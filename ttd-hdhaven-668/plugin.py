"""栖影 HDHaven 站点适配插件（TheOne-668 自维护版，基于 β v0.4.3）。v1.0.0 为 TheOne-668 自维护正式版。v1.1.0 逐项移植官方 v0.7.8 功能：ED2K/磁力离线、备注校验信息、签到防漏、手动授权兜底、额度满排队信号（侧边栏保持关闭、转发限额不预填，由 MpTtdLink 联动管理）。v1.1.1 账号卡每日上限改显自定义积分上限（接口额度分开标注）、签到获分落盘并透传。v1.1.2 介绍补 ED2K/磁力新功能、修正过时每日上限 500 文案（自定义积分上限与接口额度分开）。v1.1.3 作者署名修正为 TheOne-668。v1.1.4 对照官方 v0.7.8 补齐签到防漏：心跳记录与定时自检、补签原子抢占、查账号顺带补签、已签状态同步落盘。v1.1.5 解锁实扣落盘 spent.json 供今日消耗对账；账号卡 username 只留昵称+ID 不再截断，每日额度卡显自定义积分上限。v1.1.7 账号卡每日额度卡改显今日签到获分与今日消耗/上限（本体今日签到卡只认布尔、额外字段不渲染）。v1.1.10 读到分数（签到/解锁/查账号）第一时间写穿 token 缓存与 metadata 账号卡，TTD 页与 MpTtdLink 积分卡不再滞后；403 防护拦截不误判未授权。v1.1.8 解锁事件带 trigger（频道监控/手动区分），供工具箱合并积分监控汇总；v1.1.6 解锁事件落盘 unlock_events.json（含免费/磁力，带片名/TMDB/积分），供工具箱回传 MpTtdLink 手动台账——栖影解锁不进 TTD 日志，此前手动转存通知来源恒误显机器人/手动链接且无积分。

影视探索站点接入（与 Re0 并排）+ 每日自动签到（普通/赌狗可选、时间可设、机器人通知）。
每位用户授权自己的栖影账号，积分花自己的。v0.4.0 起适配 TgtoDrive 新插件协议：
基础配置 OAuth 自动授权；检索只读查价、绝不扣分，
付费资源显示积分，用户点转存/复制并确认后才按需解锁扣分；机器人/频道转发
栖影资源链接可识别查价，由本体按单次/每日限额决定是否解锁转存。
应用凭证由分发包内置（栖影应用审核要求），用户 Token 只存本机。
"""
import base64
import contextlib
import fcntl
import hashlib
import json
import os
import re
import secrets
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path

# 打包时由构建脚本注入真实值；源码仓库里保持占位。
CLIENT_ID = "aeb13342-38f4-447d-aa45-6fad0fc45a21"
APP_KEY = "hda_c1c8ea3ac047f764321213709e827b75ec74feb12a1af12ed63652557b7f4e21"

API = "https://hdhaven.com/api/openapi/v1"
TOKEN_URL = "https://hdhaven.com/api/openapi/oauth/token"
AUTHORIZE_URL = "https://hdhaven.com/oauth/authorize"
REDIRECT_URI = "https://example.com/hdhaven-callback"
SCOPES = "account:read checkin:write resources:read resources:unlock"
UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/131.0 Safari/537.36")
PAN_OK = {"115", "光鸭", "guangya", "ed2k", "magnet"}
PAN_QUERY = {"115": "115", "guangya": "光鸭", "ed2k": "ed2k",
             "magnet": "magnet"}
PAN_PROVIDER = {"115": "115", "光鸭": "guangya", "guangya": "guangya"}
# ED2K/磁力不是网盘分享（v1.1.0 移植官方 v0.7.8）：TgtoDrive v8.10.38 起
# resolve 解锁后返回 link_type="offline"+provider+link，由本体提交离线到
# 目标网盘并统一回执；复制返回 share_url+link_type="offline" 只复制不提交。
# 报价条目 provider 填离线目标网盘，resolve 返回 provider 须与报价一致。
OFFLINE_PANS = ("ed2k", "magnet")
OFFLINE_LABEL = {"ed2k": "ED2K", "magnet": "磁力"}
OFFLINE_TARGETS = ("115", "guangya")


def _offline_enabled(params, pan):
    return bool((params or {}).get("enable_" + pan, True))


def _any_offline_enabled(params):
    return any(_offline_enabled(params, pan) for pan in OFFLINE_PANS)


def _offline_kind(url):
    url = str(url or "")
    if url.startswith("ed2k://"):
        return "ed2k"
    if url.startswith("magnet:"):
        return "magnet"
    return ""


def _offline_target(params, override=None):
    if override in OFFLINE_TARGETS:
        return override
    t = str((params or {}).get("ed2k_target") or "115").strip()
    return t if t in OFFLINE_TARGETS else "115"
UUID_RE = re.compile(
    r"[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-"
    r"[0-9a-fA-F]{4}-[0-9a-fA-F]{12}")
CST = timezone(timedelta(hours=8))


class HavenError(RuntimeError):
    def __init__(self, code, message):
        super().__init__(message)
        self.code = code


def _request(method, url, token=None, body=None, timeout=10):
    headers = {"User-Agent": UA, "Accept": "application/json",
               "X-HDHaven-App-Key": APP_KEY}
    if token:
        headers["Authorization"] = "Bearer " + token
    data = None
    if body is not None:
        data = json.dumps(body).encode()
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return json.loads(resp.read().decode("utf-8", "replace"))
    except urllib.error.HTTPError as e:
        raw = e.read().decode("utf-8", "replace")
        try:
            payload = json.loads(raw)
        except Exception:
            payload = {}
        code = payload.get("code") or ("HTTP_%s" % e.code)
        msg = payload.get("message") or ("栖影站方防护拦截（HTTP %s），授权未失效，稍后重试" % e.code if raw.lstrip().startswith("<") else raw[:200]) or ("HTTP %s" % e.code)
        raise HavenError(code, "栖影接口错误 %s：%s" % (code, msg)) from None
    except Exception as e:
        raise HavenError("NETWORK", "连不上栖影：%s" % e) from None


def _data_dir(context):
    d = Path((context or {}).get("data_dir") or ".")
    d.mkdir(parents=True, exist_ok=True)
    return d


def _load_json(path, default):
    try:
        return json.loads(Path(path).read_text(encoding="utf-8"))
    except Exception:
        return default


def _save_json(path, obj, mode=0o600):
    path = Path(path)
    tmp = path.with_suffix(".tmp.%s" % secrets.token_hex(4))
    tmp.write_text(json.dumps(obj, ensure_ascii=False), encoding="utf-8")
    os.chmod(tmp, mode)
    os.replace(tmp, path)


@contextlib.contextmanager
def _file_lock(path):
    """同机多入口（频道/转发/探索/心跳）并发写同一 JSON 时串行化，
    防读-改-写丢更新（官方 v0.7.8 同款）。锁文件与目标同目录。"""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(str(path) + ".lock", os.O_CREAT | os.O_RDWR, 0o600)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        yield
    finally:
        fcntl.flock(fd, fcntl.LOCK_UN)
        os.close(fd)


def _update_json(path, default, fn):
    """锁内读-改-写：fn(旧值) 返回新值，返回新值。"""
    with _file_lock(path):
        new = fn(_load_json(path, default))
        _save_json(path, new)
        return new


def _sync_points(context, points, checked_in=None):
    """读到分数第一时间同步（v1.1.10，哥哥定增减都同步）。

    此前签到只写 checkin.json、解锁只写 spent.json，TTD 账号卡读
    metadata.media_accounts、MpTtdLink/工具箱读本体插件列表的
    account.balance，两处都不更新，要等用户打开 TTD 账号页触发
    oauth/account 查 /me 才刷新（2026-12-28 00:05 签到 +6 到 2919，
    上午两边仍显 2913 实证）。现凡读到余额即写穿 token.json
    （points/status_at，破 120 秒状态缓存旧值）与 metadata.json
    media_accounts.hdhaven.balance/checked_in。失败静默不挡主流程。"""
    try:
        pts = int(points)
    except (TypeError, ValueError):
        return
    if context is None:
        return
    now = int(time.time())
    try:
        def _tok(cur):
            if not isinstance(cur, dict):
                cur = {}
            cur["points"] = pts
            cur["status_at"] = now
            if checked_in is not None:
                cur["checkin_today"] = bool(checked_in)
            return cur
        _update_json(_data_dir(context) / "token.json", {}, _tok)
    except Exception:
        pass
    try:
        def _meta(cur):
            if not isinstance(cur, dict):
                cur = {}
            accts = cur.get("media_accounts")
            if not isinstance(accts, dict):
                accts = {}
            acct = accts.get("hdhaven")
            if not isinstance(acct, dict):
                acct = {}
            acct["authorized"] = True
            acct["balance"] = pts
            if checked_in is not None:
                acct["checked_in"] = bool(checked_in)
                acct["checked_in_today"] = bool(checked_in)
            # v1.1.11 签到获分/连续天数一并写穿 metadata（本体接口
            # 目前白名单剥字段，工具箱直读 checkin.json 回传 MP；
            # 此处写全供本体透传后直接可用，非今日不冒充）。
            try:
                _chk = _load_json(
                    _data_dir(context) / "checkin.json", {})
                if isinstance(_chk, dict) and str(
                        _chk.get("last_checkin_date")
                        or _chk.get("last_date") or "") == _today():
                    if _chk.get("earned") is not None and _chk.get(
                            "earned_date") in (None, _today()):
                        acct["today_earned_points"] = int(_chk["earned"])
                    if _chk.get("streak") is not None and _chk.get(
                            "streak_date") in (None, _today()):
                        acct["signin_days_total"] = int(_chk["streak"])
            except Exception:
                pass
            accts["hdhaven"] = acct
            cur["media_accounts"] = accts
            cur["updated_at"] = now
            return cur
        _update_json(_data_dir(context).parent / "metadata.json", {}, _meta)
    except Exception:
        pass


def _token(params, context):
    t = ((params or {}).get("user_token") or "").strip()
    if t:
        return t
    saved = _load_json(_data_dir(context) / "token.json", {})
    return (saved.get("access_token") or "").strip()


def _ctx_params(params, context):
    """扩展回调（resolve/消息/OAuth）的已保存设置在 context['params']。"""
    if params:
        return params
    return (context or {}).get("params") or {}


def _require_token(params, context):
    t = _token(_ctx_params(params, context), context)
    if not t:
        raise RuntimeError(
            "栖影未授权：在影视探索基础配置里点栖影「登录/授权」，"
            "跳转栖影确认授权（四项权限全勾）后自动跳回完成。")
    return t


def _api(method, path, token, body=None, timeout=10, context=None):
    if context is not None and _is_counted_path(path):
        _count_quota_use(context)
    payload = _request(method, API + path, token=token, body=body, timeout=timeout)
    data = payload.get("data", payload)
    if context is not None and isinstance(data, dict):
        _pts = data.get("points_left", data.get("points"))
        if _pts is not None and path in ("/me", "/checkin", "/checkin/gamble") \
                or (context is not None and isinstance(data, dict)
                    and data.get("points_left") is not None):
            _sync_points(context, _pts,
                         True if path.startswith("/checkin") else data.get("checkin_today"))
    return data


# ---------- 每日调用额度（v1.1.0 移植官方 v0.7.8）----------
# 检索/详情/解锁计日额度，签到与 /me 不计；额度北京时间零点重置。
# 撞额度（服务端 DAILY_QUOTA_EXCEEDED，明确未扣分）时按 TgtoDrive
# v8.10.38 协议返回 error_code="quota_exceeded"+retry_after：机器人/频道
# 由本体排队、零点重置后自动重试一次；手动检索/转存明确提示未扣分。
# 已扣费或扣费不明绝不返回额度拒绝触发重试。
QUOTA_MSG = "栖影今日额度用完，零点重置，未扣分"


def _today():
    return datetime.now(CST).strftime("%Y-%m-%d")


def _is_quota_err(e):
    return isinstance(e, HavenError) and (
        e.code == "DAILY_QUOTA_EXCEEDED" or "DAILY_QUOTA" in str(e))


def _quota_exceeded_today(context):
    state = _load_json(_data_dir(context) / "quota.json", {})
    return isinstance(state, dict) and state.get("date") == _today()


def _mark_quota(context):
    try:
        _save_json(_data_dir(context) / "quota.json",
                   {"date": _today(), "at": int(time.time())})
    except OSError:
        pass


def _is_counted_path(path):
    p = str(path or "")
    return p == "/resources" or p.startswith("/resources?") \
        or p.startswith("/resources/")


def _count_quota_use(context):
    path = _data_dir(context) / "quota_usage.json"
    state = _load_json(path, {})
    if not isinstance(state, dict) or state.get("date") != _today():
        state = {"date": _today(), "count": 0,
                 "limit": state.get("limit") if isinstance(state, dict) else None}
    state["count"] = int(state.get("count") or 0) + 1
    try:
        _save_json(path, state)
    except OSError:
        pass


def _quota_usage_text(context, limit=None):
    state = _load_json(_data_dir(context) / "quota_usage.json", {})
    if not isinstance(state, dict) or state.get("date") != _today():
        used = 0
        if limit is None and isinstance(state, dict):
            limit = state.get("limit")
    else:
        used = int(state.get("count") or 0)
        if limit is None:
            limit = state.get("limit")
    if limit is not None:
        # 记下上限供账号卡兜底显示
        try:
            cur = _load_json(_data_dir(context) / "quota_usage.json", {})
            if not isinstance(cur, dict) or cur.get("date") != _today():
                cur = {"date": _today(), "count": used}
            if cur.get("limit") != limit:
                cur["limit"] = limit
                _save_json(_data_dir(context) / "quota_usage.json", cur)
        except OSError:
            pass
        return "今日额度 %s/%s" % (used, limit)
    return "今日额度已用 %s" % used


def _retry_after_seconds():
    now = datetime.now(CST)
    nxt = (now + timedelta(days=1)).replace(
        hour=0, minute=0, second=0, microsecond=0)
    return max(1, min(86400, int((nxt - now).total_seconds()) or 1))


def _quota_errors():
    return [{"source": "hdhaven", "code": "quota_exceeded",
             "error_code": "quota_exceeded",
             "retry_after": _retry_after_seconds(),
             "error": QUOTA_MSG, "message": QUOTA_MSG}]


def _quota_search_result():
    return {"items": [], "error_code": "quota_exceeded",
            "retry_after": _retry_after_seconds(),
            "error": QUOTA_MSG, "message": QUOTA_MSG,
            "summary": QUOTA_MSG, "errors": _quota_errors()}


def _quota_resolve_result():
    return {"error_code": "quota_exceeded",
            "retry_after": _retry_after_seconds(),
            "error": QUOTA_MSG, "message": QUOTA_MSG,
            "summary": QUOTA_MSG, "errors": _quota_errors(),
            "points_spent": 0}


def _quota_message_result():
    # 不带 summary，避免短路成本体只回执不排队
    return {"claimed": True, "error_code": "quota_exceeded",
            "retry_after": _retry_after_seconds()}


# ---------- 授权 ----------

def _authorize_link(context, redirect_uri=None, state=None):
    verifier = base64.urlsafe_b64encode(secrets.token_bytes(48)).decode().rstrip("=")
    challenge = base64.urlsafe_b64encode(
        hashlib.sha256(verifier.encode()).digest()).decode().rstrip("=")
    state = state or secrets.token_hex(8)
    redirect_uri = redirect_uri or REDIRECT_URI
    _save_json(_data_dir(context) / "oauth_pending.json",
               {"code_verifier": verifier, "state": state,
                "redirect_uri": redirect_uri, "at": int(time.time())})
    qs = urllib.parse.urlencode({
        "response_type": "code", "client_id": CLIENT_ID,
        "redirect_uri": redirect_uri, "scope": SCOPES, "state": state,
        "code_challenge": challenge, "code_challenge_method": "S256"})
    return AUTHORIZE_URL + "?" + qs


def _exchange_code(code, context, redirect_uri=None):
    pending = _load_json(_data_dir(context) / "oauth_pending.json", {})
    body = {"grant_type": "authorization_code", "code": code,
            "redirect_uri": redirect_uri or pending.get("redirect_uri")
            or REDIRECT_URI}
    if pending.get("code_verifier"):
        body["code_verifier"] = pending["code_verifier"]
    payload = _request("POST", TOKEN_URL, body=body, timeout=15)
    token = payload.get("access_token") or (payload.get("data") or {}).get("access_token")
    if not token:
        raise RuntimeError("换 Token 失败：栖影没有返回 access_token。")
    _save_json(_data_dir(context) / "token.json",
               {"access_token": token, "user_number": payload.get("user_number"),
                "scope": payload.get("scope"), "at": int(time.time())})
    try:
        (_data_dir(context) / "oauth_pending.json").unlink()
    except OSError:
        pass
    return payload



def _exchange_manual(params, context):
    """内网 http 手动授权兜底：粘贴授权跳转后的完整链接提取授权码。"""
    raw = ((params or {}).get("auth_code") or "").strip()
    m = re.search(r"hdc_[a-f0-9]{64}", raw)
    if not m:
        raise RuntimeError(
            "没找到授权码：粘贴跳转后的完整链接，先保存再点「② 完成授权」。")
    return _exchange_code(m.group(0), context, redirect_uri=REDIRECT_URI)


def _record_spent(context, slug, spent, balance=None):
    """解锁实扣落盘 data/spent.json（v1.1.5）：此前只回 points_spent
    给本体、插件不记账，手动解锁扣分无处可查，MP 今日消耗栖影恒 0。
    按 slug+日期去重（重复调用走 unlocked 缓存 spent=0 不重复记）。"""
    try:
        spent = int(spent or 0)
    except (TypeError, ValueError):
        spent = 0
    if balance is not None:
        _sync_points(context, balance)
    if spent <= 0:
        return
    path = _data_dir(context) / "spent.json"
    state = _load_json(path, {})
    if not isinstance(state, dict) or not isinstance(state.get("entries"), list):
        state = {"entries": []}
    today = _today()
    if any(isinstance(e, dict) and e.get("date") == today
           and e.get("slug") == slug for e in state["entries"]):
        return
    state["entries"].append({"date": today, "at": int(time.time()),
                             "slug": slug, "points": spent,
                             "balance": balance})
    cutoff = (datetime.now(CST) - timedelta(days=90)).strftime("%Y-%m-%d")
    state["entries"] = [e for e in state["entries"]
                        if isinstance(e, dict)
                        and str(e.get("date") or "") >= cutoff][-2000:]
    try:
        _save_json(path, state)
    except OSError:
        pass


def _record_unlock_event(context, slug, spent, item=None, detail=None,
                         kind="", action="", trigger=""):
    """解锁事件落盘 data/unlock_events.json（v1.1.6，含免费/磁力）。

    栖影解锁不进 TTD 本体日志（只有通用「公开分享链接转存完成/
    离线任务提交完成」行），MpTtdLink 手动台账无从认栖影来源，
    2026-12-27 实证：手动转存免费磁力《小鬼当家2》通知显机器人、
    付费 5 分《盗梦空间》显手动链接且无积分行。事件带片名/TMDB，
    工具箱回传后 MpTtdLink 按 TMDB 精准认领。复制链接不记
    （不是转存）。同 slug 120 秒内去重防重复调用刷屏。"""
    if str(action or "") == "copy_link":
        return
    try:
        spent = max(0, int(spent or 0))
    except (TypeError, ValueError):
        spent = 0
    item = item or {}
    detail = detail or {}
    title = str(item.get("title") or detail.get("title")
                or detail.get("media_title") or "").strip()
    tmdb_id = detail.get("tmdb_id") or item.get("tmdb_id")
    if not tmdb_id:
        m = re.search(r"/(\d+)(?:[/?#]|$)", str(item.get("url") or ""))
        tmdb_id = int(m.group(1)) if m else None
    try:
        tmdb_id = int(tmdb_id) if tmdb_id else None
    except (TypeError, ValueError):
        tmdb_id = None
    path = _data_dir(context) / "unlock_events.json"
    state = _load_json(path, {})
    if not isinstance(state, dict) or not isinstance(state.get("events"), list):
        state = {"events": []}
    now = int(time.time())
    if any(isinstance(e, dict) and e.get("slug") == slug
           and abs(now - int(e.get("at") or 0)) <= 120
           for e in state["events"]):
        return
    state["events"].append({"at": now, "slug": slug, "points": spent,
                            "title": title, "tmdb_id": tmdb_id,
                            "kind": kind or "",
                            "trigger": trigger or ""})
    cutoff = now - 90 * 86400
    state["events"] = [e for e in state["events"]
                       if isinstance(e, dict)
                       and int(e.get("at") or 0) >= cutoff][-200:]
    try:
        _save_json(path, state)
    except OSError:
        pass



def _mark_monitor_slug(context, slug):
    """机器人/频道转发识别命中时标记 slug（v1.1.8）。

    本体随后调 resolve_resource 解锁转存，事件 trigger 记
    channel_monitor，工具箱据此纳入积分监控解锁汇总；
    手动/TTD搜索解锁无标记，不进监控汇总防与整合通知重复。
    """
    try:
        path = _data_dir(context) / "monitor_pending.json"
        state = _load_json(path, {})
        if not isinstance(state, dict):
            state = {}
        now = int(time.time())
        state = {k: v for k, v in state.items()
                 if now - int(v or 0) < 86400}
        state[str(slug)] = now
        _save_json(path, state)
    except Exception:
        pass


def _pop_monitor_trigger(context, slug):
    """resolve 时认领监控标记：2 小时内标记过记 channel_monitor。"""
    try:
        path = _data_dir(context) / "monitor_pending.json"
        state = _load_json(path, {})
        if not isinstance(state, dict):
            return ""
        at = int(state.pop(str(slug), 0) or 0)
        if at:
            _save_json(path, state)
            if int(time.time()) - at < 7200:
                return "channel_monitor"
    except Exception:
        pass
    return ""


def _today_spent(context):
    """今日解锁实扣合计（spent.json 台账；无台账为 0，不编造）。"""
    if context is None:
        return None
    try:
        state = _load_json(_data_dir(context) / "spent.json", {})
    except Exception:
        return None
    if not isinstance(state, dict):
        return 0
    today = _today()
    total = 0
    for e in state.get("entries") or []:
        if isinstance(e, dict) and e.get("date") == today:
            try:
                total += max(0, int(e.get("points") or 0))
            except (TypeError, ValueError):
                pass
    return total


def _forward_limits(context):
    """转发/解锁积分限额（MpTtdLink 联动写 metadata.media_messages）：
    这是用户自定义的单次/每日积分上限，与栖影接口每日调用额度
    api_daily_limit 是两回事，账号卡必须分开标注（v1.1.1）。"""
    try:
        meta = _load_json(_data_dir(context).parent / "metadata.json", {})
        mm = ((meta.get("media_messages") or {}).get("hdhaven") or {}) \
            if isinstance(meta, dict) else {}
        return mm.get("max_points"), mm.get("daily_points")
    except Exception:
        return None, None


def _checkin_state_is_today(state, today=None):
    if not isinstance(state, dict):
        return False
    today = today or _today()
    return today in (state.get("last_date"),
                     state.get("last_checkin_date"))


def _today_checkin(context):
    """今日签到落盘记录：earned 为签到接口返回的获分（v1.1.1 起保存，
    此前只存余额、事后查不到获分）；非今日记录不冒充今日。"""
    try:
        state = _load_json(_data_dir(context) / "checkin.json", {})
    except Exception:
        state = {}
    if not _checkin_state_is_today(state):
        return {}
    # v1.1.12：earned/streak 带各自日期后，旧值即使被状态日期带到
    # 今日也不能冒充今日数据；无日期字段的同日旧记录继续兼容。
    state = dict(state)
    for field in ("earned", "streak"):
        field_date = state.get(field + "_date")
        if field_date and field_date != _today():
            state[field] = None
    return state


def _daily_quota_text(checked, earned, today_spent, daily_points):
    """账号卡「每日额度」卡文案：今日签到获分 + 今日消耗/自定义上限。"""
    if checked and earned is not None:
        sign = "签到 +%s分" % earned
    elif checked:
        sign = "签到获分未记录"
    else:
        sign = "今日未签到"
    spent = today_spent if today_spent is not None else 0
    if daily_points is not None:
        return "%s · 今日消耗 %s/%s分" % (sign, spent, daily_points)
    return "%s · 今日消耗 %s分" % (sign, spent)

def _status_payload(me, context=None):
    """基础配置账号卡：协议只渲染 username + balance 两字段，
    把等级/ID/签到/限额拼进 username 富文本对齐 RE0 富卡片观感；
    另附 detail 等结构化字段，本体若透传可直接用，不透传也无害。
    每日上限显用户自定义积分上限（联动 daily_points），栖影接口
    每日调用额度 api_daily_limit 单独标「接口额度」，不再混为一谈。
    签到获分取本地落盘 earned（接口 /me 无此字段），无记录不编造。"""
    me = me or {}
    level = (me.get("level") or {}).get("name") if isinstance(me.get("level"), dict) else me.get("level")
    # v1.1.5 本体账号卡按结构化字段分卡渲染（账号/等级/积分/今日
    # 签到/每日额度各一张），username 再拼长串会被截断且与等级、
    # 签到卡重复。username 只留昵称+ID，完整信息进 detail。
    parts = [str(me.get("nickname") or "栖影账号")]
    if me.get("user_number") is not None:
        parts.append("ID %s" % me.get("user_number"))
    detail_parts = list(parts)
    if level:
        detail_parts.append(str(level))
    chk = _today_checkin(context) if context is not None else {}
    earned = chk.get("earned")
    checked = me.get("checkin_today")
    if chk:
        # 本地今日签到记录（含刚补签）优先于 /me 缓存的旧状态
        checked = True
    if checked is not None:
        label = "今日已签" if checked else "今日未签"
        if checked and earned is not None:
            label += " +%s分" % earned
        detail_parts.append(label)
    max_points, daily_points = _forward_limits(context) \
        if context is not None else (None, None)
    if daily_points is not None:
        detail_parts.append("每日积分上限 %s分" % daily_points)
    today_spent = _today_spent(context)
    if today_spent:
        detail_parts.append("今日已花 %s分" % today_spent)
    if me.get("api_daily_limit") is not None:
        detail_parts.append("接口额度 %s次/日" % me.get("api_daily_limit"))
    detail = " · ".join(detail_parts[1:])
    return {"authorized": True, "username": " · ".join(parts),
            "balance": me.get("points"),
            "nickname": me.get("nickname"), "level": level,
            "user_number": me.get("user_number"),
            "checkin_today": checked,
            "checked_in": checked,
            "checked_in_today": checked,
            "today_earned_points": earned if checked else None,
            "today_spent_points": today_spent,
            "signin_days_total": me.get("signin_days_total")
            or chk.get("streak"),
            "forward_max_points": max_points,
            "forward_daily_points": daily_points,
            "daily_points_limit": daily_points,
            "api_daily_limit": me.get("api_daily_limit"),
            # 本体账号卡只渲染 username/level/balance/checked_in/
            # daily_quota/expires_at，checked_in 只认布尔显已签到/未签到，
            # today_earned/spent 额外字段不渲染（v1.1.7 实查本体 JS）。
            # 故每日额度卡写成「签到 +X分 · 今日消耗 Y/上限分」，
            # 今日获分无落盘记录如实写未记录，不编造；数值口径仍在
            # forward_daily_points/today_*_points 字段供程序读取。
            "daily_quota": _daily_quota_text(checked, earned,
                                             today_spent, daily_points),
            "detail": detail, "description": detail}


def _account_status(token, context):
    """查 /me 并缓存公开状态到 token.json，不动 access_token。

    /me 不计日额度，但本体频繁刷新状态时走 2 分钟缓存少打接口
    （官方 v0.7.8 同款）；账号卡的签到获分/自定义限额仍实时读本地。
    /me 查到今日已签（网页/他处签的）同步落盘，心跳不再重复打签到接口。
    """
    saved0 = _load_json(_data_dir(context) / "token.json", {})
    if isinstance(saved0, dict) and saved0.get("access_token") == token \
            and saved0.get("status_at") \
            and time.time() - saved0["status_at"] < 120 \
            and saved0.get("points") is not None:
        chk = _today_checkin(context)
        if chk.get("points") is not None \
                and chk.get("points") != saved0.get("points"):
            _sync_points(context, chk.get("points"), True)
            saved0 = dict(saved0, points=chk.get("points"),
                          checkin_today=True)
        return _status_payload(saved0, context)
    me = _api("GET", "/me", token, timeout=10, context=context) or {}
    if me.get("checkin_today"):
        _remember_checkin_today(context, me.get("points"))
    _sync_points(context, me.get("points"), me.get("checkin_today"))
    saved = _load_json(_data_dir(context) / "token.json", {})
    if isinstance(saved, dict) and saved.get("access_token") == token:
        for k in ("nickname", "points", "level", "user_number",
                  "checkin_today", "api_daily_limit"):
            if me.get(k) is not None:
                saved[k] = me.get(k)
        saved["status_at"] = int(time.time())
        try:
            _save_json(_data_dir(context) / "token.json", saved)
        except OSError:
            pass
    return _status_payload(me, context)


# ---------- 新协议 OAuth 回调（基础配置登录） ----------

def build_oauth_url(context):
    """dynamic 授权：PKCE challenge 现生成，verifier 存 data_dir。

    state 与 redirect_uri 由本体写入（context 里有就用 context 的，
    本体随后覆盖也一致）；栖影为动态回调，接受本体回调地址。
    """
    context = context or {}
    return _authorize_link(context,
                           redirect_uri=context.get("redirect_uri"),
                           state=context.get("state"))


def handle_oauth_callback(code, state, context):
    context = context or {}
    _exchange_code(str(code or "").strip(), context,
                   redirect_uri=context.get("redirect_uri"))
    token = _require_token(None, context)
    try:
        return _account_status(token, context)
    except Exception:
        return {"authorized": True}


def get_oauth_status(context):
    context = context or {}
    token = _token(_ctx_params(None, context), context)
    if not token:
        return {"authorized": False}
    # 查账号顺带补签（官方 v0.7.8 同款）：没建心跳计划时，
    # 打开基础配置看账号状态也能把今日签到补上。
    _maybe_checkin(None, context)
    try:
        return _account_status(token, context)
    except HavenError as e:
        if e.code in ("UNAUTHORIZED", "HTTP_401") \
               :
            return {"authorized": False}
        saved = _load_json(_data_dir(context) / "token.json", {})
        return _status_payload(saved, context)


def logout_oauth(context):
    context = context or {}
    for name in ("token.json", "oauth_pending.json"):
        try:
            (_data_dir(context) / name).unlink()
        except FileNotFoundError:
            pass
    return {"authorized": False}


# ---------- 签到 ----------

def _checkin_time(params):
    raw = str((params or {}).get("checkin_time") or "00:05").strip()
    m = re.match(r"^(\d{1,2}):(\d{2})$", raw)
    if not m or int(m.group(1)) > 23 or int(m.group(2)) > 59:
        return 0, 5
    return int(m.group(1)), int(m.group(2))


def _notify_text(me, mode, data, already=False, test=False):
    # 样式与本体 Re0 签到机器人通知完全对齐（半角冒号、分行口径一致）：
    # 栖影签到成功: OAuth授权账号（每日签到）
    # 响应: 签到成功，获得 X 积分
    # 账号: 昵称（@id，ID 编号）/ 等级 / 积分 / 签到 / 额度
    # 栖影无邮箱、累计签到天数、分享数字段，不编造：账号用 @id，
    # 签到行只写今日已签（接口给了连续天数才附），额度用每日调用上限。
    me = me or {}
    earned = data.get("earned")
    points = data.get("points", me.get("points"))
    streak = data.get("checkin_streak")
    kind = "赌狗签到" if mode == "gamble" else "每日签到"
    lines = ["栖影签到成功: OAuth授权账号（%s）" % kind]
    if test:
        resp = "签到通知测试，今日%s签到" % ("已" if me.get("checkin_today") else "未")
    elif already:
        resp = "今日已签到"
    elif earned is None:
        resp = "签到成功"
    elif earned >= 0:
        resp = "签到成功，获得 %s 积分" % earned
    else:
        resp = "签到成功，扣除 %s 积分" % abs(earned)
    if not test and not already and mode == "gamble" and data.get("outcome"):
        resp += "（%s" % data["outcome"]
        if data.get("multiplier") is not None:
            resp += " ×%s" % data["multiplier"]
        if data.get("base") is not None:
            resp += "，基础 %s" % data["base"]
        resp += "）"
    lines.append("响应: " + resp)
    nickname = me.get("nickname") or ""
    uid = me.get("id") or ""
    number = me.get("user_number")
    account = nickname
    extra = []
    if uid and uid != nickname:
        extra.append("@" + str(uid))
    elif uid:
        extra.append("@" + str(uid))
    if number is not None:
        extra.append("ID %s" % number)
    if extra:
        account += "（%s）" % "，".join(extra)
    if account:
        lines.append("账号: " + account)
    level = (me.get("level") or {}).get("name")
    if level:
        lines.append("等级: %s" % level)
    if points is not None:
        lines.append("积分: {:,}".format(points) if isinstance(points, (int, float))
                     else "积分: %s" % points)
    checkin = "签到: 今日已签"
    if streak:
        checkin += "，连续 %s 天" % streak
    lines.append(checkin)
    limit = me.get("api_daily_limit")
    if limit is not None:
        lines.append("额度: 每日调用上限 %s" % limit)
    return "\n".join(lines)


def _send_notify(params, text):
    """用本体已配置的 Telegram 通知机器人推送。返回说明，失败不抛错。"""
    if not (params or {}).get("notify_checkin", True):
        return "机器人通知已关闭。"
    ttd = ((params or {}).get("ttd_token") or "").strip()
    if not ttd:
        return "未填 TTD OpenAPI 令牌，未发机器人通知（结果已记运行记录）。"
    try:
        req = urllib.request.Request(
            "http://127.0.0.1:12366/api/notify-bots",
            headers={"Authorization": "Bearer " + ttd,
                     "X-Toolbox-Request": "1"})
        with urllib.request.urlopen(req, timeout=10) as resp:
            cfg = json.loads(resp.read().decode("utf-8", "replace"))
        bots = cfg.get("bots") or []
        bot = next((b for b in bots if b.get("is_system")), bots[0] if bots else None)
        if not bot or not bot.get("bot_token") or not bot.get("admin_user_id"):
            return "本体未配置通知机器人，未发通知。"
        body = json.dumps({"chat_id": bot["admin_user_id"],
                           "text": text}).encode()
        req = urllib.request.Request(
            "https://api.telegram.org/bot%s/sendMessage" % bot["bot_token"],
            data=body, headers={"Content-Type": "application/json",
                                "User-Agent": UA}, method="POST")
        with urllib.request.urlopen(req, timeout=15) as resp:
            ok = json.loads(resp.read().decode("utf-8", "replace")).get("ok")
        return "机器人通知已发送。" if ok else "机器人通知发送失败。"
    except Exception as e:
        return "机器人通知发送失败：%s" % e


def _derive_checkin_values(context, prev, today, points, mode="normal"):
    """v1.1.13：接口只回 already_checked_in、earned/streak 为 null 时，
    用昨日落盘记录推导今日获分/连续天数（2026-12-30 实证：00:05
    定时签到拿到 already，昨日 +6/连续4天、余额 2925->2931，
    旧逻辑跨日丢弃昨日值后 earned/streak 双 null，MP 卡显
    「已签到 分」+累计 - 天）。

    推导条件（缺一不推，不编造）：
    - 上一条记录日期恰为昨日（连续天数 = 昨日 streak + 1）；
    - 获分 = 今日余额 - 昨日签到后余额 + 其后本插件台账消耗，
      普通签到落在 1..50、赌狗落在 -50..50 非零才认。
    返回 (earned, streak)，推不出为 (None, None) 对应项。"""
    if not isinstance(prev, dict):
        return None, None
    prev_date = prev.get("last_checkin_date") or prev.get("last_date")
    try:
        yesterday = (datetime.strptime(today, "%Y-%m-%d")
                     - timedelta(days=1)).strftime("%Y-%m-%d")
    except (TypeError, ValueError):
        return None, None
    if prev_date != yesterday:
        return None, None
    streak = None
    try:
        prev_streak = int(prev.get("streak"))
        if prev_streak >= 1:
            streak = prev_streak + 1
    except (TypeError, ValueError):
        pass
    earned = None
    try:
        delta = int(points) - int(prev.get("points"))
    except (TypeError, ValueError):
        return None, streak
    # 昨日签到后经本插件解锁的消耗会压低余额差，台账补回
    try:
        spent_state = _load_json(_data_dir(context) / "spent.json", {})
        entries = spent_state.get("entries") \
            if isinstance(spent_state, dict) else None
        prev_at = float(prev.get("at") or 0)
        for entry in entries or []:
            if not isinstance(entry, dict):
                continue
            try:
                if float(entry.get("at") or 0) > prev_at:
                    delta += int(entry.get("points") or 0)
            except (TypeError, ValueError):
                continue
    except Exception:
        pass
    if mode == "gamble":
        if -50 <= delta <= 50 and delta != 0:
            earned = delta
    elif 1 <= delta <= 50:
        earned = delta
    return earned, streak


def _checkin(params, context, scheduled=False, quick=False):
    params = params or {}
    if scheduled and not params.get("auto_checkin", True):
        return "自动签到已关闭，跳过。"
    now = datetime.now(CST)
    today = now.strftime("%Y-%m-%d")
    state_path = _data_dir(context) / "checkin.json"
    state = _load_json(state_path, {})
    if not isinstance(state, dict):
        state = {}
    # 本地记录今日已签直接跳过，不打接口（手动/定时一致）
    if state.get("last_date") == today \
            or state.get("last_checkin_date") == today:
        return "栖影今日已签到（本地记录 %s），跳过。" % today
    if scheduled:
        hh, mm = _checkin_time(params)
        if (now.hour, now.minute) < (hh, mm):
            return "未到签到时间 %02d:%02d，跳过。" % (hh, mm)
    mode = "gamble" if params.get("checkin_mode") == "gamble" else "normal"
    token = _require_token(params, context)
    path = "/checkin/gamble" if mode == "gamble" else "/checkin"
    data = _api("POST", path, token, body={}, timeout=8 if quick else 15, context=context)
    already = bool(data.get("already_checked_in"))
    earned = data.get("earned")
    streak = data.get("checkin_streak")
    points = data.get("points")
    def _merge(cur):
        if not isinstance(cur, dict):
            cur = {}
        # v1.1.12：已签到时接口可能只回 already_checked_in，
        # earned/checkin_streak 为 null；同日已落盘的获分/连续天数
        # 不能被 null 覆盖。跨日旧值不保留，避免昨日数据冒充今日。
        same_day = _checkin_state_is_today(cur, today)

        def _keep(field, value):
            if value is not None:
                return value
            if not same_day:
                return None
            field_date = cur.get(field + "_date")
            if field_date and field_date != today:
                return None
            return cur.get(field)

        e = _keep("earned", earned)
        s = _keep("streak", streak)
        derived = False
        if e is None or s is None:
            # v1.1.13：already 且接口不给获分/天数时按昨日记录推导；
            # prev 取锁内 cur（跨日时仍是昨日记录），推导值标注来源。
            d_earned, d_streak = _derive_checkin_values(
                context, cur, today, points, mode)
            if e is None and d_earned is not None:
                e, derived = d_earned, True
            if s is None and d_streak is not None:
                s, derived = d_streak, True
        if not same_day:
            # 保留昨日基线，事后可复核推导、不被今日记录覆盖丢失
            cur["prev_checkin_date"] = \
                cur.get("last_checkin_date") or cur.get("last_date")
            cur["prev_points"] = cur.get("points")
            cur["prev_streak"] = cur.get("streak")
        cur["earned_derived"] = derived
        cur.update({"last_date": today, "last_checkin_date": today,
                    "points": points, "streak": s, "mode": mode,
                    "earned": e, "already_checked_in": already,
                    "at": int(time.time())})
        if e is not None:
            cur["earned_date"] = today
        else:
            cur.pop("earned_date", None)
        if s is not None:
            cur["streak_date"] = today
        else:
            cur.pop("streak_date", None)
        return cur
    try:
        _update_json(state_path, {}, _merge)
    except OSError:
        pass
    _sync_points(context, points, True)
    if already:
        return "栖影今日已签到，积分余额 %s。" % points
    me = {}
    try:
        me = _api("GET", "/me", token, timeout=5 if quick else 10, context=context) or {}
    except Exception:
        pass
    label = "赌狗签到" if mode == "gamble" else "签到"
    msg = "栖影%s成功，获得 %s 积分，余额 %s" % (label, earned, points)
    if mode == "gamble" and data.get("outcome"):
        msg += "（%s ×%s）" % (data["outcome"], data.get("multiplier"))
    if streak:
        msg += "，连续签到 %s 天" % streak
    msg += "。"
    msg += _send_notify(params, _notify_text(me, mode, data))
    return msg


def _remember_checkin_today(context, points=None):
    """把今日已签记进本地 checkin.json（/me 查到已签时同步），
    之后 _checkin 先读本地日期即可跳过；锁内合并，不覆盖已落盘的获分。
    v1.1.13：跨日同步时按昨日记录+今日余额推导获分/连续天数，
    不再把 earned/streak 清成 null 丢掉显示数据。"""
    path = _data_dir(context) / "checkin.json"
    state = _load_json(path, {})
    if isinstance(state, dict) and (
            state.get("last_checkin_date") == _today()
            or state.get("last_date") == _today()):
        return

    def _set(cur):
        if not isinstance(cur, dict):
            cur = {}
        if not _checkin_state_is_today(cur):
            # 跨日同步“今日已签”：昨日 earned 不能冒充今日，但可按
            # 昨日基线+今日余额推导（v1.1.13）；推不出才留 null。
            d_earned, d_streak = _derive_checkin_values(
                context, cur, _today(), points)
            cur["prev_checkin_date"] = \
                cur.get("last_checkin_date") or cur.get("last_date")
            cur["prev_points"] = cur.get("points")
            cur["prev_streak"] = cur.get("streak")
            cur["earned"] = d_earned
            cur["streak"] = d_streak
            cur["earned_derived"] = d_earned is not None \
                or d_streak is not None
            if d_earned is not None:
                cur["earned_date"] = _today()
            else:
                cur.pop("earned_date", None)
            if d_streak is not None:
                cur["streak_date"] = _today()
            else:
                cur.pop("streak_date", None)
            if points is not None:
                cur["points"] = points
        cur["last_checkin_date"] = _today()
        cur["last_date"] = _today()
        return cur
    try:
        _update_json(path, {}, _set)
    except OSError:
        pass


def _maybe_checkin(params, context):
    """补签兜底（v1.1.0）：没建心跳计划时，到签到时间后检索/转发/查账号
    顺带自动补签；失败静默不挡主流程，30 分钟内不重试。"""
    try:
        params = _ctx_params(params, context)
        if not params.get("auto_checkin", True):
            return
        now = datetime.now(CST)
        if (now.hour, now.minute) < _checkin_time(params):
            return
        if not _token(params, context):
            return
        today = _today()
        claimed = []

        def _claim(state):
            # 锁内抢占：并发入口（检索/转发/查账号）只有一个能补签，
            # 其余看到 last_attempt_at 在 30 分钟内直接跳过。
            if not isinstance(state, dict):
                state = {}
            if state.get("last_checkin_date") == today \
                    or state.get("last_date") == today:
                return state
            try:
                last_attempt = float(state.get("last_attempt_at") or 0)
            except (TypeError, ValueError):
                last_attempt = 0
            if time.time() - last_attempt < 1800:
                return state
            state["last_attempt_at"] = int(time.time())
            claimed.append(True)
            return state

        _update_json(_data_dir(context) / "checkin.json", {}, _claim)
        if claimed:
            _checkin(params, context, scheduled=True, quick=True)
    except Exception:
        pass


def _notify_test(params, context):
    token = _require_token(params, context)
    me = _api("GET", "/me", token, timeout=15, context=context)
    mode = "gamble" if (params or {}).get("checkin_mode") == "gamble" else "normal"
    data = {"points": me.get("points")}
    text = _notify_text(me, mode, data, test=True)
    return "通知测试：" + _send_notify(params, text) + "\n" + text


# ---------- 影视探索检索 ----------

def _title_of(r):
    parts = []
    base = (r.get("title") or "").strip()
    media = (r.get("media_title") or "").strip()
    if base:
        parts.append(base)
    elif media:
        parts.append(media)
    ep = (r.get("episode_range") or "").strip()
    if ep and ep not in " ".join(parts):
        parts.append(ep)
    for key in ("video_resolution", "source", "version_tags"):
        for v in (r.get(key) or []):
            if v and v not in " ".join(parts):
                parts.append(str(v))
    return " ".join(parts) or media or "栖影资源"


def _quote_item(r, params=None, target_override=None):
    """栖影资源行 -> 新协议 resolve 条目（只读查价，不解锁不扣分）。

    ED2K/磁力 provider 填离线目标网盘（默认 115，设置可改光鸭；
    频道监控按频道目标网盘），备注标明离线类型、原站校验结果、
    文件数与原始文件名（v1.1.0 移植官方 v0.7.8）。集数保留原文。
    """
    pan = (r.get("pan_type") or "").strip()
    if pan in OFFLINE_PANS:
        provider = _offline_target(params, target_override)
    else:
        provider = PAN_PROVIDER.get(pan)
    slug = (r.get("slug") or "").strip()
    if not provider or not slug:
        return None
    owned = bool(r.get("is_unlocked"))
    try:
        points = int(r.get("unlock_points") or 0)
    except (TypeError, ValueError):
        points = 0
    remark_bits = []
    if owned:
        remark_bits.append("已解锁")
    elif points:
        remark_bits.append("解锁需 %s 积分" % points)
    else:
        remark_bits.append("免费")
    if pan in OFFLINE_PANS:
        remark_bits.append("%s离线到%s" % (
            OFFLINE_LABEL[pan], "115" if provider == "115" else "光鸭"))
    elif pan:
        remark_bits.append(pan)
    if r.get("share_size"):
        remark_bits.append(str(r["share_size"]))
    if r.get("episode_range"):
        remark_bits.append(str(r["episode_range"]))
    validate = str(r.get("validate_status") or "").strip().lower()
    if validate == "valid":
        remark_bits.append("校验有效")
    elif validate in ("invalid", "expired", "dead"):
        remark_bits.append("校验失效")
    try:
        file_count = int(r.get("file_count") or 0)
    except (TypeError, ValueError):
        file_count = 0
    if file_count > 1:
        remark_bits.append("%d 个文件" % file_count)
    upstream_remark = str(r.get("remark") or "").strip()
    if upstream_remark and upstream_remark not in " · ".join(remark_bits):
        remark_bits.append(upstream_remark[:300])
    item = {"title": _title_of(r), "link_type": "resolve", "slug": slug,
            "provider": provider,
            "unlock_points": 0 if owned else points,
            "points_known": True, "is_unlocked": owned,
            "url": "https://hdhaven.com/media/%s/%s" % (
                r.get("media_type") or "movie", r.get("tmdb_id") or ""),
            "remark": " · ".join(remark_bits),
            "sharer": ((r.get("user") or {}).get("nickname") or ""),
            "published_at": r.get("created_at") or ""}
    if validate:
        item["validate_status"] = validate
    if r.get("share_size"):
        item["size"] = str(r["share_size"])
    if r.get("video_resolution"):
        item["resolution"] = str(r["video_resolution"][0])
    if r.get("source"):
        item["source_tags"] = [str(v) for v in r["source"] if v]
    if r.get("unlocked_users_count") is not None:
        item["unlocked_users_count"] = r["unlocked_users_count"]
    if r.get("subtitle_language"):
        item["subtitle_languages"] = r["subtitle_language"]
    if r.get("subtitle_type"):
        item["subtitle_types"] = r["subtitle_type"]
    return item


def search_resources(query, params, context):
    """只读检索：返回 resolve 条目带积分报价，绝不调用解锁、绝不扣分。

    用户在影视探索点转存/复制并确认积分后，本体才调 resolve_resource。
    """
    params = _ctx_params(params, context)
    token = _require_token(params, context)
    if not (params.get("enable_115", True) or params.get("enable_guangya", True)
            or _any_offline_enabled(params)):
        return {"items": []}
    provider = (query.get("provider") or "").strip()
    if provider and provider not in PAN_QUERY:
        return {"items": []}
    if provider == "115" and not params.get("enable_115", True) \
            and not _any_offline_enabled(params):
        return {"items": []}
    if provider == "guangya" and not params.get("enable_guangya", True) \
            and not _any_offline_enabled(params):
        return {"items": []}
    if provider in OFFLINE_PANS and not _offline_enabled(params, provider):
        return {"items": []}
    _maybe_checkin(params, context)
    qs = {"page": 1, "page_size": 30, "sort": "newest"}
    if query.get("tmdb_id"):
        qs["tmdb_id"] = str(query["tmdb_id"])
    elif query.get("title"):
        qs["q"] = str(query["title"])[:100]
    else:
        return {"items": []}
    if query.get("media_type") in ("movie", "tv"):
        qs["type"] = query["media_type"]
    if query.get("season"):
        qs["season"] = int(query["season"])
    if query.get("episode"):
        qs["episode"] = int(query["episode"])
    # provider=115/光鸭时不带 pan：ED2K/磁力离线到该网盘也要一并出，
    # 拉全部原始行本地过滤；只查 ed2k/magnet 时才带 pan 缩小范围。
    if provider in OFFLINE_PANS:
        qs["pan"] = PAN_QUERY[provider]
    # 检索缓存+瞬时错误重试：栖影接口偶发快速报错/限流时，
    # 旧版单次请求直接失败、本体显示「站点查询失败」。
    # 同一查询 2 分钟内走缓存；接口报错先重试一次，
    # 仍失败则用 10 分钟内缓存兜底，没有缓存才报错。
    cache_key = json.dumps([qs, provider,
                            bool(params.get("enable_115", True)),
                            bool(params.get("enable_guangya", True)),
                            bool(params.get("enable_ed2k", True)),
                            bool(params.get("enable_magnet", True)),
                            _offline_target(params)],
                           sort_keys=True, ensure_ascii=False)
    cache_path = _data_dir(context) / "search_cache.json"
    cache = _load_json(cache_path, {})
    hit = cache.get(cache_key) or {}
    if hit.get("items") is not None and time.time() - hit.get("at", 0) < 120:
        return {"items": hit["items"]}
    data = None
    last_err = None
    for attempt, tmo in enumerate((8, 6)):
        try:
            data = _api("GET", "/resources?" + urllib.parse.urlencode(qs),
                        token, timeout=tmo, context=context)
            last_err = None
            break
        except HavenError as e:
            last_err = e
            code = str(e.code or "")
            transient = (code == "NETWORK" or "429" in code
                         or code.startswith("HTTP_5"))
            if not transient or attempt:
                break
            time.sleep(0.6)
    if last_err is not None:
        if hit.get("items") is not None and time.time() - hit.get("at", 0) < 600:
            return {"items": hit["items"]}
        if _is_quota_err(last_err):
            _mark_quota(context)
            return _quota_search_result()
        raise last_err
    rows = data if isinstance(data, list) else (data.get("items") or [])
    items = []
    for r in rows[:30]:
        pan = (r.get("pan_type") or "").strip()
        if pan and pan not in PAN_OK:
            continue
        if pan == "115" and not params.get("enable_115", True):
            continue
        if pan in ("光鸭", "guangya") and not params.get("enable_guangya", True):
            continue
        if pan in OFFLINE_PANS and not _offline_enabled(params, pan):
            continue
        if provider in OFFLINE_TARGETS and pan not in OFFLINE_PANS \
                and PAN_PROVIDER.get(pan) != provider:
            continue
        if provider in OFFLINE_PANS and pan != provider:
            continue
        if r.get("validate_status") == "invalid":
            continue
        item = _quote_item(
            r, params,
            target_override=provider if provider in OFFLINE_TARGETS else None)
        if item:
            items.append(item)
    items = items[:100]
    cache[cache_key] = {"at": time.time(), "items": items}
    # 只保留最近 30 条查询缓存，防文件无限长
    if len(cache) > 30:
        for k in sorted(cache, key=lambda k: cache[k].get("at", 0))[:-30]:
            cache.pop(k, None)
    try:
        _save_json(cache_path, cache)
    except OSError:
        pass
    return {"items": items}


def _offline_result(url, provider, action, spent, balance=None):
    """磁力/ED2K 解锁结果：转存返回 link_type=offline 交本体离线到
    provider 网盘；复制只回 share_url 不提交。provider 与报价一致。"""
    if action == "copy_link":
        out = {"share_url": url, "link_type": "offline",
               "points_spent": spent}
    else:
        out = {"link_type": "offline", "provider": provider,
               "link": url, "points_spent": spent}
    if balance is not None:
        out["balance"] = balance
    return out


def resolve_resource(item, action, context):
    """点转存/复制确认后才解锁：查最新价，超 max_points 不扣分返回
    price_changed；解锁把 max_points 提交栖影（服务端强制上限），
    已解锁/免费/重复调用不重复扣分。"""
    context = context or {}
    params = _ctx_params(None, context)
    token = _require_token(params, context)
    slug = str((item or {}).get("slug") or "").strip()
    if not slug:
        raise RuntimeError("栖影资源标识缺失，请重新检索后再点转存/复制。")
    try:
        max_points = int(context.get("max_points",
                                     (item or {}).get("max_points", 0)) or 0)
    except (TypeError, ValueError):
        max_points = 0
    _trigger = _pop_monitor_trigger(context, slug) or str(
        (context or {}).get("trigger")
        or (context or {}).get("source") or "")
    if _trigger not in ("channel_monitor",):
        _trigger = "manual_or_search"
    cache_path = _data_dir(context) / "unlocked.json"
    cache = _load_json(cache_path, {})
    provider = str((item or {}).get("provider") or "115").strip()
    if provider not in OFFLINE_TARGETS:
        provider = "115"
    hit = cache.get(slug)
    if hit and hit.get("url"):
        _record_unlock_event(context, slug, 0, item=item,
                             kind=_offline_kind(hit["url"]) or "share",
                             action=action, trigger=_trigger)
        if _offline_kind(hit["url"]):
            return _offline_result(hit["url"], provider, action, 0)
        out = {"share_url": hit["url"], "points_spent": 0}
        if hit.get("access_code"):
            out["password"] = hit["access_code"]
        return out
    try:
        detail = _api("GET", "/resources/" + urllib.parse.quote(slug, safe=""),
                      token, timeout=8, context=context) or {}
    except HavenError as e:
        if _is_quota_err(e):
            _mark_quota(context)
            return _quota_resolve_result()
        raise
    owned = bool(detail.get("is_unlocked"))
    try:
        price = int(detail.get("unlock_points") or 0)
    except (TypeError, ValueError):
        price = 0
    if not owned and price > max_points:
        return {"error": "price_changed"}
    if _quota_exceeded_today(context):
        return _quota_resolve_result()
    balance_before = None
    if not owned and price > 0:
        try:
            balance_before = (_api("GET", "/me", token, timeout=8,
                                  context=context)
                              or {}).get("points")
        except Exception:
            balance_before = None
    try:
        data = _api("POST",
                    "/resources/%s/unlock" % urllib.parse.quote(slug, safe=""),
                    token, body={"max_points": max_points}, timeout=10,
                    context=context) or {}
    except HavenError as e:
        if e.code == "PRICE_EXCEEDS_LIMIT":
            return {"error": "price_changed"}
        if _is_quota_err(e):
            _mark_quota(context)
            return _quota_resolve_result()
        raise
    url = (data.get("url") or "").strip().splitlines()[0].strip() \
        if data.get("url") else ""
    if not url:
        raise RuntimeError("栖影解锁未返回分享链接，未转存；请查栖影积分流水确认是否扣分。")
    balance = data.get("points_left")
    if data.get("already_owned") or owned or price == 0:
        spent = 0
    elif balance_before is not None and balance is not None:
        spent = max(0, int(balance_before) - int(balance))
    else:
        spent = price
    cache[slug] = {"url": url, "access_code": data.get("access_code") or "",
                   "at": int(time.time()), "points": spent}
    _record_spent(context, slug, spent, balance=balance)
    _record_unlock_event(context, slug, spent, item=item, detail=detail,
                         kind=_offline_kind(url) or "share", action=action,
                         trigger=_trigger)
    try:
        _save_json(cache_path, cache)
    except OSError:
        pass
    if _offline_kind(url):
        return _offline_result(url, provider, action, spent, balance=balance)
    out = {"share_url": url, "points_spent": spent}
    if data.get("access_code"):
        out["password"] = data["access_code"]
    if balance is not None:
        out["balance"] = balance
    return out


def handle_message(message, context):
    """机器人/频道转发栖影资源链接：只识别查价返回 item，不在消息内解锁。

    本体按用户设置的单次/每日积分限额检查后，再调 resolve_resource。
    """
    context = context or {}
    params = _ctx_params(None, context)
    links = (message or {}).get("links") or []
    if not links:
        return None
    m = UUID_RE.search(str(links[0]))
    if not m:
        return None
    slug = m.group(0)
    token = _token(params, context)
    if not token:
        return {"claimed": True,
                "summary": "已识别栖影资源链接，但栖影插件未授权，未解锁未扣分。"}
    _maybe_checkin(params, context)
    if _quota_exceeded_today(context):
        return _quota_message_result()
    try:
        detail = _api("GET", "/resources/" + urllib.parse.quote(slug, safe=""),
                      token, timeout=8, context=context) or {}
    except Exception as e:
        if _is_quota_err(e):
            _mark_quota(context)
            return _quota_message_result()
        return {"claimed": True,
                "summary": "已识别栖影资源链接，查价失败（%s），未解锁未扣分。" % e}
    pan = (detail.get("pan_type") or "").strip()
    want = ((message or {}).get("provider") or "").strip()
    item = _quote_item(detail, params,
                       target_override=want if want in OFFLINE_TARGETS else None)
    if not item:
        return {"claimed": True,
                "summary": "已识别栖影资源，但不是 115/光鸭/ED2K/磁力资源，未解锁未扣分。"}
    if pan in OFFLINE_PANS:
        if not _offline_enabled(params, pan):
            return {"claimed": True,
                    "summary": "已识别栖影 %s 资源，但插件设置已关闭，未解锁未扣分。"
                               % OFFLINE_LABEL[pan]}
        _mark_monitor_slug(context, slug)
        return {"claimed": True, "item": item}
    if item["provider"] == "115" and not params.get("enable_115", True):
        return {"claimed": True,
                "summary": "已识别栖影 115 资源，但插件设置已关闭 115，未解锁未扣分。"}
    if item["provider"] == "guangya" \
            and not params.get("enable_guangya", True):
        return {"claimed": True,
                "summary": "已识别栖影光鸭资源，但插件设置已关闭光鸭，未解锁未扣分。"}
    if want and want != item["provider"]:
        return {"claimed": True,
                "summary": "已识别栖影资源，但网盘与频道目标不一致，未解锁未扣分。"}
    _mark_monitor_slug(context, slug)
    return {"claimed": True, "item": item}


# ---------- 插件页运行 ----------

def _reset_saved_action(context):
    """运行动作自动纠正回「定时签到」（v1.1.0 签到防漏）：点过测试连接等
    按钮后不用手动改回，心跳不会重复执行按钮动作、签到照常跑。"""
    try:
        doc = _page_load_doc(context)
        params = dict(doc.get("params") or {})
        if params.get("action") != "scheduled":
            params["action"] = "scheduled"
            doc["params"] = params
            path = _page_settings_path(context)
            tmp = path.with_suffix(".tmp.%s" % os.getpid())
            tmp.write_text(json.dumps(doc, ensure_ascii=False),
                           encoding="utf-8")
            os.chmod(tmp, 0o600)
            os.replace(tmp, path)
    except Exception:
        pass


def _heartbeat(context):
    """记录定时心跳最近一次运行时间，供定时自检判断计划是否在跑
    （官方 v0.7.8 同款；此前自用版无此记录，心跳停了无从发现）。"""
    try:
        _save_json(_data_dir(context) / "heartbeat.json",
                   {"at": int(time.time())})
    except Exception:
        pass


def run(params, context):
    params = params or {}
    action = params.get("action") or "test"
    if action == "authorize":
        link = _authorize_link(context, redirect_uri=REDIRECT_URI)
        msg = ("内网手动授权兜底：点下面链接登录授权（四项权限全勾，"
               "10 分钟有效）→ 跳到 example.com 后复制地址栏完整链接 → "
               "粘到「授权码」框保存 → 点「② 完成授权」。"
               "能用基础配置登录时优先用基础配置。")
        _reset_saved_action(context)
        return {"message": msg, "ui": [
            {"type": "alert", "text": msg, "style": {"tone": "warning"}},
            {"type": "link", "href": link, "label": "打开栖影授权页",
             "style": {"tone": "primary", "size": "large"}},
            {"type": "text",
             "text": "授权链接（点不开时复制到浏览器打开）：\n" + link}]}
    elif action == "exchange":
        _exchange_manual(params, context)
        me = _api("GET", "/me", _require_token(params, context), timeout=15, context=context)
        msg = ("授权成功：%s，积分 %s，今日%s签到。"
               "运行动作已自动纠正回「定时签到」。" % (
                   me.get("nickname"), me.get("points"),
                   "已" if me.get("checkin_today") else "未"))
    elif action == "checkin":
        msg = _checkin(params, context, scheduled=False)
    elif action == "scheduled":
        _heartbeat(context)
        msg = _checkin(params, context, scheduled=True)
    elif action == "notify_test":
        msg = _notify_test(params, context)
    else:  # test
        me = _api("GET", "/me", _require_token(params, context), timeout=15, context=context)
        if me.get("checkin_today"):
            _remember_checkin_today(context, me.get("points"))
        level = (me.get("level") or {}).get("name") or ""
        _mp, _dp = _forward_limits(context)
        _chk = _today_checkin(context)
        _earned = _chk.get("earned")
        _sign = ("今日已签到（+%s分）" % _earned
                 if me.get("checkin_today") and _earned is not None
                 else "今日已签到（获分未记录）"
                 if me.get("checkin_today") else "今日未签到")
        msg = ("连接正常：栖影账号 %s%s，积分 %s，%s，"
               "今日消耗 %s分，每日积分上限 %s分（自定义），接口%s。" % (
            me.get("nickname"), ("（%s）" % level) if level else "",
            me.get("points"), _sign, _today_spent(context) or 0,
            _dp if _dp is not None else "未设",
            _quota_usage_text(context, me.get("api_daily_limit"))))
    if action != "scheduled":
        _reset_saved_action(context)
    return {"message": msg,
            "ui": [{"type": "alert", "text": msg, "style": {"tone": "success"}}]}


# ---------- 侧边栏设置页（影视发现，与插件表单同一份 settings.json） ----------
_PAGE_FIELDS = [
    ('action', 'select', 'scheduled',
     ['authorize', 'exchange', 'test', 'checkin', 'scheduled',
      'notify_test']),
    ('auth_code', 'text', '', None),
    ('enable_115', 'boolean', True, None),
    ('enable_guangya', 'boolean', True, None),
    ('enable_ed2k', 'boolean', True, None),
    ('enable_magnet', 'boolean', True, None),
    ('ed2k_target', 'select', '115', ['115', 'guangya']),
    ('auto_checkin', 'boolean', True, None),
    ('checkin_mode', 'select', 'normal', ['normal', 'gamble']),
    ('checkin_time', 'text', '00:05', None),
    ('notify_checkin', 'boolean', True, None),
    ('ttd_token', 'secret', '', None),
]


def _page_settings_path(context):
    return Path((context or {}).get("data_dir") or ".").parent / "settings.json"


def _page_load_doc(context):
    try:
        doc = json.loads(
            _page_settings_path(context).read_text(encoding="utf-8"))
    except Exception:
        doc = {}
    return doc if isinstance(doc, dict) else {}


def _page_params(context):
    params = dict((_page_load_doc(context).get("params") or {}))
    for k, v in ((context or {}).get("params") or {}).items():
        params.setdefault(k, v)
    return params


def _page_public(params):
    values, saved = {}, {}
    for name, kind, default, _extra in _PAGE_FIELDS:
        if kind == "secret":
            saved[name] = bool(str(params.get(name) or "").strip())
        else:
            v = params.get(name)
            values[name] = default if v is None else v
    return values, saved


def _page_status(params, context):
    lines = []
    saved = _load_json(_data_dir(context) / "token.json", {})
    if not isinstance(saved, dict):
        saved = {}
    if saved.get("access_token"):
        who = str(saved.get("nickname") or "栖影账号")
        level = saved.get("level")
        if isinstance(level, dict):
            level = level.get("name")
        if level:
            who += "（%s）" % level
        lines.append("授权状态：已授权 ✓ %s" % who)
        if saved.get("points") is not None:
            lines.append("积分余额：%s 分" % saved.get("points"))
    else:
        lines.append("授权状态：未授权 ✗ 去影视探索基础配置点栖影「登录/授权」")
    state = _load_json(_data_dir(context) / "checkin.json", {})
    today = datetime.now(CST).strftime("%Y-%m-%d")
    done = (isinstance(state, dict) and state.get("last_date") == today) \
        or bool(saved.get("checkin_today"))
    chk = _today_checkin(context)
    earned = chk.get("earned")
    lines.append("今日签到：" + ("已签" if done else "未签")
                 + ("（+%s 分）" % earned
                    if done and earned is not None
                    else "（获分未记录）" if done else ""))
    _spent = _today_spent(context)
    _mp2, _dp2 = _forward_limits(context)
    lines.append("今日消耗：%s 分%s" % (
        _spent if _spent is not None else 0,
        (" / 每日上限 %s 分" % _dp2) if _dp2 is not None else ""))
    lines.append("自动签到：" + (
        "开 ✓（%s，%s）" % (params.get("checkin_time") or "00:05",
                             "赌狗" if params.get("checkin_mode") == "gamble"
                             else "普通")
        if params.get("auto_checkin", True)
        else "关 ✗ 打开下方开关保存"))
    act_ok = params.get("action") in (None, "scheduled")
    lines.append("定时自检 ①运行动作：" + (
        "定时签到 ✓" if act_ok else "已自动纠正为定时签到 ✓"))
    lines.append("定时自检 ②自动签到：" + (
        "开 ✓" if params.get("auto_checkin", True)
        else "关 ✗ 打开下方开关保存"))
    hb = _load_json(_data_dir(context) / "heartbeat.json", {})
    at = hb.get("at") if isinstance(hb, dict) else None
    if at and time.time() - at < 660:
        lines.append("定时自检 ③心跳计划：正常 ✓（%d 分钟前跑过）"
                     % max(0, int((time.time() - at) // 60)))
    elif at:
        lines.append("定时自检 ③心跳计划：%d 分钟没跑 ✗ "
                     "检查本体「定时执行」计划是否启用"
                     % int((time.time() - at) // 60))
    else:
        lines.append("定时自检 ③心跳计划：还没记录 ✗ "
                     "按说明建 */5 心跳计划（没建也能用插件时补签）")
    meta = _load_json(_page_settings_path(context).parent / "metadata.json",
                      {})
    mm = ((meta.get("media_messages") or {}).get("hdhaven") or {}) \
        if isinstance(meta, dict) else {}
    if mm:
        lines.append(
            "转发识别：%s，单次上限 %s 分、每日上限 %s 分"
            "（在「我的插件」栖影站点开关处改）" % (
                "机器人/频道开" if (mm.get("bot") or mm.get("channel"))
                else "关",
                mm.get("max_points"), mm.get("daily_points")))
    return lines


def _page_get(context):
    params = _page_params(context)
    values, saved = _page_public(params)
    return {"values": values, "secret_saved": saved,
            "status": _page_status(params, context)}


def _page_save(payload, context):
    payload = payload or {}
    doc = _page_load_doc(context)
    new = dict(doc.get("params") or {})
    for k, v in ((context or {}).get("params") or {}).items():
        new.setdefault(k, v)
    for name, kind, default, extra in _PAGE_FIELDS:
        if kind == "secret":
            if payload.get("clear_" + name):
                new[name] = ""
            elif str(payload.get(name) or "").strip():
                new[name] = str(payload[name]).strip()
            continue
        if name not in payload:
            continue
        v = payload[name]
        if kind == "boolean":
            if isinstance(v, str):
                v = v.strip().lower() in ("true", "1", "yes", "on")
            new[name] = bool(v)
        elif kind == "select":
            if v not in extra:
                raise ValueError("%s 取值无效。" % name)
            new[name] = v
        else:
            v = str(v or "").strip()
            if name == "checkin_time" and not re.match(
                    r"^([01]?\d|2[0-3]):[0-5]\d$", v):
                raise ValueError("签到时间填 HH:MM，如 00:05。")
            new[name] = v
    new["action"] = "scheduled"
    doc["params"] = new
    doc["saved_at"] = int(time.time())
    path = _page_settings_path(context)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp.%s" % os.getpid())
    tmp.write_text(json.dumps(doc, ensure_ascii=False), encoding="utf-8")
    os.chmod(tmp, 0o600)
    os.replace(tmp, path)
    values, saved = _page_public(new)
    return {"message": "设置已保存", "values": values, "secret_saved": saved,
            "status": _page_status(new, context)}


def handle_page_action(action, payload, context):
    payload = payload or {}
    if action == "get_settings":
        return _page_get(context)
    if action == "save_settings":
        return _page_save(payload, context)
    params = _page_params(context)
    if action == "test":
        me = _api("GET", "/me", _require_token(params, context), timeout=10, context=context)
        level = (me.get("level") or {}).get("name") or ""
        return {"message": "连接正常：栖影账号 %s%s，积分 %s，今日%s签到。"
                % (me.get("nickname"),
                   ("（%s）" % level) if level else "",
                   me.get("points"),
                   "已" if me.get("checkin_today") else "未"),
                "status": _page_status(params, context)}
    if action == "checkin":
        return {"message": _checkin(params, context, scheduled=False),
                "status": _page_status(params, context)}
    if action == "notify_test":
        return {"message": _notify_test(params, context),
                "status": _page_status(params, context)}
    raise ValueError("未知页面动作：%s" % action)
