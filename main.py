from collections import defaultdict
import hashlib
import hmac
import json
import logging
import os
from pathlib import Path
import re
import threading
import time
from urllib.parse import parse_qsl

import requests
from fastapi import Body, FastAPI, Header, HTTPException, Query, Request
from fastapi.responses import FileResponse, JSONResponse

from company_engine import analyze_company

logger = logging.getLogger("main")
if not logger.handlers:
    _log_handler = logging.StreamHandler()
    _log_handler.setFormatter(logging.Formatter("%(asctime)s [%(levelname)s] %(name)s: %(message)s"))
    logger.addHandler(_log_handler)
    logger.setLevel(logging.INFO)

app = FastAPI(title="Company X-Ray")
BASE_DIR = Path(__file__).resolve().parent

TICKER_RE = re.compile(r"^[A-Z0-9._-]{1,15}$")


@app.middleware("http")
async def verify_cloudflare_proxy(request: Request, call_next):
    proxy_secret = os.getenv("PROXY_SECRET", "").strip()
    if not proxy_secret or request.url.path == "/health":
        return await call_next(request)

    incoming = request.headers.get("X-Proxy-Secret", "")
    if not hmac.compare_digest(incoming, proxy_secret):
        return JSONResponse(
            status_code=403,
            content={"detail": "Прямой доступ к серверу запрещён."},
        )
    return await call_next(request)


RATE_LIMIT_MAX_REQ = 18
RATE_LIMIT_WINDOW_SEC = 60
INIT_DATA_MAX_AGE_SEC = 7200  # подпись Telegram действительна 2 часа
SEARCH_CACHE_TTL_SEC = 300    # кэш подсказок поиска Yahoo (5 минут)

_state_lock = threading.Lock()
_rate_buckets: dict[str, list[float]] = defaultdict(list)
_search_cache: dict[str, tuple[float, list]] = {}  # query -> (ts, results)

POPULAR_COMPANIES = [
    # США
    {"symbol": "NVDA", "name": "NVIDIA Corporation", "exchange": "NASDAQ"},
    {"symbol": "AAPL", "name": "Apple Inc.", "exchange": "NASDAQ"},
    {"symbol": "MSFT", "name": "Microsoft Corporation", "exchange": "NASDAQ"},
    {"symbol": "AMZN", "name": "Amazon.com, Inc.", "exchange": "NASDAQ"},
    {"symbol": "GOOGL", "name": "Alphabet Inc.", "exchange": "NASDAQ"},
    {"symbol": "META", "name": "Meta Platforms, Inc.", "exchange": "NASDAQ"},
    {"symbol": "TSLA", "name": "Tesla, Inc.", "exchange": "NASDAQ"},
    {"symbol": "AVGO", "name": "Broadcom Inc.", "exchange": "NASDAQ"},
    {"symbol": "AMD", "name": "Advanced Micro Devices", "exchange": "NASDAQ"},
    {"symbol": "PLTR", "name": "Palantir Technologies", "exchange": "NASDAQ"},
    {"symbol": "TSM", "name": "TSMC (ADR)", "exchange": "NYSE"},
    {"symbol": "BRK-B", "name": "Berkshire Hathaway", "exchange": "NYSE"},
    {"symbol": "JPM", "name": "JPMorgan Chase & Co.", "exchange": "NYSE"},
    {"symbol": "LLY", "name": "Eli Lilly and Company", "exchange": "NYSE"},
    {"symbol": "KO", "name": "The Coca-Cola Company", "exchange": "NYSE"},
    {"symbol": "BABA", "name": "Alibaba Group (ADR)", "exchange": "NYSE"},
    # Казахстан (KASE / AIX / GDR)
    {"symbol": "KSPI", "name": "Kaspi.kz (NASDAQ / KASE)", "exchange": "NASDAQ/KASE"},
    {"symbol": "HSBK", "name": "Halyk Bank (KASE / GDR)", "exchange": "KASE/LSE"},
    {"symbol": "KZAP", "name": "Казатомпром (KASE / GDR)", "exchange": "KASE/LSE"},
    {"symbol": "AIRA", "name": "Air Astana (AIX / GDR)", "exchange": "AIX/LSE"},
    {"symbol": "KMGZ", "name": "КазМунайГаз", "exchange": "KASE"},
    {"symbol": "CCBN", "name": "Банк ЦентрКредит", "exchange": "KASE"},
    {"symbol": "KCEL", "name": "Kcell", "exchange": "KASE"},
    {"symbol": "KZTK", "name": "Казахтелеком", "exchange": "KASE"},
    {"symbol": "KEGC", "name": "KEGOC", "exchange": "KASE"},
    {"symbol": "KZTO", "name": "КазТрансОйл", "exchange": "KASE"},
    # Европа
    {"symbol": "ASML.AS", "name": "ASML Holding N.V.", "exchange": "Euronext"},
    {"symbol": "SAP.DE", "name": "SAP SE", "exchange": "XETRA"},
    {"symbol": "MC.PA", "name": "LVMH Moët Hennessy", "exchange": "Euronext"},
    {"symbol": "NVO", "name": "Novo Nordisk (ADR)", "exchange": "NYSE"},
    {"symbol": "SIE.DE", "name": "Siemens AG", "exchange": "XETRA"},
]


def _client_ip(request: Request) -> str:
    cf_ip = request.headers.get("CF-Connecting-IP")
    if cf_ip:
        return cf_ip.strip()
    xff = request.headers.get("X-Forwarded-For")
    if xff:
        return xff.split(",")[0].strip()
    return request.client.host if request.client else "anon"


def check_rate_limit(key: str) -> None:
    now = time.time()
    with _state_lock:
        recent = [ts for ts in _rate_buckets[key] if now - ts < RATE_LIMIT_WINDOW_SEC]
        if len(recent) >= RATE_LIMIT_MAX_REQ:
            raise HTTPException(
                status_code=429,
                detail="Слишком много запросов. Подождите минуту перед следующим анализом.",
            )
        recent.append(now)
        _rate_buckets[key] = recent

        # Периодическая очистка неактивных ключей для экономии памяти
        if len(_rate_buckets) > 500:
            stale = [
                k for k, vals in _rate_buckets.items()
                if not vals or (now - vals[-1]) >= RATE_LIMIT_WINDOW_SEC
            ]
            for k in stale:
                _rate_buckets.pop(k, None)


def verify_telegram_access(init_data: str) -> dict:
    bot_token = os.getenv("BOT_TOKEN", "").strip()
    chat_id = os.getenv("CHAT_ID", "").strip()

    if not bot_token or not chat_id:
        return {"allowed": True, "mode": "open", "user_id": None}

    if not init_data:
        raise HTTPException(
            status_code=403,
            detail="Откройте приложение через кнопку в Telegram-боте.",
        )

    parsed = dict(parse_qsl(init_data, keep_blank_values=True))
    received_hash = parsed.pop("hash", "")
    if not received_hash:
        raise HTTPException(status_code=403, detail="Некорректные данные авторизации Telegram.")

    try:
        auth_date = int(parsed.get("auth_date", "0"))
    except ValueError:
        auth_date = 0
    if auth_date <= 0 or (time.time() - auth_date) > INIT_DATA_MAX_AGE_SEC:
        raise HTTPException(
            status_code=403,
            detail="Сессия устарела. Закройте и заново откройте мини-приложение в Telegram.",
        )

    data_check_string = "\n".join(f"{k}={v}" for k, v in sorted(parsed.items()))
    secret_key = hmac.new(b"WebAppData", bot_token.encode(), hashlib.sha256).digest()
    calc_hash = hmac.new(secret_key, data_check_string.encode(), hashlib.sha256).hexdigest()

    if not hmac.compare_digest(calc_hash, received_hash):
        raise HTTPException(status_code=403, detail="Не удалось подтвердить подпись Telegram.")

    try:
        user_info = json.loads(parsed.get("user", "{}"))
        user_id = user_info.get("id")
    except Exception:
        user_id = None

    if not user_id:
        raise HTTPException(status_code=403, detail="Не удалось определить пользователя Telegram.")

    try:
        resp = requests.get(
            f"https://api.telegram.org/bot{bot_token}/getChatMember",
            params={"chat_id": chat_id, "user_id": user_id},
            timeout=5,
        )
        data = resp.json()
    except Exception:
        raise HTTPException(status_code=503, detail="Не удалось связаться с Telegram для проверки подписки.")

    if not data.get("ok"):
        raise HTTPException(status_code=403, detail="Доступ только для участников закрытого чата.")

    status = data.get("result", {}).get("status", "")
    if status not in ("creator", "administrator", "member"):
        raise HTTPException(status_code=403, detail="У вас нет активной подписки на закрытый чат сообщества.")

    return {"allowed": True, "user_id": str(user_id)}


@app.get("/")
def serve_home():
    return FileResponse(
        BASE_DIR / "index.html",
        headers={"Cache-Control": "no-cache, must-revalidate"},
    )


@app.get("/logo.jpg")
def serve_logo():
    return FileResponse(
        BASE_DIR / "logo.jpg",
        headers={"Cache-Control": "public, max-age=86400"},
    )


@app.get("/health")
def health_check():
    return {"status": "ok"}


@app.post("/api/auth")
def check_auth(x_telegram_init_data: str = Header(default="")):
    return verify_telegram_access(x_telegram_init_data)


@app.post("/api/check-auth")
def check_auth_compat(
    payload: dict = Body(default={}),
    x_telegram_init_data: str = Header(default=""),
):
    """
    Резервный эндпоинт для локального запуска и прямой работы без Cloudflare Worker.
    В продакшене запросы к /api/check-auth обрабатываются на уровне Cloudflare Worker.
    """
    init_data = (payload.get("initData") if isinstance(payload, dict) else "") or x_telegram_init_data
    try:
        res = verify_telegram_access(init_data)
        return {"ok": True, "user_id": res.get("user_id")}
    except HTTPException as exc:
        detail = str(exc.detail or "").lower()
        if "устарела" in detail:
            reason = "expired"
        elif "подписки" in detail or "закрытого чата" in detail:
            reason = "not_member"
        else:
            reason = "forbidden"
        return JSONResponse(
            status_code=exc.status_code,
            content={"ok": False, "reason": reason, "detail": exc.detail},
        )


@app.get("/api/search")
def search_companies(
    q: str = Query("", min_length=1, max_length=30),
    x_telegram_init_data: str = Header(default=""),
):
    verify_telegram_access(x_telegram_init_data)
    clean_q = q.strip()
    if not clean_q:
        return {"results": []}

    query = clean_q.upper()
    now = time.time()

    with _state_lock:
        cached = _search_cache.get(query)
        if cached and (now - cached[0]) < SEARCH_CACHE_TTL_SEC:
            return {"results": cached[1]}

    results = []
    seen = set()

    for item in POPULAR_COMPANIES:
        if query in item["symbol"].upper() or query in item["name"].upper():
            results.append(item)
            seen.add(item["symbol"])

    try:
        resp = requests.get(
            "https://query2.finance.yahoo.com/v1/finance/search",
            params={"q": clean_q, "quotesCount": 8, "newsCount": 0},
            headers={"User-Agent": "Mozilla/5.0"},
            timeout=3,
        )
        if resp.ok:
            for quote in resp.json().get("quotes", []):
                sym = quote.get("symbol")
                qtype = quote.get("quoteType", "")
                if not sym or sym in seen or qtype != "EQUITY":
                    continue
                results.append({
                    "symbol": sym,
                    "name": quote.get("shortname") or quote.get("longname") or sym,
                    "exchange": quote.get("exchDisp") or quote.get("exchange") or "",
                })
                seen.add(sym)
    except Exception:
        pass

    final_res = results[:10]
    with _state_lock:
        _search_cache[query] = (now, final_res)
        if len(_search_cache) > 200:
            stale = [k for k, (ts, _) in _search_cache.items() if (now - ts) >= SEARCH_CACHE_TTL_SEC]
            for k in stale:
                _search_cache.pop(k, None)

    return {"results": final_res}


@app.get("/api/company")
def get_company_xray(
    request: Request,
    ticker: str = Query(..., min_length=1, max_length=20),
    x_telegram_init_data: str = Header(default=""),
):
    auth = verify_telegram_access(x_telegram_init_data)
    rate_key = auth.get("user_id") or _client_ip(request)
    check_rate_limit(rate_key)

    clean_ticker = ticker.strip().upper()
    if not TICKER_RE.fullmatch(clean_ticker):
        raise HTTPException(
            status_code=400,
            detail="Некорректный формат тикера. Используйте латинские буквы, цифры, точку, дефис или подчёркивание.",
        )

    try:
        return analyze_company(clean_ticker)
    except ValueError as e:
        raise HTTPException(status_code=400, detail=str(e))
    except Exception:
        logger.exception("Unhandled error while analyzing ticker=%s", clean_ticker)
        raise HTTPException(
            status_code=500,
            detail="Внутренняя ошибка при анализе компании. Попробуйте повторить запрос чуть позже.",
        )