"""DropLink File Server — simplified low-overhead edition.

Retained:
- Telegram file bot and persistent per-user API keys
- POST /api/upload/file and POST /api/upload
- Existing API-key authentication and multipart request format
- Existing success JSON field structure
- Short-link creation and redirect routes
- ImgBB / Catbox / Litterbox upload pipeline

Removed:
- Website publishing
- APK building
- Push notifications
- Daily upload quotas, premium codes, ban/admin controls
- Periodic self-pinging keep-alive task

Run: python server.py
Render: Build Command `pip install -r requirements.txt`; Start Command `python server.py`.
"""
from __future__ import annotations

import asyncio
import html
import json
import logging
import mimetypes
import re
import secrets
import tempfile
import time
import unicodedata
from pathlib import Path
from typing import Any, Callable, Optional
from urllib.parse import urlparse

import aiohttp
import requests
from aiohttp import web
from requests_toolbelt.multipart.encoder import MultipartEncoder, MultipartEncoderMonitor
from telethon import Button, TelegramClient, events
from telethon.errors import FloodWaitError



# Configuration is intentionally hardcoded as requested.
# Keep this source private: it contains bot and browser-session credentials.
BOT_TOKEN = "9292658098:AAGXsaoFOIhY2eZrod_S8RiPQ1WFTKeu4g0"
API_ID = 38149523
API_HASH = "db90cbbbd596fab9f212bf8e741bbbac"

SESSION_NAME = "/tmp/cloudnest_bot_session"


# Firebase Realtime Database
FIREBASE_CONFIG = {
    "apiKey": "AIzaSyA1xamm1F6qzEAT1TEfNMpF6xD8HYJsNVo",
    "authDomain": "testfirebase-872d3.firebaseapp.com",
    "databaseURL": "https://testfirebase-872d3-default-rtdb.firebaseio.com",
    "projectId": "testfirebase-872d3",
    "storageBucket": "testfirebase-872d3.firebasestorage.app",
    "messagingSenderId": "70746254150",
    "appId": "1:70746254150:web:348b30cf428dd6d9449347",
    "measurementId": "G-PV17LVJRJK",
}
FIREBASE_DB_URL = FIREBASE_CONFIG["databaseURL"].rstrip("/")

# Original source file-এ Firebase database secret-এর value দেওয়া ছিল না; তাই blank রাখা হয়েছে।
# Firebase REST database secret was not present in the supplied source.
# Keep blank unless you have a database secret to paste here.
FIREBASE_DB_SECRET = ""



# API and upload settings. These are per-file/storage constraints, not daily quotas.
API_KEY_PREFIX = "dl_"
API_KEY_RE = re.compile(r"^[A-Za-z0-9_-]{16,80}$")
SLUG_RE = re.compile(r"^[A-Za-z0-9_.-]{1,100}$")
RESERVED_SLUGS = {"health", "ping", "api", "favicon.ico", "robots.txt"}
PORT = 10000
DEFAULT_SHORTEN = True
REGULAR_STORAGE_LIMIT = 200 * 1_000_000
TEMP_STORAGE_LIMIT = 1000 * 1_000_000
TEMP_STORAGE_LIFETIME = "72h"
REQUEST_TIMEOUT = (30, 1200)
PROGRESS_UPDATE_SECONDS = 5
# One shared slot covers both Telegram and API uploads, reducing peak RAM/CPU use.
# It is a concurrency guard only, not a daily quota or request-rate limit.
MAX_CONCURRENT_UPLOADS = 1

CATBOX_HOME = "https://catbox.moe/"
CATBOX_UPLOAD_URL = "https://catbox.moe/user/api.php"
LITTERBOX_UPLOAD_URL = "https://litterbox.catbox.moe/resources/internals/api.php"
BROWSER_HEADERS = {
    "User-Agent": "Mozilla/5.0 (compatible; DropLinkServer/2.0)",
    "Accept": "*/*",
}
IMGBB_HOME = "https://imgbb.com/"
IMGBB_UPLOAD_PAGE = "https://imgbb.com/upload"
IMGBB_JSON_URL = "https://imgbb.com/json"
IMGBB_MAX_IMAGE_BYTES = 32 * 1_000_000
IMGBB_TIMEOUT = (25, 180)
IMAGE_EXTENSIONS = {
    ".apng", ".avif", ".bmp", ".gif", ".heic", ".heif",
    ".ico", ".jfif", ".jpe", ".jpeg", ".jpg", ".png",
    ".tif", ".tiff", ".webp",
}
IMGBB_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Linux; Android 11; K) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/156.0.0.0 Mobile Safari/537.36"
    ),
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9",
    "Origin": "https://imgbb.com",
    "Referer": "https://imgbb.com/",
}
FIREBASE_DB_URL = FIREBASE_CONFIG["databaseURL"].rstrip("/")

BTN_UPLOAD = "📤 Upload File"
BTN_UPLOAD_IMAGE = "🖼 Upload Image"
BTN_DOCS = "📚 API Docs"
BTN_KEY = "🔑 My API Key"
BTN_SHORT_PREFIX = "🔗 Short URL"
MENU_BUTTONS = {BTN_UPLOAD, BTN_UPLOAD_IMAGE, BTN_DOCS, BTN_KEY}

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)s | %(name)s | %(message)s",
)
logger = logging.getLogger("droplink-server")

upload_semaphore: Optional[asyncio.Semaphore] = None
USER_SHORTEN: dict[int, bool] = {}
SEEN_BASE_URL: Optional[str] = None
_slug_lock: Optional[asyncio.Lock] = None
_account_lock: Optional[asyncio.Lock] = None
_fb_session: Optional[aiohttp.ClientSession] = None
SHORT_LINK_CACHE: dict[str, str] = {}
API_KEY_CACHE: dict[str, int] = {}

# Keep the same response field layout as the old API. The quota feature itself is
# removed; these legacy fields remain and report unlimited access.
UNLIMITED_QUOTA = {"premium": True, "used_today": None, "daily_limit": None}



class StorageUploadError(RuntimeError):
    pass


class ShortLinkError(RuntimeError):
    pass


class FirebaseError(RuntimeError):
    pass


def request_base_url(request: web.Request) -> Optional[str]:
    host = (
        request.headers.get("X-Forwarded-Host") or request.host or ""
    ).split(",")[0].strip()

    if not host or host.startswith(("localhost", "127.", "0.0.0.0")):
        return None

    proto = (
        request.headers.get("X-Forwarded-Proto") or request.scheme or "https"
    ).split(",")[0].strip()

    return f"{proto}://{host}"



def get_base_url() -> Optional[str]:
    # No environment variables: use the public host observed from an incoming request.
    return SEEN_BASE_URL



def parse_bool(value: Any, default: bool) -> bool:
    if value is None:
        return default

    text = str(value).strip().lower()

    if text in ("1", "true", "on", "yes", "y"):
        return True

    if text in ("0", "false", "off", "no", "n"):
        return False

    return default



def safe_filename(name: Optional[str], fallback: str = "file.bin") -> str:
    value = (name or fallback).replace("\\", "/").split("/")[-1]
    value = re.sub(r"[\x00-\x1f\x7f]", "_", value).strip(" .")
    return value or fallback



def human_size(size: int) -> str:
    units = ("B", "KB", "MB", "GB", "TB")
    value = float(size)

    for unit in units:
        if value < 1000 or unit == units[-1]:
            if unit == "B":
                return f"{int(value)} B"
            return f"{value:.1f} {unit}"
        value /= 1000

    return f"{value:.1f} TB"



def get_message_filename(message: Any) -> str:
    media_file = message.file
    original_name = getattr(media_file, "name", None) if media_file else None

    if original_name:
        return safe_filename(original_name)

    extension = getattr(media_file, "ext", None) if media_file else None
    extension = extension or ".bin"

    if message.photo:
        extension = ".jpg"
    elif message.voice:
        extension = ".ogg"

    return safe_filename(f"file_{message.id}{extension}")



def file_size_from_message(message: Any) -> int:
    try:
        return int(message.file.size or 0)
    except (AttributeError, TypeError, ValueError):
        return 0



def slug_from_filename(filename: str, suffix: Optional[Any] = None) -> str:
    """ফাইলের নামটা একটু বদলে (ascii, ছোট হাতের, '-' দিয়ে) slug বানায়।

    যেমন: "My Photo (1).JPG" -> "my-photo-1.jpg"
    নাম আগে থেকে নেওয়া থাকলে শেষে -2, -3 ... যোগ হয়।
    """

    name = safe_filename(filename)
    path = Path(name)
    original_stem = path.stem or "file"
    extension = re.sub(r"[^a-z0-9.]", "", path.suffix.lower())[:12]

    normalized = unicodedata.normalize("NFKD", original_stem)
    ascii_stem = normalized.encode("ascii", "ignore").decode("ascii")

    slug_stem = re.sub(r"[^A-Za-z0-9_-]+", "-", ascii_stem).strip("-_").lower()
    slug_stem = re.sub(r"[-_]{2,}", "-", slug_stem) or "file"

    if suffix is not None:
        ending = f"-{suffix}"
        slug_stem = slug_stem[: max(1, 72 - len(ending))].rstrip("-_") + ending
    else:
        slug_stem = slug_stem[:72].rstrip("-_") or "file"

    return f"{slug_stem}{extension}"[:100]



def slug_key(slug: str) -> str:
    return slug.replace(".", ",")



async def create_short_link(
    file_url: str,
    filename: str,
    owner_id: Optional[int],
    base_url: Optional[str],
) -> str:
    """ফাইলের নাম থেকে অনন্য slug বানিয়ে Firebase-এ সেভ করে; short URL ফেরত দেয়।"""

    global _slug_lock

    if not base_url:
        raise ShortLinkError(
            "The public DropLink URL has not been detected yet. Open the service URL once and try again."
        )

    if _slug_lock is None:
        _slug_lock = asyncio.Lock()

    try:
        async with _slug_lock:
            slug = ""

            for attempt in range(1, 31):
                candidate = slug_from_filename(
                    filename, None if attempt == 1 else attempt
                )

                if candidate.lower() in RESERVED_SLUGS:
                    continue

                existing = await fb_request(
                    "GET", f"short_links/{slug_key(candidate)}"
                )

                if existing is None:
                    slug = candidate
                    break

            if not slug:
                slug = slug_from_filename(filename, secrets.token_hex(3))

            await fb_request(
                "PUT",
                f"short_links/{slug_key(slug)}",
                {
                    "url": file_url,
                    "filename": filename,
                    "owner": int(owner_id) if owner_id else 0,
                    "created_at": int(time.time()),
                },
            )
    except FirebaseError as exc:
        raise ShortLinkError(f"Short link database error: {exc}") from exc

    SHORT_LINK_CACHE[slug] = file_url
    return f"{base_url.rstrip('/')}/{slug}"



async def resolve_short_link(slug: str) -> Optional[str]:
    """slug-এর আসল URL ফেরত দেয়; না থাকলে None। Firebase সমস্যা হলে FirebaseError।"""

    if not SLUG_RE.match(slug) or slug.lower() in RESERVED_SLUGS:
        return None

    cached = SHORT_LINK_CACHE.get(slug)

    if cached:
        return cached

    record = await fb_request("GET", f"short_links/{slug_key(slug)}")

    if isinstance(record, dict):
        target = str(record.get("url") or "")

        if target.startswith(("https://", "http://")):
            SHORT_LINK_CACHE[slug] = target
            return target

    return None



def is_image_file(filename: str, file_path: Optional[Path] = None) -> bool:
    """Identify common image files by extension, then by file signature."""
    if Path(filename).suffix.lower() in IMAGE_EXTENSIONS:
        return True

    if file_path is None:
        return False

    try:
        with file_path.open("rb") as handle:
            head = handle.read(512)
    except OSError:
        return False

    # Common raster image signatures.
    if (
        head.startswith(b"\xff\xd8\xff")                 # JPEG
        or head.startswith(b"\x89PNG\r\n\x1a\n")          # PNG
        or head.startswith((b"GIF87a", b"GIF89a"))        # GIF
        or head.startswith(b"BM")                          # BMP
        or head.startswith((b"II*\x00", b"MM\x00*"))      # TIFF
        or (head.startswith(b"RIFF") and head[8:12] == b"WEBP")
    ):
        return True

    # ISO-BMFF-based image formats (AVIF / HEIC).
    if len(head) >= 12 and head[4:8] == b"ftyp":
        brand = head[8:12]
        if brand in {b"avif", b"avis", b"heic", b"heix", b"hevc", b"hevx", b"mif1", b"msf1"}:
            return True

    return False



def _extract_imgbb_auth_token(page_html: str) -> Optional[str]:
    """Extract the short-lived auth_token embedded in ImgBB website HTML."""
    patterns = (
        r"PF\.obj\.config\.auth_token\s*=\s*[\"']([A-Za-z0-9_-]+)[\"']",
        r"\bauth_token\s*=\s*[\"']([A-Za-z0-9_-]+)[\"']",
        r"[\"']auth_token[\"']\s*:\s*[\"']([A-Za-z0-9_-]+)[\"']",
    )
    for pattern in patterns:
        match = re.search(pattern, page_html or "", flags=re.IGNORECASE)
        if match:
            return match.group(1)
    return None



def get_imgbb_auth_token(session: requests.Session) -> str:
    """Create a website session, retain its cookies, and fetch a fresh token."""
    try:
        # First request creates/refreshes website cookies in this Session.
        home = session.get(IMGBB_HOME, timeout=IMGBB_TIMEOUT)
        home.raise_for_status()

        token = _extract_imgbb_auth_token(home.text)
        if token:
            return token

        # Some page versions expose the token on /upload rather than /.
        upload_page = session.get(IMGBB_UPLOAD_PAGE, timeout=IMGBB_TIMEOUT)
        upload_page.raise_for_status()
        token = _extract_imgbb_auth_token(upload_page.text)
        if token:
            return token

    except requests.RequestException as exc:
        raise StorageUploadError(
            "The DropLink image upload could not be initialized. Please try again later."
        ) from exc

    raise StorageUploadError(
        "The image upload could not be initialized. Please try again later."
    )



def upload_to_imgbb(
    file_path: Path,
    filename: str,
    progress_callback: Optional[Callable[[Any], None]] = None,
) -> str:
    """Upload an image through ImgBB's website JSON endpoint (no API key)."""
    size = file_path.stat().st_size
    if size <= 0:
        raise StorageUploadError("Image file is empty.")
    if size > IMGBB_MAX_IMAGE_BYTES:
        raise StorageUploadError(
            f"The image exceeds the supported size limit. File size: {human_size(size)}."
        )

    mime_type = mimetypes.guess_type(filename)[0] or "application/octet-stream"
    if not mime_type.startswith("image/"):
        mime_type = "application/octet-stream"

    session = requests.Session()
    session.headers.update(IMGBB_HEADERS)

    try:
        # The same Session carries PHPSESSID and any other cookies from GET to POST.
        auth_token = get_imgbb_auth_token(session)

        with file_path.open("rb") as file_handle:
            fields = {
                "source": (filename, file_handle, mime_type),
                "type": "file",
                "action": "upload",
                "timestamp": str(int(time.time() * 1000)),
                "auth_token": auth_token,
                "expiration": "",
                "nsfw": "0",
            }
            encoder = MultipartEncoder(fields=fields)
            monitor = MultipartEncoderMonitor(encoder, progress_callback)

            response = session.post(
                IMGBB_JSON_URL,
                data=monitor,
                headers={
                    "Content-Type": monitor.content_type,
                    "Accept": "application/json, text/plain, */*",
                    "Accept-Language": "en-US,en;q=0.9",
                    "Origin": "https://imgbb.com",
                    "Referer": IMGBB_HOME,
                    "sec-ch-ua-platform": "\"Android\"",
                    "sec-ch-ua": "\"Not:A-Brand\";v=\"8\", \"Chromium\";v=\"156\", \"Google Chrome\";v=\"156\"",
                    "sec-ch-ua-mobile": "?0",
                    "sec-fetch-site": "same-origin",
                    "sec-fetch-mode": "cors",
                    "sec-fetch-dest": "empty",
                    "priority": "u=1, i",
                },
                timeout=IMGBB_TIMEOUT,
            )

        if response.status_code != 200:
            raise StorageUploadError(
                f"The DropLink image upload service returned an error (HTTP {response.status_code})."
            )

        try:
            payload = response.json()
        except ValueError as exc:
            raise StorageUploadError("The DropLink image upload service returned an invalid response.") from exc

        image_data = payload.get("image") if isinstance(payload, dict) else None
        direct_url = image_data.get("url") if isinstance(image_data, dict) else None
        if not isinstance(direct_url, str) or payload.get("status_code") != 200:
            detail = ""
            if isinstance(payload, dict):
                error_data = payload.get("error")
                if isinstance(error_data, dict):
                    detail = str(error_data.get("message") or error_data.get("code") or "")
                elif error_data:
                    detail = str(error_data)
                if not detail:
                    detail = str(payload.get("status_txt") or "")
            raise StorageUploadError("The DropLink image upload failed. Please try again.")

        parsed = urlparse(direct_url)
        host = (parsed.hostname or "").lower()
        allowed_host = (
            host == "ibb.co"
            or host.endswith(".ibb.co")
            or host == "ibb.co.com"
            or host.endswith(".ibb.co.com")
        )
        if parsed.scheme != "https" or not allowed_host:
            raise StorageUploadError("The DropLink server did not receive a valid image link.")

        return direct_url

    except requests.RequestException as exc:
        raise StorageUploadError(
            "The DropLink image upload service is temporarily unavailable."
        ) from exc
    finally:
        session.close()



def upload_to_storage(
    file_path: Path,
    filename: str,
    progress_callback: Optional[Callable[[Any], None]] = None,
) -> tuple[str, bool]:
    """Images <=32 MB go to ImgBB; other/oversized files keep old storage route."""
    size = file_path.stat().st_size

    if size > TEMP_STORAGE_LIMIT:
        raise StorageUploadError(
            f"The maximum file size is 1 GB. Your file is {human_size(size)}."
        )

    if is_image_file(filename, file_path) and size <= IMGBB_MAX_IMAGE_BYTES:
        return upload_to_imgbb(file_path, filename, progress_callback), False

    is_temporary = size > REGULAR_STORAGE_LIMIT or (
        filename.lower().endswith(".gif") and size > 20 * 1_000_000
    )

    if is_temporary:
        upload_url = LITTERBOX_UPLOAD_URL
        form_fields = {"reqtype": "fileupload", "time": TEMP_STORAGE_LIFETIME}
    else:
        upload_url = CATBOX_UPLOAD_URL
        form_fields = {"reqtype": "fileupload", "userhash": ""}

    mime_type = mimetypes.guess_type(filename)[0] or "application/octet-stream"

    session = requests.Session()
    session.headers.update(BROWSER_HEADERS)

    try:
        if not is_temporary:
            home = session.get(CATBOX_HOME, timeout=(20, 60))
            home.raise_for_status()

        with file_path.open("rb") as file_handle:
            fields = dict(form_fields)
            fields["fileToUpload"] = (filename, file_handle, mime_type)
            encoder = MultipartEncoder(fields=fields)
            monitor = MultipartEncoderMonitor(encoder, progress_callback)

            response = session.post(
                upload_url,
                data=monitor,
                headers={
                    "Content-Type": monitor.content_type,
                    "Accept": "*/*",
                },
                timeout=REQUEST_TIMEOUT,
            )

        body = response.text.strip()
        if response.status_code != 200:
            raise StorageUploadError(
                f"Storage service returned HTTP {response.status_code}: {body[:700]}"
            )

        match = re.search(r"https?://[^\s\"'<>]+", body)
        if match:
            direct_url = match.group(0).rstrip(".,);]")
            parsed = urlparse(direct_url)
            if parsed.scheme in ("https", "http") and parsed.netloc:
                return direct_url, is_temporary

        detail = body[:900] if body else "The storage service returned an empty response."
        raise StorageUploadError("Storage service did not return a file URL: " + detail)

    except requests.RequestException as exc:
        raise StorageUploadError(f"File upload network error: {exc}") from exc
    finally:
        session.close()



def get_fb_session() -> aiohttp.ClientSession:
    global _fb_session

    if _fb_session is None or _fb_session.closed:
        _fb_session = aiohttp.ClientSession(
            timeout=aiohttp.ClientTimeout(total=20)
        )

    return _fb_session



async def close_fb_session():
    if _fb_session is not None and not _fb_session.closed:
        await _fb_session.close()



async def fb_request(method: str, path: str, data: Any = None) -> Any:
    url = f"{FIREBASE_DB_URL}/{path}.json"
    params = {"auth": FIREBASE_DB_SECRET} if FIREBASE_DB_SECRET else None

    try:
        async with get_fb_session().request(
            method, url, params=params, json=data
        ) as response:
            text = await response.text()

            if response.status != 200:
                raise FirebaseError(
                    f"Firebase HTTP {response.status}: {text[:300]}"
                )

            return json.loads(text) if text else None

    except (aiohttp.ClientError, asyncio.TimeoutError, ValueError) as exc:
        raise FirebaseError(f"Firebase request failed: {exc}") from exc



def generate_api_key() -> str:
    return API_KEY_PREFIX + secrets.token_hex(20)



async def get_or_create_account(
    user_id: int,
    username: Optional[str] = None,
    first_name: Optional[str] = None,
) -> str:
    """Return the persistent API key for a Telegram user, creating it once."""
    global _account_lock
    if _account_lock is None:
        _account_lock = asyncio.Lock()

    uid = str(int(user_id))
    async with _account_lock:
        record = await fb_request("GET", f"users/{uid}")
        if isinstance(record, dict):
            existing = str(record.get("api_key") or "")
            if API_KEY_RE.fullmatch(existing):
                API_KEY_CACHE[existing] = int(user_id)
                return existing

        api_key = generate_api_key()
        await fb_request("PUT", f"api_keys/{api_key}", int(user_id))
        await fb_request(
            "PUT",
            f"users/{uid}",
            {
                "api_key": api_key,
                "chat_id": int(user_id),
                "username": username or "",
                "first_name": first_name or "",
                "created_at": int(time.time()),
            },
        )
        API_KEY_CACHE[api_key] = int(user_id)
        logger.info("Created API key for Telegram user %s", uid)
        return api_key



async def verify_api_key(api_key: str) -> Optional[int]:
    """key ঠিক হলে মালিকের chat_id, ভুল হলে None। Firebase সমস্যা হলে FirebaseError।"""

    if not api_key or not API_KEY_RE.match(api_key):
        return None

    cached = API_KEY_CACHE.get(api_key)

    if cached is not None:
        return cached

    owner = await fb_request("GET", f"api_keys/{api_key}")

    if isinstance(owner, int) and not isinstance(owner, bool):
        API_KEY_CACHE[api_key] = owner
        return owner

    return None



def extract_api_key(request: web.Request) -> str:
    key = request.headers.get("X-API-Key", "").strip()

    if not key:
        auth = request.headers.get("Authorization", "").strip()

        if auth.lower().startswith("bearer "):
            key = auth[7:].strip()

    if not key:
        key = request.query.get("api_key", "").strip()

    return key



async def process_file(
    local_path: Path,
    filename: str,
    shorten: bool,
    progress_callback: Optional[Callable[[Any], None]] = None,
    on_shortening: Optional[Callable[[], Any]] = None,
    owner_id: Optional[int] = None,
    base_url: Optional[str] = None,
) -> dict[str, Any]:
    """ফাইল আপলোড করে, shorten=True হলে short link বানায়।

    Storage upload fail করলে StorageUploadError raise হবে।
    Short link fail করলে raise হয় না; direct link-ই ফেরত আসে
    এবং `shorten_error`-এ কারণ থাকে।
    """

    direct_url = ""
    is_temporary = False

    for attempt in (1, 2):
        try:
            direct_url, is_temporary = await asyncio.to_thread(
                upload_to_storage, local_path, filename, progress_callback
            )
            break
        except StorageUploadError as exc:
            if attempt == 2:
                raise
            logger.warning("Storage upload failed (attempt 1): %s", exc)
            await asyncio.sleep(3)

    result: dict[str, Any] = {
        "filename": filename,
        "size": local_path.stat().st_size,
        "temporary": is_temporary,
        "expires_in": TEMP_STORAGE_LIFETIME if is_temporary else None,
        "shortened": False,
        "direct_url": direct_url,
        "short_url": None,
        "url": direct_url,
        "shorten_error": None,
    }

    if shorten:
        if on_shortening:
            try:
                await on_shortening()
            except Exception:
                pass

        try:
            short_url = await create_short_link(
                direct_url, filename, owner_id, base_url or get_base_url()
            )
            result["shortened"] = True
            result["short_url"] = short_url
            result["url"] = short_url
        except ShortLinkError as exc:
            logger.warning("Short URL creation failed: %s", exc)
            result["shorten_error"] = str(exc)[:500]

    return result



PLACEHOLDER_KEY = "YOUR_API_KEY"

RESPONSE_EXAMPLE = """{
  "success": true,
  "filename": "photo.jpg",
  "size": 183422,
  "temporary": false,
  "expires_in": null,
  "shortened": true,
  "url": "https://your-app.onrender.com/photo.jpg",
  "short_url": "https://your-app.onrender.com/photo.jpg",
  "direct_url": "https://your-file-host.example/abc123.jpg",
  "shorten_error": null,
  "quota": {"premium": true, "used_today": null, "daily_limit": null},
  "elapsed_seconds": 1.25
}"""


def curl_example(base: str, api_key: str = PLACEHOLDER_KEY) -> str:
    return (
        f'curl -X POST "{base}/api/upload/file" \\\n'
        f'  -H "X-API-Key: {api_key}" \\\n'
        '  -F "file=@photo.jpg" \\\n'
        '  -F "shorten=true"'
    )


def js_example(base: str, api_key: str = PLACEHOLDER_KEY) -> str:
    return (
        "const fd = new FormData();\n"
        'fd.append("file", fileInput.files[0]);\n'
        'fd.append("shorten", "true"); // false = direct link\n\n'
        f'const res = await fetch("{base}/api/upload/file", {{\n'
        '  method: "POST",\n'
        f'  headers: {{ "X-API-Key": "{api_key}" }},\n'
        '  body: fd\n'
        '});\n'
        'const data = await res.json();\n'
        'console.log(data.url);'
    )


def py_example(base: str, api_key: str = PLACEHOLDER_KEY) -> str:
    return (
        "import requests\n\n"
        f'url = "{base}/api/upload/file"\n'
        f'headers = {{"X-API-Key": "{api_key}"}}\n'
        'with open("photo.jpg", "rb") as f:\n'
        '    r = requests.post(\n'
        '        url,\n'
        '        headers=headers,\n'
        '        files={"file": f},\n'
        '        data={"shorten": "true"},\n'
        '        timeout=1200,\n'
        '    )\n'
        'print(r.json()["url"])'
    )


def render_index_html(base: str) -> str:
    safe_base = html.escape(base)
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>DropLink File Server API</title>
<style>
:root{{color-scheme:dark}}*{{box-sizing:border-box}}body{{font:15px/1.65 system-ui,sans-serif;max-width:820px;margin:24px auto;padding:0 16px;background:#10131a;color:#e8ebf2}}
h1{{font-size:1.6rem}}h2{{font-size:1.1rem;color:#aebcff;margin-top:26px}}.card{{background:#191e29;border:1px solid #30394b;border-radius:12px;padding:16px;margin:16px 0}}
code,pre{{font-family:ui-monospace,monospace;background:#202737;border-radius:7px}}code{{padding:2px 5px}}pre{{padding:14px;overflow:auto;white-space:pre-wrap;overflow-wrap:anywhere}}a{{color:#9bb0ff}}
</style></head><body>
<h1>☁️ DropLink File Server API</h1>
<p>Base URL: <code>{safe_base}</code></p>
<div class="card">File hosting API. Get your persistent API key from the Telegram bot using <code>/start</code> or <code>/key</code>.</div>
<h2>Upload endpoint</h2>
<p><code>POST {safe_base}/api/upload/file</code> or <code>POST {safe_base}/api/upload</code></p>
<p>Body: <code>multipart/form-data</code>. Required field: <code>file</code>. Optional field/query: <code>shorten=true|false</code> (default true).</p>
<h2>Authentication</h2>
<ul><li><code>X-API-Key: YOUR_API_KEY</code></li><li><code>Authorization: Bearer YOUR_API_KEY</code></li><li>Query parameter: <code>?api_key=YOUR_API_KEY</code></li></ul>
<h2>Examples</h2>
<h3>cURL</h3><pre>{html.escape(curl_example(base))}</pre>
<h3>JavaScript</h3><pre>{html.escape(js_example(base))}</pre>
<h3>Python</h3><pre>{html.escape(py_example(base))}</pre>
<h2>Success response</h2><pre>{html.escape(RESPONSE_EXAMPLE)}</pre>
<p>Maximum individual file size: 1 GB. Files above 200 MB are temporary and expire after 72 hours.</p>
<p>Health check: <code>GET {safe_base}/health</code></p>
</body></html>"""


CORS_HEADERS = {
    "Access-Control-Allow-Origin": "*",
    "Access-Control-Allow-Methods": "GET, POST, OPTIONS",
    "Access-Control-Allow-Headers": "Content-Type, X-API-Key, Authorization, Accept",
    "Access-Control-Max-Age": "86400",
}


def json_error(message: str, status: int) -> web.Response:
    return web.json_response(
        {"success": False, "error": message},
        status=status,
        dumps=lambda data: json.dumps(data, ensure_ascii=False),
    )


@web.middleware
async def main_middleware(request: web.Request, handler):
    global SEEN_BASE_URL
    seen = request_base_url(request)
    if seen:
        SEEN_BASE_URL = seen

    if request.method == "OPTIONS":
        response: web.StreamResponse = web.Response(status=204)
    else:
        try:
            response = await handler(request)
        except web.HTTPException as exc:
            if request.path.startswith("/api/"):
                response = json_error(exc.text or exc.reason, exc.status)
            else:
                response = exc
        except asyncio.CancelledError:
            raise
        except Exception:
            logger.exception("Unhandled server error")
            response = json_error("Internal server error", 500)

    for key, value in CORS_HEADERS.items():
        response.headers[key] = value
    return response


async def handle_index(request: web.Request) -> web.Response:
    base = get_base_url() or request_base_url(request) or "https://YOUR-APP.onrender.com"
    return web.Response(text=render_index_html(base), content_type="text/html")


async def handle_health(request: web.Request) -> web.Response:
    return web.json_response({"status": "ok", "time": int(time.time())})


def get_upload_semaphore() -> asyncio.Semaphore:
    global upload_semaphore
    if upload_semaphore is None:
        upload_semaphore = asyncio.Semaphore(MAX_CONCURRENT_UPLOADS)
    return upload_semaphore


async def handle_api_upload(request: web.Request) -> web.Response:
    api_key = extract_api_key(request)
    if not api_key:
        raise web.HTTPUnauthorized(
            text="API key required. Get your key from the Telegram bot with /start and send it in the X-API-Key header."
        )

    try:
        owner_id = await verify_api_key(api_key)
    except FirebaseError as exc:
        logger.error("API key verification failed: %s", exc)
        return json_error(
            "The DropLink service is temporarily unavailable. Please try again later.", 503
        )

    if owner_id is None:
        raise web.HTTPUnauthorized(text="The API key is invalid.")

    # Quota/premium/admin/ban checks have been removed. The old quota response
    # fields remain in the success body and indicate unlimited usage.
    return await api_upload_body(request, owner_id, dict(UNLIMITED_QUOTA))


async def api_upload_body(
    request: web.Request, owner_id: int, quota: dict[str, Any]
) -> web.Response:
    if not request.content_type.startswith("multipart/"):
        raise web.HTTPBadRequest(
            text="Send multipart/form-data with the file in the `file` field."
        )

    started = time.monotonic()
    async with get_upload_semaphore():
        with tempfile.TemporaryDirectory(prefix="droplink_api_") as temp_dir:
            local_path: Optional[Path] = None
            filename = ""
            size = 0
            fields: dict[str, str] = {}

            try:
                reader = await request.multipart()
            except Exception as exc:
                raise web.HTTPBadRequest(text="Invalid multipart request") from exc

            while True:
                part = await reader.next()
                if part is None:
                    break

                if part.filename and local_path is None:
                    filename = safe_filename(part.filename)
                    local_path = Path(temp_dir) / filename
                    with local_path.open("wb") as handle:
                        while True:
                            chunk = await part.read_chunk(1024 * 1024)
                            if not chunk:
                                break
                            size += len(chunk)
                            if size > TEMP_STORAGE_LIMIT:
                                raise web.HTTPRequestEntityTooLarge(
                                    max_size=TEMP_STORAGE_LIMIT,
                                    actual_size=size,
                                    text="The maximum file size is 1 GB.",
                                )
                            handle.write(chunk)
                else:
                    name = part.name or ""
                    fields[name] = (await part.text())[:200]

            if local_path is None or size == 0:
                raise web.HTTPBadRequest(
                    text="Provide a non-empty file in the `file` field."
                )

            shorten = parse_bool(
                request.query.get("shorten", fields.get("shorten")),
                DEFAULT_SHORTEN,
            )
            logger.info(
                "API upload: user=%s %s (%s) shorten=%s",
                owner_id, filename, human_size(size), shorten,
            )

            try:
                result = await process_file(
                    local_path,
                    filename,
                    shorten,
                    owner_id=owner_id,
                    base_url=get_base_url() or request_base_url(request),
                )
            except StorageUploadError as exc:
                logger.warning("API upload failed: %s", exc)
                return json_error(
                    "The DropLink upload service failed. Please try again later.", 502
                )

    result["success"] = True
    result["quota"] = quota
    result["elapsed_seconds"] = round(time.monotonic() - started, 2)
    return web.json_response(
        result, dumps=lambda data: json.dumps(data, ensure_ascii=False)
    )


async def handle_short_redirect(request: web.Request) -> web.Response:
    slug = request.match_info["slug"]
    try:
        target = await resolve_short_link(slug)
    except FirebaseError as exc:
        logger.error("Short-link lookup failed: %s", exc)
        raise web.HTTPServiceUnavailable(
            text="The DropLink service is temporarily unavailable. Please try again later."
        ) from exc
    if not target:
        raise web.HTTPNotFound(text="This DropLink URL was not found or has expired.")
    raise web.HTTPFound(target)


def create_app() -> web.Application:
    app = web.Application(
        middlewares=[main_middleware],
        client_max_size=TEMP_STORAGE_LIMIT + 10_000_000,
    )
    app.router.add_get("/", handle_index)
    app.router.add_get("/health", handle_health)
    app.router.add_get("/ping", handle_health)
    app.router.add_post("/api/upload/file", handle_api_upload)
    app.router.add_post("/api/upload", handle_api_upload)
    app.router.add_get("/{slug}", handle_short_redirect)
    return app


def user_shorten_enabled(user_id: Optional[int]) -> bool:
    return DEFAULT_SHORTEN if user_id is None else USER_SHORTEN.get(user_id, DEFAULT_SHORTEN)


def main_keyboard(shorten: bool):
    short_label = f"{BTN_SHORT_PREFIX}: {'ON ✅' if shorten else 'OFF ❌'}"
    return [
        [Button.text(BTN_UPLOAD, resize=True), Button.text(BTN_UPLOAD_IMAGE, resize=True)],
        [Button.text(BTN_DOCS, resize=True)],
        [Button.text(BTN_KEY, resize=True), Button.text(short_label, resize=True)],
    ]


async def edit_status(status: Any, text: str) -> None:
    try:
        await status.edit(text, link_preview=False)
    except Exception as exc:
        logger.debug("Could not update Telegram status: %s", exc)


def build_progress_callback(status: Any, phase: str) -> Callable[[int, int], None]:
    loop = asyncio.get_running_loop()
    last_update = 0.0

    def callback(current: int, total: int) -> None:
        nonlocal last_update
        now = time.monotonic()
        if total <= 0 or (now - last_update < PROGRESS_UPDATE_SECONDS and current < total):
            return
        last_update = now
        percent = min(100, int((current / total) * 100))
        message = f"{phase}\n\n{percent}% · {human_size(current)} / {human_size(total)}"
        loop.create_task(edit_status(status, message))

    return callback


def build_thread_progress_callback(status: Any) -> Callable[[Any], None]:
    loop = asyncio.get_running_loop()
    last_update = [0.0]

    def callback(monitor: MultipartEncoderMonitor) -> None:
        now = time.monotonic()
        if now - last_update[0] < PROGRESS_UPDATE_SECONDS and monitor.bytes_read < monitor.len:
            return
        last_update[0] = now
        total = monitor.len or 0
        current = min(monitor.bytes_read, total)
        percent = min(100, int((current / total) * 100)) if total else 0
        message = (
            "☁️ Uploading file...\n\n"
            f"{percent}% · {human_size(current)} / {human_size(total)}"
        )
        asyncio.run_coroutine_threadsafe(edit_status(status, message), loop)

    return callback


async def ensure_account_key(event: Any) -> Optional[str]:
    try:
        sender = await event.get_sender()
        return await get_or_create_account(
            event.sender_id,
            getattr(sender, "username", None),
            getattr(sender, "first_name", None),
        )
    except FirebaseError as exc:
        logger.error("API key lookup/creation failed: %s", exc)
        return None


def api_key_message(api_key: Optional[str]) -> str:
    if not api_key:
        return "⚠️ Your API key is temporarily unavailable. Please try again later."
    return (
        "🔑 **Your API key**\n"
        f"`{api_key}`\n\n"
        "Keep this key private. Use it in the `X-API-Key` header for API requests.\n"
        "See 📚 API Docs for examples."
    )


async def show_start(event: Any) -> None:
    api_key = await ensure_account_key(event)
    await event.respond(
        "☁️ **DropLink File Server**\n\n"
        "Send a file, image, video, PDF or ZIP to get a shareable link.\n\n"
        "• Maximum file size: 1 GB\n"
        "• Files above 200 MB use temporary links (72 hours)\n"
        "• Short URL can be turned ON or OFF\n"
        "• No daily upload quota\n\n"
        + api_key_message(api_key)
        + "\n\nChoose an option below.",
        buttons=main_keyboard(user_shorten_enabled(event.sender_id)),
        parse_mode="md",
        link_preview=False,
    )


async def show_api_key(event: Any) -> None:
    api_key = await ensure_account_key(event)
    await event.respond(
        api_key_message(api_key),
        buttons=main_keyboard(user_shorten_enabled(event.sender_id)),
        parse_mode="md",
        link_preview=False,
    )


async def show_api_docs(event: Any) -> None:
    api_key = await ensure_account_key(event)
    base = get_base_url() or "https://YOUR-APP.onrender.com"
    text = (
        "📚 **DropLink Server API**\n\n"
        f"Base URL: `{base}`\n"
        f"Upload: `POST {base}/api/upload/file`\n\n"
        f"API key: `{api_key or PLACEHOLDER_KEY}`\n\n"
        "Authentication: `X-API-Key`, Bearer token, or `api_key` query parameter.\n"
        "Request: `multipart/form-data` with `file`; optional `shorten=true|false`.\n"
        "Maximum file size: 1 GB. `GET /health` checks service status.\n\n"
        "**cURL**\n```bash\n" + curl_example(base, api_key or PLACEHOLDER_KEY) + "\n```\n"
        "**Python**\n```python\n" + py_example(base, api_key or PLACEHOLDER_KEY) + "\n```"
    )
    await event.respond(
        text,
        parse_mode="md",
        link_preview=False,
        buttons=main_keyboard(user_shorten_enabled(event.sender_id)),
    )


async def toggle_shorten(event: Any) -> None:
    user_id = event.sender_id
    enabled = not user_shorten_enabled(user_id)
    if user_id is not None:
        USER_SHORTEN[user_id] = enabled
    await event.respond(
        "🔗 Short URL is now " + ("ON ✅ — you will receive a DropLink short URL." if enabled
                                  else "OFF ❌ — you will receive a direct file link."),
        buttons=main_keyboard(enabled),
    )


async def handle_upload_message(event: Any) -> None:
    message = event.message
    user_id = event.sender_id
    if message is None or message.file is None or user_id is None:
        return

    filename = get_message_filename(message)
    advertised_size = file_size_from_message(message)
    if advertised_size and advertised_size > TEMP_STORAGE_LIMIT:
        await event.respond(
            "❌ The maximum file size is 1 GB.\n"
            f"Your file: {human_size(advertised_size)}"
        )
        return

    async with get_upload_semaphore():
        status = await event.respond("📥 File received. Downloading from Telegram...")
        try:
            with tempfile.TemporaryDirectory(prefix="droplink_bot_") as temp_dir:
                local_path = Path(temp_dir) / filename
                await message.download_media(
                    file=str(local_path),
                    progress_callback=build_progress_callback(status, "📥 Downloading from Telegram..."),
                )
                if not local_path.exists():
                    raise RuntimeError("The file could not be downloaded from Telegram.")
                actual_size = local_path.stat().st_size
                if actual_size <= 0:
                    raise StorageUploadError("The downloaded file is empty.")
                if actual_size > TEMP_STORAGE_LIMIT:
                    raise StorageUploadError("The maximum file size is 1 GB.")

                shorten = user_shorten_enabled(user_id)
                await edit_status(
                    status,
                    "☁️ Uploading through DropLink...\n"
                    f"📄 {filename}\n📦 {human_size(actual_size)}",
                )
                async def on_shortening():
                    await edit_status(status, "🔗 Creating your DropLink short URL...")

                result = await process_file(
                    local_path,
                    filename,
                    shorten,
                    progress_callback=build_thread_progress_callback(status),
                    on_shortening=on_shortening,
                    owner_id=user_id,
                    base_url=get_base_url(),
                )

            expiry = "\n⏳ This temporary link is available for 72 hours." if result["temporary"] else ""
            if shorten and not result["shortened"]:
                await edit_status(
                    status,
                    "⚠️ File uploaded, but short-link creation failed.\n\n"
                    f"📄 {filename}\n📦 {human_size(actual_size)}\n"
                    f"🔗 Direct link: {result['direct_url']}{expiry}",
                )
            else:
                await edit_status(
                    status,
                    "✅ Your link is ready!\n\n"
                    f"📄 {filename}\n📦 {human_size(actual_size)}\n"
                    f"🔗 {result['url']}{expiry}\n\nCopy and share your link.",
                )
        except FloodWaitError as exc:
            logger.warning("Telegram FloodWait: %s seconds", exc.seconds)
            await edit_status(status, f"⏳ Telegram requested a pause. Try again in {exc.seconds} seconds.")
        except (StorageUploadError, ShortLinkError):
            logger.exception("Telegram file upload failed")
            await edit_status(status, "❌ The upload could not be completed. Please try again later.")
        except Exception:
            logger.exception("Could not process Telegram media")
            await edit_status(status, "❌ The file could not be processed. Please try again later.")


async def handle_incoming_message(event: Any) -> None:
    try:
        message = event.message
        if message is None:
            return
        raw_text = (event.raw_text or "").strip()
        command = raw_text.split(maxsplit=1)[0].lower().split("@", 1)[0] if raw_text else ""

        if command in ("/start", "/help"):
            await show_start(event)
            return
        if command in ("/key",) or raw_text == BTN_KEY:
            await show_api_key(event)
            return
        if command in ("/docs",) or raw_text == BTN_DOCS:
            await show_api_docs(event)
            return
        if command in ("/upload",) or raw_text == BTN_UPLOAD:
            await event.respond(
                "📤 Send any file, image or video.",
                buttons=main_keyboard(user_shorten_enabled(event.sender_id)),
            )
            return
        if raw_text == BTN_UPLOAD_IMAGE:
            await event.respond(
                "🖼 Send an image file (JPG, PNG, GIF, WEBP, etc.).",
                buttons=main_keyboard(user_shorten_enabled(event.sender_id)),
            )
            return
        if raw_text.startswith(BTN_SHORT_PREFIX):
            await toggle_shorten(event)
            return
        if message.media:
            await handle_upload_message(event)
            return
        if raw_text and not raw_text.startswith("/"):
            await event.respond(
                "Send a file or use /start, /key, or /docs.",
                buttons=main_keyboard(user_shorten_enabled(event.sender_id)),
            )
    except asyncio.CancelledError:
        raise
    except Exception:
        logger.exception("Unhandled Telegram message error")
        try:
            await event.respond("⚠️ Something went wrong. Please try again.")
        except Exception:
            pass


async def run_bot_forever() -> None:
    """Reconnect the Telegram bot when its connection is interrupted."""
    while True:
        client: Optional[TelegramClient] = None
        try:
            client = TelegramClient(
                SESSION_NAME,
                API_ID,
                API_HASH,
                connection_retries=10,
                retry_delay=3,
            )
            await client.start(bot_token=BOT_TOKEN)
            me = await client.get_me()
            logger.info("Telegram bot started as @%s", getattr(me, "username", "unknown"))
            client.add_event_handler(handle_incoming_message, events.NewMessage(incoming=True))
            await client.run_until_disconnected()
            logger.warning("Telegram bot disconnected; reconnecting")
        except asyncio.CancelledError:
            raise
        except FloodWaitError as exc:
            wait_seconds = int(exc.seconds) + 2
            logger.warning("Telegram startup FloodWait: sleeping %s seconds", wait_seconds)
            await asyncio.sleep(wait_seconds)
        except Exception:
            logger.exception("Telegram bot crashed; retrying in 15 seconds")
            await asyncio.sleep(15)
        finally:
            if client is not None:
                try:
                    await client.disconnect()
                except Exception:
                    pass
        await asyncio.sleep(5)


async def main() -> None:
    missing = [
        name for name, value in (
            ("BOT_TOKEN", BOT_TOKEN),
            ("API_HASH", API_HASH),
            ("FIREBASE_DB_URL", FIREBASE_DB_URL),
        ) if not value
    ]
    if not API_ID:
        missing.append("API_ID")
    if missing:
        raise RuntimeError("Required hardcoded configuration is missing: " + ", ".join(missing))

    runner = web.AppRunner(create_app(), access_log=None)
    await runner.setup()
    await web.TCPSite(runner, "0.0.0.0", PORT).start()
    logger.info("DropLink API listening on port %s", PORT)

    bot_task = asyncio.create_task(run_bot_forever(), name="telegram-bot")
    try:
        await asyncio.Event().wait()
    finally:
        bot_task.cancel()
        await asyncio.gather(bot_task, return_exceptions=True)
        await close_fb_session()
        await runner.cleanup()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        logger.info("Server stopped")

