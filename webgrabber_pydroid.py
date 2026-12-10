#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
WebGrabber Pro 3.0 - ابزار حرفه‌ای دریافت و تحلیل سورس وب‌سایت

نصب پیش‌نیازها:
    pip install requests beautifulsoup4
در Pydroid 3: از منوی Pip همین دو بسته را نصب کنید.
خروجی اندروید (در صورت داشتن مجوز حافظه): Download/WebGrabber/
اختیاری (پیشنهاد می‌شود):
    pip install brotli lxml "requests[socks]"
    pip install playwright && playwright install chromium     # برای سایت‌های JS-محور (--render)

نمونه استفاده:
    python link_bot.py                                  # حالت تعاملی (مثل قبل)
    python link_bot.py example.com -y                   # تحلیل + ذخیره کامل آفلاین
    python link_bot.py example.com --analyze-only       # فقط تحلیل
    python link_bot.py example.com --crawl 2 --zip      # خزش ۲ سطح + فایل زیپ
    python link_bot.py example.com --render             # رندر جاوااسکریپت با مرورگر
    python link_bot.py example.com -y --ascii --color never   # برای ترمینال‌های ساده (مثل Pydroid)

خروجی هر اجرا: site_profile.html (پروندهٔ اختصاصی) + site_profile.json + improved_site/ + issues_and_fixes.md
"""

import argparse
import base64
import colorsys
import struct
import tempfile
import concurrent.futures as cf
import hashlib
import html as htmllib
import json
import os
import posixpath
import random
import re
import socket
import ssl
import sys
import threading
import time
import zipfile
from collections import Counter, deque
from datetime import datetime
from urllib import robotparser
from urllib.parse import urlparse, urljoin, urldefrag, unquote, quote

import requests
from bs4 import BeautifulSoup, UnicodeDammit
from bs4.element import CData, Comment, Doctype, NavigableString, ProcessingInstruction, Tag
from requests.adapters import HTTPAdapter

try:
    from urllib3.util.retry import Retry
except Exception:  # pragma: no cover
    Retry = None

try:
    import lxml  # noqa: F401
    PARSER = "lxml"
except Exception:
    PARSER = "html.parser"

try:
    import brotli  # noqa: F401
    HAS_BROTLI = True
except Exception:
    try:
        import brotlicffi  # noqa: F401
        HAS_BROTLI = True
    except Exception:
        HAS_BROTLI = False

VERSION = "3.0"

if sys.platform == "win32":
    try:
        sys.stdout.reconfigure(encoding="utf-8")
        sys.stderr.reconfigure(encoding="utf-8")
    except Exception:
        pass
    try:
        import ctypes
        ctypes.windll.kernel32.SetConsoleMode(ctypes.windll.kernel32.GetStdHandle(-11), 7)
    except Exception:
        pass

_COLORS = {
    "R": "\033[91m", "G": "\033[92m", "Y": "\033[93m", "B": "\033[94m",
    "M": "\033[95m", "C": "\033[96m", "W": "\033[97m", "BR": "\033[1;91m",
    "BG": "\033[1;92m", "BB": "\033[1;94m", "BW": "\033[1;97m", "RS": "\033[0m",
}
C = dict(_COLORS)


def disable_colors():
    for k in C:
        C[k] = ""


def enable_colors():
    C.update(_COLORS)


def _color_default():
    return bool(sys.stdout.isatty()) and not os.environ.get("NO_COLOR") and os.environ.get("TERM", "") != "dumb"


if not _color_default():
    disable_colors()

# ── لایهٔ خروجی مقاوم: flush فوری، پشتیبانی از ترمینال‌های بدون یونیکد/رنگ ──
_builtin_print = print
_ASCII_MAP = str.maketrans({"═": "=", "─": "-", "┌": "+", "│": "|", "├": "+", "└": "+", "╰": "+", "→": "->",
                            "←": "<-", "✓": "v", "✗": "x", "⚠": "!", "…": "...", "↗": "", "◆": "*"})
OUTPUT = {"ascii": False}


def print(*args, **kwargs):  # noqa: A001  (جایگزین عمدی print داخلی)
    kwargs.setdefault("flush", True)
    if OUTPUT["ascii"]:
        args = tuple(str(a).translate(_ASCII_MAP) for a in args)
    try:
        _builtin_print(*args, **kwargs)
    except UnicodeEncodeError:
        enc = getattr(sys.stdout, "encoding", None) or "ascii"
        safe = tuple(str(a).encode(enc, "replace").decode(enc, "replace") for a in args)
        _builtin_print(*safe, **kwargs)
    except BrokenPipeError:
        raise SystemExit(0)


def is_android():
    return (
        "ANDROID_ROOT" in os.environ
        or "ANDROID_DATA" in os.environ
        or os.path.exists("/system/bin")
    )


def default_output_root():
    """مسیر خروجی مناسب؛ در اندروید ابتدا پوشهٔ Download را امتحان می‌کند."""
    env_path = os.environ.get("WEBGRABBER_OUTPUT_DIR")
    if env_path:
        return env_path
    if is_android():
        for root in ("/storage/emulated/0/Download", "/sdcard/Download"):
            if os.path.isdir(root):
                return os.path.join(root, "WebGrabber")
    return os.path.join(os.path.expanduser("~"), "WebGrabber")


def ensure_writable_dir(path):
    """پوشهٔ خروجی را می‌سازد؛ اگر قابل‌نوشتن نبود به پوشهٔ خانگی یا موقت برمی‌گردد"""
    name = os.path.basename(path.rstrip("/\\")) or "webgrabber_out"
    for cand in (path, os.path.join(os.path.expanduser("~"), name), os.path.join(tempfile.gettempdir(), name)):
        try:
            os.makedirs(cand, exist_ok=True)
            probe = os.path.join(cand, ".wg_write_test")
            with open(probe, "w") as f:
                f.write("x")
            os.remove(probe)
            if cand != path:
                print(f"{C['Y']}  ⚠ مسیر {path} قابل‌نوشتن نبود؛ از {cand} استفاده شد{C['RS']}")
            return os.path.abspath(cand)
        except OSError:
            continue
    raise OSError("هیچ مسیر قابل‌نوشتنی برای خروجی پیدا نشد")


def normalize_url(raw):
    """آدرس را اعتبارسنجی و نرمال می‌کند؛ در صورت نامعتبر بودن ValueError"""
    u = (raw or "").strip().strip("\"'<>")
    if not u:
        raise ValueError("آدرسی وارد نشده است")
    if "://" not in u:
        u = "https://" + u
    p = urlparse(u)
    if p.scheme not in ("http", "https"):
        raise ValueError("فقط آدرس‌های http و https پشتیبانی می‌شوند")
    host = p.netloc.split("@")[-1].split(":")[0]
    if not host or " " in host or not (host == "localhost" or "." in host):
        raise ValueError("آدرس نامعتبر است (مثال: example.com)")
    return u

USER_AGENTS = [
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36",
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.4 Safari/605.1.15",
    "Mozilla/5.0 (X11; Linux x86_64; rv:125.0) Gecko/20100101 Firefox/125.0",
    "Mozilla/5.0 (Linux; Android 14; Pixel 8) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Mobile Safari/537.36",
]

SOCIAL_DOMAINS = {
    "instagram.com": "اینستاگرام", "t.me": "تلگرام", "telegram.me": "تلگرام",
    "twitter.com": "ایکس/توییتر", "x.com": "ایکس/توییتر", "facebook.com": "فیسبوک",
    "linkedin.com": "لینکدین", "youtube.com": "یوتیوب", "youtu.be": "یوتیوب",
    "github.com": "گیت‌هاب", "aparat.com": "آپارات", "wa.me": "واتس‌اپ",
    "whatsapp.com": "واتس‌اپ", "eitaa.com": "ایتا", "rubika.ir": "روبیکا",
    "pinterest.com": "پینترست", "tiktok.com": "تیک‌تاک", "discord.gg": "دیسکورد",
}

SECURITY_HEADERS = {
    "strict-transport-security": "HSTS",
    "content-security-policy": "CSP",
    "x-frame-options": "X-Frame-Options",
    "x-content-type-options": "X-Content-Type-Options",
    "referrer-policy": "Referrer-Policy",
    "permissions-policy": "Permissions-Policy",
}

# (دسته، نام، الگوها روی HTML/آدرس فایل‌ها)
TECH_SIGS = [
    ("سی‌ام‌اس", "وردپرس", [r"wp-content/", r"wp-includes/", r"/wp-json"]),
    ("سی‌ام‌اس", "جوملا", [r"/media/jui/", r"/components/com_", r"joomla!"]),
    ("سی‌ام‌اس", "دراپال", [r"drupal-settings-json", r"/sites/default/files", r"drupal\.js"]),
    ("سی‌ام‌اس", "مگنتو", [r"/static/frontend/", r"mage/cookies", r"magento"]),
    ("سی‌ام‌اس", "شاپیفای", [r"cdn\.shopify\.com", r"myshopify\.com"]),
    ("سی‌ام‌اس", "ویکس", [r"static\.wixstatic\.com", r"wix\.com"]),
    ("سی‌ام‌اس", "اسکوئراسپیس", [r"static1\.squarespace\.com", r"squarespace-cdn"]),
    ("سی‌ام‌اس", "وب‌فلو", [r"webflow\.com", r"data-wf-page"]),
    ("سی‌ام‌اس", "پرستاشاپ", [r"prestashop", r"/modules/ps_"]),
    ("فروشگاه", "ووکامرس", [r"woocommerce"]),
    ("فروشگاه", "اپن‌کارت", [r"catalog/view/theme", r"route=common/home"]),
    ("فریم‌ورک", "نکست‌جی‌اس", [r"/_next/static", r"__next_data__"]),
    ("فریم‌ورک", "ناکست", [r"/_nuxt/", r"__nuxt__"]),
    ("فریم‌ورک", "ری‌اکت", [r"data-reactroot", r"react(\.production|-dom)", r"__react"]),
    ("فریم‌ورک", "ویو", [r"vue(\.runtime)?(\.min)?\.js", r"data-v-[0-9a-f]{6,}", r"__vue__"]),
    ("فریم‌ورک", "آنگولار", [r"ng-version", r"_ngcontent", r"ng-app"]),
    ("فریم‌ورک", "سولت", [r"svelte-[a-z0-9]{5,}", r"/_app/immutable"]),
    ("فریم‌ورک", "لاراول", [r"laravel_session", r"name=\"csrf-token\""]),
    ("فریم‌ورک", "جنگو", [r"csrfmiddlewaretoken"]),
    ("کتابخانه", "جی‌کوئری", [r"jquery[-.\d]*(\.min)?\.js"]),
    ("کتابخانه", "بوت‌استرپ", [r"bootstrap(\.min)?\.(css|js)", r"bootstrap@"]),
    ("کتابخانه", "تیلویند", [r"tailwindcss", r"cdn\.tailwindcss\.com"]),
    ("کتابخانه", "فونت‌آوسام", [r"font-?awesome", r"fa-solid", r"fa-brands"]),
    ("کتابخانه", "گوگل‌فونت", [r"fonts\.googleapis\.com"]),
    ("آنالیتیکس", "گوگل آنالیتیکس", [r"google-analytics\.com", r"googletagmanager\.com/gtag", r"gtag\("]),
    ("آنالیتیکس", "گوگل تگ‌منیجر", [r"googletagmanager\.com/gtm\.js"]),
    ("آنالیتیکس", "یاندکس متریکا", [r"mc\.yandex\.ru", r"yandex_metrika"]),
    ("آنالیتیکس", "هات‌جار", [r"static\.hotjar\.com"]),
    ("امنیت", "ری‌کپچا", [r"google\.com/recaptcha", r"g-recaptcha"]),
]


# ───────────────────────── توابع کمکی ─────────────────────────

def norm_host(netloc):
    h = netloc.lower().split("@")[-1]
    h = h.split(":")[0]
    return h[4:] if h.startswith("www.") else h


def same_site(host_a, host_b):
    a, b = norm_host(host_a), norm_host(host_b)
    return a == b or a.endswith("." + b) or b.endswith("." + a)


def looks_binary(raw):
    sample = raw[:3000]
    if not sample:
        return False
    if b"\x00" in sample:
        return True
    bad = sum(1 for b in sample if b < 9 or 13 < b < 32)
    return bad / len(sample) > 0.08


def human_size(n):
    for unit in ("B", "KB", "MB", "GB"):
        if n < 1024:
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1024
    return f"{n:.1f} TB"


def safe_name(s, maxlen=100):
    s = re.sub(r'[<>:"|?*\\\x00-\x1f]', "_", s)
    if len(s) > maxlen:
        root, ext = os.path.splitext(s)
        s = root[: maxlen - len(ext) - 9] + "_" + hashlib.md5(s.encode()).hexdigest()[:8] + ext
    return s


CT_EXT = {
    "text/css": ".css", "text/javascript": ".js", "application/javascript": ".js",
    "application/x-javascript": ".js", "image/png": ".png", "image/jpeg": ".jpg",
    "image/gif": ".gif", "image/webp": ".webp", "image/svg+xml": ".svg",
    "image/x-icon": ".ico", "image/vnd.microsoft.icon": ".ico", "image/avif": ".avif",
    "font/woff": ".woff", "font/woff2": ".woff2", "font/ttf": ".ttf", "font/otf": ".otf",
    "application/font-woff": ".woff", "application/font-woff2": ".woff2",
    "application/json": ".json", "video/mp4": ".mp4", "audio/mpeg": ".mp3",
}

CSS_URL_RE = re.compile(r"url\(\s*(['\"]?)(.*?)\1\s*\)", re.I)
CSS_IMPORT_RE = re.compile(r"@import\s+(['\"])(.*?)\1", re.I)
SKIP_EXT_RE = re.compile(
    r"\.(pdf|zip|rar|7z|gz|tar|exe|apk|dmg|iso|mp3|mp4|avi|mkv|mov|jpg|jpeg|png|gif|webp|svg|ico|css|js|json|xml|woff2?|ttf|otf|docx?|xlsx?|pptx?)$",
    re.I,
)


class Settings:
    """تنظیمات اجرا (از آرگومان‌ها یا حالت تعاملی)"""

    def __init__(self, **kw):
        self.proxy = None
        self.timeout = 30
        self.retries = 2
        self.user_agent = None
        self.random_ua = False
        self.headers = []
        self.cookie = None
        self.insecure = False
        self.analyze_only = False
        self.assume_yes = False
        self.max_asset_mb = 15
        self.max_assets = 300
        self.workers = 8
        self.crawl = 0
        self.max_pages = 30
        self.delay = 0.3
        self.respect_robots = False
        self.max_links = 60
        self.no_links_check = False
        self.render = False
        self.zip = False
        self.quiet = False
        self.json_out = False
        self.force = False
        self.output = None
        self.rebuild = False
        self.no_rebuild = False
        self.index = False
        self.site_url = None
        self.color = "auto"
        self.ascii = False
        self.clear = False
        self.no_dossier = False
        self.__dict__.update(kw)


# ───────────────────────── کلاس اصلی ─────────────────────────

class WebGrabberPro:
    def __init__(self, url, proxy=None, timeout=30, silent=False, settings=None):
        s = settings or Settings()
        if proxy:
            s.proxy = proxy
        s.timeout = timeout or s.timeout
        s.quiet = silent or s.quiet
        self.cfg = s
        self.silent = s.quiet
        self.timeout = s.timeout
        self.url = url.strip()
        if not self.url.startswith(("http://", "https://")):
            self.url = "https://" + self.url
        self.final_url = self.url
        self.domain = urlparse(self.url).netloc
        self.proxy = {"http": s.proxy, "https": s.proxy} if s.proxy else None
        self.verify = not s.insecure

        self.session = self._make_session()

        self.html = ""
        self.raw_bytes = b""
        self.soup = None
        self.base_url = self.url
        self.response = None
        self.status_code = None
        self.content_type = ""
        self.elapsed = 0.0
        self.redirects = []
        self.rendered = False

        self.assets = {"css": [], "js": [], "images": [], "other": []}
        self.links = {"internal": [], "external": [], "broken": [], "restricted": []}
        self.link_status = {}
        self.seo_data = {}
        self.seo_issues = []
        self.seo_score = 0
        self.tech_stack = []
        self.security = {}
        self.ssl = {}
        self.ip = None
        self.robots_txt = None
        self.sitemaps = []
        self.contacts = {"emails": [], "phones": [], "social": {}}
        self.forms = []
        self.jsonld_types = []
        self.warnings = []
        self.crawl_results = []
        self.set_cookies = []
        self.seo_codes = []
        self.rebuild_info = None
        self.rebuilder = None
        self.content = None
        self.site_kind = "general"
        self.site_conf = 0
        self.site_why = []
        self.profile = None
        self.dossier_paths = None

        self.downloaded_files = []
        self.asset_map = {}
        self.asset_bytes = 0
        self.lock = threading.Lock()
        self.out_dir = None

    # ── شبکه ──
    def _make_session(self):
        s = requests.Session()
        ua = self.cfg.user_agent or (random.choice(USER_AGENTS) if self.cfg.random_ua else USER_AGENTS[0])
        enc = "gzip, deflate, br" if HAS_BROTLI else "gzip, deflate"   # رفع باگ: بدون brotli نباید br اعلام شود
        s.headers.update({
            "User-Agent": ua,
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
            "Accept-Language": "fa-IR,fa;q=0.9,en-US;q=0.8,en;q=0.7",
            "Accept-Encoding": enc,
            "Connection": "keep-alive",
            "Upgrade-Insecure-Requests": "1",
        })
        for h in self.cfg.headers or []:
            if ":" in h:
                k, v = h.split(":", 1)
                s.headers[k.strip()] = v.strip()
        if self.cfg.cookie:
            s.headers["Cookie"] = self.cfg.cookie
        if Retry is not None and self.cfg.retries:
            try:
                retry = Retry(total=self.cfg.retries, backoff_factor=0.6,
                              status_forcelist=(429, 500, 502, 503, 504),
                              allowed_methods=frozenset(["GET", "HEAD"]))
            except TypeError:   # urllib3 قدیمی (مثلاً در Pydroid)
                retry = Retry(total=self.cfg.retries, backoff_factor=0.6,
                              status_forcelist=(429, 500, 502, 503, 504),
                              method_whitelist=frozenset(["GET", "HEAD"]))
            adapter = HTTPAdapter(max_retries=retry, pool_connections=20, pool_maxsize=20)
            s.mount("http://", adapter)
            s.mount("https://", adapter)
        if self.proxy:
            s.proxies.update(self.proxy)
        if self.cfg.insecure:
            try:
                requests.packages.urllib3.disable_warnings()
            except Exception:
                pass
        return s

    def say(self, msg=""):
        if not self.silent:
            print(msg)

    def clear_screen(self):
        if self.cfg.clear and not is_android() and not self.silent and sys.stdout.isatty():
            os.system("cls" if sys.platform == "win32" else "clear")

    def print_banner(self):
        if self.silent:
            print(f"WebGrabber Pro {VERSION} -> {self.url}")
            return
        self.clear_screen()
        print(f"""
{C['BB']}  ══════════════════════════════════════════════════════════════
   {C['BG']}گرفتن سورس کد وب سایت - نسخه حرفه ای{C['BB']}
  ══════════════════════════════════════════════════════════════
   {C['Y']}ساخته شده توسط : {C['W']}Aydin Saidi
   {C['Y']}کانال          : {C['W']}@simorgh_irani
   {C['Y']}نسخه           : {C['W']}{VERSION} (اندروید / ترموکس / ویندوز / لینوکس)
   {C['Y']}تاریخ          : {C['W']}{datetime.now().strftime('%Y-%m-%d %H:%M')}
{C['BB']}  ══════════════════════════════════════════════════════════════{C['RS']}
""")

    def fetch_page(self):
        self.print_banner()
        self.say(f"{C['C']}  ├─> {C['Y']}آدرس هدف:{C['W']} {self.url}{C['RS']}")
        self.say(f"{C['C']}  ├─> {C['Y']}وضعیت:{C['W']} در حال اتصال...{C['RS']}")
        try:
            t0 = time.time()
            r = self.session.get(self.url, timeout=self.timeout, allow_redirects=True, verify=self.verify)
            self.elapsed = time.time() - t0
        except requests.exceptions.SSLError:
            print(f"{C['R']}  ✗ خطای گواهی SSL. اگر به سایت اطمینان دارید با --insecure دوباره اجرا کنید{C['RS']}")
            return False
        except requests.exceptions.Timeout:
            print(f"{C['R']}  ✗ زمان اتصال به پایان رسید (بیش از {self.timeout} ثانیه){C['RS']}")
            return False
        except requests.exceptions.ProxyError:
            print(f"{C['R']}  ✗ خطا در اتصال به پروکسی (برای socks نیاز به: pip install \"requests[socks]\"){C['RS']}")
            return False
        except requests.exceptions.ConnectionError:
            print(f"{C['R']}  ✗ خطا در اتصال به سرور (آدرس یا اینترنت را بررسی کنید){C['RS']}")
            return False
        except Exception as e:
            print(f"{C['R']}  ✗ خطا: {e}{C['RS']}")
            return False

        self.response = r
        self.status_code = r.status_code
        self.content_type = r.headers.get("content-type", "")
        self.final_url = r.url
        self.domain = urlparse(r.url).netloc
        self.redirects = [h.url for h in r.history]
        self.raw_bytes = r.content
        try:
            self.set_cookies = list(r.raw.headers.getlist("Set-Cookie"))
        except Exception:
            self.set_cookies = []

        if r.status_code >= 400 and not self.cfg.force:
            print(f"{C['R']}  ✗ خطای HTTP {r.status_code} (برای ادامه با وجود خطا از --force استفاده کنید){C['RS']}")
            return False

        ct = self.content_type.lower()
        if ct and not any(x in ct for x in ("html", "xml", "text", "json")):
            print(f"{C['R']}  ✗ این آدرس صفحه HTML نیست ({self.content_type}){C['RS']}")
            return False

        if looks_binary(self.raw_bytes):
            enc = r.headers.get("content-encoding", "")
            hint = " (pip install brotli)" if "br" in enc and not HAS_BROTLI else ""
            print(f"{C['R']}  ✗ محتوای دریافتی باینری/فشرده است و قابل خواندن نیست{hint}{C['RS']}")
            return False

        self.html = self._decode(self.raw_bytes, ct)
        self._parse()

        if self.redirects:
            self.say(f"{C['C']}  ├─> {C['Y']}ریدایرکت:{C['W']} {len(self.redirects)} بار → {self.final_url}{C['RS']}")
        self.say(f"{C['C']}  ├─> {C['G']}وضعیت:{C['W']} {self.status_code} ✓  ({self.elapsed:.2f} ثانیه){C['RS']}")
        self.say(f"{C['C']}  └─> {C['G']}نوع محتوا:{C['W']} {self.content_type}{C['RS']}")
        return True

    @staticmethod
    def _decode(raw, content_type=""):
        known = []
        m = re.search(r"charset=([\w\-]+)", content_type or "", re.I)
        if m:
            known.append(m.group(1))
        d = UnicodeDammit(raw, known_definite_encodings=known, is_html=True)
        return d.unicode_markup or raw.decode("utf-8", "replace")

    def _parse(self):
        self.soup = BeautifulSoup(self.html, PARSER)
        base = self.soup.find("base", href=True)
        self.base_url = urljoin(self.final_url, base["href"]) if base else self.final_url

    # ── رندر با مرورگر (اختیاری) ──
    def render_with_browser(self):
        try:
            from playwright.sync_api import sync_playwright
        except Exception:
            self.warnings.append("پکیج playwright نصب نیست؛ رندر انجام نشد.")
            self.say(f"{C['Y']}  ⚠ برای --render نصب کنید: pip install playwright && playwright install chromium{C['RS']}")
            return False
        self.say(f"{C['C']}  ├─> {C['W']}در حال رندر جاوااسکریپت با مرورگر...{C['RS']}")
        try:
            with sync_playwright() as p:
                kw = {"proxy": {"server": self.cfg.proxy}} if self.cfg.proxy else {}
                br = p.chromium.launch(**kw)
                ctx = br.new_context(user_agent=self.session.headers["User-Agent"], ignore_https_errors=self.cfg.insecure)
                page = ctx.new_page()
                page.goto(self.final_url, wait_until="networkidle", timeout=self.timeout * 1000)
                self.html = page.content()
                br.close()
            self.rendered = True
            self._parse()
            return True
        except Exception as e:
            self.warnings.append(f"رندر ناموفق بود: {e}")
            return False

    # ── تشخیص تکنولوژی ──
    def detect_technologies(self):
        if not self.soup:
            return
        blob = self.html.lower()
        refs = " ".join(
            [s.get("src", "") for s in self.soup.find_all("script", src=True)]
            + [l.get("href", "") for l in self.soup.find_all("link", href=True)]
        ).lower()
        text = blob + " " + refs
        techs = set()
        for cat, name, pats in TECH_SIGS:
            if any(re.search(p, text) for p in pats):
                techs.add(f"{cat}: {name}")

        gen = self.soup.find("meta", attrs={"name": re.compile("^generator$", re.I)})
        if gen and gen.get("content"):
            techs.add(f"جنراتور: {gen['content'].strip()[:50]}")

        h = {k.lower(): v for k, v in (self.response.headers.items() if self.response is not None else [])}
        if "server" in h:
            techs.add(f"وب‌سرور: {h['server'][:50]}")
        if "x-powered-by" in h:
            techs.add(f"پشتیبان: {h['x-powered-by'][:50]}")
        if "cf-ray" in h or "cloudflare" in h.get("server", "").lower():
            techs.add("شبکه توزیع محتوا: کلودفلر")
        if "x-vercel-id" in h:
            techs.add("هاستینگ: ورسل")
        if "x-nf-request-id" in h:
            techs.add("هاستینگ: نتلیفای")
        if "x-amz-cf-id" in h or "cloudfront" in h.get("via", "").lower():
            techs.add("شبکه توزیع محتوا: آمازون کلودفرانت")
        cookies = " ".join(self.session.cookies.keys()).lower()
        if "phpsessid" in cookies:
            techs.add("زبان: PHP")
        if "asp.net" in cookies:
            techs.add("زبان: ASP.NET")
        if "laravel_session" in cookies:
            techs.add("فریم‌ورک: لاراول")
        self.tech_stack = sorted(techs)

    # ── هدرهای امنیتی ──
    def analyze_security(self):
        if self.response is None:
            return
        h = {k.lower(): v for k, v in self.response.headers.items()}
        self.security = {name: (key in h) for key, name in SECURITY_HEADERS.items()}
        self.security["HTTPS"] = urlparse(self.final_url).scheme == "https"

    def ssl_and_dns(self):
        host = norm_host(self.domain) if ":" not in self.domain else self.domain.split(":")[0]
        host = self.domain.split(":")[0]
        try:
            self.ip = socket.gethostbyname(host)
        except Exception:
            self.ip = None
        if urlparse(self.final_url).scheme != "https" or self.proxy:
            return
        try:
            port = int(self.domain.split(":")[1]) if ":" in self.domain else 443
            ctx = ssl.create_default_context()
            if not self.verify:
                ctx.check_hostname = False
                ctx.verify_mode = ssl.CERT_NONE
            with socket.create_connection((host, port), timeout=min(self.timeout, 10)) as sock:
                with ctx.wrap_socket(sock, server_hostname=host) as ss:
                    cert = ss.getpeercert()
                    self.ssl["protocol"] = ss.version()
            if cert:
                issuer = dict(x[0] for x in cert.get("issuer", []))
                exp = ssl.cert_time_to_seconds(cert["notAfter"])
                self.ssl["issuer"] = issuer.get("organizationName") or issuer.get("commonName", "")
                self.ssl["expires"] = datetime.fromtimestamp(exp).strftime("%Y-%m-%d")
                self.ssl["days_left"] = int((exp - time.time()) // 86400)
        except Exception as e:
            self.ssl["error"] = str(e)[:80]

    def fetch_robots_and_sitemap(self):
        root = f"{urlparse(self.final_url).scheme}://{self.domain}"
        try:
            r = self.session.get(root + "/robots.txt", timeout=min(self.timeout, 10), verify=self.verify)
            if r.status_code == 200 and "html" not in r.headers.get("content-type", "").lower():
                self.robots_txt = self._decode(r.content, r.headers.get("content-type", ""))
                for line in self.robots_txt.splitlines():
                    if line.lower().startswith("sitemap:"):
                        self.sitemaps.append(line.split(":", 1)[1].strip())
        except Exception:
            pass
        cand = self.sitemaps[:1] or [root + "/sitemap.xml"]
        try:
            r = self.session.get(cand[0], timeout=min(self.timeout, 10), verify=self.verify)
            if r.status_code == 200 and b"<loc>" in r.content[:200000].lower():
                n = len(re.findall(rb"<loc>", r.content, re.I))
                self.sitemap_count = n
                if cand[0] not in self.sitemaps:
                    self.sitemaps.append(cand[0])
        except Exception:
            pass

    # ── سئو ──
    def _clean_text(self):
        s = BeautifulSoup(self.html, PARSER)
        for t in s(["script", "style", "noscript", "template"]):
            t.decompose()
        return s.get_text(" ", strip=True)

    def extract_seo_info(self):
        if not self.soup:
            return
        soup = self.soup
        seo = {}

        def meta(**attrs):
            m = soup.find("meta", attrs=attrs)
            return m.get("content", "").strip() if m and m.get("content") else None

        t = soup.find("title")
        seo["title"] = t.get_text(strip=True) if t and t.get_text(strip=True) else "پیدا نشد"
        seo["description"] = meta(name="description") or "پیدا نشد"
        seo["keywords"] = meta(name="keywords") or "پیدا نشد"
        canon = soup.find("link", rel="canonical")
        seo["canonical"] = canon.get("href", "") if canon else "تنظیم نشده"
        seo["robots"] = meta(name="robots") or "تنظیم نشده"
        seo["og_title"] = meta(property="og:title") or "تنظیم نشده"
        seo["og_description"] = meta(property="og:description") or "تنظیم نشده"
        seo["og_image"] = meta(property="og:image") or "تنظیم نشده"
        seo["twitter_card"] = meta(name="twitter:card") or "تنظیم نشده"
        seo["viewport"] = meta(name="viewport") or "تنظیم نشده"
        seo["lang"] = (soup.html.get("lang") if soup.html and soup.html.get("lang") else "تنظیم نشده")
        seo["charset"] = "تنظیم شده" if soup.find("meta", charset=True) or soup.find("meta", attrs={"http-equiv": re.compile("content-type", re.I)}) else "تنظیم نشده"
        seo["hreflang"] = len(soup.find_all("link", rel="alternate", hreflang=True))

        h1 = [h.get_text(strip=True) for h in soup.find_all("h1")]
        h2 = [h.get_text(strip=True) for h in soup.find_all("h2")]
        h3 = soup.find_all("h3")
        seo.update(h1_count=len(h1), h1_tags=h1[:5], h2_count=len(h2), h2_tags=h2[:5], h3_count=len(h3))

        imgs = soup.find_all("img")
        seo["images_count"] = len(imgs)
        seo["images_without_alt"] = sum(1 for i in imgs if not (i.get("alt") or "").strip())

        a_tags = soup.find_all("a")
        seo["links_count"] = len(a_tags)
        internal = external = nofollow = 0
        for a in a_tags:
            href = (a.get("href") or "").strip()
            if not href or href.startswith(("#", "javascript:", "mailto:", "tel:")):
                continue
            full = urljoin(self.base_url, href)
            if "nofollow" in (a.get("rel") or []):
                nofollow += 1
            if same_site(urlparse(full).netloc, self.domain):
                internal += 1
            else:
                external += 1
        seo.update(internal_links=internal, external_links=external, nofollow_links=nofollow)

        text = self._clean_text()
        seo["word_count"] = len(text.split())

        # JSON-LD
        types = []
        for sc in soup.find_all("script", type="application/ld+json"):
            try:
                data = json.loads(sc.string or "")
                items = data if isinstance(data, list) else data.get("@graph", [data]) if isinstance(data, dict) else []
                for it in items:
                    if isinstance(it, dict) and it.get("@type"):
                        tp = it["@type"]
                        types.extend(tp if isinstance(tp, list) else [tp])
            except Exception:
                pass
        self.jsonld_types = sorted(set(map(str, types)))
        seo["structured_data"] = self.jsonld_types

        self.seo_data = seo
        self._score_seo()
        self._detect_spa()

    def _score_seo(self):
        s = self.seo_data
        issues, codes, score = [], [], 100

        def bad(pts, code, msg):
            nonlocal score
            score -= pts
            issues.append(msg)
            codes.append(code)

        tl = len(s["title"]) if s["title"] != "پیدا نشد" else 0
        if tl == 0:
            bad(15, "title_missing", "تگ title وجود ندارد")
        elif tl < 20 or tl > 65:
            bad(5, "title_len", f"طول title مناسب نیست ({tl} کاراکتر؛ بهتر است ۲۰ تا ۶۵)")
        dl = len(s["description"]) if s["description"] != "پیدا نشد" else 0
        if dl == 0:
            bad(12, "desc_missing", "meta description وجود ندارد")
        elif dl < 70 or dl > 170:
            bad(4, "desc_len", f"طول description مناسب نیست ({dl} کاراکتر؛ بهتر است ۷۰ تا ۱۶۰)")
        if s["h1_count"] == 0:
            bad(10, "h1_missing", "تگ H1 وجود ندارد")
        elif s["h1_count"] > 1:
            bad(4, "h1_multi", f"بیش از یک H1 ({s['h1_count']})")
        if s["images_without_alt"]:
            bad(min(10, s["images_without_alt"]), "img_alt", f"{s['images_without_alt']} تصویر بدون alt")
        if s["canonical"] == "تنظیم نشده":
            bad(5, "canonical", "canonical تنظیم نشده")
        if s["viewport"] == "تنظیم نشده":
            bad(10, "viewport", "meta viewport برای موبایل تنظیم نشده")
        if s["lang"] == "تنظیم نشده":
            bad(4, "lang", "ویژگی lang روی تگ html تنظیم نشده")
        if s["og_title"] == "تنظیم نشده":
            bad(4, "og", "تگ‌های Open Graph تنظیم نشده")
        if "noindex" in s["robots"].lower():
            bad(10, "noindex", "صفحه noindex است")
        if not self.security.get("HTTPS", urlparse(self.final_url).scheme == "https"):
            bad(10, "no_https", "سایت روی HTTPS نیست")
        if s["word_count"] < 150:
            bad(5, "thin", f"محتوای متنی کم است ({s['word_count']} کلمه)")
        self.seo_score = max(0, score)
        self.seo_issues = issues
        self.seo_codes = codes

    def _detect_spa(self):
        if not self.soup:
            return
        has_root = self.soup.select_one("#root, #app, #__next, #__nuxt, [data-reactroot]")
        scripts = len(self.soup.find_all("script", src=True))
        if self.seo_data.get("word_count", 0) < 60 and scripts >= 1 and (has_root or scripts >= 3) and not self.rendered:
            self.warnings.append("به‌نظر می‌رسد سایت با جاوااسکریپت رندر می‌شود و محتوای HTML اولیه خالی است؛ برای دریافت کامل از --render استفاده کنید.")

    # ── لینک‌ها ──
    def extract_links(self):
        if not self.soup:
            return
        internal, external = [], []
        for a in self.soup.find_all("a", href=True):
            href = a["href"].strip()
            if not href or href.startswith(("#", "javascript:", "mailto:", "tel:", "data:")):
                continue
            full, _ = urldefrag(urljoin(self.base_url, href))
            if not full.startswith(("http://", "https://")):
                continue
            (internal if same_site(urlparse(full).netloc, self.domain) else external).append(full)
        self.links["internal"] = list(dict.fromkeys(internal))[:300]
        self.links["external"] = list(dict.fromkeys(external))[:150]

    def check_links(self):
        if self.cfg.no_links_check:
            return
        n = self.cfg.max_links
        targets = self.links["internal"][: n] + self.links["external"][: max(10, n // 3)]
        if not targets:
            return
        self.say(f"{C['Y']}  ├─> {C['W']}در حال بررسی {len(targets)} لینک...{C['RS']}")

        def check(u):
            try:
                r = self.session.head(u, timeout=8, allow_redirects=True, verify=self.verify)
                if r.status_code in (400, 403, 405, 406, 501):
                    r = self.session.get(u, timeout=8, allow_redirects=True, stream=True, verify=self.verify)
                    r.close()
                return u, r.status_code
            except Exception:
                return u, None

        with cf.ThreadPoolExecutor(max_workers=min(10, self.cfg.workers + 2)) as ex:
            for u, code in ex.map(check, targets):
                self.link_status[u] = code
                if code is None or code >= 400:
                    if code in (401, 403, 429, 999):
                        self.links["restricted"].append(u)
                    else:
                        self.links["broken"].append(u)

    # ── منابع ──
    def extract_assets(self):
        if not self.soup:
            return
        css, js, img, other = [], [], [], []
        b = self.base_url
        for l in self.soup.find_all("link", href=True):
            rel = " ".join(l.get("rel") or []).lower()
            u = urljoin(b, l["href"])
            if "stylesheet" in rel:
                css.append(u)
            elif "icon" in rel or "apple-touch" in rel:
                img.append(u)
            elif "manifest" in rel:
                other.append(u)
        for s in self.soup.find_all("script", src=True):
            js.append(urljoin(b, s["src"]))
        for i in self.soup.find_all(["img", "source", "video", "input"]):
            for attr in ("src", "data-src", "data-original", "poster"):
                v = i.get(attr)
                if v and not v.startswith("data:"):
                    (other if i.name in ("video",) and attr == "src" else img).append(urljoin(b, v))
            for attr in ("srcset", "data-srcset"):
                for u, _ in self._parse_srcset(i.get(attr)):
                    img.append(urljoin(b, u))
        for m in self.soup.find_all("meta", attrs={"property": "og:image"}):
            if m.get("content"):
                img.append(urljoin(b, m["content"]))
        ok = lambda u: u.startswith(("http://", "https://"))
        self.assets["css"] = list(dict.fromkeys(filter(ok, css)))
        self.assets["js"] = list(dict.fromkeys(filter(ok, js)))
        self.assets["images"] = list(dict.fromkeys(filter(ok, img)))
        self.assets["other"] = list(dict.fromkeys(filter(ok, other)))

    @staticmethod
    def _parse_srcset(val):
        out = []
        for part in (val or "").split(","):
            part = part.strip()
            if part:
                bits = part.split()
                out.append((bits[0], " ".join(bits[1:])))
        return out

    # ── اطلاعات تماس ──
    def extract_contacts(self):
        if not self.soup:
            return
        emails, phones, social = set(), set(), {}
        for a in self.soup.find_all("a", href=True):
            h = a["href"].strip()
            if h.lower().startswith("mailto:"):
                emails.add(h[7:].split("?")[0].strip())
            elif h.lower().startswith("tel:"):
                phones.add(h[4:].strip())
            else:
                host = urlparse(urljoin(self.base_url, h)).netloc.lower()
                for dom, name in SOCIAL_DOMAINS.items():
                    if host == dom or host.endswith("." + dom):
                        social.setdefault(name, urljoin(self.base_url, h))
        text = self._clean_text()
        emails.update(re.findall(r"[A-Za-z0-9._%+\-]+@[A-Za-z0-9.\-]+\.[A-Za-z]{2,}", text))
        phones.update(p.strip() for p in re.findall(r"(?:\+98|0098|0)9\d{9}", re.sub(r"[\s\-]", "", text)))
        self.contacts = {"emails": sorted(emails)[:20], "phones": sorted(phones)[:20], "social": social}
        for f in self.soup.find_all("form"):
            self.forms.append({
                "action": urljoin(self.base_url, f.get("action", "")),
                "method": (f.get("method") or "GET").upper(),
                "inputs": len(f.find_all(["input", "textarea", "select"])),
            })

    # ── آینه‌سازی آفلاین ──
    def _local_path(self, url, ctype=""):
        p = urlparse(url)
        path = unquote(p.path) or "/"
        if path.endswith("/"):
            path += "index"
        parts = [safe_name(x) for x in path.split("/") if x not in ("", ".", "..")] or ["index"]
        name = parts[-1]
        root, ext = os.path.splitext(name)
        if p.query:
            root += "_" + hashlib.md5(p.query.encode()).hexdigest()[:8]
        if not ext:
            ext = CT_EXT.get((ctype or "").split(";")[0].strip().lower(), "")
        parts[-1] = safe_name(root + ext)
        host = re.sub(r"[^A-Za-z0-9._-]", "_", p.netloc)
        return "/".join(["assets", host] + parts)

    def _fetch_bytes(self, url):
        limit = self.cfg.max_asset_mb * 1024 * 1024
        try:
            r = self.session.get(url, timeout=min(self.timeout, 20), stream=True, verify=self.verify)
            if r.status_code != 200:
                r.close()
                return None
            chunks, size = [], 0
            for ch in r.iter_content(65536):
                size += len(ch)
                if size > limit:
                    r.close()
                    return None
                chunks.append(ch)
            return b"".join(chunks), r.headers.get("content-type", "")
        except Exception:
            return None

    def _download(self, url, depth=0):
        with self.lock:
            if url in self.asset_map:
                return self.asset_map[url]
            if len(self.asset_map) >= self.cfg.max_assets:
                return None
        res = self._fetch_bytes(url)
        if not res:
            with self.lock:
                self.asset_map[url] = None
            return None
        data, ctype = res
        rel = self._local_path(url, ctype)
        is_css = "css" in ctype.lower() or urlparse(url).path.lower().endswith(".css")
        if is_css and depth < 3:
            text = self._decode(data, ctype)
            data = self._rewrite_css(text, url, rel, depth + 1).encode("utf-8")
        full = os.path.join(self.out_dir, *rel.split("/"))
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, "wb") as f:
            f.write(data)
        with self.lock:
            self.asset_map[url] = rel
            self.downloaded_files.append(full)
            self.asset_bytes += len(data)
        return rel

    def _rewrite_css(self, text, css_url, css_rel, depth):
        css_dir = posixpath.dirname(css_rel)

        def local_of(raw):
            raw = raw.strip()
            if not raw or raw.startswith(("data:", "#", "about:")):
                return None
            abs_url = urljoin(css_url, raw)
            if not abs_url.startswith(("http://", "https://")):
                return None
            rel = self._download(abs_url, depth)
            return posixpath.relpath(rel, css_dir) if rel else None

        def sub_url(m):
            new = local_of(m.group(2))
            return f"url('{new}')" if new else m.group(0)

        def sub_imp(m):
            new = local_of(m.group(2))
            return f"@import '{new}'" if new else m.group(0)

        text = CSS_IMPORT_RE.sub(sub_imp, text)
        return CSS_URL_RE.sub(sub_url, text)

    def mirror_page(self, base_dir):
        """ذخیره صفحه به‌صورت آفلاین: دانلود منابع و بازنویسی مسیرها"""
        soup = BeautifulSoup(self.html, PARSER)
        b = self.base_url
        jobs = []   # (element, attr, abs_url)
        style_jobs = []

        for el in soup.find_all(True):
            n = el.name
            if n == "link" and el.get("href"):
                rel = " ".join(el.get("rel") or []).lower()
                if any(k in rel for k in ("stylesheet", "icon", "apple-touch", "manifest")) or (
                        "preload" in rel and el.get("as") in ("style", "font", "image", "script")):
                    jobs.append((el, "href", urljoin(b, el["href"])))
            elif n in ("script", "embed", "audio", "input") and el.get("src"):
                jobs.append((el, "src", urljoin(b, el["src"])))
            elif n in ("img", "source", "video"):
                for attr in ("src", "data-src", "data-original", "poster"):
                    if el.get(attr) and not el[attr].startswith("data:"):
                        jobs.append((el, attr, urljoin(b, el[attr])))
            if el.get("style") and "url(" in el["style"]:
                style_jobs.append(el)

        urls = {u for _, _, u in jobs if u.startswith(("http://", "https://"))}
        for el in soup.find_all(style=True):
            for m in CSS_URL_RE.finditer(el["style"]):
                u = urljoin(b, m.group(2))
                if u.startswith(("http://", "https://")) and not m.group(2).startswith("data:"):
                    urls.add(u)
        for st in soup.find_all("style"):
            for m in CSS_URL_RE.finditer(st.string or ""):
                u = urljoin(b, m.group(2))
                if u.startswith(("http://", "https://")) and not m.group(2).startswith("data:"):
                    urls.add(u)
        for el in soup.find_all(["img", "source"]):
            for attr in ("srcset", "data-srcset"):
                for u, _ in self._parse_srcset(el.get(attr)):
                    urls.add(urljoin(b, u))

        self.out_dir = base_dir
        urls = list(urls)[: self.cfg.max_assets]
        self.say(f"{C['Y']}  ├─> {C['W']}دانلود {len(urls)} فایل همراه با {self.cfg.workers} اتصال همزمان...{C['RS']}")
        done = 0
        with cf.ThreadPoolExecutor(max_workers=self.cfg.workers) as ex:
            futs = [ex.submit(self._download, u) for u in urls]
            for _ in cf.as_completed(futs):
                done += 1
                if not self.silent and sys.stdout.isatty() and done % 5 == 0:
                    print(f"\r{C['C']}  │   {done}/{len(urls)}{C['RS']}", end="", flush=True)
        if not self.silent and sys.stdout.isatty():
            print()

        def local(u):
            rel = self.asset_map.get(u)
            return rel

        for el, attr, u in jobs:
            rel = local(u)
            if rel:
                el[attr] = rel
                for a in ("integrity", "crossorigin"):
                    if el.has_attr(a):
                        del el[a]
        for el in soup.find_all(["img", "source"]):
            for attr in ("srcset", "data-srcset"):
                if el.get(attr):
                    parts = []
                    for u, d in self._parse_srcset(el[attr]):
                        rel = local(urljoin(b, u))
                        parts.append(f"{rel or u} {d}".strip())
                    el[attr] = ", ".join(parts)

        def css_sub(text):
            def sub(m):
                if m.group(2).startswith("data:"):
                    return m.group(0)
                rel = local(urljoin(b, m.group(2)))
                return f"url('{rel}')" if rel else m.group(0)
            return CSS_URL_RE.sub(sub, text)

        for el in soup.find_all(style=True):
            el["style"] = css_sub(el["style"])
        for st in soup.find_all("style"):
            if st.string:
                st.string = css_sub(st.string)
        for a in soup.find_all(["a", "area"], href=True):
            if not a["href"].startswith(("#", "javascript:", "mailto:", "tel:", "data:")):
                a["href"] = urljoin(b, a["href"])
        for f in soup.find_all("form", action=True):
            f["action"] = urljoin(b, f["action"])

        with open(os.path.join(base_dir, "index.html"), "w", encoding="utf-8") as f:
            f.write(str(soup))
        self.downloaded_files.append(os.path.join(base_dir, "index.html"))

    # ── ذخیره ──
    def save_page(self, base_dir, mirror=True):
        os.makedirs(base_dir, exist_ok=True)
        self.out_dir = base_dir

        with open(os.path.join(base_dir, "original.html"), "w", encoding="utf-8") as f:
            f.write(self.html)
        self.downloaded_files.append(os.path.join(base_dir, "original.html"))

        if mirror:
            self.mirror_page(base_dir)
        else:
            with open(os.path.join(base_dir, "index.html"), "w", encoding="utf-8") as f:
                f.write(self.html)

        meta_file = os.path.join(base_dir, "metadata.json")
        with open(meta_file, "w", encoding="utf-8") as f:
            json.dump(self.metadata(), f, indent=2, ensure_ascii=False)
        self.downloaded_files.append(meta_file)

        if not self.cfg.no_rebuild:
            self.rebuild_site(base_dir)
        self.write_profile(base_dir)

        if self.robots_txt:
            with open(os.path.join(base_dir, "robots.txt"), "w", encoding="utf-8") as f:
                f.write(self.robots_txt)

        if self.cfg.zip:
            zpath = base_dir.rstrip("/\\") + ".zip"
            with zipfile.ZipFile(zpath, "w", zipfile.ZIP_DEFLATED) as z:
                for root, _, files in os.walk(base_dir):
                    for fn in files:
                        full = os.path.join(root, fn)
                        z.write(full, os.path.relpath(full, os.path.dirname(base_dir) or "."))
            self.zip_path = zpath

    def metadata(self):
        return {
            "url": self.url,
            "final_url": self.final_url,
            "domain": self.domain,
            "ip": self.ip,
            "timestamp": datetime.now().isoformat(),
            "status_code": self.status_code,
            "content_type": self.content_type,
            "response_time_sec": round(self.elapsed, 3),
            "redirects": self.redirects,
            "rendered_with_browser": self.rendered,
            "tech_stack": self.tech_stack,
            "seo": self.seo_data,
            "seo_score": self.seo_score,
            "seo_issues": self.seo_issues,
            "security_headers": self.security,
            "ssl": self.ssl,
            "robots_txt": bool(self.robots_txt),
            "sitemaps": self.sitemaps,
            "contacts": self.contacts,
            "forms": self.forms,
            "assets": {k: len(v) for k, v in self.assets.items()},
            "links": {k: len(v) for k, v in self.links.items()},
            "broken_links": self.links["broken"],
            "asset_urls": self.assets,
            "warnings": self.warnings,
            "crawl": self.crawl_results,
        }

    # ── خزش چندصفحه‌ای ──
    def crawl(self):
        depth_max = self.cfg.crawl
        if depth_max <= 0:
            return
        rp = None
        if self.cfg.respect_robots and self.robots_txt:
            rp = robotparser.RobotFileParser()
            rp.parse(self.robots_txt.splitlines())
        self.say(f"{C['Y']}  ├─> {C['W']}خزش سایت تا عمق {depth_max} (حداکثر {self.cfg.max_pages} صفحه)...{C['RS']}")

        def key(u):
            p = urlparse(urldefrag(u)[0])
            return (norm_host(p.netloc), p.path.rstrip("/") or "/", p.query)

        seen = {key(self.final_url)}
        q = deque()
        results = []

        def summarize(url, html, status, elapsed, depth):
            sp = BeautifulSoup(html, PARSER)
            t = sp.find("title")
            for x in sp(["script", "style", "noscript"]):
                x.decompose()
            return {
                "url": url, "status": status, "depth": depth,
                "title": t.get_text(strip=True)[:120] if t else "",
                "h1": len(sp.find_all("h1")), "words": len(sp.get_text(" ", strip=True).split()),
                "time": round(elapsed, 2),
            }

        # صفحه اصلی را دوباره دانلود نمی‌کنیم
        results.append(summarize(self.final_url, self.html, self.status_code, self.elapsed, 0))
        for u in self.links["internal"]:
            k = key(u)
            if k not in seen and not SKIP_EXT_RE.search(urlparse(u).path):
                seen.add(k)
                q.append((u, 1))

        while q and len(results) < self.cfg.max_pages:
            url, d = q.popleft()
            if rp and not rp.can_fetch("*", url):
                continue
            time.sleep(self.cfg.delay)
            try:
                t0 = time.time()
                r = self.session.get(url, timeout=min(self.timeout, 20), verify=self.verify)
                el = time.time() - t0
                ct = r.headers.get("content-type", "").lower()
                if "html" not in ct or looks_binary(r.content):
                    continue
                html = self._decode(r.content, ct)
                results.append(summarize(r.url, html, r.status_code, el, d))
                if d < depth_max:
                    sp = BeautifulSoup(html, PARSER)
                    for a in sp.find_all("a", href=True):
                        h = a["href"].strip()
                        if not h or h.startswith(("#", "javascript:", "mailto:", "tel:")):
                            continue
                        full = urljoin(r.url, h)
                        if not full.startswith(("http://", "https://")) or not same_site(urlparse(full).netloc, self.domain):
                            continue
                        if SKIP_EXT_RE.search(urlparse(full).path):
                            continue
                        k = key(full)
                        if k not in seen:
                            seen.add(k)
                            q.append((full, d + 1))
                if self.crawl_dir:
                    name = safe_name(re.sub(r"\.html?$", "", re.sub(r"[^\w.\-]+", "_", urlparse(r.url).path.strip("/") or "index"))) + ".html"
                    with open(os.path.join(self.crawl_dir, name), "w", encoding="utf-8") as f:
                        f.write(html)
            except Exception:
                results.append({"url": url, "status": None, "depth": d, "title": "", "h1": 0, "words": 0, "time": 0})
        self.crawl_results = results

    crawl_dir = None
    sitemap_count = 0
    zip_path = None

    def print_rebuild_summary(self, base_dir):
        r = self.rebuild_info
        if not r:
            return
        sc = r["scores"]
        print(f"\n{C['M']}  ┌── {C['BW']}نسخهٔ بهبودیافته{C['M']} ──{C['RS']}")
        self._kv("نوع سایت", f"{TYPE_NAMES_FA[r['kind']]} (چیدمان {r['layout']})")
        self._kv("امنیت", f"{sc['security'][0]} ← {sc['security'][1]}", "G")
        self._kv("دسترس‌پذیری", f"{sc['a11y'][0]} ← {sc['a11y'][1]}", "G")
        self._kv("سئو", f"{sc['seo'][0]} ← {sc['seo'][1]}", "G")
        self._kv("سایت جدید", f"{base_dir}/improved_site/index.html", "G")
        self._kv("گزارش مشکلات", f"{base_dir}/issues_and_fixes.md  (+ .html)", "G")
        if r["deploy"] or r["manual"]:
            print(f"{C['Y']}  │  ⚠ {r['manual']} مورد نیازمند بررسی شما و {r['deploy']} مورد نیازمند استقرار پیکربندی سرور است{C['RS']}")

    # ── نمایش ──
    def _kv(self, label, value, color="W"):
        print(f"{C['C']}  │ {C['Y']}{label:<18}: {C[color]}{value}{C['RS']}")

    def _section(self, title, color="G"):
        print(f"\n{C[color]}  ┌── {C['BW']}{title}{C[color]} ──{C['RS']}")

    def display_stats(self):
        if self.silent:
            return
        s = self.seo_data
        self._section("آمار صفحه")
        self._kv("آدرس نهایی", self.final_url[:70])
        self._kv("وضعیت", self.status_code)
        self._kv("نوع محتوا", self.content_type[:50])
        self._kv("زمان پاسخ", f"{self.elapsed:.2f} ثانیه")
        self._kv("حجم", human_size(len(self.raw_bytes)))
        self._kv("تعداد خطوط", len(self.html.splitlines()))
        self._kv("تعداد کلمات", s.get("word_count", 0))
        self._kv("آی‌پی سرور", self.ip or "نامشخص")
        self._kv("تصاویر", len(self.assets["images"]))
        self._kv("فایل‌های CSS", len(self.assets["css"]))
        self._kv("فایل‌های JS", len(self.assets["js"]))
        self._kv("لینک داخلی", len(self.links["internal"]))
        self._kv("لینک خارجی", len(self.links["external"]))
        self._kv("لینک خراب", len(self.links["broken"]), "R" if self.links["broken"] else "W")

        if self.tech_stack:
            self._section("تکنولوژی‌های تشخیص داده شده", "C")
            for t in self.tech_stack:
                print(f"{C['C']}  │  └─> {C['W']}{t}{C['RS']}")

        if s.get("title"):
            self._section("اطلاعات سئو", "M")
            self._kv("عنوان صفحه", s["title"][:60])
            self._kv("توضیحات", s["description"][:60])
            self._kv("کلمات کلیدی", s["keywords"][:60])
            self._kv("H1 / H2 / H3", f"{s['h1_count']} / {s['h2_count']} / {s['h3_count']}")
            self._kv("تصاویر بدون Alt", s["images_without_alt"])
            self._kv("canonical", s["canonical"][:50])
            self._kv("زبان (lang)", s["lang"])
            self._kv("داده ساختاریافته", ", ".join(s["structured_data"][:5]) or "ندارد")
            col = "G" if self.seo_score >= 80 else "Y" if self.seo_score >= 55 else "R"
            self._kv("امتیاز سئو", f"{self.seo_score} از 100", col)
            for i in self.seo_issues[:8]:
                print(f"{C['M']}  │  ⚠ {C['W']}{i}{C['RS']}")

        if self.security:
            self._section("امنیت", "B")
            for k, v in self.security.items():
                print(f"{C['B']}  │ {C['G'] if v else C['R']}{'✓' if v else '✗'} {C['W']}{k}{C['RS']}")
            if self.ssl.get("expires"):
                self._kv("گواهی SSL", f"{self.ssl.get('issuer','')} - انقضا {self.ssl['expires']} ({self.ssl['days_left']} روز)",
                         "G" if self.ssl["days_left"] > 14 else "R")

        c = self.contacts
        if c["emails"] or c["phones"] or c["social"]:
            self._section("اطلاعات تماس", "Y")
            for e in c["emails"][:5]:
                self._kv("ایمیل", e)
            for p in c["phones"][:5]:
                self._kv("تلفن", p)
            for n, u in list(c["social"].items())[:8]:
                self._kv(n, u[:60])

        if self.robots_txt or self.sitemaps:
            self._kv("robots.txt", "دارد" if self.robots_txt else "ندارد")
            if self.sitemaps:
                self._kv("sitemap", f"{self.sitemaps[0][:50]} ({self.sitemap_count} آدرس)")

        if self.links["broken"]:
            print(f"\n{C['R']}  ⚠ لینک‌های خراب پیدا شد:{C['RS']}")
            for link in self.links["broken"][:8]:
                code = self.link_status.get(link) or "بدون پاسخ"
                print(f"{C['R']}  │   └─> {C['W']}[{code}] {link[:70]}{C['RS']}")

        if self.crawl_results:
            self._section(f"نتیجه خزش ({len(self.crawl_results)} صفحه)", "C")
            for r in self.crawl_results[:15]:
                print(f"{C['C']}  │ {C['W']}[{r['status']}] {r['url'][:55]} {C['Y']}{r['title'][:30]}{C['RS']}")

        for w in self.warnings:
            print(f"\n{C['Y']}  ⚠ {w}{C['RS']}")

    def show_source_preview(self):
        if self.silent:
            return
        lines = self.html.splitlines()
        total = len(lines)
        show = min(30, total)
        print(f"\n{C['C']}  ═══════[ {C['BW']}پیش‌نمایش سورس کد{C['C']} ]═══════{C['RS']}")
        print(f"{C['Y']}  نمایش {show} خط اول از {total} خط{C['RS']}")
        for i in range(show):
            print(f"{C['C']}  {i+1:3} │ {C['W']}{lines[i][:100]}{C['RS']}")
        if total > show:
            print(f"{C['Y']}  ... {total - show} خط دیگر{C['RS']}")

    # ── گزارش HTML ──
    def build_html_report(self):
        e = htmllib.escape
        s = self.seo_data
        col = "#2ecc71" if self.seo_score >= 80 else "#f1c40f" if self.seo_score >= 55 else "#e74c3c"

        def rows(d):
            return "".join(f"<tr><th>{e(str(k))}</th><td>{e(str(v))}</td></tr>" for k, v in d)

        info = rows([
            ("آدرس", self.final_url), ("وضعیت", self.status_code), ("زمان پاسخ", f"{self.elapsed:.2f} ثانیه"),
            ("آی‌پی", self.ip or "-"), ("حجم", human_size(len(self.raw_bytes))), ("تعداد کلمات", s.get("word_count", 0)),
            ("نوع محتوا", self.content_type),
        ])
        seo = rows([(k, ", ".join(v) if isinstance(v, list) else v) for k, v in s.items()])
        tech = "".join(f"<li>{e(t)}</li>" for t in self.tech_stack) or "<li>چیزی تشخیص داده نشد</li>"
        sec = "".join(f"<li class='{'ok' if v else 'no'}'>{'✓' if v else '✗'} {e(k)}</li>" for k, v in self.security.items())
        issues = "".join(f"<li>{e(i)}</li>" for i in self.seo_issues) or "<li>مشکلی پیدا نشد</li>"
        broken = "".join(f"<li dir='ltr'>[{self.link_status.get(u) or '-'}] {e(u)}</li>" for u in self.links["broken"]) or "<li>لینک خرابی پیدا نشد</li>"
        crawl = ""
        if self.crawl_results:
            crawl = "<h2>خزش سایت</h2><table><tr><th>آدرس</th><th>وضعیت</th><th>عنوان</th><th>کلمات</th></tr>" + "".join(
                f"<tr><td dir='ltr'>{e(r['url'])}</td><td>{r['status']}</td><td>{e(r['title'])}</td><td>{r['words']}</td></tr>"
                for r in self.crawl_results) + "</table>"
        return f"""<!DOCTYPE html>
<html lang="fa" dir="rtl"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>گزارش {e(self.domain)}</title>
<style>
body{{font-family:Tahoma,Vazirmatn,sans-serif;background:#0f1720;color:#e6edf3;margin:0;padding:16px;line-height:1.7}}
h1,h2{{color:#58a6ff}} .card{{background:#161f2b;border-radius:12px;padding:14px;margin:12px 0}}
table{{width:100%;border-collapse:collapse;font-size:14px}} th,td{{border-bottom:1px solid #263445;padding:6px;text-align:right;word-break:break-all}}
th{{color:#8b9bb0;width:34%}} .score{{font-size:40px;font-weight:bold;color:{col}}} li.ok{{color:#2ecc71}} li.no{{color:#e74c3c}}
ul{{padding-right:20px}} .wrap{{overflow-x:auto}}
</style></head><body>
<h1>گزارش تحلیل: {e(self.domain)}</h1><p>تاریخ: {datetime.now().strftime('%Y-%m-%d %H:%M')} — WebGrabber Pro {VERSION}</p>
<div class="card"><div class="score">{self.seo_score}/100</div> امتیاز سئو<ul>{issues}</ul></div>
<div class="card"><h2>اطلاعات کلی</h2><div class="wrap"><table>{info}</table></div></div>
<div class="card"><h2>تکنولوژی‌ها</h2><ul>{tech}</ul></div>
<div class="card"><h2>امنیت</h2><ul>{sec}</ul></div>
<div class="card"><h2>سئو</h2><div class="wrap"><table>{seo}</table></div></div>
<div class="card"><h2>لینک‌های خراب</h2><ul>{broken}</ul></div>
<div class="card">{crawl}</div>
</body></html>"""

    def analyze_content(self):
        try:
            self.content = SiteContent(self).build()
            self.site_kind, self.site_conf, self.site_why = self.content.classify()
        except Exception as e:
            self.content = None
            self.warnings.append(f"استخراج ساختار محتوا ناموفق بود: {e}")
            if os.environ.get("DEBUG"):
                raise

    def display_content_outline(self):
        c = self.content
        if self.silent or not c:
            return
        st = c.stats
        self._section(f"ساختار محتوا — سایت {TYPE_NAMES_FA[self.site_kind]} ({int(self.site_conf * 100)}٪)", "M")
        if self.site_why:
            self._kv("نشانه‌ها", "، ".join(self.site_why[:4]))
        self._kv("عنوان اصلی", c.page_title[:70])
        if c.lead_text:
            self._kv("معرفی", c.lead_text[:90])
        self._kv("خلاصه", f"{max(0, len(c.sections) - 1)} بخش، {st['paragraphs']} پاراگراف، {st['cards']} کارت، {st['images']} تصویر، {max(st['words'], self.seo_data.get('word_count', 0))} کلمه")
        visible = [x for x in c.sections if x["blocks"] or x["title"]]
        shown = visible[:22]
        for i, sec in enumerate(shown):
            cnt = _count_blocks(sec["blocks"])
            tags = " ".join(f"{lab}:{cnt[k]}" for k, lab in (("paragraphs", "p"), ("cards", "card"), ("images", "img"), ("lists", "list"), ("code", "code"), ("tables", "table")) if cnt[k])
            print(f"{C['M']}  │ {C['BW']}{i + 1:>2}. {C['W']}{(sec['title'] or 'مقدمه')[:44]} {C['Y']}{tags}{C['RS']}")
            pv = _preview(sec["blocks"], 80)
            if pv:
                print(f"{C['M']}  │      {C['C']}{pv}{C['RS']}")
        if len(visible) > len(shown):
            print(f"{C['M']}  │ {C['Y']}... و {len(visible) - len(shown)} بخش دیگر (در site_profile.html){C['RS']}")
        kw = top_keywords(c, 8)
        if kw:
            self._kv("واژه‌های پرتکرار", "، ".join(f"{k['word']}({k['count']})" for k in kw))
        if self.profile and self.profile["content"].get("price_stats"):
            ps = self.profile["content"]["price_stats"]
            self._kv("قیمت‌ها", f"{ps['count']} قیمت؛ از {ps['min']:,} تا {ps['max']:,} (میانگین {ps['avg']:,})")

    def display_quality(self):
        pr = self.profile
        if self.silent or not pr:
            return
        sc = pr["scores"]
        self._section("امتیازها و مهم‌ترین مشکلات", "Y")
        for label, key in (("امنیت", "security"), ("دسترس‌پذیری", "accessibility"), ("سئو", "seo")):
            v = sc[key]
            self._kv(label, f"{v} از 100", "G" if v >= 80 else "Y" if v >= 55 else "R")
        for r in pr["recommendations"][:6]:
            col = {"high": "R", "med": "Y"}.get(r["sev"], "W")
            print(f"{C['Y']}  │ {C[col]}[{SEV_FA.get(r['sev'], '')}] {C['W']}{r['title'][:80]}{C['RS']}")
        if pr["summary"]["strengths"]:
            self._kv("نقاط قوت", "، ".join(pr["summary"]["strengths"][:3]))

    def quick_accent(self):
        counter = Counter()
        if self.soup:
            for nm in ("theme-color", "msapplication-TileColor"):
                m = self.soup.find("meta", attrs={"name": nm})
                if m and m.get("content"):
                    collect_colors(m["content"], counter, 40)
            for st_ in self.soup.find_all("style"):
                collect_colors(st_.string or "", counter, 1)
        return pick_brand_color(counter)

    def write_profile(self, base_dir):
        if self.cfg.no_dossier:
            return
        accent = getattr(self.rebuilder, "base_color", None) or self.quick_accent()
        try:
            jp, hp = write_dossier(self, base_dir, accent)
            self.dossier_paths = (jp, hp)
            self.downloaded_files += [jp, hp]
        except Exception as e:
            self.warnings.append(f"ساخت پروندهٔ سایت ناموفق بود: {e}")
            print(f"{C['R']}  ✗ ساخت پروندهٔ سایت ناموفق بود: {e}{C['RS']}")
            if os.environ.get("DEBUG"):
                raise

    def print_outputs(self, base_dir):
        rows = [("پروندهٔ سایت (قالب اختصاصی)", "site_profile.html"), ("داده‌های ساختاریافته", "site_profile.json"),
                ("سایت بازطراحی‌شدهٔ امن", "improved_site/index.html"), ("مشکلات و راه‌حل‌ها", "issues_and_fixes.md"),
                ("کپی آفلاین صفحه", "index.html"), ("سورس خام", "original.html"), ("متادیتا", "metadata.json")]
        print(f"\n{C['G']}  ┌── {C['BW']}فایل‌های خروجی{C['G']} ──{C['RS']}")
        print(f"{C['G']}  │ {C['Y']}پوشه: {C['W']}{base_dir}{C['RS']}")
        for label, rel in rows:
            fp = os.path.join(base_dir, *rel.split("/"))
            if os.path.exists(fp):
                print(f"{C['G']}  │ ✓ {C['W']}{label:<28}{C['C']}{rel}  ({human_size(os.path.getsize(fp))}){C['RS']}")

    def print_compact_summary(self, base_dir):
        pr = self.profile
        if not pr:
            return
        sc = pr["scores"]
        print(f"{pr['source']['final_url']}  [{pr['classification']['type_fa']}]  امنیت {sc['security']} | دسترس‌پذیری {sc['accessibility']} | سئو {sc['seo']}")
        print(f"خروجی: {base_dir}")

    def rebuild_site(self, base_dir):
        try:
            rb = SiteRebuilder(self, base_dir).build()
            self.rebuilder = rb
            self.rebuild_info = rb.summary()
        except Exception as e:
            self.warnings.append(f"ساخت نسخهٔ بهبودیافته با خطا مواجه شد: {e}")
            print(f"{C['R']}  ✗ ساخت نسخهٔ بهبودیافته ناموفق بود: {e}{C['RS']}")
            if os.environ.get("DEBUG"):
                raise

    # ── اجرا ──
    def run(self):
        if not self.fetch_page():
            return False

        if self.cfg.render:
            self.render_with_browser()

        self.extract_seo_info_safe()
        return self._finish()

    def extract_seo_info_safe(self):
        self.detect_technologies()
        self.analyze_security()
        self.extract_seo_info()
        self.extract_assets()
        self.extract_links()
        self.extract_contacts()

    def _finish(self):
        self.say(f"{C['Y']}  ├─> {C['W']}بررسی DNS، گواهی SSL، robots.txt و sitemap...{C['RS']}")
        self.ssl_and_dns()
        self.fetch_robots_and_sitemap()
        self.check_links()
        self.say(f"{C['Y']}  ├─> {C['W']}استخراج ساختار محتوا و تشخیص نوع سایت...{C['RS']}")
        self.analyze_content()

        default_root = default_output_root()
        default_name = f"page_{re.sub(r'[^A-Za-z0-9._-]', '_', self.domain)}_{datetime.now().strftime('%Y%m%d_%H%M%S')}"
        base_dir = self.cfg.output or os.path.join(default_root, default_name)
        base_dir = ensure_writable_dir(base_dir)
        if self.cfg.crawl:
            self.crawl_dir = os.path.join(base_dir, "pages")
            os.makedirs(self.crawl_dir, exist_ok=True)
            self.crawl()

        try:
            self.profile = build_profile(self, self.quick_accent())
        except Exception as e:
            self.profile = None
            self.warnings.append(f"محاسبهٔ پروفایل ناموفق بود: {e}")
            if os.environ.get("DEBUG"):
                raise

        self.display_stats()
        self.display_content_outline()
        self.display_quality()

        if self.cfg.json_out:
            print(json.dumps(self.metadata(), ensure_ascii=False, indent=2))

        if self.cfg.analyze_only:
            choice = "n"
        elif self.silent or self.cfg.assume_yes:
            choice = "y"
        else:
            print(f"\n{C['Y']}  [?] آیا صفحه و گزارش‌ها ذخیره شوند؟ (y/n، Enter = بله) : {C['W']}", end="")
            try:
                choice = input().strip().lower() or "y"
            except EOFError:
                choice = "y"
            print(C["RS"], end="")

        if choice in ("y", "yes", "ب", "بله"):
            self.save_page(base_dir)
            self.say(f"\n{C['G']}  ✓ صفحه در پوشه ذخیره شد: {C['W']}{base_dir}/{C['RS']}")
            self.say(f"{C['G']}  ✓ تعداد فایل‌های ذخیره شده: {C['W']}{len(self.downloaded_files)} ({human_size(self.asset_bytes)} منابع){C['RS']}")
            if not self.silent:
                self.print_rebuild_summary(base_dir)
                self.print_outputs(base_dir)
            failed = sum(1 for v in self.asset_map.values() if v is None)
            if failed:
                self.say(f"{C['Y']}  ⚠ {failed} فایل دانلود نشد (حجم زیاد یا خطای سرور){C['RS']}")
            if self.zip_path:
                self.say(f"{C['G']}  ✓ فایل زیپ: {C['W']}{self.zip_path}{C['RS']}")
        else:
            if not self.cfg.analyze_only:
                self.show_source_preview()
            else:
                os.makedirs(base_dir, exist_ok=True)
                with open(os.path.join(base_dir, "metadata.json"), "w", encoding="utf-8") as f:
                    json.dump(self.metadata(), f, indent=2, ensure_ascii=False)
                if self.cfg.rebuild:
                    self.rebuild_site(base_dir)
                self.write_profile(base_dir)
                if not self.silent:
                    self.print_rebuild_summary(base_dir)
                    self.print_outputs(base_dir)

        if self.silent:
            self.print_compact_summary(base_dir)
            return True
        print(f"""
{C['G']}  ══════════════════════════════════════════════════════════════
   {C['BW']}✓ انجام شد! تحلیل صفحه کامل شد{C['G']}
   {C['Y']}برای ابزارهای بیشتر به @Modrencode بپیوندید{C['G']}
  ══════════════════════════════════════════════════════════════{C['RS']}
""")
        return True



# ═══════════════════════════════════════════════════════════════════════════
#  نسخهٔ بهبودیافته (Rebuild)
#  استخراج محتوا ← تشخیص نوع سایت ← طراحی متناسب با همان سایت ← خروجی امن
# ═══════════════════════════════════════════════════════════════════════════

SKIP_STR = (Comment, Doctype, ProcessingInstruction, CData)
HEADINGS = ("h1", "h2", "h3", "h4", "h5", "h6")
INLINE = {"a", "span", "strong", "em", "b", "i", "br", "small", "mark", "time", "u",
          "abbr", "code", "sup", "sub", "label", "font", "s", "del", "ins", "cite", "q", "kbd"}
BLOCKISH = set(HEADINGS) | {"p", "ul", "ol", "table", "blockquote", "pre", "img", "picture", "figure",
                            "div", "section", "article", "dl", "hr", "form", "main", "header",
                            "footer", "aside", "nav", "li", "video", "details"}

PRICE_RE = re.compile(
    r"(?:[$€£]\s?\d[\d,.]*|\d[\d,.٬٫]*\s*(?:هزار\s*)?(?:تومان|تومن|ریال|درهم|دلار|یورو|USD|EUR|IRR|AED))", re.I)
DATE_RE = re.compile(r"\b(?:19|20)\d{2}[-/.]\d{1,2}[-/.]\d{1,2}\b|\b1[34]\d{2}[-/]\d{1,2}[-/]\d{1,2}\b")
NOISE_ATTR_RE = re.compile(
    r"(?:^|[\s_-])(navbar|nav|breadcrumbs?|cookie|cookies|consent|gdpr|popup|modal|share|sharing|social-share|"
    r"sidebar|widget|advert|ads?|adsense|newsletter|skip-link|screen-reader-text|sr-only)(?:[\s_-]|$)", re.I)

TYPE_KEYWORDS = {
    "ecommerce": ["سبد خرید", "افزودن به سبد", "خرید", "فروشگاه", "محصولات", "محصول", "تخفیف", "add to cart",
                  "cart", "checkout", "shop", "product", "sale", "buy now"],
    "blog": ["مقاله", "وبلاگ", "نویسنده", "مطالب", "ادامه مطلب", "دیدگاه", "blog", "post", "article", "author",
             "read more", "comments", "اخبار", "news"],
    "docs": ["documentation", "docs", "api reference", "getting started", "installation", "tutorial", "مستندات",
             "راهنمای", "نصب", "changelog", "sdk", "reference"],
    "portfolio": ["رزومه", "نمونه کار", "نمونه‌کار", "درباره من", "پروژه‌ها", "پروژه ها", "مهارت", "portfolio",
                  "resume", "cv", "about me", "my work", "projects", "skills", "hire me", "freelance",
                  "توسعه‌دهنده", "developer", "designer", "photographer", "عکاس", "طراح"],
    "business": ["خدمات", "درباره ما", "تماس با ما", "مشتریان", "شرکت", "سازمان", "مشاوره", "services", "about us",
                 "contact us", "our team", "company", "solutions", "clients", "partners"],
    "restaurant": ["منو", "رستوران", "کافه", "رزرو میز", "غذا", "menu", "restaurant", "cafe", "reservation",
                   "pizza", "coffee", "نوشیدنی"],
    "landing": ["دانلود", "شروع کنید", "ویژگی‌ها", "قیمت‌گذاری", "اپلیکیشن", "get started", "features", "pricing",
                "download", "sign up", "free trial", "app"],
    "education": ["دوره", "آموزشگاه", "کلاس", "دانشگاه", "course", "academy", "lesson", "learn", "students", "مدرس"],
}
TYPE_NAMES_FA = {
    "ecommerce": "فروشگاهی", "blog": "وبلاگ / مجله", "docs": "مستندات فنی", "portfolio": "شخصی / نمونه‌کار",
    "business": "شرکتی / خدماتی", "restaurant": "رستوران / کافه", "landing": "صفحهٔ معرفی محصول / اپ",
    "education": "آموزشی", "general": "عمومی",
}
TYPE_LAYOUT = {
    "portfolio": "portfolio", "business": "corporate", "education": "corporate", "blog": "editorial",
    "ecommerce": "catalog", "docs": "docs", "restaurant": "menu", "landing": "landing", "general": "general",
}
TYPE_DEFAULT_ACCENT = {
    "portfolio": "#6d5dfc", "business": "#1769e0", "education": "#0f8a6d", "blog": "#c2410c", "ecommerce": "#e11d48",
    "docs": "#0d7ea8", "restaurant": "#b45309", "landing": "#7c3aed", "general": "#2563eb",
}
LAYOUT_RADIUS = {"portfolio": "22px", "corporate": "14px", "editorial": "6px", "catalog": "16px",
                 "docs": "9px", "menu": "20px", "landing": "26px", "general": "14px"}
BRAND_SKIP_HEX = {"#ffffff", "#000000"}


# ───────────── رنگ و تصویر ─────────────

def _hex_to_rgb(h):
    h = h.lstrip("#")
    if len(h) == 3:
        h = "".join(c * 2 for c in h)
    return tuple(int(h[i:i + 2], 16) for i in (0, 2, 4))


def _rgb_to_hex(rgb):
    return "#%02x%02x%02x" % tuple(max(0, min(255, int(round(x)))) for x in rgb)


def _lum(rgb):
    def f(c):
        c /= 255.0
        return c / 12.92 if c <= 0.03928 else ((c + 0.055) / 1.055) ** 2.4
    r, g, b = (f(x) for x in rgb)
    return 0.2126 * r + 0.7152 * g + 0.0722 * b


def contrast_ratio(a, b):
    la, lb = _lum(a), _lum(b)
    hi, lo = max(la, lb), min(la, lb)
    return (hi + 0.05) / (lo + 0.05)


def tune_accent(hexc, bg_hex, minc=4.6):
    """رنگ برند را آن‌قدر روشن/تیره می‌کند که روی پس‌زمینه کنتراست قابل‌قبول (WCAG AA) داشته باشد"""
    r, g, b = _hex_to_rgb(hexc)
    h, l, s = colorsys.rgb_to_hls(r / 255, g / 255, b / 255)
    bg = _hex_to_rgb(bg_hex)
    dark_bg = _lum(bg) < 0.4
    rgb = (r, g, b)
    for _ in range(60):
        rgb = [x * 255 for x in colorsys.hls_to_rgb(h, l, s)]
        if contrast_ratio(rgb, bg) >= minc:
            break
        l = min(1.0, l + 0.02) if dark_bg else max(0.0, l - 0.02)
    return _rgb_to_hex(rgb)


def on_color(hexc):
    rgb = _hex_to_rgb(hexc)
    return "#ffffff" if contrast_ratio(rgb, (255, 255, 255)) >= contrast_ratio(rgb, (15, 23, 32)) else "#0f1720"


def collect_colors(text, counter, weight=1):
    for m in re.finditer(r"#([0-9a-fA-F]{6}|[0-9a-fA-F]{3})\b", text or ""):
        hx = "#" + m.group(1).lower()
        if len(m.group(1)) == 3:
            hx = _rgb_to_hex(_hex_to_rgb(hx))
        counter[hx] += weight
    for m in re.finditer(r"rgba?\(\s*(\d{1,3})\s*,\s*(\d{1,3})\s*,\s*(\d{1,3})", text or ""):
        rgb = tuple(min(255, int(x)) for x in m.groups())
        counter[_rgb_to_hex(rgb)] += weight


def pick_brand_color(counter):
    best, best_score = None, 0
    for hx, n in counter.items():
        if hx in BRAND_SKIP_HEX:
            continue
        r, g, b = _hex_to_rgb(hx)
        h, l, s = colorsys.rgb_to_hls(r / 255, g / 255, b / 255)
        if s < 0.28 or l < 0.16 or l > 0.84:
            continue
        score = n * (0.6 + s)
        if score > best_score:
            best, best_score = hx, score
    return best


def image_info(data):
    """(پسوند، عرض، ارتفاع) یا None. SVG عمداً پذیرفته نمی‌شود (می‌تواند اسکریپت داشته باشد)."""
    try:
        if data[:8] == b"\x89PNG\r\n\x1a\n":
            w, h = struct.unpack(">II", data[16:24])
            return ".png", w, h
        if data[:6] in (b"GIF87a", b"GIF89a"):
            w, h = struct.unpack("<HH", data[6:10])
            return ".gif", w, h
        if data[:3] == b"\xff\xd8\xff":
            i = 2
            while i + 9 < len(data):
                if data[i] != 0xFF:
                    i += 1
                    continue
                m = data[i + 1]
                if m in (0xD8, 0x01) or 0xD0 <= m <= 0xD7:
                    i += 2
                    continue
                if m in (0xD9, 0xDA):
                    break
                ln = struct.unpack(">H", data[i + 2:i + 4])[0]
                if 0xC0 <= m <= 0xCF and m not in (0xC4, 0xC8, 0xCC):
                    h, w = struct.unpack(">HH", data[i + 5:i + 9])
                    return ".jpg", w, h
                i += 2 + ln
            return ".jpg", 0, 0
        if data[:4] == b"RIFF" and data[8:12] == b"WEBP":
            ch = data[12:16]
            if ch == b"VP8X":
                return ".webp", 1 + int.from_bytes(data[24:27], "little"), 1 + int.from_bytes(data[27:30], "little")
            if ch == b"VP8 ":
                return ".webp", struct.unpack("<H", data[26:28])[0] & 0x3FFF, struct.unpack("<H", data[28:30])[0] & 0x3FFF
            if ch == b"VP8L":
                bits = int.from_bytes(data[21:25], "little")
                return ".webp", (bits & 0x3FFF) + 1, ((bits >> 14) & 0x3FFF) + 1
            return ".webp", 0, 0
        if data[4:12] in (b"ftypavif", b"ftypavis"):
            return ".avif", 0, 0
    except Exception:
        return None
    return None


# ───────────── ممیزی‌ها (روی سایت اصلی و دوباره روی نسخهٔ جدید اجرا می‌شوند) ─────────────

SEV_W = {"high": 15, "med": 8, "low": 3, "info": 0}
SEV_FA = {"high": "بالا", "med": "متوسط", "low": "کم", "info": "اطلاعاتی"}
STATUS_FA = {"fixed": "✅ حل شد", "deploy": "🟡 حل شد؛ نیازمند استقرار روی سرور", "manual": "🔶 نیازمند بررسی شما",
             "na": "ℹ️ قابل اجرا نیست"}
TRACKER_HINTS = ("google-analytics.com", "googletagmanager.com", "googleadservices.com", "doubleclick.net",
                 "connect.facebook.net", "facebook.net/en_us/fbevents", "hotjar.com", "mc.yandex.ru", "clarity.ms",
                 "snap.licdn.com", "analytics.tiktok.com", "static.ads-twitter.com", "matomo", "plausible.io")
TRACKER_INLINE = ("gtag(", "fbq(", "_gaq", "ga('create'", 'ga("create"', "ym(", "hj(", "dataLayer")
LIB_RULES = [
    ("jQuery", r"jquery[-.@/]?v?(\d+\.\d+(?:\.\d+)?)", "CVE-2020-11022 / CVE-2020-11023 (XSS)", (3, 5, 0)),
    ("Bootstrap", r"bootstrap[-.@/]?v?(\d+\.\d+(?:\.\d+)?)", "CVE-2019-8331 (XSS)", None),
    ("AngularJS", r"angular(?:\.min)?[-.@/]?v?(1\.\d+(?:\.\d+)?)", "AngularJS 1.x پشتیبانی رسمی ندارد (EOL)", (99, 0, 0)),
]


def _vt(s):
    return tuple(int(x) for x in (s.split(".") + ["0", "0"])[:3])


def _third_party(url, page_host):
    host = urlparse(url).netloc.lower()
    return bool(host) and not same_site(host, page_host)


def _mk(F, cat):
    def add(i, sev, title, detail, fix, status="fixed"):
        F.append({"id": i, "cat": cat, "sev": sev, "title": title, "detail": detail, "fix": fix, "status": status})
    return add


def audit_security(soup, page_url, headers, cookies, ssl_info, https):
    F = []
    add = _mk(F, "security")
    host = urlparse(page_url).netloc
    h = {k.lower(): str(v) for k, v in (headers or {}).items()}
    csp = h.get("content-security-policy", "")

    if not https:
        add("no_https", "high", "سایت روی HTTPS ارائه نمی‌شود", f"آدرس نهایی: {page_url}",
            "فایل‌های پیکربندی (`.htaccess`، `nginx.conf.example`، `_headers`) فقط HTTPS را مجاز می‌کنند و ریدایرکت اجباری و HSTS دارند.",
            "deploy")

    checks = [
        ("hdr_csp", "content-security-policy", "high", "هدر Content-Security-Policy ارسال نمی‌شود",
         "CSP مهم‌ترین سد در برابر XSS و تزریق اسکریپت است.",
         "CSP سخت‌گیرانه (`default-src 'none'` و فقط منابع همان دامنه) هم به‌صورت meta در HTML و هم در فایل‌های هدر اعمال شد.", "fixed"),
        ("hdr_hsts", "strict-transport-security", "med", "هدر HSTS ارسال نمی‌شود",
         "بدون HSTS امکان حمله‌های downgrade و SSL-strip وجود دارد.", "Strict-Transport-Security با max-age یک‌ساله در پیکربندی سرور اضافه شد.", "deploy"),
        ("hdr_xcto", "x-content-type-options", "low", "هدر X-Content-Type-Options ارسال نمی‌شود",
         "مرورگر ممکن است نوع فایل را حدس بزند (MIME sniffing).", "`X-Content-Type-Options: nosniff` اضافه شد.", "deploy"),
        ("hdr_refpol", "referrer-policy", "low", "هدر Referrer-Policy ارسال نمی‌شود",
         "آدرس کامل صفحه ممکن است به سایت‌های دیگر درز کند.", "`Referrer-Policy: strict-origin-when-cross-origin` اضافه شد (و در meta هم هست).", "deploy"),
        ("hdr_perm", "permissions-policy", "low", "هدر Permissions-Policy ارسال نمی‌شود",
         "دسترسی به دوربین، میکروفن، موقعیت مکانی و … محدود نشده است.", "همهٔ قابلیت‌های حساس مرورگر در `Permissions-Policy` بسته شد.", "deploy"),
    ]
    for i, key, sev, title, detail, fix, st in checks:
        if key == "strict-transport-security" and not https:
            continue
        if key not in h:
            add(i, sev, title, detail, fix, st)
    if "x-frame-options" not in h and "frame-ancestors" not in csp:
        add("hdr_xfo", "med", "محافظت در برابر Clickjacking وجود ندارد",
            "سایت می‌تواند داخل iframe سایت دیگر نمایش داده شود.",
            "`X-Frame-Options: DENY` و `frame-ancestors 'none'` اضافه شد.", "deploy")

    scripts = soup.find_all("script")
    ext = [s for s in scripts if s.get("src")]
    tp = [s for s in ext if _third_party(urljoin(page_url, s["src"]), host)]
    if tp:
        hosts = sorted({urlparse(urljoin(page_url, s["src"])).netloc for s in tp})
        add("third_party_js", "high" if len(tp) > 5 else "med", f"{len(tp)} اسکریپت از دامنه‌های دیگر بارگذاری می‌شود",
            "دامنه‌ها: " + "، ".join(hosts[:8]) + (" …" if len(hosts) > 8 else "")
            + ". اگر یکی از این دامنه‌ها هک شود، کد مخرب روی سایت شما اجرا می‌شود.",
            "هیچ اسکریپت شخص‌ثالثی در نسخهٔ جدید نیست؛ فقط یک فایل JS کوچک از همان دامنه با SRI.")
        nosri = [s for s in tp if not s.get("integrity")]
        if nosri:
            add("no_sri", "med", f"{len(nosri)} اسکریپت خارجی بدون Subresource Integrity",
                "بدون SRI، تغییر فایل در CDN توسط مرورگر شناسایی نمی‌شود.", "منابع خارجی حذف شدند؛ منابع محلی دارای `integrity` (SHA-384) هستند.")
    tp_css = [l for l in soup.find_all("link", href=True)
              if "stylesheet" in " ".join(l.get("rel") or []).lower() and _third_party(urljoin(page_url, l["href"]), host)]
    if tp_css:
        hosts = sorted({urlparse(urljoin(page_url, l["href"])).netloc for l in tp_css})
        add("third_party_css", "low", f"{len(tp_css)} فایل CSS از دامنه‌های دیگر", "دامنه‌ها: " + "، ".join(hosts[:6]),
            "یک فایل CSS محلی و بهینه جایگزین شد.")

    blob = " ".join(s.get("src", "") for s in ext).lower() + " " + " ".join(
        (s.string or "") for s in scripts if not s.get("src") and (s.get("type") or "").lower() != "application/ld+json")
    found = sorted({t for t in TRACKER_HINTS if t in blob} | {t.rstrip("(") for t in TRACKER_INLINE if t in blob and t != "dataLayer"})
    if found:
        add("trackers", "med", "ردیاب‌ها و اسکریپت‌های آنالیتیکس شناسایی شد", "موارد: " + "، ".join(found[:8]),
            "همهٔ ردیاب‌ها حذف شدند؛ نسخهٔ جدید بدون کوکی و بدون ردیابی است (نیازی به بنر رضایت کوکی هم نیست).")

    srcs = " ".join(s.get("src", "") for s in ext) + " " + " ".join(l.get("href", "") for l in soup.find_all("link", href=True))
    for lib, pat, why, thr in LIB_RULES:
        m = re.search(pat, srcs, re.I)
        if not m and lib == "jQuery":
            m = re.search(r"jquery[^\"'\s]*?[?&]ver=(\d+\.\d+(?:\.\d+)?)", srcs, re.I)
        if not m:
            continue
        v = _vt(m.group(1))
        bad = False
        if lib == "Bootstrap":
            bad = (v[0] == 3 and v < (3, 4, 1)) or (v[0] == 4 and v < (4, 3, 1)) or v[0] < 3
        else:
            bad = v < thr
        if bad:
            add(f"lib_{lib.lower()}", "high" if lib != "AngularJS" else "med", f"{lib} نسخهٔ قدیمی و آسیب‌پذیر ({m.group(1)})",
                f"آسیب‌پذیری شناخته‌شده: {why}. (نسخه از نام فایل تشخیص داده شد)", f"{lib} کاملاً حذف شد؛ نسخهٔ جدید با JavaScript بومی و بدون وابستگی کار می‌کند.")

    handlers = 0
    for tag in soup.find_all(True):
        handlers += sum(1 for a in tag.attrs if isinstance(a, str) and a.lower().startswith("on") and len(a) > 2)
    if handlers:
        add("inline_handlers", "med", f"{handlers} رویداد inline (مثل onclick)", "با CSP سخت‌گیرانه سازگار نیستند و سطح حملهٔ XSS را بزرگ می‌کنند.",
            "تمام رویدادها در فایل `app.js` با addEventListener ثبت شدند؛ هیچ handler داخل HTML نیست.")
    inl = [s for s in scripts if not s.get("src") and (s.string or "").strip() and (s.get("type") or "").lower() not in ("application/ld+json", "application/json")]
    if inl:
        add("inline_scripts", "med", f"{len(inl)} اسکریپت inline", "اسکریپت inline باعث می‌شود نتوان `script-src 'self'` را فعال کرد.",
            "هیچ اسکریپت inline وجود ندارد؛ فقط JSON-LD (که اجرا نمی‌شود).")
    jsurls = sum(1 for a in soup.find_all("a", href=True) if a["href"].strip().lower().startswith("javascript:"))
    if jsurls:
        add("js_urls", "med", f"{jsurls} لینک با آدرس javascript:", "الگوی ناامن که CSP آن را مسدود می‌کند.", "همهٔ این لینک‌ها حذف یا به لینک معمولی تبدیل شدند.")

    if https:
        mixed = []
        for tag, attr in (("script", "src"), ("link", "href"), ("img", "src"), ("iframe", "src"), ("source", "src"),
                          ("video", "src"), ("audio", "src"), ("form", "action")):
            for el in soup.find_all(tag):
                v = (el.get(attr) or "").strip().lower()
                if v.startswith("http://") and not (tag == "link" and "stylesheet" not in " ".join(el.get("rel") or []).lower()):
                    mixed.append(v)
        if mixed:
            add("mixed", "high", f"{len(mixed)} منبع ناامن (HTTP) روی صفحهٔ HTTPS", "نمونه: " + mixed[0][:90],
                "همهٔ منابع محلی‌سازی شدند و CSP با `upgrade-insecure-requests` از بارگذاری HTTP جلوگیری می‌کند.")

    insecure_act = pw_http = no_csrf = 0
    for f in soup.find_all("form"):
        act = urljoin(page_url, f.get("action") or "")
        post = (f.get("method") or "get").lower() == "post"
        if f.find("input", {"type": "password"}) and not act.startswith("https://"):
            pw_http += 1
        if https and act.startswith("http://"):
            insecure_act += 1
        if post:
            names = " ".join(((i.get("name") or "") + " " + (i.get("id") or "")) for i in f.find_all("input")).lower()
            if not re.search(r"csrf|token|nonce|authenticity|xsrf", names):
                no_csrf += 1
    if pw_http:
        add("form_pw_http", "high", f"{pw_http} فرم رمز عبور بدون HTTPS", "رمز عبور به‌صورت متن ساده ارسال می‌شود.", "فرم حذف شد (نسخهٔ جدید ایستا است و داده‌ای دریافت نمی‌کند).")
    if insecure_act:
        add("form_http", "high", f"{insecure_act} فرم با مقصد HTTP", "داده‌های فرم بدون رمزنگاری ارسال می‌شوند.", "فرم حذف و با اطلاعات تماس جایگزین شد.")
    if no_csrf:
        add("form_csrf", "info", f"{no_csrf} فرم POST بدون توکن CSRF قابل‌مشاهده",
            "ممکن است توکن به شکل دیگری (کوکی/هدر) ارسال شود؛ از بیرون قابل تأیید نیست.",
            "فرم‌ها حذف شدند. اگر به فرم نیاز دارید باید در سمت سرور با توکن CSRF و اعتبارسنجی ساخته شود.", "manual")

    blank = sum(1 for a in soup.find_all("a", target="_blank") if "noopener" not in " ".join(a.get("rel") or []).lower())
    if blank:
        add("blank_noopener", "low", f"{blank} لینک target=_blank بدون rel=noopener", "صفحهٔ مقصد می‌تواند به window.opener دسترسی پیدا کند (tabnabbing).",
            "همهٔ لینک‌های خارجی `rel=\"noopener noreferrer\"` دارند.")
    ifr = [f for f in soup.find_all("iframe") if f.get("src")]
    if ifr:
        add("iframes", "med", f"{len(ifr)} iframe", "محتوای شخص‌ثالث داخل صفحه جاسازی شده است: " + "، ".join(sorted({urlparse(urljoin(page_url, f['src'])).netloc for f in ifr})[:5]),
            "iframe‌ها حذف شدند (CSP هم `frame-src` را می‌بندد). به‌جای آن لینک مستقیم می‌توان گذاشت.")

    gen = soup.find("meta", attrs={"name": re.compile("^generator$", re.I)})
    if gen and re.search(r"\d", gen.get("content", "")):
        add("gen_version", "low", "نسخهٔ نرم‌افزار در meta generator فاش شده است", gen.get("content", "")[:80],
            "تگ generator حذف شد تا مهاجم نسخهٔ آسیب‌پذیر را حدس نزند.")
    disclose = [f"{k}: {h[k]}" for k in ("server", "x-powered-by", "x-aspnet-version") if k in h and re.search(r"\d", h[k])]
    if disclose:
        add("srv_version", "low", "نسخهٔ نرم‌افزار سرور در هدرها فاش می‌شود", "؛ ".join(disclose),
            "در پیکربندی‌ها `server_tokens off`، `ServerSignature Off` و حذف `X-Powered-By` اعمال شد.", "deploy")

    weak = []
    for c in cookies or []:
        low = c.lower()
        miss = [n for n, k in (("Secure", "secure"), ("HttpOnly", "httponly"), ("SameSite", "samesite")) if k not in low]
        if miss:
            weak.append(f"{c.split('=')[0]} (فاقد {'، '.join(miss)})")
    if weak:
        add("cookies", "med", f"{len(weak)} کوکی بدون ویژگی‌های امنیتی", "؛ ".join(weak[:5]),
            "نسخهٔ جدید هیچ کوکی‌ای تنظیم نمی‌کند.")
    if ssl_info:
        if ssl_info.get("error"):
            add("ssl_err", "high", "مشکل در گواهی SSL", ssl_info["error"], "گواهی معتبر باید روی سرور جدید نصب شود (مثلاً Let's Encrypt).", "manual")
        elif ssl_info.get("days_left") is not None and ssl_info["days_left"] < 21:
            add("ssl_exp", "high" if ssl_info["days_left"] < 7 else "med", f"گواهی SSL تا {ssl_info['days_left']} روز دیگر منقضی می‌شود",
                f"تاریخ انقضا: {ssl_info.get('expires', '')}", "تمدید خودکار گواهی (certbot / ارائه‌دهندهٔ هاست) را فعال کنید.", "manual")
    return F


def audit_a11y(soup):
    F = []
    add = _mk(F, "a11y")
    root = soup.find("html")
    if not (root and (root.get("lang") or "").strip()):
        add("a_lang", "med", "ویژگی lang روی تگ html تعریف نشده", "صفحه‌خوان‌ها زبان را اشتباه تلفظ می‌کنند.", "`lang` و `dir` بر اساس زبان محتوا تنظیم شد.")
    noalt = sum(1 for i in soup.find_all("img") if i.get("alt") is None)
    if noalt:
        add("a_alt", "med", f"{noalt} تصویر بدون ویژگی alt", "کاربران نابینا از محتوای تصویر بی‌خبر می‌مانند.",
            "برای هر تصویر alt ساخته شد (از متن اصلی یا نزدیک‌ترین عنوان/توضیح). لطفاً متن‌های خودکار را مرور کنید.", "manual")
    hs = [int(h.name[1]) for h in soup.find_all(HEADINGS)]
    h1 = hs.count(1)
    if h1 == 0:
        add("a_h1", "med", "صفحه تگ H1 ندارد", "ساختار عنوان‌ها ناقص است.", "یک H1 یکتا ساخته شد.")
    elif h1 > 1:
        add("a_h1m", "low", f"{h1} تگ H1 در یک صفحه", "ساختار سندی مبهم می‌شود.", "فقط یک H1 باقی ماند؛ بقیه به H2 تبدیل شدند.")
    skips = sum(1 for p, c in zip(hs, hs[1:]) if c > p + 1)
    if skips:
        add("a_skip", "low", f"{skips} پرش در سطح عنوان‌ها (مثلاً H2 → H4)", "ناوبری با صفحه‌خوان را مختل می‌کند.", "سلسله‌مراتب عنوان‌ها دوباره و پیوسته چیده شد.")
    if not (soup.find("main") or soup.find(attrs={"role": "main"})):
        add("a_main", "low", "landmark اصلی (main) وجود ندارد", "کاربر صفحه‌خوان نمی‌تواند مستقیم به محتوا برود.", "ساختار `header / nav / main / footer` معنایی ایجاد شد.")
    first = [a for a in soup.find_all("a", href=True)[:6] if a["href"].startswith("#")]
    if not any(re.search(r"skip|پرش|رد شدن|محتوا|content", a.get_text(" ") + " ".join(a.get("class") or []), re.I) for a in first):
        add("a_skiplink", "low", "لینک «پرش به محتوا» وجود ندارد", "کاربران کیبورد مجبورند از میان همهٔ منو عبور کنند.", "لینک پرش به محتوا اضافه شد.")
    empty = 0
    for a in soup.find_all("a", href=True):
        if not (a.get_text(strip=True) or a.get("aria-label") or a.get("title") or a.find("img", alt=lambda v: v)):
            empty += 1
    if empty:
        add("a_empty", "med", f"{empty} لینک بدون متن قابل‌خواندن", "صفحه‌خوان فقط «لینک» می‌گوید.", "لینک‌های بی‌نام حذف یا برچسب‌گذاری شدند.")
    vp = soup.find("meta", attrs={"name": "viewport"})
    if vp and re.search(r"user-scalable\s*=\s*(no|0)|maximum-scale\s*=\s*1(\.0)?\b", vp.get("content", ""), re.I):
        add("a_zoom", "med", "زوم کاربر غیرفعال شده است", "افراد کم‌بینا نمی‌توانند متن را بزرگ کنند.", "محدودیت زوم برداشته شد.")
    unl = 0
    for i in soup.find_all(["input", "textarea", "select"]):
        if (i.get("type") or "").lower() in ("hidden", "submit", "button", "image", "reset"):
            continue
        idv = i.get("id")
        if i.get("aria-label") or i.get("aria-labelledby") or i.get("title"):
            continue
        if i.find_parent("label") or (idv and soup.find("label", attrs={"for": idv})):
            continue
        unl += 1
    if unl:
        add("a_label", "med", f"{unl} فیلد فرم بدون برچسب", "کاربر نمی‌داند فیلد برای چیست.", "همهٔ فیلدهای ورودی دارای label یا aria-label شدند.")
    noti = sum(1 for f in soup.find_all("iframe") if not f.get("title"))
    if noti:
        add("a_iframe", "low", f"{noti} iframe بدون title", "", "iframe‌ها حذف شدند.")
    return F


def audit_perf(soup, html_bytes, page_url, asset_total=None):
    host = urlparse(page_url).netloc
    css = [l for l in soup.find_all("link", href=True) if "stylesheet" in " ".join(l.get("rel") or []).lower()]
    js = soup.find_all("script", src=True)
    imgs = soup.find_all("img")
    hosts = {urlparse(urljoin(page_url, x.get("src") or x.get("href"))).netloc for x in (css + js + imgs)} - {""}
    third = [x for x in hosts if not same_site(x, host)]
    head = soup.find("head")
    blocking = [s for s in (head.find_all("script", src=True) if head else []) if not (s.has_attr("defer") or s.has_attr("async") or (s.get("type") or "") == "module")]
    nodim = sum(1 for i in imgs if not (i.get("width") and i.get("height")))
    nolazy = sum(1 for i in imgs[1:] if (i.get("loading") or "").lower() != "lazy")
    stats = {"html_bytes": html_bytes, "css": len(css), "js": len(js), "images": len(imgs),
             "requests": len(css) + len(js) + len(imgs), "third_party_hosts": len(third),
             "render_blocking": len(blocking), "images_no_dims": nodim, "images_no_lazy": nolazy}
    F = []
    add = _mk(F, "perf")
    if blocking:
        add("p_block", "med" if len(blocking) > 3 else "low", f"{len(blocking)} اسکریپت مسدودکنندهٔ رندر در head", "صفحه تا اجرای اسکریپت‌ها خالی می‌ماند.", "اسکریپت با `defer` و در انتهای سند بارگذاری می‌شود.")
    if len(third) > 3:
        add("p_hosts", "med", f"اتصال به {len(third)} دامنهٔ خارجی", "هر دامنه یک DNS + TLS جدا می‌خواهد: " + "، ".join(sorted(third)[:6]), "تمام منابع از همان دامنه سرو می‌شوند.")
    if html_bytes > 400_000:
        add("p_html", "med", f"حجم HTML زیاد است ({human_size(html_bytes)})", "", "فقط محتوای معنادار نگه داشته شد.")
    if stats["requests"] > 60:
        add("p_req", "med", f"تعداد درخواست‌ها زیاد است ({stats['requests']})", "", "یک CSS + یک JS + تصاویر ضروری (lazy).")
    if nodim > 3:
        add("p_dim", "low", f"{nodim} تصویر بدون width/height", "باعث پرش چیدمان (CLS) می‌شود.", "ابعاد واقعی هر تصویر از فایل خوانده و در تگ ثبت شد.")
    if nolazy > 5:
        add("p_lazy", "low", f"{nolazy} تصویر بدون lazy-loading", "همهٔ تصاویر همان ابتدا دانلود می‌شوند.", "تصاویر زیر خط تا به صفحه برسند بارگذاری نمی‌شوند.")
    return stats, F


def score_from(findings):
    return max(0, 100 - sum(SEV_W.get(f["sev"], 0) for f in findings))


SEO_INFO = {
    "title_missing": ("high", "تگ title وجود ندارد", "عنوان یکتا و توصیفی از محتوا ساخته شد."),
    "title_len": ("low", "طول title مناسب نیست", "عنوان به طول بهینه (حدود ۲۰ تا ۶۵ کاراکتر) تنظیم شد."),
    "desc_missing": ("high", "meta description وجود ندارد", "توضیح متا از ابتدای محتوا ساخته شد."),
    "desc_len": ("low", "طول description مناسب نیست", "توضیح متا به طول بهینه (۷۰ تا ۱۶۰) رسید."),
    "h1_missing": ("med", "تگ H1 وجود ندارد", "یک H1 یکتا افزوده شد."),
    "h1_multi": ("low", "بیش از یک H1", "فقط یک H1 باقی ماند."),
    "img_alt": ("med", "تصاویر بدون alt", "alt برای همهٔ تصاویر ساخته شد."),
    "canonical": ("low", "canonical تنظیم نشده", "با گزینهٔ --site-url آدرس نهایی را بدهید تا canonical و sitemap ساخته شود."),
    "viewport": ("high", "meta viewport برای موبایل نیست", "viewport افزوده شد؛ طراحی کاملاً واکنش‌گرا است."),
    "lang": ("low", "lang تنظیم نشده", "lang و dir تنظیم شد."),
    "og": ("low", "Open Graph تنظیم نشده", "تگ‌های Open Graph و Twitter Card افزوده شد."),
    "noindex": ("info", "صفحه noindex است", "نسخهٔ جدید عمداً به‌صورت پیش‌نویس noindex است؛ برای انتشار از --index استفاده کنید."),
    "no_https": ("high", "سایت روی HTTPS نیست", "پیکربندی استقرار فقط HTTPS است."),
    "thin": ("low", "محتوای متنی کم است", "محتوا بدون حشو بازچینی شد؛ برای سئو بهتر است متن بیشتری نوشته شود."),
}


# ───────────── استخراج محتوا ─────────────

def _norm(s):
    return re.sub(r"\s+", " ", s or "").strip()


class SiteContent:
    """محتوای معنادار صفحه را از HTML خام بیرون می‌کشد و به بخش‌های تمیز تبدیل می‌کند"""

    def __init__(self, g):
        self.g = g
        self.base = g.base_url
        self.broken = set(g.links.get("broken", []))
        self.flow = []
        self.sections = []
        self.nav_items = []
        self.title_h = None
        self.site_name = ""
        self.page_title = ""
        self.lead_html = ""
        self.lead_text = ""
        self.description = ""
        self.stats = Counter()
        self.author = ""
        self.date = ""
        self.lang = "fa"
        self.rtl = True

    # ── آدرس و متن امن ──
    def safe_url(self, href):
        href = (href or "").strip()
        if not href or href.startswith("#") or len(href) > 2000:
            return None
        href = re.sub(r"[\x00-\x20]+", "", href) if href.lower().startswith(("javascript", "data", "vbscript")) else href
        full = urljoin(self.base, href)
        p = urlparse(full)
        if p.scheme not in ("http", "https", "mailto", "tel"):
            return None
        if p.scheme in ("http", "https") and not p.netloc:
            return None
        return full

    def img_src(self, img):
        if img is None:
            return None
        cand = None
        for a in ("srcset", "data-srcset"):
            if img.get(a):
                best = self.g._parse_srcset(img[a])
                if best:
                    cand = best[-1][0]
        for a in ("src", "data-src", "data-lazy-src", "data-original"):
            if not cand and img.get(a):
                cand = img[a]
        if not cand or cand.startswith("data:"):
            return None
        if re.search(r"pixel|spacer|blank\.|1x1|tracking|beacon", cand, re.I):
            return None
        full = urljoin(self.base, cand.strip())
        return full if full.startswith(("http://", "https://")) else None

    def _inline_node(self, n):
        if isinstance(n, SKIP_STR):
            return ""
        if isinstance(n, NavigableString):
            return htmllib.escape(str(n))
        nm = n.name
        if nm == "br":
            return "<br>"
        inner = "".join(self._inline_node(c) for c in n.children)
        if nm in ("strong", "b"):
            return f"<strong>{inner}</strong>" if inner.strip() else ""
        if nm in ("em", "i", "cite"):
            return f"<em>{inner}</em>" if inner.strip() else ""
        if nm in ("code", "kbd"):
            return f"<code>{inner}</code>" if inner.strip() else ""
        if nm in ("sup", "sub"):
            return f"<{nm}>{inner}</{nm}>"
        if nm == "a":
            href = self.safe_url(n.get("href"))
            if href and href not in self.broken and _norm(n.get_text(" ")):
                extra = ' target="_blank" rel="noopener noreferrer"' if href.startswith("http") else ""
                return f'<a href="{htmllib.escape(href, quote=True)}"{extra}>{inner}</a>'
            return inner
        if nm in ("script", "style", "noscript", "svg", "iframe"):
            return ""
        return inner

    def inline_html(self, node):
        return _norm("".join(self._inline_node(c) for c in node.children))

    # ── جمع‌آوری ──
    def _is_cta(self, a):
        cls = " ".join(a.get("class") or []).lower()
        return bool(re.search(r"\b(btn|button|cta)\b|btn-|button-", cls) or a.get("role") == "button")

    def _add_p(self, node, html=None):
        t = _norm(node.get_text(" "))
        if len(t) < 2:
            return
        if self.flow and self.flow[-1].get("t") == t:
            return
        self.flow.append({"k": "p", "t": t, "h": html or self.inline_html(node)})

    def _flush(self, run):
        if not run:
            return
        html = _norm("".join(self._inline_node(x) for x in run))
        t = _norm("".join((str(x) if isinstance(x, NavigableString) else x.get_text(" ")) for x in run if not isinstance(x, SKIP_STR)))
        run.clear()
        if len(t) < 2:
            return
        if self.flow and self.flow[-1].get("t") == t:
            return
        self.flow.append({"k": "p", "t": t, "h": html})

    def _has_block_desc(self, node):
        return any(isinstance(d, Tag) and d.name in BLOCKISH for d in node.descendants)

    def _try_cards(self, node):
        kids = [c for c in node.children if isinstance(c, Tag) and c.name not in ("script", "style")]
        if not (3 <= len(kids) <= 80):
            return False
        if len({k.name for k in kids}) != 1 or kids[0].name not in ("div", "li", "article", "section", "a", "figure"):
            return False
        items, rich, seen = [], 0, set()
        for k in kids:
            txt = _norm(k.get_text(" "))
            if not txt or len(txt) > 700:
                continue
            head = k.find(list(HEADINGS))
            img = k.find("img")
            a = k if k.name == "a" else k.find("a", href=True)
            if head:
                title = _norm(head.get_text(" "))
            elif k.find(["strong", "b"]):
                title = _norm(k.find(["strong", "b"]).get_text(" "))
            elif a and _norm(a.get_text(" ")):
                title = _norm(a.get_text(" "))
            else:
                title = txt[:80]
            if not title or title in seen:
                continue
            seen.add(title)
            pm = PRICE_RE.search(txt)
            price = pm.group(0).strip() if pm else None
            body = txt.replace(title, "", 1)
            if price:
                body = body.replace(price, "", 1)
            body = body.strip(" -–—:|•·")
            href = self.safe_url(a.get("href")) if a is not None else None
            items.append({"title": title[:140], "text": body[:280], "img": self.img_src(img), "alt": _norm(img.get("alt", "")) if img else "",
                          "href": href, "price": price})
            if img or head:
                rich += 1
        if len(items) < 3 or len(items) < 0.7 * len(kids) or rich < 0.5 * len(items):
            return False
        self.flow.append({"k": "cards", "items": items[:48]})
        return True

    def _add_list(self, node):
        items = []
        for li in node.find_all("li", recursive=False):
            sub = [c for c in li.children if isinstance(c, Tag) and c.name in ("ul", "ol")]
            for s in sub:
                s.extract()
            h = self.inline_html(li)
            t = _norm(li.get_text(" "))
            if t:
                items.append({"h": h, "t": t})
        if items:
            self.flow.append({"k": "list", "ordered": node.name == "ol", "items": items[:60]})

    def _add_table(self, node):
        rows = []
        for tr in node.find_all("tr")[:26]:
            cells = [_norm(c.get_text(" ")) for c in tr.find_all(["th", "td"])][:8]
            if any(cells):
                rows.append({"cells": cells, "head": bool(tr.find("th"))})
        if len(rows) >= 2:
            self.flow.append({"k": "table", "rows": rows})

    def _add_img(self, node, caption=""):
        img = node if node.name == "img" else node.find("img")
        src = self.img_src(img)
        if src:
            self.flow.append({"k": "img", "src": src, "alt": _norm(img.get("alt", "")) if img else "", "cap": caption})

    def _walk(self, node):
        run = []
        for ch in list(node.children):
            if isinstance(ch, SKIP_STR):
                continue
            if isinstance(ch, NavigableString) or ch.name in INLINE:
                run.append(ch)
                continue
            self._flush(run)
            n = ch.name
            if n in HEADINGS:
                t = _norm(ch.get_text(" "))
                if t:
                    self.flow.append({"k": "h", "l": int(n[1]), "t": t})
            elif n == "p":
                self._add_p(ch)
            elif n in ("ul", "ol"):
                if not self._try_cards(ch):
                    self._add_list(ch)
            elif n == "blockquote":
                t = _norm(ch.get_text(" "))
                if t:
                    self.flow.append({"k": "quote", "t": t, "h": self.inline_html(ch)})
            elif n == "pre":
                code = ch.get_text("\n").strip("\n")
                if code.strip():
                    self.flow.append({"k": "code", "t": code[:6000]})
            elif n == "table":
                self._add_table(ch)
            elif n in ("img", "picture"):
                self._add_img(ch)
            elif n == "figure":
                cap = ch.find("figcaption")
                self._add_img(ch, _norm(cap.get_text(" ")) if cap else "")
            elif n == "dl":
                for dt in ch.find_all("dt"):
                    dd = dt.find_next_sibling("dd")
                    if dd:
                        self.flow.append({"k": "p", "t": _norm(dt.get_text(" ") + " " + dd.get_text(" ")),
                                          "h": f"<strong>{htmllib.escape(_norm(dt.get_text(' ')))}</strong> {self.inline_html(dd)}"})
            elif n == "hr" or n in ("button", "input", "select", "textarea", "video", "audio", "canvas"):
                continue
            else:
                if self._try_cards(ch):
                    continue
                if self._has_block_desc(ch):
                    self._walk(ch)
                else:
                    self._add_p(ch)
        self._flush(run)

    # ── ساخت ──
    def build(self):
        g = self.g
        soup = BeautifulSoup(g.html, PARSER)
        for t in soup(["script", "style", "noscript", "template", "iframe", "object", "embed", "svg", "canvas", "link", "meta", "form", "button", "select", "textarea"]):
            t.decompose()

        navs = []
        for nv in soup.find_all(["nav"]) + soup.select("[role=navigation]"):
            for a in nv.find_all("a", href=True):
                t, u = _norm(a.get_text(" ")), self.safe_url(a["href"])
                if t and u and u.startswith("http") and len(t) < 40:
                    navs.append((t, u))
        seen, nav_items = set(), []
        for t, u in navs:
            if (t, u) not in seen:
                seen.add((t, u))
                nav_items.append({"t": t, "href": u})
        self.nav_items = nav_items[:12]

        for el in soup.find_all(["nav", "footer", "aside"]):
            el.decompose()
        for el in list(soup.find_all(True)):
            if getattr(el, "decomposed", False) or not getattr(el, "attrs", None):
                continue
            ident = " ".join(el.get("class") or []) + " " + (el.get("id") or "")
            if ident.strip() and NOISE_ATTR_RE.search(ident) and el.name not in ("html", "body", "main", "article"):
                el.decompose()

        root = soup.find("main") or soup.find(attrs={"role": "main"})
        if root is None:
            arts = soup.find_all("article")
            root = arts[0] if len(arts) == 1 else (soup.body or soup)
        total = len(_norm(root.get_text(" "))) or 1
        for _ in range(6):
            kids = [c for c in root.children if isinstance(c, Tag)]
            big = [k for k in kids if len(_norm(k.get_text(" "))) >= 0.85 * total and k.name in ("div", "section", "article", "main")]
            if len(big) == 1 and not self._try_cards_peek(root):
                root = big[0]
            else:
                break

        if not self._try_cards(root):
            self._walk(root)

        self._sectionize()
        self._meta(soup)
        return self

    def _try_cards_peek(self, node):
        saved = list(self.flow)
        ok = self._try_cards(node)
        self.flow = saved
        return ok

    def _sectionize(self):
        flow = self.flow[:self.g.cfg.__dict__.get("max_blocks", 900)]
        heads = [b for b in flow if b["k"] == "h"]
        title_h = next((b for b in heads if b["l"] == 1), None)
        self.title_h = title_h
        levels = [b["l"] for b in heads if b is not title_h]
        sec_level = min(levels) if levels else 2
        intro = {"id": None, "title": None, "blocks": []}
        sections = [intro]
        used = set()
        for b in flow:
            if b is title_h:
                continue
            if b["k"] == "h":
                if b["l"] <= sec_level:
                    sid = re.sub(r"[^\w\-]+", "-", b["t"], flags=re.U).strip("-")[:40] or f"s{len(sections)}"
                    base, i = sid, 2
                    while sid in used:
                        sid, i = f"{base}-{i}", i + 1
                    used.add(sid)
                    sections.append({"id": sid, "title": b["t"][:120], "blocks": []})
                else:
                    sections[-1]["blocks"].append({"k": "sub", "t": b["t"][:140]})
            else:
                sections[-1]["blocks"].append(b)
        self.sections = ([intro] + [x for x in sections[1:] if x["blocks"]])[:40]

    def _meta(self, soup):
        g = self.g
        seo = g.seo_data or {}
        title = seo.get("title", "")
        title = "" if title == "پیدا نشد" else title
        og_site = g.soup.find("meta", attrs={"property": "og:site_name"}) if g.soup else None
        if og_site and og_site.get("content"):
            self.site_name = _norm(og_site["content"])[:60]
        else:
            parts = [p.strip() for p in re.split(r"\s[|–—·»:-]\s", title) if p.strip()]
            host_key = norm_host(g.domain).split(".")[0].lower()
            pick = next((p for p in parts if host_key and host_key in re.sub(r"\W", "", p.lower())), None)
            self.site_name = (pick or (min(parts, key=len) if len(parts) > 1 else (parts[0] if parts else ""))
                              or norm_host(g.domain))[:60]
        h1 = self.title_h["t"] if self.title_h else ""
        self.page_title = (h1 or title or self.site_name)[:140]
        d = seo.get("description", "")
        self.description = "" if d == "پیدا نشد" else _norm(d)
        intro = self.sections[0]["blocks"] if self.sections else []
        for i, b in enumerate(intro):
            if b["k"] == "p" and 25 <= len(b["t"]):
                self.lead_text = b["t"][:300]
                self.lead_html = b["h"] if len(b["t"]) <= 300 else htmllib.escape(self.lead_text)
                intro.pop(i)
                break
        if not self.lead_text and self.description:
            self.lead_text = self.description[:300]
            self.lead_html = htmllib.escape(self.lead_text)
        for sel in ({"name": "author"}, {"property": "article:author"}):
            m = g.soup.find("meta", attrs=sel) if g.soup else None
            if m and m.get("content"):
                self.author = _norm(m["content"])[:60]
                break
        tm = g.soup.find("time", datetime=True) if g.soup else None
        if tm:
            self.date = tm["datetime"][:10]
        lang = ((g.soup.html.get("lang") if g.soup and g.soup.html else "") or "").lower()
        sample = self.page_title + " " + self.lead_text + " " + " ".join(x["title"] or "" for x in self.sections)
        letters = [c for c in sample if c.isalpha()]
        rtl_chars = sum(1 for c in letters if "\u0590" <= c <= "\u08ff")
        self.rtl = (rtl_chars / len(letters) > 0.3) if letters else lang[:2] in ("fa", "ar", "he", "ur")
        if self.rtl:
            self.lang = lang[:2] if lang[:2] in ("fa", "ar", "he", "ur") else "fa"
        else:
            self.lang = lang[:2] if lang[:2].isalpha() else "en"
        self.ui = "fa" if self.rtl else "en"
        # آمار برای تشخیص نوع
        allb = [b for s in self.sections for b in s["blocks"]]
        self.stats.update(
            paragraphs=sum(1 for b in allb if b["k"] == "p"), cards=sum(len(b["items"]) for b in allb if b["k"] == "cards"),
            code=sum(1 for b in allb if b["k"] == "code"), images=sum(1 for b in allb if b["k"] == "img"),
            prices=sum(1 for b in allb if b["k"] == "cards" for it in b["items"] if it.get("price")) + sum(
                1 for b in allb if b["k"] == "list" for it in b["items"] if PRICE_RE.search(it["t"])),
            sections=max(0, len(self.sections) - 1),
            dates=len(DATE_RE.findall(" ".join(b.get("t", "") for b in allb if b["k"] == "p"))),
            words=sum(len(b.get("t", "").split()) for b in allb if b["k"] == "p"))

    # ── تشخیص نوع سایت ──
    def classify(self):
        g = self.g
        bag_hi = (self.page_title + " " + self.site_name + " " + self.description).lower()
        bag_mid = " ".join([s["title"] or "" for s in self.sections] + [n["t"] for n in self.nav_items] + [urlparse(g.final_url).path]).lower()
        bag_lo = " ".join(b.get("t", "") for s in self.sections for b in s["blocks"] if b["k"] in ("p", "sub"))[:8000].lower()
        score, why = Counter(), {}
        for typ, kws in TYPE_KEYWORDS.items():
            ev = []
            for kw in kws:
                k = kw.lower()
                w = 3 if k in bag_hi else 2 if k in bag_mid else 1 if k in bag_lo else 0
                if w:
                    score[typ] += w
                    ev.append(kw)
            why[typ] = ev[:5]
        st = self.stats
        jt = " ".join(g.jsonld_types).lower()
        ogt = g.soup.find("meta", attrs={"property": "og:type"}) if g.soup else None
        ogt = (ogt.get("content", "") if ogt else "").lower()

        def boost(typ, pts, reason):
            score[typ] += pts
            why.setdefault(typ, []).append(reason)

        if st["prices"] >= 3:
            boost("ecommerce", 8, f"{st['prices']} قیمت در صفحه")
        if "product" in jt:
            boost("ecommerce", 10, "داده ساختاریافتهٔ Product")
        if "article" in jt or "blogposting" in jt or "newsarticle" in jt or ogt == "article":
            boost("blog", 8, "داده ساختاریافتهٔ Article")
        if st["paragraphs"] >= 10 and st["cards"] < 4:
            boost("blog", 3, "متن بلند پیوسته")
        if st["dates"] >= 3:
            boost("blog", 3, "تاریخ‌های متعدد")
        if st["code"] >= 3:
            boost("docs", 8, f"{st['code']} بلوک کد")
        if "person" in jt:
            boost("portfolio", 8, "داده ساختاریافتهٔ Person")
        if "restaurant" in jt or "foodestablishment" in jt:
            boost("restaurant", 10, "داده ساختاریافتهٔ Restaurant")
        if "organization" in jt or "localbusiness" in jt:
            boost("business", 5, "داده ساختاریافتهٔ Organization")
        if st["prices"] >= 3 and score["restaurant"] >= 4:
            boost("restaurant", 4, "فهرست قیمت‌دار غذا/نوشیدنی")
            score["ecommerce"] -= 4
        top = score.most_common(2)
        if not top or top[0][1] < 5:
            return "general", 0.3, ["نشانهٔ قوی برای نوع خاصی پیدا نشد"]
        total = sum(v for v in score.values() if v > 0) or 1
        return top[0][0], round(top[0][1] / total, 2), why.get(top[0][0], [])[:5]


# ───────────── متن‌های رابط ─────────────

UI = {
    "fa": {"skip": "پرش به محتوا", "menu": "منو", "theme": "تغییر پوسته روشن/تاریک", "orig": "مشاهده سایت اصلی",
           "toc": "فهرست مطالب", "search": "جستجو…", "sort": "مرتب‌سازی", "sort_def": "پیش‌فرض", "sort_lo": "ارزان‌ترین",
           "sort_hi": "گران‌ترین", "read": "دقیقه مطالعه", "view": "دیدن در سایت اصلی", "contact": "تماس",
           "follow": "شبکه‌های اجتماعی", "copy": "کپی", "noresult": "موردی پیدا نشد", "source": "نسخهٔ بازطراحی‌شدهٔ ایستا از",
           "others": "صفحه‌های دیگر سایت اصلی", "notrack": "بدون ردیاب و بدون کوکی", "more": "ادامه", "gallery": "گالری",
           "empty": "محتوای متنی این صفحه در HTML اولیه موجود نبود (احتمالاً با جاوااسکریپت ساخته می‌شود).",
           "formnote": "فرم‌های سایت اصلی در این نسخه حذف شد؛ از راه‌های زیر تماس بگیرید.", "by": "ساخته‌شده با WebGrabber Pro",
           "table": "جدول"},
    "en": {"skip": "Skip to content", "menu": "Menu", "theme": "Toggle light/dark theme", "orig": "Visit original site",
           "toc": "Contents", "search": "Search…", "sort": "Sort", "sort_def": "Default", "sort_lo": "Price: low to high",
           "sort_hi": "Price: high to low", "read": "min read", "view": "View on original site", "contact": "Contact",
           "follow": "Follow", "copy": "Copy", "noresult": "Nothing found", "source": "Static redesigned version of",
           "others": "More pages on the original site", "notrack": "No trackers, no cookies", "more": "More", "gallery": "Gallery",
           "empty": "No text content was present in the initial HTML (the page is probably rendered with JavaScript).",
           "formnote": "The original site's forms were removed in this version; please reach out below.",
           "by": "Built with WebGrabber Pro", "table": "Table"},
}

CSP_META = ("default-src 'none'; img-src 'self' data:; style-src 'self'; script-src 'self'; font-src 'self'; "
            "connect-src 'none'; manifest-src 'self'; base-uri 'none'; form-action 'none'; upgrade-insecure-requests")
CSP_HEADER = CSP_META + "; frame-ancestors 'none'"
PERMISSIONS = "camera=(), microphone=(), geolocation=(), payment=(), usb=(), accelerometer=(), gyroscope=(), magnetometer=(), interest-cohort=()"

CSS_TEMPLATE = r"""
:root{color-scheme:light dark;--w:__W__;--r:__R__;--measure:__M__;--font:__FONT__;--fontd:__FONTD__;__LIGHT__}
@media (prefers-color-scheme:dark){:root:not([data-theme=light]){__DARK__}}
:root[data-theme=dark]{__DARK__}
*,*::before,*::after{box-sizing:border-box}
[hidden]{display:none!important}
html{-webkit-text-size-adjust:100%;scroll-behavior:smooth;scroll-padding-top:5rem}
body{margin:0;background:var(--bg);color:var(--text);font-family:var(--font);font-size:clamp(1rem,.96rem + .2vw,1.075rem);line-height:1.8;text-rendering:optimizeLegibility;-webkit-font-smoothing:antialiased}
img{max-width:100%;height:auto;display:block}
a{color:var(--accent);text-underline-offset:.22em}
a:hover{text-decoration-thickness:2px}
:focus-visible{outline:3px solid var(--accent);outline-offset:3px;border-radius:6px}
h1,h2,h3,h4{font-family:var(--fontd);line-height:1.3;text-wrap:balance}
.skip{position:absolute;inset-inline-start:1rem;top:-5rem;background:var(--accent);color:var(--on-accent);padding:.6rem 1rem;border-radius:10px;z-index:100;text-decoration:none;font-weight:700}
.skip:focus{top:1rem}
.wrap{width:min(100% - 2.5rem,var(--w));margin-inline:auto}
.progress{position:fixed;inset-block-start:0;inset-inline-start:0;height:3px;width:0;background:var(--accent);z-index:80}
.site-header{position:sticky;top:0;z-index:60;background:var(--bg);background:color-mix(in srgb,var(--bg) 84%,transparent);-webkit-backdrop-filter:saturate(1.5) blur(14px);backdrop-filter:saturate(1.5) blur(14px);border-bottom:1px solid var(--line)}
.bar{display:flex;align-items:center;gap:1rem;min-height:3.8rem}
.brand{font-family:var(--fontd);font-weight:800;font-size:1.15rem;color:var(--text);text-decoration:none;margin-inline-end:auto;display:flex;align-items:center;gap:.6rem}
.brand i{width:2rem;height:2rem;border-radius:.6rem;background:var(--accent);color:var(--on-accent);display:grid;place-items:center;font-style:normal;font-size:1rem}
.nav{display:flex;gap:.25rem;align-items:center}
.nav a{color:var(--muted);text-decoration:none;padding:.45rem .8rem;border-radius:999px;font-size:.95rem}
.nav a:hover,.nav a[aria-current]{color:var(--text);background:var(--surface2)}
.icon-btn{appearance:none;border:1px solid var(--line);background:var(--surface);color:var(--text);width:2.5rem;height:2.5rem;border-radius:50%;cursor:pointer;font-size:1.05rem;display:grid;place-items:center}
.icon-btn:hover{background:var(--surface2)}
#menu-toggle{display:none}
@media(max-width:820px){
 #menu-toggle{display:grid}
 .nav{position:absolute;inset-inline:0;top:100%;background:var(--bg);border-bottom:1px solid var(--line);flex-direction:column;align-items:stretch;padding:.6rem 1.25rem 1rem;display:none}
 .nav.open{display:flex}
}
.hero{position:relative;padding-block:clamp(3rem,8vw,6.5rem);overflow:hidden;isolation:isolate}
.hero::before{content:"";position:absolute;inset:-30% -10% auto;height:130%;z-index:-1;background:radial-gradient(55% 45% at 15% 0%,var(--accent-soft),transparent 70%),radial-gradient(40% 40% at 95% 15%,var(--accent-soft),transparent 70%)}
.hero-grid{display:grid;gap:2.5rem;align-items:center}
@media(min-width:880px){.hero-grid.has-media{grid-template-columns:1.1fr .9fr}}
.hero h1{font-size:clamp(2rem,5.4vw,3.7rem);line-height:1.15;margin:0 0 1.1rem;letter-spacing:-.01em}
.lead{font-size:clamp(1.05rem,1.7vw,1.3rem);color:var(--muted);max-width:62ch;margin:0 0 1.6rem}
.lead a{color:inherit}
.eyebrow{display:inline-block;font-size:.82rem;font-weight:700;color:var(--accent);background:var(--accent-soft);padding:.25rem .85rem;border-radius:999px;margin-bottom:1rem}
.meta{display:flex;flex-wrap:wrap;gap:.4rem 1.2rem;color:var(--muted);font-size:.92rem;margin-bottom:1.4rem}
.cta{display:flex;flex-wrap:wrap;gap:.75rem}
.btn{display:inline-flex;align-items:center;gap:.5rem;padding:.8rem 1.5rem;border-radius:999px;background:var(--accent);color:var(--on-accent);text-decoration:none;font-weight:700;border:0;cursor:pointer;box-shadow:var(--shadow);transition:transform .15s,filter .15s}
.btn:hover{transform:translateY(-1px);filter:brightness(1.07)}
.btn.ghost{background:transparent;color:var(--accent);box-shadow:inset 0 0 0 2px var(--accent)}
.hero-media img{border-radius:var(--r);box-shadow:var(--shadow);width:100%;height:auto}
.hero--band{background:linear-gradient(135deg,var(--accent),var(--accent2));color:var(--on-accent)}
.hero--band::before{display:none}
.hero--band .lead,.hero--band .meta{color:inherit;opacity:.93}
.hero--band .eyebrow{background:rgba(255,255,255,.16);color:inherit}
.hero--band .btn{background:var(--on-accent);color:var(--accent)}
.hero--band .btn.ghost{background:transparent;color:inherit;box-shadow:inset 0 0 0 2px currentColor}
.layout-editorial .hero,.layout-landing .hero{text-align:center}
.layout-editorial .lead,.layout-landing .lead{margin-inline:auto}
.layout-editorial .cta,.layout-landing .cta,.layout-editorial .meta{justify-content:center}
.layout-editorial .hero-grid,.layout-landing .hero-grid{grid-template-columns:1fr!important;justify-items:center}
.layout-editorial .hero-media,.layout-landing .hero-media{width:min(100%,56rem)}
.layout-docs .hero{padding-block:2.2rem 1rem}
.layout-docs .hero h1{font-size:clamp(1.8rem,4vw,2.6rem)}
.layout-catalog .hero{padding-block:clamp(2rem,5vw,3.5rem)}
.sec{padding-block:clamp(2.5rem,6vw,4.5rem)}
.sec:nth-of-type(even){background:var(--surface)}
.sec h2{font-size:clamp(1.5rem,3.2vw,2.25rem);margin:0 0 1.4rem;position:relative;padding-block-end:.7rem}
.sec h2::after{content:"";position:absolute;inset-inline-start:0;bottom:0;width:3.2rem;height:4px;border-radius:4px;background:var(--accent)}
.sec h3{font-size:1.25rem;margin:1.6rem 0 .6rem}
.prose{max-width:var(--measure)}
.prose p,.prose ul,.prose ol{margin:0 0 1.15em}
.prose li{margin-block:.35em}
.prose img{border-radius:var(--r)}
blockquote{margin:1.4rem 0;padding:.4rem 1.2rem;border-inline-start:4px solid var(--accent);color:var(--muted);background:var(--accent-soft);border-radius:0 var(--r) var(--r) 0}
[dir=rtl] blockquote{border-radius:var(--r) 0 0 var(--r)}
code{font-family:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;font-size:.9em;background:var(--surface2);padding:.1em .4em;border-radius:6px}
.code{position:relative;margin:1.2rem 0}
.code pre{margin:0;background:#0b1118;color:#e8eef5;padding:1.1rem;border-radius:var(--r);overflow:auto;direction:ltr;text-align:left;line-height:1.6;font-size:.9rem}
.code pre code{background:none;padding:0;color:inherit}
.copy{position:absolute;inset-block-start:.5rem;inset-inline-end:.5rem;border:1px solid rgba(255,255,255,.25);background:rgba(255,255,255,.08);color:#e8eef5;border-radius:8px;padding:.2rem .7rem;font-size:.8rem;cursor:pointer}
.fig{margin:1.4rem 0}
.fig img{border-radius:var(--r);box-shadow:var(--shadow)}
.fig figcaption{color:var(--muted);font-size:.9rem;margin-top:.5rem;text-align:center}
.table-wrap{overflow-x:auto;margin:1.2rem 0;border:1px solid var(--line);border-radius:var(--r)}
table{border-collapse:collapse;width:100%;font-size:.95rem}
th,td{padding:.7rem 1rem;text-align:start;border-bottom:1px solid var(--line)}
th{background:var(--surface2)}
tr:last-child td{border-bottom:0}
.grid{display:grid;gap:1.3rem;grid-template-columns:repeat(auto-fill,minmax(min(100%,17.5rem),1fr));margin:0;padding:0;list-style:none}
.card{background:var(--bg);border:1px solid var(--line);border-radius:var(--r);overflow:hidden;display:flex;flex-direction:column;box-shadow:var(--shadow);transition:transform .2s,border-color .2s}
.sec:nth-of-type(even) .card{background:var(--bg)}
.card:hover{transform:translateY(-3px);border-color:var(--accent)}
.card img{width:100%;aspect-ratio:4/3;object-fit:cover}
.card-body{padding:1.1rem 1.2rem 1.3rem;display:flex;flex-direction:column;gap:.5rem;flex:1}
.card h2,.card h3{font-size:1.1rem;margin:0}
.card h2::after{display:none}
.card p{margin:0;color:var(--muted);font-size:.95rem;line-height:1.7}
.card .go{margin-top:auto;font-weight:700;font-size:.92rem}
.price{display:inline-block;align-self:flex-start;background:var(--accent-soft);color:var(--accent);font-weight:800;padding:.2rem .8rem;border-radius:999px;font-size:.95rem}
.chips{display:flex;flex-wrap:wrap;gap:.6rem;list-style:none;padding:0;margin:0 0 1.2rem}
.chips li{padding:.45rem 1rem;border-radius:999px;background:var(--surface2);border:1px solid var(--line);margin:0;font-size:.95rem}
.sec:nth-of-type(even) .chips li{background:var(--bg)}
.gallery{display:grid;gap:.9rem;grid-template-columns:repeat(auto-fill,minmax(min(100%,14rem),1fr));margin-top:1.4rem}
.gallery .fig{margin:0}
.gallery img{aspect-ratio:1;object-fit:cover;width:100%}
.menu{list-style:none;padding:0;margin:0 0 1.5rem;max-width:44rem}
.menu li{display:flex;align-items:baseline;gap:.8rem;padding:.7rem 0;margin:0}
.menu .dots{flex:1;border-bottom:2px dotted var(--line);transform:translateY(-.25em)}
.menu .price{background:none;padding:0;font-size:1.05rem}
.toolbar{display:flex;flex-wrap:wrap;gap:.75rem;margin-block-end:1.5rem}
.toolbar input,.toolbar select{font:inherit;padding:.7rem 1.1rem;border-radius:999px;border:1px solid var(--line);background:var(--bg);color:var(--text);min-width:0}
.toolbar input{flex:1 1 16rem}
.with-toc{display:grid;gap:2.5rem;padding-block:2rem 3rem}
@media(min-width:1000px){.with-toc{grid-template-columns:15rem minmax(0,1fr)}}
.with-toc .sec{padding-block:2rem}
.with-toc .sec:nth-of-type(even){background:none}
.toc{position:sticky;top:5rem;align-self:start;max-height:calc(100vh - 6rem);overflow:auto;font-size:.92rem;border-inline-end:1px solid var(--line);padding-inline-end:1rem}
@media(max-width:999px){.toc{position:static;border:1px solid var(--line);border-radius:var(--r);padding:1rem;max-height:none}}
.toc-title{font-weight:800;margin:0 0 .6rem;font-family:var(--fontd)}
.toc ol{list-style:none;margin:0;padding:0}
.toc a{display:block;padding:.3rem .6rem;border-radius:8px;color:var(--muted);text-decoration:none}
.toc a:hover,.toc a[aria-current]{color:var(--accent);background:var(--accent-soft)}
.layout-editorial{--measure:68ch}
.layout-editorial .prose{font-size:1.08em;line-height:1.95}
.layout-editorial .sec h2::after{width:2rem;height:3px}
.layout-portfolio .hero h1{font-size:clamp(2.4rem,7vw,4.6rem)}
.layout-menu .sec h2{text-align:center}
.layout-menu .sec h2::after{inset-inline-start:calc(50% - 1.6rem)}
.layout-menu .menu{margin-inline:auto}
.explore{display:flex;flex-wrap:wrap;gap:.6rem;list-style:none;padding:0;margin:0}
.explore a{display:inline-block;padding:.5rem 1rem;border:1px solid var(--line);border-radius:999px;text-decoration:none;background:var(--bg)}
.explore a:hover{border-color:var(--accent)}
.site-footer{border-top:1px solid var(--line);background:var(--surface);padding-block:2.5rem;margin-top:2rem;color:var(--muted);font-size:.95rem}
.foot{display:grid;gap:2rem;grid-template-columns:repeat(auto-fit,minmax(14rem,1fr))}
.site-footer h2{font-size:1rem;color:var(--text);margin:0 0 .6rem}
.site-footer ul{list-style:none;margin:0;padding:0}
.site-footer li{margin-block:.3rem}
.fine{margin-top:2rem;padding-top:1.2rem;border-top:1px solid var(--line);font-size:.85rem}
.reveal{transition:opacity .6s ease,transform .6s ease}
.reveal.pre{opacity:0;transform:translateY(16px)}
.reveal.in{opacity:1;transform:none}
@media(prefers-reduced-motion:reduce){html{scroll-behavior:auto}*{transition:none!important;animation:none!important}.reveal.pre{opacity:1;transform:none}}
@media print{.site-header,.progress,.toolbar,.copy,.toc,.hero::before{display:none!important}body{background:#fff;color:#000}.sec:nth-of-type(even){background:none}}
"""

JS_SOURCE = r"""(function(){'use strict';
var d=document,r=d.documentElement;
function ls(f){try{return f();}catch(e){return null;}}
r.classList.add('js');
var saved=ls(function(){return localStorage.getItem('theme');});
if(saved==='dark'||saved==='light'){r.setAttribute('data-theme',saved);}
var tb=d.getElementById('theme-toggle');
if(tb){tb.addEventListener('click',function(){var cur=r.getAttribute('data-theme')||(matchMedia('(prefers-color-scheme: dark)').matches?'dark':'light');var nx=cur==='dark'?'light':'dark';r.setAttribute('data-theme',nx);ls(function(){localStorage.setItem('theme',nx);});tb.setAttribute('aria-pressed',String(nx==='dark'));});}
var mt=d.getElementById('menu-toggle'),nav=d.getElementById('site-nav');
if(mt&&nav){mt.addEventListener('click',function(){var o=nav.classList.toggle('open');mt.setAttribute('aria-expanded',String(o));});nav.addEventListener('click',function(e){if(e.target.tagName==='A'){nav.classList.remove('open');mt.setAttribute('aria-expanded','false');}});}
var els=[].slice.call(d.querySelectorAll('.reveal'));
if('IntersectionObserver' in window&&!matchMedia('(prefers-reduced-motion: reduce)').matches){
var io=new IntersectionObserver(function(es){es.forEach(function(en){if(en.isIntersecting){en.target.classList.add('in');io.unobserve(en.target);}});},{rootMargin:'0px 0px -8% 0px'});
els.forEach(function(el){if(el.getBoundingClientRect().top>innerHeight){el.classList.add('pre');io.observe(el);}});}
var links=[].slice.call(d.querySelectorAll('[data-spy] a[href^="#"]'));
if(links.length&&'IntersectionObserver' in window){
var map={};links.forEach(function(a){map[a.getAttribute('href').slice(1)]=a;});
var so=new IntersectionObserver(function(es){es.forEach(function(en){var a=map[en.target.id];if(a&&en.isIntersecting){links.forEach(function(x){x.removeAttribute('aria-current');});a.setAttribute('aria-current','true');}});},{rootMargin:'-30% 0px -60% 0px'});
Object.keys(map).forEach(function(id){var s=d.getElementById(id);if(s){so.observe(s);}});}
var pg=d.getElementById('progress');
if(pg){var upd=function(){var h=r.scrollHeight-innerHeight;pg.style.width=(h>0?Math.min(100,scrollY/h*100):0)+'%';};addEventListener('scroll',upd,{passive:true});upd();}
var q=d.getElementById('q'),items=[].slice.call(d.querySelectorAll('[data-search]')),nr=d.getElementById('noresult');
if(q&&items.length){q.addEventListener('input',function(){var v=(q.value||'').trim().toLowerCase(),n=0;items.forEach(function(it){var ok=!v||it.getAttribute('data-search').indexOf(v)>-1;it.hidden=!ok;if(ok){n++;}});if(nr){nr.hidden=n>0;}});}
var so2=d.getElementById('sort');
if(so2){so2.addEventListener('change',function(){var g=d.querySelector('.grid[data-sortable]');if(!g){return;}var cards=[].slice.call(g.children),m=so2.value;cards.sort(function(a,b){var pa=+a.getAttribute('data-price')||0,pb=+b.getAttribute('data-price')||0,oa=+a.getAttribute('data-i'),ob=+b.getAttribute('data-i');return m==='lo'?pa-pb:(m==='hi'?pb-pa:oa-ob);});cards.forEach(function(c){g.appendChild(c);});});}
[].forEach.call(d.querySelectorAll('.copy'),function(b){b.addEventListener('click',function(){var pre=b.parentNode.querySelector('pre');if(!pre||!navigator.clipboard){return;}navigator.clipboard.writeText(pre.textContent).then(function(){var o=b.textContent;b.textContent='✓';setTimeout(function(){b.textContent=o;},1500);});});});
})();
"""

_FA_DIGITS = str.maketrans("۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩", "01234567890123456789")


def _price_num(s):
    digits = re.sub(r"\D", "", (s or "").translate(_FA_DIGITS))
    return int(digits) if digits else 0


def optimize_image(data, ext, w, h):
    """بهینه‌سازی و حذف متادیتا (EXIF/GPS) در صورت نصب بودن Pillow؛ در غیر این صورت فقط EXIF جی‌پگ حذف می‌شود"""
    had_exif = (ext == ".jpg" and b"Exif\x00\x00" in data[:65536]) or (ext == ".png" and b"eXIf" in data[:65536])
    try:
        from PIL import Image
        import io
        if ext in (".gif", ".avif"):
            return data, ext, w, h, had_exif
        im = Image.open(io.BytesIO(data))
        if getattr(im, "is_animated", False):
            return data, ext, w, h, had_exif
        im.load()
        if im.width > 1600:
            ratio = 1600 / im.width
            im = im.resize((1600, max(1, int(im.height * ratio))), Image.LANCZOS)
        if im.mode not in ("RGB", "RGBA"):
            im = im.convert("RGBA" if "A" in im.mode or im.mode == "P" else "RGB")
        buf = io.BytesIO()
        im.save(buf, "WEBP", quality=82, method=4)
        out = buf.getvalue()
        if len(out) < len(data) or had_exif or im.width != w:
            return out, ".webp", im.width, im.height, had_exif
    except Exception:
        pass
    if ext == ".jpg" and had_exif:
        try:   # حذف قطعهٔ APP1 (EXIF) به‌صورت دستی
            out, i = bytearray(data[:2]), 2
            while i + 4 <= len(data) and data[i] == 0xFF:
                m = data[i + 1]
                if m == 0xDA:
                    break
                ln = struct.unpack(">H", data[i + 2:i + 4])[0]
                if m != 0xE1:
                    out += data[i:i + 2 + ln]
                i += 2 + ln
            out += data[i:]
            return bytes(out), ext, w, h, True
        except Exception:
            pass
    return data, ext, w, h, had_exif


class SiteRebuilder:
    """ساخت نسخهٔ جدید، امن و متناسب با نوع سایت + گزارش مشکلات و راه‌حل‌ها"""

    def __init__(self, g, base_dir):
        self.g = g
        self.cfg = g.cfg
        self.base_dir = base_dir
        self.out = os.path.join(base_dir, "improved_site")
        self.imgs = {}
        self.img_stats = {"orig": 0, "new": 0, "exif": 0, "count": 0}
        self.alt_generated = 0
        self.hero_src = None
        self.files = []

    # ── ساخت ──
    def build(self):
        g = self.g
        for sub in ("assets/img", "css", "js"):
            os.makedirs(os.path.join(self.out, *sub.split("/")), exist_ok=True)
        if g.content is not None:
            self.c, (self.kind, self.conf, self.why) = g.content, (g.site_kind, g.site_conf, g.site_why)
        else:
            self.c = SiteContent(g).build()
            self.kind, self.conf, self.why = self.c.classify()
        self.layout = TYPE_LAYOUT[self.kind]
        self.t = UI[self.c.ui]
        self._palette()
        self._images()
        self._write_static_assets()
        self.html = self._render()
        self._write("index.html", self.html)
        self._write("404.html", self._render_404())
        self._write_security_files()
        self._self_audit()
        self._write_reports()
        return self

    def _write(self, rel, text, binary=False):
        p = os.path.join(self.out, *rel.split("/"))
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "wb" if binary else "w", **({} if binary else {"encoding": "utf-8", "newline": "\n"})) as f:
            f.write(text)
        self.files.append(rel)

    # ── رنگ برند ──
    def _palette(self):
        g = self.g
        counter = Counter()
        soup = g.soup
        for name in ("theme-color", "msapplication-TileColor"):
            m = soup.find("meta", attrs={"name": name}) if soup else None
            if m and m.get("content"):
                collect_colors(m["content"], counter, 40)
        for st in (soup.find_all("style") if soup else []):
            collect_colors(st.string or "", counter, 1)
        css_urls = g.assets.get("css", [])[:4]
        if css_urls:
            with cf.ThreadPoolExecutor(max_workers=4) as ex:
                for res in ex.map(g._fetch_bytes, css_urls):
                    if res:
                        text = g._decode(res[0][:400_000], res[1])
                        collect_colors(text, counter, 1)
                        for m in re.finditer(r"--(?:primary|accent|brand|main|theme)[\w-]*\s*:\s*(#[0-9a-fA-F]{3,6})", text):
                            collect_colors(m.group(1), counter, 30)
        brand = pick_brand_color(counter)
        self.brand_from_site = bool(brand)
        base = brand or TYPE_DEFAULT_ACCENT[self.kind]
        self.base_color = base
        self.acc_l = tune_accent(base, "#ffffff")
        self.acc_d = tune_accent(base, "#0b1118")

    # ── تصاویر ──
    def _images(self):
        g, c = self.g, self.c
        urls = []

        def add(u):
            if u and u not in urls:
                urls.append(u)

        og = g.soup.find("meta", attrs={"property": "og:image"}) if g.soup else None
        og_url = urljoin(g.base_url, og["content"]) if og and og.get("content") else None
        add(og_url)
        for s in c.sections:
            for b in s["blocks"]:
                if b["k"] == "img":
                    add(b["src"])
                elif b["k"] == "cards":
                    for it in b["items"]:
                        add(it.get("img"))
        urls = [u for u in urls if u.startswith(("http://", "https://"))][:self.cfg.__dict__.get("max_site_images", 40)]
        if not urls:
            return
        with cf.ThreadPoolExecutor(max_workers=min(8, self.cfg.workers)) as ex:
            results = list(ex.map(g._fetch_bytes, urls))
        for u, res in zip(urls, results):
            if not res:
                continue
            data = res[0]
            info = image_info(data)
            if not info:
                continue
            ext, w, h = info
            if w and h and w < 48 and h < 48:
                continue
            new, ext2, w2, h2, exif = optimize_image(data, ext, w, h)
            name = hashlib.sha1(new).hexdigest()[:12] + ext2
            self._write("assets/img/" + name, new, binary=True)
            self.imgs[u] = {"path": "assets/img/" + name, "w": w2, "h": h2}
            self.img_stats["orig"] += len(data)
            self.img_stats["new"] += len(new)
            self.img_stats["exif"] += 1 if exif else 0
            self.img_stats["count"] += 1
        # تصویر اصلی (hero)
        if og_url and og_url in self.imgs and self.imgs[og_url]["w"] >= 300:
            self.hero_src = og_url
        else:
            for s in c.sections:
                for b in s["blocks"]:
                    if b["k"] == "img" and b["src"] in self.imgs and self.imgs[b["src"]]["w"] >= 400 and not self.hero_src:
                        self.hero_src = b["src"]
        if self.layout in ("catalog", "docs"):
            self.hero_src = None

    # ── استاتیک‌ها (CSS/JS با SRI) ──
    def _vars(self, dark):
        acc = self.acc_d if dark else self.acc_l
        r, g_, b = _hex_to_rgb(acc)
        base = ("--bg:#0b1118;--surface:#111a24;--surface2:#182433;--text:#e8eef5;--muted:#9fb0c3;--line:#223245;"
                "--shadow:0 1px 2px rgba(0,0,0,.4),0 12px 32px rgba(0,0,0,.35);") if dark else (
                "--bg:#ffffff;--surface:#f6f8fb;--surface2:#edf1f6;--text:#0f1720;--muted:#4b5a6b;--line:#e2e8f0;"
                "--shadow:0 1px 2px rgba(15,23,32,.06),0 10px 28px rgba(15,23,32,.08);")
        on = on_color(acc)
        hh, ll, ss = colorsys.rgb_to_hls(r / 255, g_ / 255, b / 255)
        ll2 = max(0.0, ll - 0.1) if on == "#ffffff" else min(1.0, ll + 0.1)
        acc2 = _rgb_to_hex([x * 255 for x in colorsys.hls_to_rgb((hh + 0.04) % 1, ll2, ss)])
        return f"{base}--accent:{acc};--accent2:{acc2};--on-accent:{on};--accent-soft:rgba({r},{g_},{b},{.16 if dark else .10});"

    def _write_static_assets(self):
        c = self.c
        sans = '"Vazirmatn","Noto Sans Arabic","Segoe UI",Tahoma,system-ui,-apple-system,"Helvetica Neue",Arial,sans-serif' if c.rtl \
            else 'system-ui,-apple-system,"Segoe UI",Roboto,"Helvetica Neue",Arial,sans-serif'
        serif = 'Georgia,"Times New Roman",serif'
        body_font = serif if (self.layout == "editorial" and not c.rtl) else sans
        width = {"docs": "76rem", "catalog": "76rem", "editorial": "64rem"}.get(self.layout, "70rem")
        css = (CSS_TEMPLATE.replace("__W__", width).replace("__R__", LAYOUT_RADIUS[self.layout]).replace("__M__", "70ch")
               .replace("__FONTD__", sans).replace("__FONT__", body_font)
               .replace("__LIGHT__", self._vars(False)).replace("__DARK__", self._vars(True)))
        css = re.sub(r"\n\s*", "\n", css).strip() + "\n"
        self._write("css/style.css", css)
        self._write("js/app.js", JS_SOURCE)

        def sri(s):
            return "sha384-" + base64.b64encode(hashlib.sha384(s.encode("utf-8")).digest()).decode()
        self.css_sri, self.js_sri = sri(css), sri(JS_SOURCE)
        self.css_bytes, self.js_bytes = len(css.encode()), len(JS_SOURCE.encode())

    # ── رندر ──
    def _e(self, s):
        return htmllib.escape(str(s), quote=True)

    def _img(self, url, alt, lazy=True, cls=""):
        info = self.imgs.get(url)
        if not info:
            return ""
        if not alt:
            alt = self.c.page_title
            self.alt_generated += 1
        dims = f' width="{info["w"]}" height="{info["h"]}"' if info["w"] and info["h"] else ""
        loading = ' loading="lazy" decoding="async"' if lazy else ' fetchpriority="high"'
        c = f' class="{cls}"' if cls else ""
        return f'<img src="{info["path"]}" alt="{self._e(alt)}"{dims}{loading}{c}>'

    def _blocks(self, blocks, titled, sec_title):
        e, out = self._e, []
        sub_tag = "h3" if titled else "h2"
        imgs = [b for b in blocks if b["k"] == "img" and b["src"] in self.imgs]
        textual = [b for b in blocks if b["k"] in ("p", "list")]
        gallery = len(imgs) >= 3 and len(textual) <= 1
        gallery_done = False
        for b in blocks:
            k = b["k"]
            if k == "p":
                out.append(f"<p>{b['h']}</p>")
            elif k == "sub":
                out.append(f"<{sub_tag}>{e(b['t'])}</{sub_tag}>")
            elif k == "list":
                out.append(self._list(b))
            elif k == "quote":
                out.append(f"<blockquote>{b['h']}</blockquote>")
            elif k == "code":
                out.append(f'<div class="code"><button class="copy" type="button" aria-label="{e(self.t["copy"])}">{e(self.t["copy"])}</button>'
                           f'<pre tabindex="0"><code>{e(b["t"])}</code></pre></div>')
            elif k == "table":
                rows = b["rows"]
                head = rows[0] if rows[0]["head"] else None
                body = rows[1:] if head else rows
                th = "<thead><tr>" + "".join(f'<th scope="col">{e(x)}</th>' for x in head["cells"]) + "</tr></thead>" if head else ""
                tb = "".join("<tr>" + "".join(f"<td>{e(x)}</td>" for x in r["cells"]) + "</tr>" for r in body)
                out.append(f'<div class="table-wrap" role="region" tabindex="0" aria-label="{e(self.t["table"])}"><table>{th}<tbody>{tb}</tbody></table></div>')
            elif k == "cards":
                out.append(self._cards(b["items"], titled))
            elif k == "img":
                if b["src"] not in self.imgs:
                    continue
                if gallery:
                    if not gallery_done:
                        gallery_done = True
                        figs = "".join(f'<figure class="fig">{self._img(i["src"], i["alt"] or i["cap"] or sec_title)}</figure>' for i in imgs[:24])
                        out.append(f'<div class="gallery">{figs}</div>')
                    continue
                cap = f"<figcaption>{e(b['cap'])}</figcaption>" if b.get("cap") else ""
                out.append(f'<figure class="fig">{self._img(b["src"], b["alt"] or b["cap"] or sec_title)}{cap}</figure>')
        return "\n".join(out), gallery

    def _list(self, b):
        e = self._e
        items = b["items"]
        priced = [it for it in items if PRICE_RE.search(it["t"])]
        if len(priced) >= max(2, len(items) // 2):
            rows = []
            for it in items:
                m = PRICE_RE.search(it["t"])
                if m:
                    name = it["t"][:m.start()].strip(" -–—:.…·|") or it["t"]
                    rows.append(f'<li><span>{e(name)}</span><span class="dots" aria-hidden="true"></span><span class="price">{e(m.group(0).strip())}</span></li>')
                else:
                    rows.append(f"<li><span>{e(it['t'])}</span></li>")
            return '<ul class="menu">' + "".join(rows) + "</ul>"
        avg = sum(len(it["t"]) for it in items) / max(1, len(items))
        if len(items) >= 4 and avg < 48 and not b["ordered"] and self.layout in ("portfolio", "corporate", "landing", "general"):
            return '<ul class="chips">' + "".join(f"<li>{it['h']}</li>" for it in items) + "</ul>"
        tag = "ol" if b["ordered"] else "ul"
        return f"<{tag}>" + "".join(f"<li>{it['h']}</li>" for it in items) + f"</{tag}>"

    def _cards(self, items, titled):
        e, t = self._e, self.t
        tag = "h3" if titled else "h2"
        sortable = sum(1 for i in items if i.get("price")) >= 3
        cards = []
        for n, it in enumerate(items):
            search = e((it["title"] + " " + it["text"]).lower())
            img = self._img(it.get("img"), it.get("alt") or it["title"])
            price = f'<span class="price">{e(it["price"])}</span>' if it.get("price") else ""
            txt = f"<p>{e(it['text'])}</p>" if it.get("text") else ""
            link = ""
            if it.get("href") and it["href"].startswith("http") and it["href"] not in self.g.links.get("broken", []):
                link = f'<a class="go" href="{e(it["href"])}" target="_blank" rel="noopener noreferrer">{e(t["view"])} ↗</a>'
            attrs = f' data-search="{search}" data-i="{n}"' + (f' data-price="{_price_num(it.get("price"))}"' if sortable else "")
            cards.append(f'<article class="card"{attrs}>{img}<div class="card-body"><{tag}>{e(it["title"])}</{tag}>{price}{txt}{link}</div></article>')
        return f'<div class="grid"{" data-sortable" if sortable else ""}>' + "".join(cards) + "</div>"

    def _section(self, s, wrapped=True):
        e = self._e
        titled = bool(s["title"])
        body, is_gallery = self._blocks(s["blocks"], titled, s["title"] or self.c.page_title)
        has_cards = any(b["k"] == "cards" for b in s["blocks"])
        inner_cls = "" if (has_cards or is_gallery) else ' class="prose"'
        head = f'<h2 id="h-{e(s["id"])}">{e(s["title"])}</h2>' if titled else ""
        sid = f' id="{e(s["id"])}"' if titled else ""
        label = f' aria-labelledby="h-{e(s["id"])}"' if titled else ""
        content = f'{head}<div{inner_cls}>{body}</div>'
        if wrapped:
            content = f'<div class="wrap">{content}</div>'
        return f'<section class="sec reveal{" sec-intro" if not titled else ""}"{sid}{label}>{content}</section>'

    def _jsonld(self):
        c, kind = self.c, self.kind
        d = {"@context": "https://schema.org"}
        socials = list(self.g.contacts.get("social", {}).values())[:8]
        emails, phones = self.g.contacts.get("emails", []), self.g.contacts.get("phones", [])
        desc = self._description()
        if kind == "blog":
            d.update({"@type": "Article", "headline": c.page_title[:110], "inLanguage": c.lang, "description": desc})
            if c.author:
                d["author"] = {"@type": "Person", "name": c.author}
            if c.date:
                d["datePublished"] = c.date
        elif kind == "docs":
            d.update({"@type": "TechArticle", "headline": c.page_title[:110], "inLanguage": c.lang, "description": desc})
        elif kind == "ecommerce":
            names = [i["title"] for s in c.sections for b in s["blocks"] if b["k"] == "cards" for i in b["items"]][:20]
            d.update({"@type": "ItemList", "name": c.page_title, "itemListElement": [{"@type": "ListItem", "position": n + 1, "name": x} for n, x in enumerate(names)]})
        elif kind == "portfolio":
            d.update({"@type": "Person", "name": c.site_name or c.page_title, "description": desc})
            if socials:
                d["sameAs"] = socials
        elif kind == "restaurant":
            d.update({"@type": "Restaurant", "name": c.site_name or c.page_title, "description": desc})
            if phones:
                d["telephone"] = phones[0]
        elif kind in ("business", "education"):
            d.update({"@type": "Organization", "name": c.site_name or c.page_title, "description": desc})
            if emails:
                d["email"] = emails[0]
            if phones:
                d["telephone"] = phones[0]
            if socials:
                d["sameAs"] = socials
        else:
            d.update({"@type": "WebSite", "name": c.site_name or c.page_title, "inLanguage": c.lang, "description": desc})
        if self.cfg.site_url:
            d["url"] = self.cfg.site_url
        return json.dumps(d, ensure_ascii=False).replace("</", "<\\/")

    def _description(self):
        c = self.c
        cands = [x for x in (c.description, c.lead_text) if x]
        best = next((x for x in cands if 70 <= len(x) <= 170), None) or (max(cands, key=len) if cands else c.page_title)
        if len(best) > 160:
            best = best[:157].rsplit(" ", 1)[0] + "…"
        return best

    def _title(self):
        c = self.c
        t = c.page_title
        if c.site_name and c.site_name.lower() not in t.lower():
            t = f"{t} | {c.site_name}"
        return t if len(t) <= 65 else t[:62].rsplit(" ", 1)[0] + "…"

    def _render(self):
        g, c, t, e = self.g, self.c, self.t, self._e
        rtl = c.rtl
        titled = [s for s in c.sections if s["title"]]
        contacts = g.contacts
        has_contact = bool(contacts["emails"] or contacts["phones"] or g.forms)
        use_toc = self.layout in ("editorial", "docs") and len(titled) >= 3

        # منو
        nav_secs = titled[:6]
        nav = "".join(f'<a href="#{e(s["id"])}">{e(s["title"][:26])}</a>' for s in nav_secs)
        if has_contact or contacts["social"]:
            nav += f'<a href="#contact">{e(t["contact"])}</a>'
        spy = "" if use_toc else " data-spy"
        initial = e((c.site_name or c.page_title or "؟")[:1].upper())

        # hero
        emails = contacts["emails"]
        primary = (f'<a class="btn" href="mailto:{e(emails[0])}">{e(t["contact"])}</a>' if emails and re.fullmatch(r"[^\s@<>\"']+@[^\s@<>\"']+", emails[0])
                   else f'<a class="btn" href="{e(g.final_url)}" target="_blank" rel="noopener noreferrer">{e(t["orig"])} ↗</a>')
        secondary = (f'<a class="btn ghost" href="#{e(titled[0]["id"])}">{e(t["more"])} ↓</a>' if titled else "")
        eyebrow = ""
        if self.layout in ("portfolio", "corporate", "landing", "menu", "general") and c.site_name and c.site_name != c.page_title:
            eyebrow = f'<span class="eyebrow">{e(c.site_name)}</span>'
        meta = ""
        if self.layout == "editorial":
            bits = []
            if c.author:
                bits.append(e(c.author))
            if c.date:
                bits.append(e(c.date))
            words = c.stats["words"]
            if words:
                bits.append(f"{max(1, round(words / 200))} {e(t['read'])}")
            spans = " · ".join("<span>" + b + "</span>" for b in bits)
            meta = '<div class="meta">' + spans + "</div>" if bits else ""
        hero_img = self._img(self.hero_src, c.page_title, lazy=False) if self.hero_src else ""
        band = " hero--band" if self.layout in ("corporate", "landing") else ""
        media = f'<div class="hero-media">{hero_img}</div>' if hero_img else ""
        lead = f'<p class="lead">{c.lead_html}</p>' if c.lead_html else ""
        hero = (f'<header class="hero hero--{self.layout}{band}"><div class="wrap hero-grid{" has-media" if hero_img else ""}">'
                f'<div>{eyebrow}<h1>{e(c.page_title)}</h1>{meta}{lead}<div class="cta">{primary}{secondary}</div></div>{media}</div></header>')

        # توضیح: وقتی محتوا استخراج نشده
        body_sections = [s for s in c.sections if s["blocks"]]
        toolbar = ""
        if self.layout == "catalog" and any(b["k"] == "cards" for s in c.sections for b in s["blocks"]):
            sort_opts = ""
            if c.stats["prices"] >= 3:
                sort_opts = (f'<label class="sr" for="sort" hidden></label><select id="sort" aria-label="{e(t["sort"])}">'
                             f'<option value="">{e(t["sort_def"])}</option><option value="lo">{e(t["sort_lo"])}</option><option value="hi">{e(t["sort_hi"])}</option></select>')
            toolbar = (f'<div class="wrap toolbar" role="search"><input id="q" type="search" placeholder="{e(t["search"])}" aria-label="{e(t["search"])}" autocomplete="off">{sort_opts}</div>'
                       f'<p class="wrap" id="noresult" hidden>{e(t["noresult"])}</p>')

        sections_html = ""
        if use_toc:
            toc = "".join(f'<li><a href="#{e(s["id"])}">{e(s["title"])}</a></li>' for s in titled)
            aside = f'<nav class="toc" aria-label="{e(t["toc"])}" data-spy><p class="toc-title">{e(t["toc"])}</p><ol>{toc}</ol></nav>'
            inner = "\n".join(self._section(s, wrapped=False) for s in body_sections)
            sections_html = f'<div class="wrap with-toc">{aside}<div>{inner}</div></div>'
        else:
            sections_html = "\n".join(self._section(s) for s in body_sections)
        if not body_sections:
            sections_html = f'<section class="sec"><div class="wrap prose"><p>{e(t["empty"])}</p></div></section>'

        # صفحه‌های دیگر
        others = []
        for r in g.crawl_results[1:13]:
            if r.get("status") and r["status"] < 400 and r.get("title"):
                others.append((r["title"], r["url"]))
        if not others:
            others = [(n["t"], n["href"]) for n in c.nav_items if n["href"] not in g.links.get("broken", [])][:12]
        explore = ""
        if others:
            lis = "".join(f'<li><a href="{e(u)}" target="_blank" rel="noopener noreferrer">{e(tt[:50])} ↗</a></li>' for tt, u in others)
            explore = f'<section class="sec reveal" id="explore"><div class="wrap"><h2>{e(t["others"])}</h2><ul class="explore">{lis}</ul></div></section>'

        # تماس
        contact_html = ""
        if has_contact or contacts["social"]:
            items = []
            for m in emails[:3]:
                if re.fullmatch(r"[^\s@<>\"']+@[^\s@<>\"']+", m):
                    items.append(f'<li><a href="mailto:{e(m)}">{e(m)}</a></li>')
            for p in contacts["phones"][:3]:
                if re.fullmatch(r"[+\d][\d\s\-]{5,18}", p):
                    tel_digits = re.sub(r"[^+0-9]", "", p)
                    items.append(f'<li><a href="tel:{e(tel_digits)}" dir="ltr">{e(p)}</a></li>')
            soc = "".join(f'<li><a href="{e(u)}" target="_blank" rel="noopener noreferrer">{e(n)} ↗</a></li>'
                          for n, u in list(contacts["social"].items())[:8] if u.startswith("http"))
            note = f"<p>{e(t['formnote'])}</p>" if g.forms else ""
            contact_html = (f'<section class="sec reveal" id="contact" aria-labelledby="h-contact"><div class="wrap"><h2 id="h-contact">{e(t["contact"])}</h2>{note}'
                            f'<ul class="chips">{"".join(items)}</ul>{"<ul class=chips>" + soc + "</ul>" if soc else ""}</div></section>')

        footer = (f'<footer class="site-footer"><div class="wrap"><div class="foot">'
                  f'<div><h2>{e(c.site_name or c.page_title)}</h2><p>{e(t["notrack"])}</p></div>'
                  f'<div><h2>{e(t["orig"])}</h2><ul><li><a href="{e(g.final_url)}" target="_blank" rel="noopener noreferrer">{e(norm_host(g.domain))} ↗</a></li></ul></div></div>'
                  f'<p class="fine">{e(t["source"])} {e(norm_host(g.domain))} · {datetime.now().strftime("%Y-%m-%d")} · {e(t["by"])}</p></div></footer>')

        robots = "index,follow" if self.cfg.index else "noindex,nofollow"
        canonical = f'<link rel="canonical" href="{e(self.cfg.site_url)}">' if self.cfg.site_url else ""
        ogurl = f'<meta property="og:url" content="{e(self.cfg.site_url)}">' if self.cfg.site_url else ""
        desc = self._description()
        title = self._title()
        fav_svg = (f"<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 64 64'><rect width='64' height='64' rx='16' fill='{self.acc_l}'/>"
                   f"<text x='32' y='44' font-size='34' text-anchor='middle' fill='{on_color(self.acc_l)}' font-family='sans-serif' font-weight='700'>{htmllib.escape(initial)}</text></svg>")
        fav = "data:image/svg+xml," + quote(fav_svg)
        og_image = ""
        progress = '<div class="progress" id="progress" aria-hidden="true"></div>' if self.layout == "editorial" else ""
        theme_btn = f'<button class="icon-btn" id="theme-toggle" type="button" aria-label="{e(t["theme"])}" aria-pressed="false">◐</button>'
        menu_btn = f'<button class="icon-btn" id="menu-toggle" type="button" aria-label="{e(t["menu"])}" aria-expanded="false" aria-controls="site-nav">☰</button>'

        return f"""<!DOCTYPE html>
<html lang="{e(c.lang)}" dir="{'rtl' if rtl else 'ltr'}">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="{e(CSP_META)}">
<meta name="referrer" content="strict-origin-when-cross-origin">
<title>{e(title)}</title>
<meta name="description" content="{e(desc)}">
<meta name="robots" content="{robots}">
<meta name="color-scheme" content="light dark">
<meta name="theme-color" content="{self.acc_l}" media="(prefers-color-scheme: light)">
<meta name="theme-color" content="#0b1118" media="(prefers-color-scheme: dark)">
<meta property="og:type" content="{'article' if self.kind == 'blog' else 'website'}">
<meta property="og:title" content="{e(title)}">
<meta property="og:description" content="{e(desc)}">
<meta property="og:locale" content="{e(c.lang)}">
{ogurl}{og_image}<meta name="twitter:card" content="summary">
{canonical}
<link rel="icon" href="{e(fav)}">
<link rel="stylesheet" href="css/style.css" integrity="{self.css_sri}">
<script type="application/ld+json">{self._jsonld()}</script>
<script src="js/app.js" defer integrity="{self.js_sri}"></script>
</head>
<body id="top" class="layout-{self.layout}">
<a class="skip" href="#main">{e(t["skip"])}</a>
{progress}
<div class="site-header"><div class="wrap bar"><a class="brand" href="#top"><i aria-hidden="true">{initial}</i><span>{e((c.site_name or c.page_title)[:32])}</span></a>
<nav class="nav" id="site-nav" aria-label="{e(t["menu"])}"{spy}>{nav}</nav>{theme_btn}{menu_btn}</div></div>
<main id="main">
{hero}
{toolbar}
{sections_html}
{explore}
{contact_html}
</main>
{footer}
</body>
</html>
"""

    def _render_404(self):
        e, t = self._e, self.t
        return (f'<!DOCTYPE html><html lang="{e(self.c.lang)}" dir="{"rtl" if self.c.rtl else "ltr"}"><head><meta charset="utf-8">'
                f'<meta name="viewport" content="width=device-width, initial-scale=1"><meta http-equiv="Content-Security-Policy" content="{e(CSP_META)}">'
                f'<meta name="robots" content="noindex"><title>404</title><link rel="stylesheet" href="/css/style.css" integrity="{self.css_sri}"></head>'
                f'<body class="layout-{self.layout}"><main id="main" class="hero"><div class="wrap"><h1>404</h1><p class="lead">'
                f'{"صفحه‌ای که دنبالش بودید پیدا نشد." if self.c.rtl else "The page you were looking for was not found."}</p>'
                f'<a class="btn" href="/">{"بازگشت به خانه" if self.c.rtl else "Back home"}</a></div></main></body></html>')

    # ── فایل‌های امنیتی و استقرار ──
    def _write_security_files(self):
        noindex = not self.cfg.index
        site = (self.cfg.site_url or "").rstrip("/")
        hdr = [("Strict-Transport-Security", "max-age=31536000; includeSubDomains"), ("Content-Security-Policy", CSP_HEADER),
               ("X-Frame-Options", "DENY"), ("X-Content-Type-Options", "nosniff"),
               ("Referrer-Policy", "strict-origin-when-cross-origin"), ("Permissions-Policy", PERMISSIONS),
               ("Cross-Origin-Opener-Policy", "same-origin"), ("Cross-Origin-Resource-Policy", "same-origin")]
        if noindex:
            hdr.append(("X-Robots-Tag", "noindex, nofollow"))
        self.headers_present = {k.lower(): v for k, v in hdr}
        self._write("_headers", "/*\n" + "\n".join(f"  {k}: {v}" for k, v in hdr) + "\n/assets/*\n  Cache-Control: public, max-age=31536000, immutable\n/css/*\n  Cache-Control: public, max-age=31536000, immutable\n/js/*\n  Cache-Control: public, max-age=31536000, immutable\n")
        self._write(".htaccess", (
            "# Apache — نیازمند mod_headers و mod_rewrite\nOptions -Indexes\nServerSignature Off\n"
            "<IfModule mod_rewrite.c>\n  RewriteEngine On\n  RewriteCond %{HTTPS} !=on\n  RewriteRule ^ https://%{HTTP_HOST}%{REQUEST_URI} [L,R=301]\n</IfModule>\n"
            "<IfModule mod_headers.c>\n" + "\n".join(f'  Header always set {k} "{v}"' for k, v in hdr) + "\n  Header always unset X-Powered-By\n</IfModule>\n"
            "ErrorDocument 404 /404.html\n"))
        self._write("nginx.conf.example", (
            "# بخش server{} را در پیکربندی nginx خود قرار دهید\nserver_tokens off;\nadd_header_dummy off;\n".replace("add_header_dummy off;\n", "")
            + "\n".join(f'add_header {k} "{v}" always;' for k, v in hdr)
            + "\nerror_page 404 /404.html;\nlocation ~ /\\. { deny all; }\nlocation / { try_files $uri $uri/ =404; }\n"))
        self._write("robots.txt", ("User-agent: *\nAllow: /\n" + (f"Sitemap: {site}/sitemap.xml\n" if site else "")) if self.cfg.index else "User-agent: *\nDisallow: /\n")
        if site and self.cfg.index:
            self._write("sitemap.xml", f'<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9"><url><loc>{htmllib.escape(site)}/</loc><lastmod>{datetime.now().strftime("%Y-%m-%d")}</lastmod></url></urlset>\n')

    # ── خودبازرسی ──
    def _self_audit(self):
        g = self.g
        https_before = urlparse(g.final_url).scheme == "https"
        hb = dict(g.response.headers) if g.response is not None else {}
        self.sec_before = audit_security(g.soup, g.final_url, hb, g.set_cookies, g.ssl, https_before)
        self.a11y_before = audit_a11y(g.soup)
        self.perf_stats_before, self.perf_before = audit_perf(g.soup, len(g.raw_bytes), g.final_url)

        soup = BeautifulSoup(self.html, PARSER)
        fake_url = self.cfg.site_url or "https://example.com/"
        self.sec_after = audit_security(soup, fake_url, self.headers_present, [], {}, True)
        self.a11y_after = audit_a11y(soup)
        self.perf_stats_after, self.perf_after = audit_perf(soup, len(self.html.encode()), fake_url)
        n_img = self.img_stats["count"]
        self.perf_stats_after.update(css=1, js=1, requests=2 + n_img,
                                     html_bytes=len(self.html.encode()) + self.css_bytes + self.js_bytes)

        tmp = WebGrabberPro(fake_url, settings=self.cfg)
        tmp.html, tmp.soup, tmp.final_url, tmp.base_url = self.html, soup, fake_url, fake_url
        tmp.domain = urlparse(fake_url).netloc
        tmp.security = {"HTTPS": True}
        tmp.extract_seo_info()
        self.seo_after, self.seo_after_score = set(tmp.seo_codes), tmp.seo_score
        self.contrast = {
            "text_light": contrast_ratio(_hex_to_rgb("#0f1720"), (255, 255, 255)),
            "accent_light": contrast_ratio(_hex_to_rgb(self.acc_l), (255, 255, 255)),
            "accent_dark": contrast_ratio(_hex_to_rgb(self.acc_d), _hex_to_rgb("#0b1118")),
            "btn_light": contrast_ratio(_hex_to_rgb(on_color(self.acc_l)), _hex_to_rgb(self.acc_l)),
            "btn_dark": contrast_ratio(_hex_to_rgb(on_color(self.acc_d)), _hex_to_rgb(self.acc_d)),
        }

    # ── گزارش مشکلات و راه‌حل‌ها ──
    def _collect_findings(self):
        g = self.g
        after_ids = {f["id"] for f in self.sec_after + self.a11y_after + self.perf_after}
        rows = []

        def push(f, still=False):
            r = dict(f)
            if f["id"] in after_ids:
                r["status"] = "manual"
                r["fix"] += " (⚠ خودبازرسی نشان داد این مورد هنوز کامل حل نشده است)"
            rows.append(r)

        for f in self.sec_before + self.a11y_before + self.perf_before:
            push(f)
        for code in g.seo_codes:
            sev, title, fix = SEO_INFO.get(code, ("low", code, ""))
            st = "manual" if code in self.seo_after else "fixed"
            if code in ("noindex",):
                st = "na"
            rows.append({"id": "seo_" + code, "cat": "seo", "sev": sev, "title": title, "detail": "", "fix": fix, "status": st})
        if not g.robots_txt:
            rows.append({"id": "seo_robots", "cat": "seo", "sev": "low", "title": "فایل robots.txt وجود ندارد", "detail": "",
                         "fix": "robots.txt ساخته شد.", "status": "fixed"})
        if not g.sitemaps:
            rows.append({"id": "seo_sitemap", "cat": "seo", "sev": "low", "title": "نقشهٔ سایت (sitemap.xml) پیدا نشد", "detail": "",
                         "fix": "با گزینه‌های `--index --site-url https://دامنه‌شما` فایل sitemap.xml ساخته می‌شود." if not (self.cfg.index and self.cfg.site_url) else "sitemap.xml ساخته شد.",
                         "status": "fixed" if (self.cfg.index and self.cfg.site_url) else "manual"})
        if g.links.get("broken"):
            ev = "؛ ".join(f"[{g.link_status.get(u) or 'بدون پاسخ'}] {u[:70]}" for u in g.links["broken"][:5])
            rows.append({"id": "c_broken", "cat": "content", "sev": "med", "title": f"{len(g.links['broken'])} لینک خراب", "detail": ev,
                         "fix": "لینک‌های خراب از نسخهٔ جدید حذف شدند (متن بدون لینک باقی ماند).", "status": "fixed"})
        if len(g.redirects) >= 2:
            rows.append({"id": "c_redirect", "cat": "content", "sev": "low", "title": f"زنجیرهٔ ریدایرکت ({len(g.redirects)} مرحله)", "detail": " → ".join(g.redirects[:4]),
                         "fix": "هر ریدایرکت اضافه سرعت را کم می‌کند؛ در سرور جدید مستقیم به آدرس نهایی بروید.", "status": "manual"})
        for w in g.warnings:
            rows.append({"id": "c_warn", "cat": "content", "sev": "med", "title": "هشدار هنگام دریافت", "detail": w, "fix": "برای استخراج کامل محتوا از `--render` استفاده کنید.", "status": "manual"})
        if g.forms:
            rows.append({"id": "c_forms", "cat": "content", "sev": "info", "title": f"{len(g.forms)} فرم در سایت اصلی", "detail": "؛ ".join(f"{f['method']} → {f['action'][:50]}" for f in g.forms[:3]),
                         "fix": "نسخهٔ ایستا نمی‌تواند فرم را پردازش کند؛ جای آن اطلاعات تماس گذاشته شد. برای فرم واقعی باید بک‌اند امن (با CSRF، اعتبارسنجی و rate-limit) اضافه شود.", "status": "manual"})
        if self.alt_generated:
            rows.append({"id": "c_alt", "cat": "a11y", "sev": "info", "title": f"{self.alt_generated} متن alt به‌صورت خودکار ساخته شد", "detail": "",
                         "fix": "متن‌های جایگزین تصاویر از عنوان بخش/صفحه ساخته شده‌اند؛ برای کیفیت بهتر آن‌ها را دستی توصیف کنید.", "status": "manual"})
        if self.img_stats["exif"]:
            rows.append({"id": "c_exif", "cat": "security", "sev": "low", "title": f"{self.img_stats['exif']} تصویر دارای متادیتا (EXIF) بود", "detail": "ممکن است شامل موقعیت GPS یا مدل دوربین باشد.",
                         "fix": "متادیتای همهٔ تصاویر در نسخهٔ جدید پاک شد.", "status": "fixed"})
        order = {"high": 0, "med": 1, "low": 2, "info": 3}
        rows.sort(key=lambda r: (r["cat"], order.get(r["sev"], 9)))
        return rows

    CAT_FA = {"security": "🔒 امنیت", "a11y": "♿ دسترس‌پذیری", "seo": "🔎 سئو", "perf": "⚡ کارایی", "content": "📄 محتوا و لینک‌ها"}

    def _write_reports(self):
        g, c = self.g, self.c
        self.rows = self._collect_findings()
        sec_b, sec_a = score_from(self.sec_before), score_from(self.sec_after)
        a_b, a_a = score_from(self.a11y_before), score_from(self.a11y_after)
        seo_b, seo_a = g.seo_score, self.seo_after_score
        pb, pa = self.perf_stats_before, self.perf_stats_after
        self.scores = {"security": (sec_b, sec_a), "a11y": (a_b, a_a), "seo": (seo_b, seo_a)}
        by_status = Counter(r["status"] for r in self.rows)
        manual = [r for r in self.rows if r["status"] == "manual"]
        deploy = [r for r in self.rows if r["status"] == "deploy"]
        reasons = "، ".join(self.why) if self.why else "—"
        layout_desc = {
            "portfolio": "هیروی بزرگ با نام و معرفی، کارت‌های پروژه، چیپ‌های مهارت و دعوت به تماس",
            "corporate": "باند رنگی برند، کارت‌های خدمات، بخش‌های خوانا و فراخوان تماس",
            "editorial": "چیدمان مقاله‌محور با عرض خط بهینهٔ خواندن، فهرست مطالب چسبان، نوار پیشرفت مطالعه و زمان مطالعه",
            "catalog": "شبکهٔ محصولات با نشان قیمت، جستجوی زنده و مرتب‌سازی بر اساس قیمت",
            "docs": "سایدبار فهرست با ردیاب بخش فعال، بلوک‌های کد با دکمهٔ کپی",
            "menu": "منوی دو‌ستونه با خط نقطه‌چین و قیمت، پالت گرم و تیترهای وسط‌چین",
            "landing": "هیروی وسط‌چین با دعوت به اقدام، شبکهٔ ویژگی‌ها و باند رنگی",
            "general": "چیدمان تمیز و عمومی با هیرو، بخش‌های بلوکی و کارت‌ها",
        }[self.layout]
        palette_note = ("رنگ اصلی از خود سایت (CSS/متا) استخراج شد" if self.brand_from_site else "رنگی در سایت اصلی پیدا نشد؛ پالت پیش‌فرض متناسب با نوع سایت انتخاب شد")
        ct = self.contrast
        compare = [
            ("امتیاز امنیت (۰–۱۰۰)", sec_b, sec_a), ("امتیاز دسترس‌پذیری (۰–۱۰۰)", a_b, a_a), ("امتیاز سئو (۰–۱۰۰)", seo_b, seo_a),
            ("اسکریپت خارجی", len([1 for f in self.sec_before if f["id"] == "third_party_js"]) and "دارد" or "ندارد", "ندارد"),
            ("تعداد درخواست‌های صفحه", pb["requests"], pa["requests"]),
            ("دامنه‌های خارجی", pb["third_party_hosts"], 0),
            ("حجم HTML (+CSS/JS)", human_size(pb["html_bytes"]), human_size(pa["html_bytes"])),
            ("اسکریپت مسدودکنندهٔ رندر", pb["render_blocking"], 0),
            ("تصاویر بدون ابعاد", pb["images_no_dims"], 0),
        ]
        if self.img_stats["count"]:
            compare.append(("حجم تصاویر", human_size(self.img_stats["orig"]), human_size(self.img_stats["new"])))

        def esc_md(x):
            return str(x).replace("|", "¦").replace("\n", " ")

        md = [f"# گزارش مشکلات و راه‌حل‌ها — {norm_host(g.domain)}", "",
              f"- آدرس بررسی‌شده: {g.final_url}", f"- تاریخ: {datetime.now().strftime('%Y-%m-%d %H:%M')}",
              f"- خروجی: پوشهٔ `improved_site/` (نسخهٔ جدید و امن) در کنار همین فایل", "",
              "## ۱. خلاصه (قبل و بعد)", "", "| معیار | سایت اصلی | نسخهٔ جدید |", "|---|---|---|"]
        md += [f"| {a} | {b} | {d} |" for a, b, d in compare]
        md += ["", "> امتیاز «بعد» با اجرای همان بازرسی‌ها روی HTML تولیدشده و با فرض اعمال فایل‌های هدر روی سرور محاسبه شده است.", "",
               f"از {len(self.rows)} مورد: ✅ {by_status['fixed']} حل‌شده، 🟡 {by_status['deploy']} حل‌شده در پیکربندی (نیازمند استقرار)، "
               f"🔶 {by_status['manual']} نیازمند اقدام شما، ℹ️ {by_status['na']} اطلاعاتی.", "",
               "## ۲. نوع سایت و دلیل طراحی اختصاصی", "",
               f"- نوع تشخیص‌داده‌شده: **{TYPE_NAMES_FA[self.kind]}** (اطمینان تقریبی {int(self.conf * 100)}٪)",
               f"- نشانه‌ها: {reasons}",
               f"- چیدمان انتخابی: {layout_desc}",
               f"- زبان و جهت: {'فارسی/راست‌به‌چپ' if c.rtl else 'چپ‌به‌راست'} با ویژگی‌های منطقی CSS",
               f"- {palette_note}: `{self.base_color}` ← برای کنتراست WCAG AA تنظیم شد (روشن `{self.acc_l}`، تاریک `{self.acc_d}`)",
               f"- کنتراست‌ها: متن/زمینه {ct['text_light']:.1f}:1، رنگ برند روی روشن {ct['accent_light']:.1f}:1، روی تاریک {ct['accent_dark']:.1f}:1، دکمه‌ها {min(ct['btn_light'], ct['btn_dark']):.1f}:1 (حداقل لازم ۴٫۵)",
               f"- بخش‌های استخراج‌شده: {max(0, len(c.sections) - 1)} بخش، {c.stats['paragraphs']} پاراگراف، {c.stats['cards']} کارت، {self.img_stats['count']} تصویر", "",
               "## ۳. فهرست مشکلات و راه‌حل‌ها", ""]
        for cat in ("security", "a11y", "seo", "perf", "content"):
            rs = [r for r in self.rows if r["cat"] == cat]
            if not rs:
                continue
            md += [f"### {self.CAT_FA[cat]}", "", "| اهمیت | مشکل در سایت اصلی | شواهد | راه‌حل در نسخهٔ جدید | وضعیت |", "|---|---|---|---|---|"]
            md += [f"| {SEV_FA[r['sev']]} | {esc_md(r['title'])} | {esc_md(r['detail'])} | {esc_md(r['fix'])} | {STATUS_FA[r['status']]} |" for r in rs]
            md.append("")
        md += ["## ۴. کارهایی که باید خودتان انجام دهید", ""]
        todo = []
        if deploy:
            todo.append("**استقرار پیکربندی امنیتی:** فایل مناسب سرور خود را اعمال کنید (`_headers` برای Netlify/Cloudflare Pages، `.htaccess` برای Apache، `nginx.conf.example` برای nginx) و HTTPS را فعال کنید. بدون این مرحله هدرهای امنیتی ارسال نمی‌شوند.")
        todo += [f"{r['title']} — {r['fix']}" for r in manual[:12]]
        if not self.cfg.index:
            todo.append("نسخهٔ جدید عمداً `noindex` است. پس از بازبینی و انتشار روی دامنهٔ خودتان، با `--index --site-url https://دامنه‌شما` دوباره بسازید تا canonical، sitemap و ایندکس فعال شود.")
        todo.append("پیش از انتشار مطمئن شوید که حق استفاده از متن و تصاویر را دارید (این ابزار فقط محتوای عمومی صفحه را بازچینی می‌کند).")
        md += [f"{i}. {t}" for i, t in enumerate(todo, 1)]
        md += ["", "## ۵. نتیجهٔ خودبازرسی نسخهٔ جدید", ""]
        rem = [f for f in self.sec_after + self.a11y_after + self.perf_after]
        md.append("هیچ یافتهٔ امنیتی، دسترس‌پذیری یا کارایی در نسخهٔ جدید باقی نماند ✅" if not rem else "موارد باقی‌مانده:\n" + "\n".join(f"- {r['title']}" for r in rem))
        md += ["", "## ۶. چه چیزهایی با طراحی تضمین شده‌اند", "",
               "- CSP سخت‌گیرانه: فقط منابع همان دامنه؛ بدون inline script/style، بدون iframe و بدون اتصال به دامنهٔ دیگر",
               "- SRI (SHA-384) روی CSS و JS، بدون کوکی، بدون ردیاب، بدون کتابخانهٔ شخص‌ثالث",
               "- متن‌ها همه escape شده‌اند و فقط لینک‌های http/https/mailto/tel با `rel=noopener noreferrer` مجازند",
               "- ساختار معنایی (header/nav/main/footer)، لینک پرش به محتوا، فوکوس قابل‌مشاهده، احترام به `prefers-reduced-motion`، حالت تاریک/روشن",
               "- ابعاد تصاویر و lazy-loading برای جلوگیری از پرش چیدمان؛ متادیتای تصاویر پاک شد", "",
               "## ۷. محدودیت‌ها (صادقانه)", "",
               "- خروجی یک صفحهٔ ایستا از **همین صفحه** است؛ صفحات دیگر سایت (مگر با `--crawl`) بازسازی نمی‌شوند و در پایین صفحه لینک می‌شوند.",
               "- قابلیت‌های پویا (سبد خرید، ورود، فرم، جستجوی سمت سرور، نظرات) بازتولید نمی‌شوند.",
               "- تشخیص نوع سایت و استخراج محتوا مبتنی بر الگوهای قابل‌اتکا اما تقریبی است؛ همیشه خروجی را مرور کنید.",
               "- نسخه‌های کتابخانه‌ها از نام فایل تشخیص داده می‌شوند و ممکن است دقیق نباشند.",
               "- فونت‌های وب دانلود/جاسازی نمی‌شوند؛ از فونت‌های سیستم استفاده می‌شود (اگر Vazirmatn نصب باشد از آن).", "",
               "## ۸. فایل‌ها", "", "```", "improved_site/", *[f"  {f}" for f in sorted(self.files) if not f.startswith("assets/")], f"  assets/img/ ({self.img_stats['count']} فایل)", "```"]
        self.report_md = "\n".join(md) + "\n"
        with open(os.path.join(self.base_dir, "issues_and_fixes.md"), "w", encoding="utf-8", newline="\n") as f:
            f.write(self.report_md)
        with open(os.path.join(self.base_dir, "issues_and_fixes.html"), "w", encoding="utf-8", newline="\n") as f:
            f.write(self._report_html(compare, todo))

    def _report_html(self, compare, todo):
        e, g, c = htmllib.escape, self.g, self.c
        sec_b, sec_a = self.scores["security"]

        def ring(v):
            col = "#2ecc71" if v >= 80 else "#f1c40f" if v >= 55 else "#e74c3c"
            return f'<span class="ring" data-v="{v}" style="--c:{col}">{v}</span>'

        cmp_rows = "".join(f"<tr><th>{e(str(a))}</th><td>{e(str(b))}</td><td class='after'>{e(str(d))}</td></tr>" for a, b, d in compare)
        sections = ""
        for cat in ("security", "a11y", "seo", "perf", "content"):
            rs = [r for r in self.rows if r["cat"] == cat]
            if not rs:
                continue
            trs = "".join(
                f"<tr><td><span class='sev {r['sev']}'>{SEV_FA[r['sev']]}</span></td><td><b>{e(r['title'])}</b><br><small>{e(r['detail'])}</small></td>"
                f"<td>{e(r['fix'])}</td><td class='st {r['status']}'>{e(STATUS_FA[r['status']])}</td></tr>" for r in rs)
            sections += f"<h2>{self.CAT_FA[cat]}</h2><div class='wrap'><table><tr><th>اهمیت</th><th>مشکل در سایت اصلی</th><th>راه‌حل در نسخهٔ جدید</th><th>وضعیت</th></tr>{trs}</table></div>"
        todo_html = "".join(f"<li>{e(t)}</li>" for t in todo)
        return f"""<!DOCTYPE html><html lang="fa" dir="rtl"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>مشکلات و راه‌حل‌ها — {e(norm_host(g.domain))}</title>
<style>
:root{{color-scheme:light dark;--bg:#fff;--card:#f6f8fb;--text:#0f1720;--muted:#4b5a6b;--line:#e2e8f0;--acc:{self.acc_l}}}
@media(prefers-color-scheme:dark){{:root{{--bg:#0b1118;--card:#111a24;--text:#e8eef5;--muted:#9fb0c3;--line:#223245;--acc:{self.acc_d}}}}}
body{{margin:0;font-family:Vazirmatn,Tahoma,system-ui,sans-serif;background:var(--bg);color:var(--text);line-height:1.8;padding:1rem}}
main{{max-width:68rem;margin:auto}} h1{{font-size:1.7rem}} h2{{margin-top:2.2rem;border-bottom:2px solid var(--acc);padding-bottom:.3rem}}
.wrap{{overflow-x:auto}} table{{width:100%;border-collapse:collapse;font-size:.92rem;background:var(--card);border-radius:12px}}
th,td{{padding:.65rem .8rem;border-bottom:1px solid var(--line);text-align:right;vertical-align:top}} small{{color:var(--muted)}}
.after{{font-weight:700;color:var(--acc)}} .sev{{padding:.1rem .6rem;border-radius:999px;font-size:.8rem;font-weight:700;color:#fff;background:#64748b;white-space:nowrap}}
.sev.high{{background:#c0392b}} .sev.med{{background:#b9770e}} .sev.low{{background:#2471a3}}
.hero{{display:flex;gap:1rem;flex-wrap:wrap;margin:1rem 0}} .box{{background:var(--card);border:1px solid var(--line);border-radius:14px;padding:1rem 1.3rem;min-width:11rem}}
.ring{{display:inline-grid;place-items:center;width:3.6rem;height:3.6rem;border-radius:50%;border:5px solid var(--c);font-weight:800;font-size:1.2rem}}
code{{background:var(--card);padding:.1em .4em;border-radius:6px;direction:ltr;unicode-bidi:embed}} .st{{white-space:nowrap}}
</style></head><body><main>
<h1>گزارش مشکلات و راه‌حل‌ها — {e(norm_host(g.domain))}</h1>
<p>آدرس بررسی‌شده: <code>{e(g.final_url)}</code> · تاریخ: {datetime.now().strftime('%Y-%m-%d %H:%M')}</p>
<div class="hero"><div class="box">امنیت<br>{ring(sec_b)} ← {ring(sec_a)}</div><div class="box">دسترس‌پذیری<br>{ring(self.scores['a11y'][0])} ← {ring(self.scores['a11y'][1])}</div><div class="box">سئو<br>{ring(self.scores['seo'][0])} ← {ring(self.scores['seo'][1])}</div></div>
<h2>خلاصهٔ قبل و بعد</h2><div class="wrap"><table><tr><th>معیار</th><th>سایت اصلی</th><th>نسخهٔ جدید</th></tr>{cmp_rows}</table></div>
<h2>نوع سایت و دلیل طراحی اختصاصی</h2>
<p>نوع تشخیص‌داده‌شده: <b>{e(TYPE_NAMES_FA[self.kind])}</b> (اطمینان تقریبی {int(self.conf * 100)}٪). نشانه‌ها: {e('، '.join(self.why) or '—')}.<br>
رنگ برند: <code>{e(self.base_color)}</code> {'(از خود سایت)' if self.brand_from_site else '(پیش‌فرض متناسب با نوع سایت)'} — با کنتراست AA تنظیم شد. چیدمان: <b>{e(self.layout)}</b>.</p>
{sections}
<h2>کارهایی که باید خودتان انجام دهید</h2><ol>{todo_html}</ol>
<h2>محدودیت‌ها</h2><ul><li>خروجی یک صفحهٔ ایستا از همین صفحه است؛ قابلیت‌های پویا (سبد خرید، ورود، فرم، نظرات) بازتولید نمی‌شوند.</li>
<li>تشخیص نوع سایت و استخراج محتوا تقریبی است؛ خروجی را پیش از انتشار مرور کنید.</li><li>از حق استفادهٔ خود از متن و تصاویر مطمئن شوید.</li></ul>
<p><small>جزئیات کامل‌تر: <code>issues_and_fixes.md</code></small></p></main></body></html>"""

    def summary(self):
        return {"kind": self.kind, "layout": self.layout, "scores": self.scores, "images": self.img_stats["count"],
                "dir": self.out, "remaining": len(self.sec_after + self.a11y_after + self.perf_after),
                "manual": sum(1 for r in self.rows if r["status"] == "manual"),
                "deploy": sum(1 for r in self.rows if r["status"] == "deploy"), "total": len(self.rows)}



# ═══════════════════════════════════════════════════════════════════════════
#  پروندهٔ سایت (Site Dossier)
#  قالب اختصاصی ابزار برای ارائهٔ اطلاعات سایت — مستقل از ظاهر سایت اصلی
#  خروجی: site_profile.json (ساختار نسخه‌دار) + site_profile.html (سند طراحی‌شده)
# ═══════════════════════════════════════════════════════════════════════════

PROFILE_SCHEMA = "webgrabber.site-profile/1.0"
STOPWORDS = set("""و در به از که این را با است برای آن یک هم یا تا بر هر می شود شده های ها کرد کنید کنیم
the and for are you with that this from have your not but can all our more about was will they their has its
را بود اگر نیز ولی پس چه تر ترین همه خود دارد دارند باید میشود کنند بین روی همین چند بعد قبل مورد""".split())


def _count_blocks(blocks):
    c = Counter(b["k"] for b in blocks)
    return {"paragraphs": c["p"], "lists": c["list"], "cards": sum(len(b["items"]) for b in blocks if b["k"] == "cards"),
            "images": c["img"], "code": c["code"], "tables": c["table"], "quotes": c["quote"]}


def _preview(blocks, n=150):
    for b in blocks:
        if b["k"] == "p":
            return b["t"][:n]
        if b["k"] == "cards":
            return "کارت‌ها: " + "، ".join(i["title"] for i in b["items"][:4])[:n]
        if b["k"] == "list":
            return "فهرست: " + "؛ ".join(i["t"] for i in b["items"][:3])[:n]
    return ""


def top_keywords(content, n=14):
    words = Counter()
    texts = [content.page_title, content.lead_text] + [s["title"] or "" for s in content.sections]
    for s in content.sections:
        for b in s["blocks"]:
            if b["k"] == "p":
                texts.append(b["t"])
            elif b["k"] == "cards":
                texts += [i["title"] + " " + i["text"] for i in b["items"]]
    for w in re.findall(r"[\w\u200c]{3,}", " ".join(texts).lower()):
        if w not in STOPWORDS and not w.isdigit():
            words[w] += 1
    return [{"word": w, "count": c} for w, c in words.most_common(n) if c >= 2]


def build_profile(g, accent=None):
    """ساخت ساختار دادهٔ کامل پرونده؛ منبع واحد برای JSON و HTML"""
    c = g.content
    https = urlparse(g.final_url).scheme == "https"
    hdrs = dict(g.response.headers) if g.response is not None else {}
    sec = audit_security(g.soup, g.final_url, hdrs, g.set_cookies, g.ssl, https)
    a11y = audit_a11y(g.soup)
    perf_stats, perf = audit_perf(g.soup, len(g.raw_bytes), g.final_url)
    scores = {"security": score_from(sec), "accessibility": score_from(a11y), "seo": g.seo_score}

    outline, products, menu = [], [], []
    stats = {}
    if c:
        stats = dict(c.stats)
        for i, s in enumerate(c.sections):
            cnt = _count_blocks(s["blocks"])
            outline.append({"id": s["id"] or "intro", "title": s["title"] or "مقدمه", **cnt, "preview": _preview(s["blocks"])})
            for b in s["blocks"]:
                if b["k"] == "cards":
                    products += [{"title": it["title"], "price": it.get("price"), "text": it["text"][:120], "url": it.get("href")} for it in b["items"]]
                if b["k"] == "list":
                    for it in b["items"]:
                        m = PRICE_RE.search(it["t"])
                        if m:
                            menu.append({"name": it["t"][:m.start()].strip(" -–—:.…·|") or it["t"], "price": m.group(0).strip()})
    nums = [_price_num(p["price"]) for p in products if p.get("price")]
    nums = [n for n in nums if n > 0]
    price_stats = {"count": len(nums), "min": min(nums), "max": max(nums), "avg": int(sum(nums) / len(nums))} if nums else None

    ext_hosts = Counter(norm_host(urlparse(u).netloc) for u in g.links.get("external", []))
    third = Counter()
    for kind in ("js", "css", "images"):
        for u in g.assets.get(kind, []):
            h = urlparse(u).netloc
            if h and not same_site(h, g.domain):
                third[norm_host(h)] += 1

    issues = []
    for code, msg in zip(g.seo_codes, g.seo_issues):
        if code == "no_https" and any(f["id"] == "no_https" for f in sec):
            continue   # همان مشکل در بخش امنیت آمده است
        sev, _title, fix = SEO_INFO.get(code, ("low", msg, ""))
        issues.append({"area": "seo", "sev": sev, "title": msg, "action": fix})
    for f in sec + a11y + perf:
        issues.append({"area": f["cat"], "sev": f["sev"], "title": f["title"], "detail": f["detail"], "action": f["fix"]})
    if g.links.get("broken"):
        issues.append({"area": "content", "sev": "med", "title": f"{len(g.links['broken'])} لینک خراب",
                       "detail": "؛ ".join(g.links["broken"][:3]), "action": "لینک‌ها را اصلاح یا حذف کنید."})
    order = {"high": 0, "med": 1, "low": 2, "info": 3}
    issues.sort(key=lambda x: order.get(x["sev"], 9))

    strengths = []
    if https:
        strengths.append("ارائه روی HTTPS")
    present = [k for k, v in g.security.items() if v and k != "HTTPS"]
    if len(present) >= 4:
        strengths.append(f"{len(present)} هدر امنیتی از ۶ هدر استاندارد فعال است")
    if g.elapsed and g.elapsed < 1.0:
        strengths.append(f"زمان پاسخ سریع ({g.elapsed:.2f} ثانیه)")
    if not g.links.get("broken"):
        strengths.append("لینک خرابی پیدا نشد")
    if g.seo_data.get("viewport") not in (None, "تنظیم نشده"):
        strengths.append("سازگار با موبایل (viewport)")
    if g.jsonld_types:
        strengths.append("داده ساختاریافته: " + "، ".join(g.jsonld_types[:3]))
    if not third:
        strengths.append("بدون وابستگی به دامنه‌های خارجی برای منابع")
    risks = [x["title"] for x in issues if x["sev"] in ("high", "med")][:5]

    kind = g.site_kind if c else "general"
    kind_fa = TYPE_NAMES_FA.get(kind, "عمومی")
    name = (c.site_name if c else "") or norm_host(g.domain)
    summary = (f"«{name}» یک سایت {kind_fa} است"
               + (f" با {max(0, len(c.sections) - 1)} بخش محتوایی و حدود {max(stats.get('words', 0), g.seo_data.get('word_count', 0))} کلمه" if c else "")
               + f". سرور با کد {g.status_code} در {g.elapsed:.2f} ثانیه پاسخ داد"
               + (f" و آدرس آی‌پی آن {g.ip} است" if g.ip else "")
               + f". امتیاز امنیت {scores['security']}، دسترس‌پذیری {scores['accessibility']} و سئو {scores['seo']} از ۱۰۰ است")
    if risks:
        summary += "؛ مهم‌ترین ریسک: " + risks[0]
    summary += "."

    tech = {}
    for t in g.tech_stack:
        cat, _, nm = t.partition(": ")
        tech.setdefault(cat, []).append(nm)

    return {
        "schema": PROFILE_SCHEMA,
        "generated_at": datetime.now().isoformat(timespec="seconds"),
        "tool": {"name": "WebGrabber Pro", "version": VERSION},
        "source": {"url": g.url, "final_url": g.final_url, "domain": g.domain, "ip": g.ip, "status": g.status_code,
                   "content_type": g.content_type, "response_time_sec": round(g.elapsed, 3), "redirects": g.redirects,
                   "size_bytes": len(g.raw_bytes), "rendered_with_browser": g.rendered},
        "identity": {"site_name": name, "page_title": c.page_title if c else "", "description": (c.description if c else ""),
                     "lead": c.lead_text if c else "", "language": c.lang if c else "", "direction": "rtl" if (c and c.rtl) else "ltr",
                     "author": c.author if c else "", "date": c.date if c else ""},
        "classification": {"type": kind, "type_fa": kind_fa, "confidence": g.site_conf if c else 0, "evidence": g.site_why if c else []},
        "summary": {"text": summary, "strengths": strengths, "risks": risks},
        "scores": scores,
        "content": {"stats": stats, "outline": outline, "keywords": top_keywords(c) if c else [],
                    "products": products[:80], "price_stats": price_stats, "menu": menu[:60],
                    "navigation": c.nav_items if c else []},
        "technology": tech,
        "seo": {"score": g.seo_score, "meta": {k: v for k, v in g.seo_data.items() if not isinstance(v, list)},
                "structured_data": g.jsonld_types, "robots_txt": bool(g.robots_txt), "sitemaps": g.sitemaps},
        "security": {"score": scores["security"], "https": https, "headers": g.security, "ssl": g.ssl,
                     "cookies": len(g.set_cookies), "findings": sec},
        "accessibility": {"score": scores["accessibility"], "findings": a11y},
        "performance": {"stats": perf_stats, "findings": perf},
        "assets": {k: len(v) for k, v in g.assets.items()},
        "third_party_hosts": dict(third.most_common(10)),
        "links": {"internal": len(g.links["internal"]), "external": len(g.links["external"]),
                  "broken": [{"url": u, "status": g.link_status.get(u)} for u in g.links["broken"]],
                  "restricted": len(g.links["restricted"]), "top_external_domains": dict(ext_hosts.most_common(8))},
        "contacts": g.contacts, "forms": g.forms, "crawl": g.crawl_results,
        "recommendations": [dict(priority=i + 1, **x) for i, x in enumerate(issues[:14])],
        "warnings": g.warnings,
        "brand_color": accent,
    }


class Dossier:
    """رندر پروندهٔ سایت به‌صورت یک سند HTML مستقل (بدون جاوااسکریپت، با CSP بسته)"""

    SEV_COL = {"high": "#d64545", "med": "#e0a021", "low": "#3b82c4", "info": "#7a8794"}

    def __init__(self, profile, accent):
        self.p = profile
        base = accent or TYPE_DEFAULT_ACCENT.get(profile["classification"]["type"], "#2563eb")
        self.acc_l, self.acc_d = tune_accent(base, "#ffffff"), tune_accent(base, "#0d141c")

    @staticmethod
    def e(x):
        return htmllib.escape(str(x), quote=True)

    def gauge(self, v, label):
        col = "#2fa866" if v >= 80 else "#e0a021" if v >= 55 else "#d64545"
        return (f'<div class="gauge"><svg viewBox="0 0 36 36" role="img" aria-label="{self.e(label)} {v}">'
                f'<circle cx="18" cy="18" r="15.9" fill="none" stroke="var(--line)" stroke-width="3"/>'
                f'<circle cx="18" cy="18" r="15.9" fill="none" stroke="{col}" stroke-width="3" stroke-linecap="round" '
                f'stroke-dasharray="{v} 100" transform="rotate(-90 18 18)"/>'
                f'<text x="18" y="20.5" text-anchor="middle" font-size="9" font-weight="800" fill="currentColor">{v}</text></svg>'
                f'<span>{self.e(label)}</span></div>')

    def kv(self, rows):
        return '<dl class="kv">' + "".join(f"<div><dt>{self.e(k)}</dt><dd>{v}</dd></div>" for k, v in rows if v not in (None, "")) + "</dl>"

    def badge(self, ok, yes="دارد", no="ندارد"):
        return f'<span class="b {"ok" if ok else "no"}">{self.e(yes if ok else no)}</span>'

    def sec(self, sid, title, body, sub=""):
        s = f'<p class="sub">{self.e(sub)}</p>' if sub else ""
        return f'<section id="{sid}"><h2>{self.e(title)}</h2>{s}{body}</section>'

    def render(self):
        p, e = self.p, self.e
        src, ident, cls, sc = p["source"], p["identity"], p["classification"], p["scores"]
        nav = [("summary", "خلاصه"), ("identity", "هویت"), ("content", "نقشهٔ محتوا"), ("tech", "فناوری"), ("seo", "سئو"),
               ("security", "امنیت"), ("quality", "کیفیت"), ("links", "لینک‌ها و منابع"), ("contacts", "تماس"),
               ("actions", "اقدامات پیشنهادی"), ("appendix", "پیوست")]
        nav_html = "".join(f'<a href="#{i}">{t}</a>' for i, t in nav)

        # خلاصه
        good = "".join(f"<li>{e(x)}</li>" for x in p["summary"]["strengths"]) or "<li>—</li>"
        bad = "".join(f"<li>{e(x)}</li>" for x in p["summary"]["risks"]) or "<li>موردی با اهمیت بالا یا متوسط پیدا نشد</li>"
        summary = (f'<p class="lead">{e(p["summary"]["text"])}</p><div class="cols"><div class="card good"><h3>نقاط قوت</h3><ul>{good}</ul></div>'
                   f'<div class="card warn"><h3>ریسک‌ها</h3><ul>{bad}</ul></div></div>')

        # هویت
        ev = "، ".join(cls["evidence"]) or "—"
        identity = self.kv([
            ("آدرس نهایی", f'<span dir="ltr">{e(src["final_url"])}</span>'), ("نام سایت", e(ident["site_name"])),
            ("عنوان صفحه", e(ident["page_title"])), ("توضیح", e(ident["description"] or ident["lead"])),
            ("نوع تشخیص‌داده‌شده", f'<b>{e(cls["type_fa"])}</b> · اطمینان {int(cls["confidence"] * 100)}٪'), ("نشانه‌ها", e(ev)),
            ("زبان / جهت", f'{e(ident["language"])} / {e(ident["direction"])}'), ("آی‌پی", f'<span dir="ltr">{e(src["ip"] or "—")}</span>'),
            ("وضعیت HTTP", e(src["status"])), ("زمان پاسخ", f'{src["response_time_sec"]:.2f} ثانیه'),
            ("حجم HTML", human_size(src["size_bytes"])), ("ریدایرکت", f'{len(src["redirects"])} مرحله' if src["redirects"] else "ندارد"),
            ("نویسنده / تاریخ", e(" · ".join(x for x in (ident["author"], ident["date"]) if x))),
        ])

        # نقشهٔ محتوا
        ct = p["content"]
        st = ct["stats"]
        chips = "".join(f'<span class="chip">{e(k)}: <b>{v}</b></span>' for k, v in (
            ("بخش", max(0, len(ct["outline"]) - 1)), ("پاراگراف", st.get("paragraphs", 0)), ("کارت", st.get("cards", 0)),
            ("تصویر", st.get("images", 0)), ("کد", st.get("code", 0)), ("کلمه", st.get("words", 0))))
        det = []
        for o in ct["outline"]:
            tags = " ".join(f'<span class="mini">{e(n)} {o[k]}</span>' for k, n in (("paragraphs", "¶"), ("cards", "کارت"), ("images", "تصویر"), ("lists", "فهرست"), ("code", "کد"), ("tables", "جدول")) if o[k])
            det.append(f'<details><summary><b>{e(o["title"])}</b> {tags}</summary><p>{e(o["preview"] or "—")}</p></details>')
        content = f'<div class="chips">{chips}</div>' + ("".join(det) or "<p>محتوایی استخراج نشد.</p>")
        content += self._type_panel(p)
        if ct["keywords"]:
            mx = ct["keywords"][0]["count"]
            content += '<h3>واژه‌های پرتکرار</h3><div class="bars">' + "".join(
                f'<div class="bar"><span>{e(k["word"])}</span><i style="width:{max(6, int(k["count"] / mx * 100))}%"></i><b>{k["count"]}</b></div>' for k in ct["keywords"]) + "</div>"

        # فناوری
        if p["technology"]:
            tech = "".join(f'<div class="card"><h3>{e(cat)}</h3><div class="chips">' + "".join(f'<span class="chip">{e(n)}</span>' for n in names) + "</div></div>"
                           for cat, names in p["technology"].items())
            tech = f'<div class="cols">{tech}</div>'
        else:
            tech = "<p>فناوری مشخصی تشخیص داده نشد.</p>"

        # سئو
        meta = p["seo"]["meta"]

        def mrow(label, key, lo=None, hi=None):
            v = meta.get(key, "")
            missing = v in ("", "پیدا نشد", "تنظیم نشده")
            ok = (not missing) and (lo is None or lo <= len(str(v)) <= hi)
            return f'<tr><th>{e(label)}</th><td>{e(str(v)[:140])}</td><td>{self.badge(ok, "مناسب", "نیاز به بهبود")}</td></tr>'
        seo_tbl = ('<div class="wrap"><table>' + mrow("عنوان (title)", "title", 20, 65) + mrow("توضیحات (description)", "description", 70, 170)
                   + mrow("canonical", "canonical") + mrow("viewport", "viewport") + mrow("زبان (lang)", "lang") + mrow("Open Graph", "og_title")
                   + f'<tr><th>H1 / H2 / H3</th><td>{meta.get("h1_count", 0)} / {meta.get("h2_count", 0)} / {meta.get("h3_count", 0)}</td><td>{self.badge(meta.get("h1_count", 0) == 1, "مناسب", "نیاز به بهبود")}</td></tr>'
                   + f'<tr><th>تصاویر بدون alt</th><td>{meta.get("images_without_alt", 0)} از {meta.get("images_count", 0)}</td><td>{self.badge(not meta.get("images_without_alt"), "مناسب", "نیاز به بهبود")}</td></tr>'
                   + f'<tr><th>robots.txt / sitemap</th><td>{self.badge(p["seo"]["robots_txt"])} / {self.badge(bool(p["seo"]["sitemaps"]))}</td><td></td></tr>'
                   + f'<tr><th>داده ساختاریافته</th><td>{e("، ".join(p["seo"]["structured_data"]) or "ندارد")}</td><td></td></tr></table></div>')
        seo = f'<div class="row">{self.gauge(sc["seo"], "امتیاز سئو")}</div>' + seo_tbl

        # امنیت
        hdr = "".join(f'<div class="hdr {"ok" if v else "no"}"><span>{"✓" if v else "✗"}</span>{e(k)}</div>' for k, v in p["security"]["headers"].items())
        ssl_ = p["security"]["ssl"]
        ssl_html = ""
        if ssl_.get("expires"):
            ssl_html = f'<div class="card"><h3>گواهی SSL</h3>{self.kv([("صادرکننده", e(ssl_.get("issuer", ""))), ("انقضا", e(ssl_["expires"])), ("روز باقی‌مانده", e(ssl_["days_left"])), ("پروتکل", e(ssl_.get("protocol", "")))])}</div>'
        findings = self._findings(p["security"]["findings"])
        security = f'<div class="row">{self.gauge(sc["security"], "امتیاز امنیت")}</div><div class="hdrs">{hdr}</div>{ssl_html}{findings}'

        # کیفیت
        ps = p["performance"]["stats"]
        mx = max(1, ps["css"], ps["js"], ps["images"])
        perf = '<div class="bars">' + "".join(
            f'<div class="bar"><span>{n}</span><i style="width:{max(4, int(v / mx * 100))}%"></i><b>{v}</b></div>'
            for n, v in (("CSS", ps["css"]), ("JS", ps["js"]), ("تصویر", ps["images"]))) + "</div>"
        perf += self.kv([("اسکریپت مسدودکنندهٔ رندر", ps["render_blocking"]), ("دامنهٔ خارجی", ps["third_party_hosts"]), ("تصاویر بدون ابعاد", ps["images_no_dims"])])
        quality = (f'<div class="row">{self.gauge(sc["accessibility"], "دسترس‌پذیری")}</div>{self._findings(p["accessibility"]["findings"])}'
                   f'<h3>کارایی</h3>{perf}{self._findings(p["performance"]["findings"])}')

        # لینک‌ها
        lk = p["links"]
        total = max(1, lk["internal"] + lk["external"])
        broken_n = len(lk["broken"])
        donut = (f'<div class="bars"><div class="bar"><span>داخلی</span><i style="width:{int(lk["internal"] / total * 100) or 3}%"></i><b>{lk["internal"]}</b></div>'
                 f'<div class="bar"><span>خارجی</span><i style="width:{int(lk["external"] / total * 100) or 3}%"></i><b>{lk["external"]}</b></div>'
                 f'<div class="bar"><span>خراب</span><i class="bad" style="width:{int(broken_n / total * 100) or 2}%"></i><b>{broken_n}</b></div></div>')
        dom = "".join(f'<li><span dir="ltr">{e(d)}</span> <b>{n}</b></li>' for d, n in lk["top_external_domains"].items())
        broken = "".join(f'<li dir="ltr">[{e(b["status"] or "—")}] {e(b["url"][:90])}</li>' for b in lk["broken"][:10])
        third = "".join(f'<li><span dir="ltr">{e(d)}</span> <b>{n}</b></li>' for d, n in p["third_party_hosts"].items())
        links = (donut + f'<div class="cols"><div class="card"><h3>دامنه‌های خارجی پرتکرار</h3><ul class="plain">{dom or "<li>—</li>"}</ul></div>'
                 f'<div class="card"><h3>منابع از دامنهٔ دیگر</h3><ul class="plain">{third or "<li>ندارد</li>"}</ul></div></div>'
                 + (f'<div class="card warn"><h3>لینک‌های خراب</h3><ul class="plain">{broken}</ul></div>' if broken else "")
                 + self.kv([("فایل CSS", p["assets"].get("css", 0)), ("فایل JS", p["assets"].get("js", 0)), ("تصویر", p["assets"].get("images", 0)), ("سایر", p["assets"].get("other", 0))]))

        # تماس
        ctc = p["contacts"]
        rows = [("ایمیل", "، ".join(f'<span dir="ltr">{e(x)}</span>' for x in ctc["emails"])), ("تلفن", "، ".join(f'<span dir="ltr">{e(x)}</span>' for x in ctc["phones"]))]
        rows += [(n, f'<span dir="ltr">{e(u[:70])}</span>') for n, u in list(ctc["social"].items())[:8]]
        rows.append(("فرم‌ها", f'{len(p["forms"])} فرم' if p["forms"] else ""))
        contacts = self.kv(rows) if any(v for _, v in rows) else "<p>اطلاعات تماس عمومی پیدا نشد.</p>"

        crawl = ""
        if p["crawl"]:
            trs = "".join(f'<tr><td dir="ltr">{e(r["url"][:70])}</td><td>{e(r["status"])}</td><td>{e(r["title"][:50])}</td><td>{r["words"]}</td></tr>' for r in p["crawl"][:40])
            crawl = f'<section id="crawl"><h2>نقشهٔ خزش ({len(p["crawl"])} صفحه)</h2><div class="wrap"><table><tr><th>آدرس</th><th>وضعیت</th><th>عنوان</th><th>کلمات</th></tr>{trs}</table></div></section>'

        # اقدامات
        acts = "".join(
            f'<li><span class="sevdot" style="background:{self.SEV_COL.get(r["sev"], "#7a8794")}"></span><div><b>{e(r["title"])}</b>'
            f'<small>{e(r.get("detail", ""))}</small><p>{e(r["action"])}</p></div><em>{e(SEV_FA.get(r["sev"], ""))}</em></li>' for r in p["recommendations"])
        actions = f'<ol class="acts">{acts or "<li>موردی پیدا نشد 🎉</li>"}</ol>'

        warn = "".join(f"<li>{e(w)}</li>" for w in p["warnings"])
        appendix = (f'<p>این سند را ابزار WebGrabber Pro نسخهٔ {e(VERSION)} در {e(p["generated_at"].replace("T", " "))} تولید کرده است. '
                    f'داده‌های ماشین‌خوان در <code>site_profile.json</code> (طرح: <code>{e(PROFILE_SCHEMA)}</code>) ذخیره شده‌اند.</p>'
                    f'<ul><li>تشخیص نوع سایت و استخراج محتوا مبتنی بر الگوهای قابل‌اتکا اما تقریبی است.</li>'
                    f'<li>بازرسی‌ها فقط از بیرون و روی همین صفحه انجام شده‌اند؛ جایگزین تست نفوذ نیستند.</li>'
                    f'<li>نسخهٔ کتابخانه‌ها از نام فایل‌ها تشخیص داده می‌شود.</li></ul>' + (f'<h3>هشدارها</h3><ul>{warn}</ul>' if warn else ""))

        body = "".join([
            self.sec("summary", "خلاصهٔ مدیریتی", summary), self.sec("identity", "هویت سایت", identity),
            self.sec("content", "نقشهٔ محتوا", content, f"ساختار استخراج‌شدهٔ محتوا برای یک سایت {cls['type_fa']}"),
            self.sec("tech", "فناوری‌ها", tech), self.sec("seo", "سئو", seo), self.sec("security", "امنیت", security),
            self.sec("quality", "دسترس‌پذیری و کارایی", quality), self.sec("links", "لینک‌ها و منابع", links),
            self.sec("contacts", "اطلاعات تماس", contacts), crawl, self.sec("actions", "اقدامات پیشنهادی (به ترتیب اولویت)", actions),
            self.sec("appendix", "پیوست", appendix)])
        gauges = self.gauge(sc["security"], "امنیت") + self.gauge(sc["accessibility"], "دسترس‌پذیری") + self.gauge(sc["seo"], "سئو")
        title = f'پروندهٔ سایت — {ident["site_name"]}'
        return f"""<!DOCTYPE html>
<html lang="fa" dir="rtl"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; img-src data:; base-uri 'none'; form-action 'none'">
<meta name="robots" content="noindex"><meta name="color-scheme" content="light dark"><title>{e(title)}</title>
<style>{self._css()}</style></head><body>
<aside class="side"><div class="logo"><i>◆</i> Site Dossier</div><nav aria-label="فهرست">{nav_html}</nav></aside>
<main>
<header class="cover"><span class="eyebrow">{e(cls["type_fa"])} · {e(p["generated_at"][:10])}</span>
<h1>{e(ident["site_name"])}</h1><p class="url" dir="ltr">{e(src["final_url"])}</p><div class="gauges">{gauges}</div></header>
{body}
<footer>تولید‌شده با WebGrabber Pro {e(VERSION)} · {e(p["generated_at"].replace("T", " "))}</footer>
</main></body></html>"""

    def _findings(self, fs):
        if not fs:
            return '<p class="okmsg">✓ موردی پیدا نشد.</p>'
        lis = "".join(
            f'<li><span class="sevdot" style="background:{self.SEV_COL.get(f["sev"], "#7a8794")}"></span><div><b>{self.e(f["title"])}</b>'
            f'<small>{self.e(f.get("detail", ""))}</small></div><em>{self.e(SEV_FA.get(f["sev"], ""))}</em></li>' for f in fs)
        return f'<ol class="acts">{lis}</ol>'

    def _type_panel(self, p):
        e, kind, ct = self.e, p["classification"]["type"], p["content"]
        if kind in ("ecommerce",) and ct["products"]:
            ps = ct["price_stats"]
            stat = (f'<div class="chips"><span class="chip">محصول: <b>{len(ct["products"])}</b></span><span class="chip">کمترین قیمت: <b>{ps["min"]:,}</b></span>'
                    f'<span class="chip">بیشترین: <b>{ps["max"]:,}</b></span><span class="chip">میانگین: <b>{ps["avg"]:,}</b></span></div>') if ps else ""
            trs = "".join(f'<tr><td>{e(x["title"])}</td><td>{e(x["price"] or "—")}</td></tr>' for x in ct["products"][:25])
            return f'<h3>محصولات و قیمت‌ها</h3>{stat}<div class="wrap"><table><tr><th>محصول</th><th>قیمت</th></tr>{trs}</table></div>'
        if kind == "restaurant" and ct["menu"]:
            trs = "".join(f'<tr><td>{e(x["name"])}</td><td>{e(x["price"])}</td></tr>' for x in ct["menu"][:30])
            return f'<h3>منو و قیمت‌ها</h3><div class="wrap"><table><tr><th>مورد</th><th>قیمت</th></tr>{trs}</table></div>'
        st = ct["stats"]
        if kind == "blog":
            words = st.get("words", 0)
            minutes = f"{max(1, round(words / 200))} دقیقه"
            return f'<h3>تحلیل مقاله</h3>{self.kv([("تعداد کلمات", words), ("زمان مطالعه", minutes), ("نویسنده", e(p["identity"]["author"])), ("تاریخ", e(p["identity"]["date"]))])}'
        if kind == "docs":
            return f'<h3>ساختار مستندات</h3>{self.kv([("بلوک کد", st.get("code", 0)), ("بخش‌ها", max(0, len(ct["outline"]) - 1)), ("جدول", sum(o["tables"] for o in ct["outline"]))])}'
        if ct["products"]:
            li = "".join(f'<li>{e(x["title"])}</li>' for x in ct["products"][:16])
            return f'<h3>موارد کارتی استخراج‌شده</h3><ul class="plain cols2">{li}</ul>'
        return ""

    def _css(self):
        return """
:root{--bg:#f7f9fc;--card:#fff;--text:#0f1720;--muted:#526173;--line:#e1e7ef;--acc:%(al)s;--on:%(onl)s;--shadow:0 1px 2px rgba(15,23,32,.05),0 8px 24px rgba(15,23,32,.06)}
@media(prefers-color-scheme:dark){:root{--bg:#0d141c;--card:#131d28;--text:#e8eef5;--muted:#9fb0c3;--line:#233246;--acc:%(ad)s;--on:%(ond)s;--shadow:0 1px 2px rgba(0,0,0,.4),0 10px 28px rgba(0,0,0,.35)}}
*{box-sizing:border-box}html{scroll-behavior:smooth;scroll-padding-top:1rem}
body{margin:0;background:var(--bg);color:var(--text);font-family:Vazirmatn,"Segoe UI",Tahoma,system-ui,sans-serif;line-height:1.85;display:flex;align-items:flex-start}
.side{position:sticky;top:0;height:100vh;width:15rem;flex:none;padding:1.4rem 1rem;border-inline-end:1px solid var(--line);background:var(--card);overflow:auto}
.logo{font-weight:800;font-size:1.05rem;margin-bottom:1.2rem;display:flex;gap:.5rem;align-items:center}.logo i{color:var(--acc);font-style:normal}
.side nav{display:flex;flex-direction:column;gap:.15rem}.side a{color:var(--muted);text-decoration:none;padding:.4rem .7rem;border-radius:10px;font-size:.93rem}
.side a:hover{background:color-mix(in srgb,var(--acc) 12%%,transparent);color:var(--acc)}
main{flex:1;min-width:0;padding:1.5rem clamp(1rem,4vw,3rem) 3rem;max-width:62rem;margin-inline:auto}
.cover{background:linear-gradient(135deg,var(--acc),color-mix(in srgb,var(--acc) 55%%,#000));color:var(--on);border-radius:24px;padding:clamp(1.4rem,4vw,2.6rem);box-shadow:var(--shadow);margin-bottom:2rem}
.eyebrow{display:inline-block;background:rgba(255,255,255,.18);padding:.15rem .8rem;border-radius:999px;font-size:.82rem;font-weight:700}
.cover h1{margin:.6rem 0 .2rem;font-size:clamp(1.8rem,5vw,2.8rem);line-height:1.2}.url{margin:0;opacity:.9;word-break:break-all;text-align:left;font-size:.9rem}
.gauges{display:flex;gap:1rem;flex-wrap:wrap;margin-top:1.4rem}.cover .gauge{background:rgba(255,255,255,.95);color:#0f1720}
.gauge{display:flex;flex-direction:column;align-items:center;gap:.2rem;background:var(--card);border-radius:18px;padding:.7rem 1rem;box-shadow:var(--shadow);min-width:6.4rem;font-size:.85rem}
.gauge svg{width:4.6rem;height:4.6rem}.row{display:flex;gap:1rem;margin-bottom:1rem}
section{margin-top:2.4rem}h2{font-size:1.4rem;margin:0 0 .4rem;padding-inline-start:.8rem;border-inline-start:5px solid var(--acc)}
h3{font-size:1.02rem;margin:1.2rem 0 .5rem}.sub{color:var(--muted);margin:0 0 1rem}.lead{font-size:1.08rem}
.cols{display:grid;gap:1rem;grid-template-columns:repeat(auto-fit,minmax(15rem,1fr))}
.card{background:var(--card);border:1px solid var(--line);border-radius:16px;padding:1rem 1.2rem;box-shadow:var(--shadow)}.card h3{margin-top:0}
.card.good{border-inline-start:5px solid #2fa866}.card.warn{border-inline-start:5px solid #e0a021}
ul,ol{padding-inline-start:1.3rem}.plain{list-style:none;padding:0;margin:0}.plain li{display:flex;justify-content:space-between;gap:1rem;border-bottom:1px dashed var(--line);padding:.25rem 0}
.cols2{columns:2;column-gap:2rem}
.kv{display:grid;grid-template-columns:repeat(auto-fit,minmax(16rem,1fr));gap:.6rem;margin:0}.kv>div{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:.6rem .9rem}
.kv dt{font-size:.78rem;color:var(--muted)}.kv dd{margin:0;word-break:break-word}
.chips{display:flex;flex-wrap:wrap;gap:.5rem;margin:.4rem 0 1rem}.chip{background:var(--card);border:1px solid var(--line);padding:.2rem .8rem;border-radius:999px;font-size:.9rem}
details{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:.5rem .9rem;margin:.5rem 0}summary{cursor:pointer}details p{color:var(--muted);margin:.5rem 0 .2rem}
.mini{font-size:.75rem;background:color-mix(in srgb,var(--acc) 12%%,transparent);color:var(--acc);padding:.05rem .5rem;border-radius:999px;margin-inline-start:.3rem}
.wrap{overflow-x:auto;border:1px solid var(--line);border-radius:14px;background:var(--card)}table{width:100%%;border-collapse:collapse;font-size:.92rem}
th,td{padding:.55rem .8rem;text-align:start;border-bottom:1px solid var(--line)}th{color:var(--muted);font-weight:600;white-space:nowrap}tr:last-child>*{border-bottom:0}
.b{padding:.05rem .65rem;border-radius:999px;font-size:.78rem;font-weight:700}.b.ok{background:#2fa86622;color:#2fa866}.b.no{background:#d6454522;color:#d64545}
.hdrs{display:grid;grid-template-columns:repeat(auto-fit,minmax(13rem,1fr));gap:.5rem;margin:.5rem 0 1rem}.hdr{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:.4rem .8rem}
.hdr span{display:inline-block;width:1.4rem;font-weight:800}.hdr.ok span{color:#2fa866}.hdr.no span{color:#d64545}
.bars{display:grid;gap:.4rem;margin:.5rem 0 1rem}.bar{display:grid;grid-template-columns:6rem 1fr 3rem;align-items:center;gap:.6rem;font-size:.9rem}
.bar i{display:block;height:.7rem;border-radius:999px;background:var(--acc)}.bar i.bad{background:#d64545}.bar b{text-align:end}
.acts{list-style:none;padding:0;display:grid;gap:.6rem}.acts li{display:flex;gap:.8rem;align-items:flex-start;background:var(--card);border:1px solid var(--line);border-radius:14px;padding:.7rem 1rem}
.acts li>div{flex:1}.acts small{display:block;color:var(--muted)}.acts p{margin:.2rem 0 0;color:var(--muted)}.acts em{font-style:normal;font-size:.78rem;color:var(--muted)}
.sevdot{width:.7rem;height:.7rem;border-radius:50%%;margin-top:.6rem;flex:none}.okmsg{color:#2fa866;font-weight:700}
code{background:var(--card);border:1px solid var(--line);padding:.05em .4em;border-radius:6px;direction:ltr;unicode-bidi:embed}
footer{margin-top:3rem;color:var(--muted);font-size:.85rem;text-align:center}
@media(max-width:860px){body{display:block}.side{position:static;height:auto;width:auto;border:0;border-bottom:1px solid var(--line)}.side nav{flex-direction:row;flex-wrap:wrap}.cols2{columns:1}}
@media print{.side{display:none}body{display:block;background:#fff}.cover{box-shadow:none}}
""" % {"al": self.acc_l, "onl": on_color(self.acc_l), "ad": self.acc_d, "ond": on_color(self.acc_d)}


def write_dossier(g, base_dir, accent=None):
    """نوشتن site_profile.json و site_profile.html؛ مسیرها را برمی‌گرداند"""
    profile = build_profile(g, accent)
    jp = os.path.join(base_dir, "site_profile.json")
    hp = os.path.join(base_dir, "site_profile.html")
    with open(jp, "w", encoding="utf-8", newline="\n") as f:
        json.dump(profile, f, ensure_ascii=False, indent=2, default=str)
    with open(hp, "w", encoding="utf-8", newline="\n") as f:
        f.write(Dossier(profile, accent).render())
    return jp, hp


# ───────────────────────── ورودی برنامه ─────────────────────────

def build_parser():
    p = argparse.ArgumentParser(description="WebGrabber Pro - دریافت و تحلیل سورس وب‌سایت")
    p.add_argument("url", nargs="?", help="آدرس سایت (اگر خالی باشد حالت تعاملی اجرا می‌شود)")
    p.add_argument("-o", "--output", help="نام پوشه خروجی")
    p.add_argument("--proxy", help="مثال: http://ip:port  یا  socks5://ip:port")
    p.add_argument("-t", "--timeout", type=int, default=30, help="زمان انتظار (ثانیه)")
    p.add_argument("--retries", type=int, default=2, help="تعداد تلاش مجدد")
    p.add_argument("--user-agent", help="User-Agent دلخواه")
    p.add_argument("--random-ua", action="store_true", help="انتخاب تصادفی User-Agent")
    p.add_argument("-H", "--header", action="append", default=[], help='هدر دلخواه، مثل "Authorization: Bearer x"')
    p.add_argument("--cookie", help="کوکی دلخواه")
    p.add_argument("--insecure", action="store_true", help="نادیده گرفتن خطای گواهی SSL")
    p.add_argument("--analyze-only", action="store_true", help="فقط تحلیل؛ بدون دانلود فایل‌ها")
    p.add_argument("-y", "--yes", dest="assume_yes", action="store_true", help="بدون پرسش، ذخیره کن")
    p.add_argument("--workers", type=int, default=8, help="تعداد دانلود همزمان")
    p.add_argument("--max-assets", type=int, default=300, help="حداکثر تعداد فایل همراه")
    p.add_argument("--max-asset-mb", type=int, default=15, help="حداکثر حجم هر فایل (مگابایت)")
    p.add_argument("--crawl", type=int, default=0, metavar="DEPTH", help="خزش صفحات داخلی تا عمق مشخص")
    p.add_argument("--max-pages", type=int, default=30, help="حداکثر صفحه در خزش")
    p.add_argument("--delay", type=float, default=0.3, help="تاخیر بین درخواست‌های خزش (ثانیه)")
    p.add_argument("--respect-robots", action="store_true", help="رعایت robots.txt در خزش")
    p.add_argument("--max-links", type=int, default=60, help="حداکثر لینک داخلی برای بررسی سلامت")
    p.add_argument("--no-links-check", action="store_true", help="بررسی لینک‌های خراب انجام نشود")
    p.add_argument("--render", action="store_true", help="رندر جاوااسکریپت با Playwright")
    p.add_argument("--zip", action="store_true", help="ساخت فایل زیپ از خروجی")
    p.add_argument("--json", dest="json_out", action="store_true", help="چاپ متادیتا به‌صورت JSON")
    p.add_argument("--force", action="store_true", help="ادامه حتی با خطای HTTP 4xx/5xx")
    p.add_argument("-q", "--quiet", action="store_true", help="حالت بی‌صدا")
    p.add_argument("--rebuild", action="store_true", help="ساخت نسخهٔ بهبودیافته حتی در حالت --analyze-only")
    p.add_argument("--no-rebuild", action="store_true", help="نسخهٔ بهبودیافته ساخته نشود")
    p.add_argument("--index", action="store_true", help="نسخهٔ جدید قابل‌ایندکس باشد (پیش‌فرض: noindex)")
    p.add_argument("--site-url", help="آدرس نهایی انتشار (برای canonical و sitemap)")
    p.add_argument("--no-color", action="store_true", help="بدون رنگ (معادل --color never)")
    p.add_argument("--color", choices=["auto", "always", "never"], default="auto", help="رنگ در ترمینال (پیش‌فرض: خودکار)")
    p.add_argument("--ascii", action="store_true", help="فقط نویسه‌های ساده (برای ترمینال‌هایی که کادرها را درست نشان نمی‌دهند)")
    p.add_argument("--clear", action="store_true", help="پاک‌کردن صفحه قبل از نمایش")
    p.add_argument("--no-dossier", action="store_true", help="پروندهٔ سایت (site_profile) ساخته نشود")
    return p


def _ask_int(ask, q, default, lo, hi):
    raw = ask(q)
    return int(raw) if raw.isdigit() and lo <= int(raw) <= hi else default


def interactive(args):
    def ask(q):
        try:
            return input(f"{C['Y']}  [?] {q} : {C['W']}").strip()
        except EOFError:
            return ""
        finally:
            print(C["RS"], end="")
    print(f"{C['C']}  ══════════════════════════════════════════════════════════════")
    print(f"   {C['BW']}ابزار حرفه‌ای دریافت و تحلیل سایت  (نسخه {VERSION}){C['C']}")
    print(f"  ══════════════════════════════════════════════════════════════{C['RS']}")
    for _ in range(3):
        raw = ask("آدرس سایت (مثال: example.com)")
        try:
            args.url = normalize_url(raw)
            break
        except ValueError as e:
            print(f"{C['R']}  ✗ {e}{C['RS']}")
    else:
        print(f"{C['R']}  ✗ آدرس معتبری وارد نشد{C['RS']}")
        sys.exit(1)
    mode = ask("حالت: 1) تحلیل و ذخیره کامل  2) فقط تحلیل  3) خزش چندصفحه‌ای  (Enter = 1)")
    if mode == "2":
        args.analyze_only = True
    elif mode == "3":
        args.crawl = _ask_int(ask, "عمق خزش (1 تا 3، Enter = 1)", 1, 1, 5)
    if ask("استفاده از پروکسی؟ (y/n، Enter = خیر)").lower() == "y":
        args.proxy = ask("آدرس پروکسی (مثال: http://ip:port)") or None
    args.timeout = _ask_int(ask, "زمان انتظار به ثانیه (Enter = 30)", 30, 3, 300)
    if ask("رندر با مرورگر برای سایت‌های جاوااسکریپتی؟ (y/n، Enter = خیر)").lower() == "y":
        args.render = True
    # نمایش کامل اطلاعات در ترمینال پیش‌فرض است؛ فقط با پاسخ صریح «n» کم‌حرف می‌شود
    args.quiet = ask("نمایش کامل اطلاعات در ترمینال؟ (Enter = بله، n = خلاصه)").lower() == "n"
    return args


def _log_crash(exc):
    import traceback
    path = os.path.join(tempfile.gettempdir(), "webgrabber_error.log")
    try:
        with open(path, "w", encoding="utf-8") as f:
            f.write(f"WebGrabber Pro {VERSION} - {datetime.now().isoformat()}\n")
            f.write(traceback.format_exc())
        return path
    except OSError:
        return None


def main():
    try:
        args = build_parser().parse_args()
        if args.ascii:
            OUTPUT["ascii"] = True
        if args.no_color or args.color == "never":
            disable_colors()
        elif args.color == "always":
            enable_colors()
        if not args.url:
            args = interactive(args)
        else:
            try:
                args.url = normalize_url(args.url)
            except ValueError as e:
                print(f"{C['R']}  ✗ {e}{C['RS']}")
                sys.exit(1)
        args.timeout = min(max(args.timeout, 3), 300)
        args.workers = min(max(args.workers, 1), 32)
        args.crawl = min(max(args.crawl, 0), 5)
        args.max_pages = min(max(args.max_pages, 1), 500)
        cfg = Settings(**{k: v for k, v in vars(args).items() if k not in ("url", "header")})
        cfg.headers = args.header
        grabber = WebGrabberPro(args.url, settings=cfg)
        ok = grabber.run()
        sys.exit(0 if ok else 2)
    except KeyboardInterrupt:
        print(f"\n\n{C['Y']}  [!] اجرا توسط کاربر متوقف شد{C['RS']}")
        sys.exit(130)
    except SystemExit:
        raise
    except Exception as e:
        log = _log_crash(e)
        print(f"\n{C['R']}  ✗ خطای پیش‌بینی‌نشده: {e}{C['RS']}")
        if log:
            print(f"{C['Y']}  جزئیات فنی در این فایل ذخیره شد: {log}{C['RS']}")
        sys.exit(1)


if __name__ == "__main__":
    main()
