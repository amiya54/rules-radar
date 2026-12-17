#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
规范雷达 / Class Rules Radar
============================
监测 CCS / DNV / ABS / LR / BV 五家船级社与 IMO 的规范、规则改版与强制文件生效动态，
输出一期静态 HTML 报告，并维护跨期台账（新增 / 持续跟踪 / 生效倒计时）。

设计原则
- 零第三方依赖（只用标准库），GitHub Actions 上直接跑，不需要 pip install。
- 双通道取数：官方列表页（html）+ 新闻 RSS（rss）。官方页抓不到就降级，不影响整体出报。
- 全部条目保留原始链接，报告只做线索整理，不做法律判断。

用法
  python scripts/radar.py                  # 正常跑一期
  python scripts/radar.py --offline-test   # 用本地缓存/样例数据渲染，不联网
"""

import argparse
import csv
import hashlib
import io
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import date, datetime, timedelta, timezone
from html import unescape
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
CONFIG = ROOT / "config" / "sources.json"
DATA = ROOT / "data"
OUTPUT = ROOT / "output"
ARCHIVE = OUTPUT / "archive"
ITEMS_FILE = DATA / "items.json"
RUNLOG_FILE = DATA / "run_log.json"

UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/120.0 Safari/537.36")
TODAY = date.today()
NOW = datetime.now(timezone.utc)

# ----------------------------------------------------------------------------
# 词表
# ----------------------------------------------------------------------------
REG_STRONG = [
    "rule", "rules", "rule set", "regulation", "regulations", "amendment", "amendments",
    "entry into force", "enters into force", "enter into force", "in force", "statutory", "resolution", "circular",
    "regulatory news", "compliance", "solas", "marpol", "msc", "mepc", "class rule",
    "规范", "规则", "修正案", "修正", "通函", "决议", "生效", "新规", "技术通告", "强制性",
]
REG_ASYNC = ["update", "revised", "revision", "draft", "consultation", "修订", "征求意见"]

# 噪声：导航文字、企业动态、会议/签约类，不算规范改版
NOISE_PAT = [
    "our ", "solutions", "learn more", "read more", "contact us", "book a", "get in touch",
    "战略合作", "签约", "签署", "备忘录", "交流会", "研讨会", "论坛", "峰会", "任命", "收购", "并购",
    "获奖", "荣获", "招聘", "股价", "财报", "业绩", "这场会议", "释放了哪些", "解读会", "发布会",
    "reject", "veto", "sanction", "geopolit", "tariff", "election",
    "增订", "订单", "交付", "封锁", "军事", "军演", "rugby", "cosmetic", "wake surf",
    "lake ", "county", "city council", "school district",
    "praises", "congratulat", "condemn", "sanctions", "state police", "constitutional amendment",
    "appoints", "appointed", "acquires", "acquisition", "partnership", "signs mou",
    "awarded", "wins award", "appointment", "recruit", "share price", "quarterly result",
]
NOISE_EXACT = {
    "rules and regulations", "statutory compliance", "regulatory news", "abs regulatory news",
    "class news", "latest news", "news", "media centre", "media center", "imo regulatory news & trends",
    "eu regulatory news", "shipping decarbonization regulations", "regulatory updates",
}
DOMAIN_TAGS = [
    ("氨燃料", ["ammonia", "氨"]),
    ("甲醇燃料", ["methanol", "甲醇"]),
    ("LNG", ["lng", "liquefied natural gas", "液化天然气"]),
    ("氢燃料", ["hydrogen", "氢"]),
    ("替代燃料", ["alternative fuel", "biofuel", "e-fuel", "替代燃料", "绿色燃料"]),
    ("散货船", ["bulk carrier", "bulker", "散货"]),
    ("油轮", ["tanker", "油轮"]),
    ("集装箱船", ["container", "集装箱"]),
    ("客船/邮轮", ["passenger", "cruise", "客船", "邮轮"]),
    ("消防", ["fire", "firefighting", "消防"]),
    ("救生", ["life-saving", "lifesaving", "救生"]),
    ("结构强度", ["structural", "strength", "hull", "结构", "强度"]),
    ("电气", ["electrical", "electric", "电气"]),
    ("防污染", ["pollution", "marpol", "防污染"]),
    ("温室气体", ["ghg", "eexi", "cii", "decarbon", "emission", "温室气体", "碳"]),
    ("压载水", ["ballast", "压载水"]),
    ("自主船", ["autonomous", "mass", "无人", "自主"]),
    ("网络安全", ["cyber", "网络安全"]),
]

# 生效日期正则
MONTHS = {m: i for i, m in enumerate(
    ["january", "february", "march", "april", "may", "june", "july",
     "august", "september", "october", "november", "december"], start=1)}
RE_ISO = re.compile(r"\b(20\d{2})-(\d{1,2})-(\d{1,2})\b")
RE_EN_DMY = re.compile(r"\b(\d{1,2})\s+(jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)[a-z]*\.?,?\s+(20\d{2})\b", re.I)
RE_EN_MDY = re.compile(r"\b(jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)[a-z]*\.?\s+(\d{1,2}),?\s+(20\d{2})\b", re.I)
RE_EN_MY = re.compile(r"\b(jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)[a-z]*\.?\s+(20\d{2})\b", re.I)
RE_CN = re.compile(r"(20\d{2})\s*年\s*(\d{1,2})\s*月(?:\s*(\d{1,2})\s*日)?")
RE_CN_MD = re.compile(r"(?<!\d)(\d{1,2})\s*月\s*(\d{1,2})\s*日")
RE_YEAR_CN = re.compile(r"(20\d{2})\s*年(?=[^。；;]{0,10}(?:生效|施行|实施))")
RE_YEAR_EN = re.compile(r"(?:\bin\b|\bfrom\b|\buntil\b|\bby\b|\bduring\b|as of|at least|early|late|mid|effective)[\s-]+(20\d{2})\b", re.I)
RE_EN_D = re.compile(r"(?<!\d)(\d{1,2})\s+(jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)[a-z]*\b", re.I)
MON_IDX = {m[:3]: i for m, i in MONTHS.items()}


def is_noise(title):
    t = title.strip().lower()
    if t in NOISE_EXACT:
        return True
    if len(title.strip()) < 16:
        return True
    return any(p in t for p in NOISE_PAT)


# 与「船舶设计/建造规范」无关的题材：地方通航管制、天气预警、贸易协定、社会新闻。
# 这些能通过海事门（因为有"港/船"字样），但对船厂技术中心没有参考价值。
OFFTOPIC_PAT = [
    "禁限航", "定线制", "航行警告", "大风", "台风", "寒潮", "橙警", "黄色预警",
    "蓝色预警", "红色预警", "能见度不良", "渔船管控", "三无船舶",
    "tariff", "export ban", "trade deal",
    "plastic pellet", "crackdown", "smuggl", "human traffick",
    "ferry accident", "capsiz", "rescue operation", "oil spill clean",
]
OFFTOPIC_RE = re.compile(r"\bfta\b|\bnurdles?\b|\bsanctions?\b", re.I)


def is_offtopic(text):
    low = text.lower()
    if any(p in low for p in OFFTOPIC_PAT):
        return True
    return bool(OFFTOPIC_RE.search(text))


# 机构名识别：标题里明确点名了谁，就归谁。
# 起因：Google News 按查询抓取，"CCS 规范"查询会命中 DNV 的新闻，导致 DNV 内容挂在 CCS 栏目下。
ORG_HINTS = [
    ("CCS", ["中国船级社", "ccs ", "ccs:", "ccs（", "chinese classification society"]),
    ("DNV", ["dnv", "det norske veritas"]),
    ("ABS", ["american bureau of shipping", "abs rules", "abs class", "eagle.org"]),
    ("LR", ["lloyd's register", "lloyds register", "lloyd’s register", "lr class"]),
    ("BV", ["bureau veritas", "bv marine"]),
    ("IMO", ["imo ", "imo:", "国际海事组织", "international maritime organization",
             "msc ", "mepc ", "msc.", "mepc."]),
]


def org_mentions(text):
    """返回标题中明确点名的机构 → 首次出现位置（按位置排序，越靠前越是标题主语）。"""
    low = " " + text.lower() + " "
    hits = {}
    for org, keys in ORG_HINTS:
        pos = [low.find(k) for k in keys if k in low]
        if pos:
            hits[org] = min(pos)
    # 单独出现的 ABS 极易误撞（"abs" 是常用词），必须带船级社语境
    if "ABS" not in hits and re.search(r"\babs\b", low) and any(
            w in low for w in ("class", "bureau", "rule", "guide", "requirement")):
        hits["ABS"] = low.find("abs")
    return hits


def normalize_org(src_org, text):
    """按标题内容校正机构归属。

    - 标题点名的机构包含源机构 → 保持（联合发布时各自栏目出现都合理）；
    - 标题只点名了别家 → 改归标题主语那一家（取最靠前出现的）；
    - 标题未点名任何机构 → 保持源机构。
    """
    hits = org_mentions(text)
    if not hits or src_org in hits:
        return src_org
    return min(hits, key=hits.get)


# ----------------------------------------------------------------------------
# 网络
# ----------------------------------------------------------------------------
def proxies():
    env = (os.environ.get("RADAR_PROXY") or os.environ.get("HTTPS_PROXY")
           or os.environ.get("https_proxy") or "").strip()
    if env:
        return {"http": env, "https": env}
    return {}


def fetch(url, timeout=25, retries=2):
    # 源页面偶尔会带进不可见控制字符，直接丢给 urllib 会抛 InvalidURL
    url = re.sub(r"[\x00-\x1f\x7f\u200b-\u200d\ufeff\s]", "", url)
    """返回 (status, bytes)。失败重试，最终返回 (0, b\"\")。"""
    req = urllib.request.Request(url, headers={
        "User-Agent": UA,
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "zh-CN,zh;q=0.9,en;q=0.8",
        "Accept-Encoding": "identity",
    })
    px = proxies()
    opener = urllib.request.build_opener(
        urllib.request.ProxyHandler(px) if px else urllib.request.ProxyHandler({}))
    last = ""
    for i in range(retries + 1):
        try:
            with opener.open(req, timeout=timeout) as r:
                return r.status, r.read()
        except urllib.error.HTTPError as e:
            last = f"HTTP {e.code}"
            if e.code in (403, 404, 410):
                break
        except Exception as e:  # noqa: BLE001
            last = type(e).__name__ + ": " + str(e)[:80]
        time.sleep(1.2 * (i + 1))
    print(f"    ! 抓取失败 {last} -> {url[:90]}")
    return 0, b""


# ----------------------------------------------------------------------------
# 解析
# ----------------------------------------------------------------------------
def parse_rss(raw):
    out = []
    try:
        root = ET.fromstring(raw)
    except ET.ParseError:
        return out
    for it in root.iter("item"):
        t = (it.findtext("title") or "").strip()
        l = (it.findtext("link") or "").strip()
        d = (it.findtext("pubDate") or "").strip()
        desc = re.sub(r"<[^>]+>", " ", it.findtext("description") or "")
        if t and l:
            out.append({"title": t, "link": l, "date_raw": d,
                        "summary": unescape(re.sub(r"\s+", " ", desc)).strip()[:300]})
    for it in root.iter("{http://www.w3.org/2005/Atom}entry"):
        t = (it.findtext("{http://www.w3.org/2005/Atom}title") or "").strip()
        lk = it.find("{http://www.w3.org/2005/Atom}link")
        l = (lk.get("href") if lk is not None else "") or ""
        d = (it.findtext("{http://www.w3.org/2005/Atom}updated") or "").strip()
        if t and l:
            out.append({"title": t, "link": l, "date_raw": d, "summary": ""})
    return out


RE_A = re.compile(r'<a\b[^>]*href="([^"]+)"[^>]*>(.*?)</a>', re.S | re.I)


def parse_html_listing(raw, cfg):
    html = raw.decode("utf-8", "ignore")
    out, seen = [], set()
    for href, inner in RE_A.findall(html):
        text = unescape(re.sub(r"<[^>]+>", " ", inner))
        text = re.sub(r"\s+", " ", text).strip()
        if len(text) < 18 or len(text) > 220:
            continue
        if cfg.get("href_include") and not any(k.lower() in href.lower() for k in cfg["href_include"]):
            continue
        gate = [k.lower() for k in cfg.get("keyword_gate", [])]
        if gate and not any(k in text.lower() for k in gate):
            continue
        if href.startswith("/"):
            href = "https://" + urllib.parse.urlparse(cfg["url"]).netloc + href
        if not href.startswith("http") or href in seen:
            continue
        seen.add(href)
        out.append({"title": text, "link": href, "date_raw": "", "summary": ""})
        if len(out) >= int(cfg.get("limit", 20)):
            break
    return out


RE_TR = re.compile(r"<tr[^>]*>([\s\S]*?)</tr>", re.I)
RE_TD = re.compile(r"<t[dh][^>]*>([\s\S]*?)</t[dh]>", re.I)


def _plain(s):
    return re.sub(r"\s+", " ", unescape(re.sub(r"<[^>]+>", " ", s))).strip()


def _list_date(s):
    """'1 Jan 2026' / '1 Sept 2026' 这类清单里的日期。"""
    m = re.match(r"^\s*(\d{1,2})\s+([A-Za-z]{3,4})\.?\s+(\d{4})", s or "")
    if not m:
        return None
    mo = MON_IDX.get(m.group(2).lower()[:3])
    if not mo:
        return None
    try:
        return date(int(m.group(3)), mo, int(m.group(1)))
    except ValueError:
        return None


def _table_title(desc, res):
    """清单表的描述按整段写，取第一个分句做标题，决议号缀在后面保证不撞 key。"""
    main = re.split(r"\s+[-\u2013\u2014]\s+|\.\s", desc, 1)[0].strip().rstrip(" .;,")
    if len(main) > 120:
        main = main[:120].rsplit(" ", 1)[0] + "…"
    m = re.search(r"(?:MSC|MEPC)\.?\s*\d+\s*\(\s*\d+\s*\)", res or "")
    tag = " (" + re.sub(r"\s+", "", m.group(0)) + ")" if m else ""
    return (main + tag).strip()


def parse_table_listing(raw, cfg):
    """官方「生效日期清单」表格：日期列向下继承，第二列文书与描述，第三列决议号。

    IMO 的 Amendments to IMO instruments 页就是这种结构。日期由官方直接给出，
    不用再从正文里猜——这是把倒计时做准的关键，新闻稿几乎从不写生效日。
    """
    html = raw.decode("utf-8", "ignore")
    m = re.search(r"<table[\s\S]*?</table>", html, re.I)
    if not m:
        return []
    out, cur, seen = [], None, set()
    for tr in RE_TR.findall(m.group(0)):
        cells = [_plain(c) for c in RE_TD.findall(tr)]
        if len(cells) < 3:
            continue
        d = _list_date(cells[0])
        if d:
            cur = d
        desc, res = cells[1], cells[2]
        if not cur or not desc or not re.search(r"[A-Za-z\u4e00-\u9fa5]{3}", desc):
            continue
        # 分组标题行（“SOLAS and IGC and IGF Code”这种）：只有类别名、没有决议号
        if not res and len(desc) < 56:
            continue
        title = _table_title(desc, res)
        if not title or title in seen:
            continue
        seen.add(title)
        out.append({"title": title, "link": cfg["url"], "date_raw": "",
                    "summary": desc[:280] + ("｜" + res if res else ""),
                    "eif_hard": cur.isoformat()})
        if len(out) >= int(cfg.get("limit", 60)):
            break
    return out


def parse_csv_listing(raw, cfg):
    """CSV 型清单（政府开放数据，如香港海事处 MSIN）。

    cfg["columns"] 把语义名映射到表头名或列下标，换一家数据源只改配置不动代码。
    """
    text = raw.decode("utf-8-sig", "ignore")
    rows = list(csv.reader(io.StringIO(text)))
    if not rows:
        return []
    head = [c.strip() for c in rows[0]]
    spec = cfg.get("columns") or {}
    idx = {}
    for k, v in spec.items():
        if isinstance(v, str) and v in head:
            idx[k] = head.index(v)
        elif isinstance(v, int):
            idx[k] = v

    def cell(r, k):
        i = idx.get(k)
        return r[i].strip() if isinstance(i, int) and 0 <= i < len(r) else ""

    gate = [k.lower() for k in cfg.get("keyword_gate", [])]
    deny = [k.lower() for k in cfg.get("deny", [])]
    out = []
    for r in rows[1:]:
        title, note, link = cell(r, "title"), cell(r, "note"), cell(r, "link")
        no = cell(r, "no")
        full = (title + " " + note).strip()
        if not link.startswith("http") or len(full) < 8:
            continue
        # 打包下载入口不是通函，别混进条目
        if re.search(r"\.(zip|xlsx?|docx?|7z)$", link, re.I):
            continue
        low = full.lower()
        if gate and not any(k in low for k in gate):
            continue
        if deny and any(k in low for k in deny):
            continue
        # 编号缀进标题：同一事项会以不同通函号多次发布，不编号就会在去重时被合并掉
        head = (title if len(title) >= 12 else full)[:140]
        if no and no not in head:
            head = f"{head}（MSIN {no}）"
        out.append({"title": head, "link": link, "date_raw": cell(r, "date"),
                    "summary": note[:200]})
        if len(out) >= int(cfg.get("limit", 40)):
            break
    return out


def parse_pubdate(s):
    if not s:
        return None
    s = s.strip()
    for fmt in ("%a, %d %b %Y %H:%M:%S %z", "%a, %d %b %Y %H:%M:%S %Z",
                "%Y-%m-%dT%H:%M:%S%z", "%Y-%m-%dT%H:%M:%SZ", "%Y-%m-%d", "%Y/%m/%d"):
        try:
            dt = datetime.strptime(s.replace("GMT", "+0000"), fmt)
            return dt.date()
        except ValueError:
            continue
    m = RE_ISO.search(s)
    if m:
        try:
            return date(int(m.group(1)), int(m.group(2)), int(m.group(3)))
        except ValueError:
            return None
    return None


def clean_title(t):
    """Google News 标题形如 'Title - Reuters'，拆出来源。"""
    t = unescape(t).strip()
    src = ""
    if " - " in t:
        head, tail = t.rsplit(" - ", 1)
        if 2 < len(tail) < 40 and len(head) > 15:
            t, src = head.strip(), tail.strip()
    return t, src


def find_eif(text, ref=None):
    """从标题+摘要里抽生效日期，返回 date 或 None。ref 为发布日期，用于补年份。"""
    low = text.lower()
    if not any(k in low for k in ("entry into force", "enters into force", "enter into force",
                                  "in force", "take effect", "takes effect", "effective",
                                  "生效", "施行", "applicable from")):
        if "生效" not in text:
            return None, ""
    if isinstance(ref, str):
        try:
            ref = date.fromisoformat(ref[:10])
        except ValueError:
            ref = None
    ref_year = (ref or TODAY).year
    cands = []
    for m in RE_ISO.finditer(text):
        try:
            cands.append(date(int(m.group(1)), int(m.group(2)), int(m.group(3))))
        except ValueError:
            pass
    for m in RE_EN_DMY.finditer(text):
        mo = MON_IDX.get(m.group(2).lower()[:3])
        if mo:
            cands.append(date(int(m.group(3)), mo, int(m.group(1))))
    for m in RE_EN_MDY.finditer(text):
        mo = MON_IDX.get(m.group(1).lower()[:3])
        if mo:
            cands.append(date(int(m.group(3)), mo, int(m.group(2))))
    for m in RE_EN_MY.finditer(text):
        mo = MON_IDX.get(m.group(1).lower()[:3])
        if mo:
            cands.append(date(int(m.group(2)), mo, 1))
    for m in RE_CN.finditer(text):
        y, mo = int(m.group(1)), int(m.group(2))
        d = int(m.group(3)) if m.group(3) else 1
        try:
            cands.append(date(y, mo, d))
        except ValueError:
            pass
    # 不带年份的写法（"10月1日" / "31 August"）：用发布日期补年，若已过则顺延一年
    if not cands:
        for m in RE_CN_MD.finditer(text):
            try:
                c = date(ref_year, int(m.group(1)), int(m.group(2)))
                cands.append(c if c >= TODAY - timedelta(days=45) else c.replace(year=ref_year + 1))
            except ValueError:
                pass
        for m in RE_EN_D.finditer(text):
            mo = MON_IDX.get(m.group(2).lower()[:3])
            if mo:
                try:
                    c = date(ref_year, mo, int(m.group(1)))
                    cands.append(c if c >= TODAY - timedelta(days=45) else c.replace(year=ref_year + 1))
                except ValueError:
                    pass
    valid = [c for c in cands if TODAY - timedelta(days=400) <= c <= TODAY + timedelta(days=900)]
    if valid:
        d = max(valid)
        return d, eif_precision(text, d)
    m = RE_YEAR_CN.search(text)
    if m:
        y = int(m.group(1))
        if TODAY.year - 1 <= y <= TODAY.year + 3:
            return date(y, 1, 1), "year"
    # 英文只写年份（"in 2027" / "until at least 2028" / "from 2029"）
    for m in RE_YEAR_EN.finditer(text):
        y = int(m.group(1))
        if TODAY.year <= y <= TODAY.year + 5:
            return date(y, 1, 1), "year"
    return None, ""



def eif_precision(text, d):
    """判断生效日期的精度：日 / 月 / 年。"""
    y, m, dd = d.year, d.month, d.day
    if dd != 1:
        return "day"
    if re.search(rf"{y}\s*年\s*{m}\s*月\s*{dd}\s*日", text) or \
       re.search(rf"{m}\s*月\s*{dd}\s*日", text) or \
       re.search(rf"{dd}\s+(jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)", text, re.I):
        return "day"
    if re.search(rf"{y}\s*年\s*{m}\s*月", text):
        return "month"
    if re.search(rf"{y}-{m:02d}-{dd:02d}", text):
        return "day"
    return "month"


def classify(title, summary):
    low = (title + " " + summary).lower()
    if any(k in low for k in ("entry into force", "enters into force", "takes effect", "生效", "施行")):
        return "生效提醒"
    if any(k in low for k in ("amendment", "amendments", "修正案")):
        return "修正案"
    if any(k in low for k in ("resolution", "circular", "决议", "通函")):
        return "决议/通函"
    if any(k in low for k in ("regulatory news", "statutory alert", "regulatory update", "通报", "技术通告")):
        return "法规通报"
    if any(k in low for k in ("requirements", "requirement", "convention", "code of", "公约", "要求", "指南")):
        return "要求/指南"
    if any(k in low for k in ("rule", "rules", "rule set", "规范", "规则")):
        return "规则改版"
    return "行业动态"


def domain_tags(text):
    low = text.lower()
    return [name for name, keys in DOMAIN_TAGS if any(k in low for k in keys)]


def score(item):
    s = 15
    low = (item["title"] + " " + item.get("summary", "")).lower()
    if any(k in low for k in REG_STRONG):
        s += 30
    if any(k in low for k in REG_ASYNC):
        s += 5
    if item["org"] in ("CCS", "DNV", "ABS", "LR", "BV", "IMO"):
        s += 12
    if item.get("official"):
        s += 8
    if item["tags"]:
        s += min(18, 6 * len(item["tags"]))
    if item.get("eif"):
        d = (item["eif"] - TODAY).days
        if 0 <= d <= 90:
            s += 22
        elif 0 <= d <= 365:
            s += 14
        elif d < 0:
            s += 4
    return min(100, s)


# ----------------------------------------------------------------------------
# 主流程
# ----------------------------------------------------------------------------
def load_json(p, default):
    try:
        return json.loads(Path(p).read_text(encoding="utf-8"))
    except Exception:  # noqa: BLE001
        return default


def load_ledger():
    """台账是核心资产：文件损坏时宁可让本次运行失败，也不能静默当空表——
    空表起步会把全部抓到的条目当新条目重录，直接覆盖掉整个历史台账
    （2026-11-24 事故：上游截断的 items.json 让 112 条台账缩成 52 条全新条目）。"""
    p = Path(ITEMS_FILE)
    if not p.exists():
        return {}
    try:
        data = json.loads(p.read_text(encoding="utf-8"))
    except json.JSONDecodeError as e:
        raise SystemExit(
            f"[致命] 台账 {p} JSON 损坏（{e}）。拒绝以空台账覆盖历史；"
            f"请从仓库最近一次完好提交恢复该文件后再跑。")
    if not isinstance(data, dict):
        raise SystemExit(f"[致命] 台账 {p} 结构异常（非对象），拒绝覆盖。")
    return data


def save_ledger(ledger):
    """原子写台账：先写临时文件再替换，进程中断不会留下截断的 JSON。"""
    ITEMS_FILE.parent.mkdir(parents=True, exist_ok=True)
    tmp = ITEMS_FILE.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(ledger, ensure_ascii=False, indent=1), encoding="utf-8")
    os.replace(tmp, ITEMS_FILE)


def key_of(org, title):
    norm = re.sub(r"[^0-9a-z\u4e00-\u9fa5]+", "", title.lower())[:90]
    return hashlib.md5((org + "|" + norm).encode()).hexdigest()[:16]


def _tokens(title):
    t = re.sub(r"(中国船级社|船级社|lloyd'?s register|bureau veritas|american bureau of shipping|"
               r"dnv|abs|lr|bv|ccs|imo)", " ", title.lower())
    t = re.sub(r"[^0-9a-z\u4e00-\u9fa5]+", " ", t)
    words = [w for w in t.split() if len(w) > 1]
    cjk = "".join(ch for ch in t if "\u4e00" <= ch <= "\u9fa5")
    grams = {cjk[i:i + 2] for i in range(max(0, len(cjk) - 1))}
    return set(words) | grams


def similar(a, b):
    ta, tb = _tokens(a), _tokens(b)
    if not ta or not tb:
        return False
    inter = len(ta & tb)
    return inter / len(ta | tb) >= 0.5


# 船级社规范按版本年月发布、当月 1 日生效是行业惯例（如 "DNV 2026 年 7 月版…入级规范"）。
# 必须同时命中"规范/规则"类词，防止把《LR 船级新闻 07/2026》这类期刊期号当成生效日。
RE_VER_EIF = re.compile(r"(\d{4})\s*年\s*(1[0-2]|[1-9])\s*月版")
RE_VER_GATE = re.compile(r"(规范|规则|标准|指南|入级|rules|standards|guidelines)", re.I)


def eif_from_version(title):
    m = RE_VER_EIF.search(title or "")
    if not m or not RE_VER_GATE.search(title or ""):
        return None
    try:
        return date(int(m.group(1)), int(m.group(2)), 1)
    except ValueError:
        return None


def collect(cfg, offline=False):
    items, health = [], []
    for src in cfg["sources"]:
        if not src.get("enabled", True):
            continue
        print(f"  · {src['id']:<16} {src['name']}")
        if offline:
            health.append({"id": src["id"], "name": src["name"], "status": "跳过",
                           "count": 0, "note": "离线测试"})
            continue
        status, raw = fetch(src["url"])
        rows = []
        if status == 200 and raw:
            if src["type"] == "rss":
                rows = parse_rss(raw)
            elif src["type"] == "table":
                rows = parse_table_listing(raw, src)
            elif src["type"] == "csv":
                rows = parse_csv_listing(raw, src)
            else:
                rows = parse_html_listing(raw, src)
        status_txt = "OK" if rows else ("空" if status == 200 else f"失败({status})")
        health.append({"id": src["id"], "name": src["name"], "status": status_txt,
                       "count": len(rows), "note": ""})
        print(f"    -> {status_txt} {len(rows)} 条")
        for r in rows[: int(src.get("limit", 20))]:
            title, rss_src = clean_title(r["title"])
            title = re.sub(r"\s*-\s*船级社\s*$", "", title).strip()
            title = re.sub(r"^(News Content Hub|News)\s*[-–—:]\s*", "", title).strip()
            low = (title + " " + r.get("summary", "")).lower()
            # 清单型源的条目本身就是规则条文，不走新闻关键词门控，也不再判题材
            hard = bool(r.get("eif_hard"))
            if src["type"] == "rss" and not any(k in low for k in REG_STRONG):
                continue
            if is_noise(title):
                continue
            pub = parse_pubdate(r.get("date_raw", ""))
            # 「新增」必须是新近报道：240 天宽门曾让半年前的文章顶着"本期新增"进场
            if pub and (TODAY - pub).days > int(src.get("max_age_days", 60)):
                continue
            if src["type"] == "rss" and pub is None:
                # rss 一定带 pubDate，解析不出来说明条目异常，宁缺毋滥
                continue
            if hard:
                eif = date.fromisoformat(r["eif_hard"])
                eif_prec = "day"
            else:
                eif, eif_prec = find_eif(title + " " + r.get("summary", ""), ref=pub)
                if not eif:
                    veif = eif_from_version(title)
                    if veif:
                        eif, eif_prec = veif, "month"
                if not is_maritime(title + " " + r.get("summary", "")):
                    continue
                if is_offtopic(title + " " + r.get("summary", "")):
                    continue
            # 清单型源的归属由配置固定：表格/CSV 里常出现别家机构名，按标题反推会张冠李戴
            org = (src["org"] if src["type"] in ("table", "csv")
                   else normalize_org(src["org"], title))
            rec = {
                "org": org, "org_cn": src["org_cn"] if org == src["org"] else ORG_CN.get(org, org),
                "title": title, "link": r["link"], "summary": r.get("summary", ""),
                "pub": pub.isoformat() if pub else "",
                "eif": eif.isoformat() if eif else "",
                "eif_prec": eif_prec,
                "type": classify(title, r.get("summary", "")),
                "tags": domain_tags(title + " " + r.get("summary", "")),
                "source": src["name"], "origin": rss_src or src["org"],
                "official": bool(src.get("official")),
                "favicon": "",
            }
            if hard:
                rec["eif_src"] = "list"
                rec["fixed_org"] = True
                # 清单里早已生效的条目是规则索引，不该挤进「本期新增」刷屏
                if (eif - TODAY).days < -180:
                    rec["suppress"] = True
            elif src["type"] == "csv":
                rec["fixed_org"] = True
            rec["score"] = score({**rec, "eif": eif})
            # 清单条目的差异全在标题末尾（决议号 / 通函编号），而 key_of 只取前 90 字符，
            # 同系列条目会撞成一个 key 被互相覆盖——所以把日期放在 key 的最前面
            if hard:
                seed = rec["eif"] + "|" + rec["title"]
            elif src["type"] == "csv":
                seed = (rec["pub"] or "") + "|" + rec["title"]
            else:
                seed = rec["title"]
            rec["key"] = key_of(rec["org"], seed)
            items.append(rec)
        time.sleep(0.4)
    # 去重：先按规范化标题，再做同机构内近似标题合并（"launches new rules" / "released new rules"）
    best = {}
    for it in items:
        k = it["key"]
        if k not in best or it["score"] > best[k]["score"]:
            best[k] = it
    uniq = sorted(best.values(), key=lambda x: -x["score"])
    merged = []
    for it in uniq:
        # 官方清单条目逐条对应一条法规，标题长得像也不能合并——并掉就丢规则
        if it.get("eif_src") == "list":
            merged.append(it)
            continue
        # 跨机构也要合并：同一条新闻常被多家媒体转述，落进不同查询源就会重复出现
        dup = next((m for m in merged
                    if m.get("eif_src") != "list"
                    and (similar(m["title"], it["title"]) or _variant_same(m, it))), None)
        if dup:
            dup["tags"] = sorted(set(dup["tags"]) | set(it["tags"]))
            if not dup.get("eif") and it.get("eif"):
                dup["eif"] = it["eif"]
                dup["eif_prec"] = it.get("eif_prec", "")
            dup["score"] = max(dup.get("score", 0), it.get("score", 0))
            # 官方源优先：官方条目替换掉媒体转述的说法
            if it.get("official") and not dup.get("official"):
                for f in ("org", "org_cn", "title", "link", "summary", "source", "official"):
                    dup[f] = it[f]
            others = dup.setdefault("also", [])
            if it["link"] != dup["link"] and it["link"] not in [a["link"] for a in others]:
                others.append({"org": it["org"], "source": it["source"], "link": it["link"]})
            continue
        merged.append(it)
    return merged, health



# 英文标题比对用的停用词：都是规范新闻里的框架词，不构成事件区分度
_EN_STOP = {"into", "force", "enters", "entry", "effect", "take", "takes", "will",
            "from", "have", "been", "that", "this", "with", "under", "about",
            "amendments", "amendment", "code", "rules", "rule", "maritime",
            "international", "organisation", "organization", "ships", "ship",
            "marine", "regulation", "regulations", "measures", "measure"}


def _en_terms(title):
    return {w for w in re.findall(r"[a-z]{4,}", (title or "").lower()) if w not in _EN_STOP}


def _variant_same(m, it):
    """同事件变体判定：同生效日且英文内容词/中文显著词重合≥2。

    用于抓"同一新闻换媒体、换措辞重新出现"的场景——标题不同导致 key 不同，
    similar() 的 0.5 阈值对中英混合、改写标题抓不住，得靠内容词兜底。
    """
    if not (m.get("eif") and m.get("eif") == it.get("eif")):
        return False
    return (len(_en_terms(m.get("title", "")) & _en_terms(it.get("title", ""))) >= 2
            or len(_sig_terms(m) & _sig_terms(it)) >= 2)


def _consolidate(ledger):
    """台账自愈：同生效日且显著词重合≥2 的历史条目一次性归并（如同一条约的英文原题+两个中文译法）。

    贪心聚类：新条目跟组内任一成员命中即并入，避免「英文原题没中文映照、
    两条中文译法互相对不上第一条」时漏并。
    """
    groups = {}
    for k, v in ledger.items():
        if v.get("eif") and v.get("eif_src") != "list":
            groups.setdefault(v["eif"], []).append((k, v))
    n = 0
    for arr in groups.values():
        keep_k, keep = arr[0]
        members = [keep]
        # 多轮扫描：第 1 轮并进来的成员可能恰好是另一条待并条目的命中对象
        pending = arr[1:]
        for _ in range(len(pending) + 1):
            rest = []
            progressed = False
            for k, v in pending:
                hit = any((len(_sig_terms(m) & _sig_terms(v)) >= 2) or
                          (len(_en_terms(m.get("title", "")) & _en_terms(v.get("title", ""))) >= 2)
                          for m in members)
                if not hit:
                    rest.append((k, v))
                    continue
                keep["times_seen"] = max(keep.get("times_seen", 1), v.get("times_seen", 1))
                keep["score"] = max(keep.get("score", 0), v.get("score", 0))
                if not keep.get("title_zh") and v.get("title_zh"):
                    keep["title_zh"] = v["title_zh"]
                oa = keep.setdefault("also", [])
                known = {a.get("link") for a in oa} | {keep.get("link")}
                if v.get("link") and v["link"] not in known:
                    oa.append({"org": v.get("org", ""), "source": v.get("source", ""), "link": v["link"]})
                oa.extend(a for a in (v.get("also") or [])
                          if a.get("link") and a["link"] not in known)
                del ledger[k]
                members.append(v)
                n += 1
                progressed = True
            pending = rest
            if not progressed:
                break
    if n:
        print(f"[合并] 同事件台账条目归并 {n} 条")
    return n


def merge_ledger(fresh):
    ledger = load_ledger()
    today_s = TODAY.isoformat()
    _consolidate(ledger)
    for it in fresh:
        k = it["key"]
        if k not in ledger and not it.get("fixed_org"):
            # 跨期近似合并：同一条新闻被不同媒体转述时标题有差异，按相似度挂到台账已有条目上，
            # 避免"同一事件每周换个标题重新入库"。清单条目一条对一条规则，不能这样并。
            old = next((v for v in ledger.values()
                        if similar(v.get("title", ""), it["title"])
                        or (not v.get("eif_src") == "list" and not v.get("fixed_org")
                            and _variant_same(v, it))), None)
            if old:
                k = old["key"]
                it["key"] = k
                it["also"] = (it.get("also") or []) + (old.get("also") or [])
        if k in ledger:
            old = ledger[k]
            old["last_seen"] = today_s
            old["times_seen"] = old.get("times_seen", 1) + 1
            old["score"] = max(old.get("score", 0), it["score"])
            # 官方清单给的日期是硬日期，优先级高于此前从正文里猜出来的
            if it.get("eif") and (not old.get("eif") or it.get("eif_src") == "list"):
                old["eif"] = it["eif"]
                old["eif_prec"] = it.get("eif_prec", "")
                if it.get("eif_src"):
                    old["eif_src"] = it["eif_src"]
            old["tags"] = sorted(set(old.get("tags", [])) | set(it["tags"]))
            # 各期采集到的其他来源链接持续归并到同一条目下
            if it.get("also"):
                oa = old.setdefault("also", [])
                known = {a.get("link") for a in oa} | {old.get("link")}
                oa.extend(a for a in it["also"] if a.get("link") and a["link"] not in known)
            it["first_seen"] = old.get("first_seen", today_s)
            it["status"] = "持续跟踪" if old.get("first_seen") != today_s else "本期新增"
            it["times_seen"] = old["times_seen"]
            if old.get("closed"):
                it["closed"] = True
        else:
            it["first_seen"] = today_s
            it["status"] = "本期新增"
            it["times_seen"] = 1
        ledger[k] = it
    # 观察池结案：连续 6 期仍挖不到生效日的普通媒体稿自动归档，不再长期占着跟踪区
    # （官方清单/固定机构条目豁免；有生效日的条目走倒计时，也无需结案）
    closed_n = 0
    for v in ledger.values():
        if (not v.get("eif") and not v.get("fixed_org")
                and v.get("times_seen", 1) >= 6 and not v.get("closed")):
            v["closed"] = True
            closed_n += 1
    if closed_n:
        print(f"[结案] {closed_n} 条连续 6 期无生效日的条目移出跟踪区（台账保留，出现新进展可复活）")
    # 收尾再并一轮：开跑前的自愈只覆盖历史台账，本期刚收进来的重复条目要在这一步才归并，
    # 否则"被并掉的 key 下期又会从新条目里长回来"
    _consolidate(ledger)
    # 现行规则复核：过滤规则每期都在收紧，老条目必须跟着重判，否则报告里会一直挂着早期漏网的内容
    dropped, rekeyed = [], 0
    for k, v in list(ledger.items()):
        # 清单型源：条目本身就是规则条文，机构由配置固定，不做题材过滤也不按标题反推
        if v.get("eif_src") == "list" or v.get("fixed_org"):
            continue
        txt = v.get("title", "") + " " + v.get("summary", "")
        reason = ("噪声" if is_noise(v.get("title", "")) else
                  "海事无关" if not is_maritime(txt) else
                  "题材无关" if is_offtopic(txt) else "")
        if reason:
            dropped.append({"title": v.get("title", ""), "org": v.get("org", ""),
                            "reason": reason, "first_seen": v.get("first_seen", "")})
            del ledger[k]
            continue
        # 机构归属同样要回溯校正（早期按查询源分错了机构）
        new_org = normalize_org(v.get("org", ""), v.get("title", ""))
        if new_org != v.get("org"):
            v["org"] = new_org
            v["org_cn"] = ORG_CN.get(new_org, new_org)
            nk = key_of(new_org, v.get("title", ""))
            if nk != k:
                del ledger[k]
                ledger[nk] = v
                rekeyed += 1
    if dropped:
        print(f"[台账] 复核剔除 {len(dropped)} 条：")
        for d in dropped:
            print(f"    - ({d['reason']}) {d['title'][:70]}")
    if rekeyed:
        print(f"[台账] 校正机构归属 {rekeyed} 条")
    # 清理 120 天没再出现的；但尚未生效的条目一律保留——远期生效的规则往往只被提一次，
    # 按 "没再出现就删" 会在生效前把它清掉，倒计时区因此越跑越空
    cut = (TODAY - timedelta(days=120)).isoformat()
    kept = {}
    for k, v in ledger.items():
        if v.get("last_seen", today_s) >= cut:
            kept[k] = v
        elif (v.get("eif") or "") >= today_s:
            kept[k] = v
    pruned = len(ledger) - len(kept)
    if pruned:
        print(f"[台账] 清理 {pruned} 条 120 天未再现且已生效/无日期的条目")
    ledger = kept
    save_ledger(ledger)
    return ledger, fresh


# ----------------------------------------------------------------------------
# AI 增强（DeepSeek）：中文映照标题 + 本期重点解读；失败不阻塞出报
# ----------------------------------------------------------------------------
AI_URL = "https://api.deepseek.com/chat/completions"
AI_MODEL = "deepseek-chat"


def ai_enhance(fresh, ledger):
    """返回 ai 字典（overall/points/model），失败或未配置时返回 None。"""
    key = (os.environ.get("DEEPSEEK_API_KEY") or "").strip()
    if not key:
        print("[AI] 未配置 DEEPSEEK_API_KEY，跳过 AI 增强")
        return None
    targets = sorted(fresh, key=lambda x: -x["score"])[:30]
    if not targets:
        return None
    # 旧条目回溯：台账里还没识别到生效日期的条目每期补 15 条，逐期把倒计时区补全
    seen = {it["key"] for it in targets}
    undated = [v for k, v in ledger.items() if k not in seen and not v.get("eif")]
    undated.sort(key=lambda x: -x.get("score", 0))
    targets += undated[:15]

    lines = []
    fresh_keys = {it["key"] for it in fresh}
    for i, it in enumerate(targets):
        summ = (it.get("summary") or "")[:160]
        tag = " | fresh=1" if it["key"] in fresh_keys else " | fresh=0(旧条目，仅挖日期/翻译)"
        lines.append(f"[{i}] org={it['org']} | type={it['type']} | eif={it.get('eif') or '-'}{tag}\n"
                     f"title: {it['title']}\nsummary: {summ}")
    listing = "\n".join(lines)
    # 把台账倒计时区也喂给 AI，解读"生效节点"段才有据可依
    up = sorted((v for v in ledger.values() if v.get("eif") and v["eif"] >= TODAY.isoformat()),
                key=lambda x: x["eif"])[:15]
    up_lines = [f"- {v['eif']}（剩 {(date.fromisoformat(v['eif']) - TODAY).days} 天）"
                f"[{v.get('org')}] {v.get('title_zh') or v.get('title', '')}" for v in up]
    user_prompt = f"""以下是本期自动采集的船级社/IMO 规范动态条目（按相关度排序，fresh=1 为本期新增，fresh=0 为往期跟踪条目）。请完成三件事：

1. 给每个条目的英文标题写一个简洁的中文映照标题（zh）。要求：机构缩写（CCS/DNV/ABS/LR/BV/IMO）与文件编号保留原文；
   只翻译标题本身，不要加解释。
2. 从中挑出 4~8 条最值得船厂技术部门注意的条目（优先：即将生效的强制要求、影响船型广的规范改版、
   涉及新燃料/安全的修正案），写 2~3 句理由（落到具体条款、船型、时间点或影响面）。不要选纯新闻类条目。
   【highlights 只能从 fresh=1 的条目里选】，不要选往期条目。
3. 从条目的标题/摘要中提取明确的生效/施行日期（dates）。【只允许提取原文中明确写出的日期】，
   原文没有具体日期就绝对不要输出该条目，禁止推测或编造。eif 已有日期的条目（eif != '-'）跳过。
   若原文只写年份（如 "in 2027" / "2028年生效"），日期填该年 01-01 即可。
   日期格式 YYYY-MM-DD，年份缺失时按上下文合理补全；只输出今天之后、5 年以内的日期。

条目列表：
{listing}

台账生效倒计时现状（写【生效节点】段时以此为依据，highlights 仍只能从上面 fresh=1 的条目里选）：
{chr(10).join(up_lines) or '-（暂无未来生效条目）'}

【overall 的写作要求】600~800 字中文深度解读，必须分四段，段首分别用【本期主线】【生效节点】【机构动向】【建议关注】标注，段与段之间用空行分隔：
- 【本期主线】2~3 句概括本期规范动态的整体走向；
- 【生效节点】结合倒计时现状，讲清最近半年到一年内的关键生效时间点、涉及哪些船型/系统、留给大家的反应窗口有多久；
- 【机构动向】按机构（IMO/CCS/DNV/ABS/LR/BV 等）分别归纳本期新条目的要点；
- 【建议关注】给船厂技术部门 2~4 条可操作建议（设计输入、检验计划、材料与系统选型、排期等），只基于上面给出的事实。
【硬性约束】所有日期、决议号、条款必须来自给定条目，禁止编造条目里没有的数字、日期、船型或规范名称。

只输出 JSON，格式：
{{"overall": "按上述要求写成的四段长文",
 "highlights": [{{"i": 0, "why": "理由"}}],
 "translations": [{{"i": 0, "zh": "中文映照标题"}}],
 "dates": [{{"i": 5, "date": "2027-01-01"}}]}}"""

    payload = {
        "model": AI_MODEL,
        "messages": [
            {"role": "system",
             "content": "你是船舶行业规范情报分析员，为船厂技术部门服务。输出必须是严格合法的 JSON，不要输出多余文字。"},
            {"role": "user", "content": user_prompt},
        ],
        "response_format": {"type": "json_object"},
        "temperature": 0.3,
        "max_tokens": 6000,
    }
    req = urllib.request.Request(
        AI_URL, data=json.dumps(payload).encode("utf-8"), method="POST",
        headers={"Content-Type": "application/json", "Authorization": f"Bearer {key}"})
    try:
        print(f"[AI] 调用 {AI_MODEL} 分析 {len(targets)} 条…")
        with urllib.request.urlopen(req, timeout=180) as r:
            resp = json.loads(r.read())
        content = resp["choices"][0]["message"]["content"].strip()
        m = re.search(r"\{.*\}", content, re.S)
        obj = json.loads(m.group(0) if m else content)
    except Exception as e:  # noqa: BLE001
        print(f"[AI] 调用失败，本期跳过：{type(e).__name__}: {str(e)[:120]}")
        return None

    zh_map = {}
    for tr in obj.get("translations", []):
        try:
            i, zh = int(tr.get("i")), (tr.get("zh") or "").strip()
        except (TypeError, ValueError):
            continue
        if 0 <= i < len(targets) and zh:
            zh_map[i] = zh
            it = targets[i]
            it["title_zh"] = zh
            k = it["key"]
            if k in ledger:
                ledger[k]["title_zh"] = zh
    if zh_map:
        save_ledger(ledger)
        print(f"[AI] 中文映照 {len(zh_map)}/{len(targets)} 条，已写入台账")

    points = []
    for h in obj.get("highlights", []):
        try:
            i, why = int(h.get("i")), (h.get("why") or "").strip()
        except (TypeError, ValueError):
            continue
        if 0 <= i < len(targets) and why:
            it = targets[i]
            points.append({"why": why, "title": it["title"], "title_zh": it.get("title_zh", ""),
                           "link": it["link"], "org": it["org"]})
    if not obj.get("overall") and not points:
        print("[AI] 返回内容为空，本期跳过")
        return None

    # AI 挖出的生效日期：严格校验后写回台账，并重算相关度分
    n_date = 0
    for dv in obj.get("dates", []):
        try:
            i, ds = int(dv.get("i")), str(dv.get("date") or "").strip()
        except (TypeError, ValueError):
            continue
        if not (0 <= i < len(targets)) or not re.fullmatch(r"20\d{2}-\d{2}-\d{2}", ds):
            continue
        it = targets[i]
        if it.get("eif"):
            continue
        try:
            d = date.fromisoformat(ds)
        except ValueError:
            continue
        if not (TODAY < d <= TODAY + timedelta(days=1850)):
            continue
        it["eif"] = ds
        prec = "year" if ds.endswith("-01-01") else "day"
        it["eif_prec"] = prec
        it["eif_src"] = "ai"
        it["score"] = score({**it, "eif": d})
        k = it["key"]
        if k in ledger:
            ledger[k].update({"eif": ds, "eif_prec": prec, "eif_src": "ai",
                              "score": it["score"]})
        n_date += 1
    if n_date:
        save_ledger(ledger)
        print(f"[AI] 挖出生效日期 {n_date} 条，已写入台账")

    print(f"[AI] 完成：重点 {len(points)} 条")
    return {"model": AI_MODEL, "overall": (obj.get("overall") or "").strip(), "points": points}


# ----------------------------------------------------------------------------
# 渲染
# ----------------------------------------------------------------------------
def esc(s):
    return (s or "").replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace('"', "&quot;")


TOPIC_WORDS = ["ship", "ships", "shipping", "vessel", "maritime", "marine", "imo", "msc", "mepc",
               "class society", "classification society", "classed", "flag state", "port state",
               "offshore", "yacht", "fleet", "naval", "seafarer", "solas", "marpol", "load line",
               "船", "舰", "海事", "航运", "船舶", "港", "船级社", "海工", "船员", "海上"]


def is_maritime(text):
    low = text.lower()
    return any(k in low for k in TOPIC_WORDS)


ORG_ORDER = ["CCS", "DNV", "ABS", "LR", "BV", "IMO", "HKMD", "行业"]
ORG_CN = {"CCS": "中国船级社", "DNV": "挪威船级社", "ABS": "美国船级社",
          "LR": "英国劳氏船级社", "BV": "法国必维船级社", "IMO": "国际海事组织",
          "HKMD": "中国香港海事处", "行业": "行业媒体"}
ORG_COLOR = {"CCS": "#b91c1c", "DNV": "#1d4ed8", "ABS": "#0f766e",
             "LR": "#7c3aed", "BV": "#c2410c", "IMO": "#0369a1",
             "HKMD": "#0e7490", "行业": "#475569"}


def eta_class(days):
    if days is None:
        return "n"
    if days < 0:
        return "past"
    if days <= 30:
        return "hot"
    if days <= 90:
        return "warn"
    return "ok"


def item_row(it):
    tags = "".join(f'<span class="tag">{esc(t)}</span>' for t in it["tags"][:4])
    new_tag = '<span class="new-tag">NEW</span>' if it["status"] == "本期新增" else ""
    eif = ""
    if it.get("eif"):
        d = (date.fromisoformat(it["eif"]) - TODAY).days
        prec = it.get("eif_prec", "day")
        when = it["eif"][:4] + " 年" if prec == "year" else (it["eif"][:7] if prec == "month" else it["eif"])
        label = "已生效" if d < 0 else (f"{d} 天后生效" if prec == "day" else f"约 {d} 天后生效")
        eif = f'<span class="eif {eta_class(d)}">{label} · {when}</span>'
    src = esc(it.get("origin") or "")
    srcline = esc(it["source"]) + (f" · {src}" if src and src != it["org"] else "")
    if it.get("also"):
        srcline += f' · 另 {len(it["also"])} 源同报'
    color = ORG_COLOR.get(it["org"], "#475569")
    zh = f'<div class="zh">{esc(it["title_zh"])}</div>' if it.get("title_zh") else ""
    return f"""        <div class="row" style="--c:{color}" data-org="{esc(it['org'])}" data-text="{esc((it['title'] + ' ' + ' '.join(it['tags'])).lower())}">
          <div class="row-main">
            <a class="row-title" href="{esc(it['link'])}" target="_blank" rel="noopener">{esc(it['title'])}</a>
            {new_tag}
            {zh}
            <div class="row-meta">
              <span class="badge" style="--c:{color}">{esc(it['org'])}</span>
              <span class="kind">{esc(it['type'])}</span>
              {eif}
              {tags}
              <span class="src">{srcline}</span>
            </div>
          </div>
          <div class="row-side">
            <span class="pub">{esc(it.get('pub') or it.get('first_seen') or '')}</span>
            <span class="st {'new' if it['status'] == '本期新增' else ''}">{esc(it['status'])}</span>
          </div>
        </div>"""


CSS = """
:root{--bg:#eef2f7;--panel:#fff;--ink:#0b1220;--ink2:#3d4a5c;--ink3:#7c8a9c;
--line:#e3e9f1;--line2:#eef2f7;--accent:#1d4ed8;--accent-bg:#eaf0fe;
--hot:#c2410c;--hotbg:#fff4ed;--warn:#a16207;--warnbg:#fffaeb;--okc:#0f766e;--okbg:#effcf8;
--sh-sm:0 1px 2px rgba(16,24,40,.05),0 1px 3px rgba(16,24,40,.05);
--sh-md:0 14px 34px -18px rgba(16,24,40,.3),0 2px 6px rgba(16,24,40,.05)}
*{box-sizing:border-box}
html{scroll-behavior:smooth}
body{margin:0;background:var(--bg);color:var(--ink);font-size:14px;line-height:1.65;
font-family:"Inter","Segoe UI",-apple-system,BlinkMacSystemFont,"PingFang SC","Hiragino Sans GB","Microsoft YaHei",sans-serif;
-webkit-font-smoothing:antialiased}
.wrap{max-width:1080px;margin:0 auto;padding:28px 20px 72px}

.hero{position:relative;overflow:hidden;border-radius:20px;padding:26px 28px 24px;color:#e8eefb;
background:radial-gradient(120% 150% at 6% 0%,#1e3a8a 0%,#111c33 44%,#0a1120 100%);box-shadow:var(--sh-md)}
.hero::after{content:"";position:absolute;right:-14%;top:-45%;width:70%;height:220%;pointer-events:none;
background:radial-gradient(closest-side,rgba(56,189,248,.22),transparent 72%)}
.hero-top{display:flex;align-items:center;gap:10px;font-size:11px;letter-spacing:.16em;text-transform:uppercase;color:rgba(232,238,251,.55)}
.hero-top .issue{margin-left:auto;letter-spacing:0;text-transform:none;font-size:11.5px;padding:2px 10px;
border:1px solid rgba(232,238,251,.22);border-radius:999px;color:rgba(232,238,251,.8)}
.hero h1{margin:12px 0 0;font-size:clamp(20px,2.6vw,27px);font-weight:600;line-height:1.35;letter-spacing:.01em}
.ai-sys-sign{margin:8px 0 0;line-height:1.5}
.ai-sys-sign .l1{display:block;font-size:13px;font-weight:600;color:rgba(232,238,251,.9)}
.ai-sys-sign .l2{display:block;font-size:11.5px;color:rgba(232,238,251,.6);margin-top:2px}
.hero-sub{margin:6px 0 0;font-size:12.5px;color:rgba(232,238,251,.62);max-width:64ch}
.stats{display:grid;grid-template-columns:repeat(4,1fr);gap:10px;margin-top:20px}
.stat{padding:11px 14px;border-radius:12px;background:rgba(255,255,255,.07);border:1px solid rgba(255,255,255,.1)}
.stat i{display:block;font-style:normal;font-size:11px;color:rgba(232,238,251,.55);margin-bottom:3px}
.stat b{font-size:24px;font-weight:600;line-height:1.2;font-variant-numeric:tabular-nums}
.stat b small{font-size:11.5px;font-weight:400;color:rgba(232,238,251,.55);margin-left:3px}

.nav{position:sticky;top:12px;z-index:30;display:flex;align-items:center;gap:4px;margin-top:16px;padding:7px;
border-radius:13px;background:rgba(255,255,255,.9);border:1px solid var(--line);box-shadow:var(--sh-sm);
backdrop-filter:blur(10px) saturate(140%);overflow-x:auto}
.nav a{font-size:12.5px;color:var(--ink2);text-decoration:none;padding:6px 12px;border-radius:9px;white-space:nowrap;transition:.15s}
.nav a:hover{background:#f1f5fb;color:var(--ink)}
.nav-sp{flex:1}
.nav-meta{font-size:11.5px;color:var(--ink3);padding-right:8px;white-space:nowrap}

.sec{margin-top:32px;scroll-margin-top:78px}
.sec-h{display:flex;align-items:center;gap:10px;margin-bottom:6px}
.sec-h .num{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:11px;font-weight:600;letter-spacing:.1em;
color:var(--accent);background:var(--accent-bg);border:1px solid #d6e2fd;border-radius:6px;padding:3px 7px}
.sec-h h2{margin:0;font-size:16px;font-weight:600}
.sec-h .note{margin-left:auto;font-size:11.5px;color:var(--ink3)}
.lead{margin:0 0 14px;font-size:12.5px;color:var(--ink3);max-width:78ch}

.eif-grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(272px,1fr));gap:12px}
.eif-card{display:flex;gap:14px;padding:14px;background:var(--panel);border:1px solid var(--line);border-radius:14px;
text-decoration:none;color:inherit;box-shadow:var(--sh-sm);transition:transform .16s ease,box-shadow .16s ease,border-color .16s ease}
.eif-card:hover{transform:translateY(-2px);box-shadow:var(--sh-md);border-color:#cfdcf0}
.dn{flex:none;width:64px;padding:8px 0;border-radius:10px;text-align:center;background:#f5f8fc}
.dn b{display:block;font-size:22px;font-weight:600;line-height:1.15;font-variant-numeric:tabular-nums}
.dn i{font-style:normal;font-size:10.5px;color:var(--ink3)}
.dn.hot{background:var(--hotbg)}.dn.hot b{color:var(--hot)}
.dn.warn{background:var(--warnbg)}.dn.warn b{color:var(--warn)}
.dn.ok{background:var(--okbg)}.dn.ok b{color:var(--okc)}
.dn.past b{font-size:15px;color:var(--ink3);padding:5px 0}
.eif-card .body{min-width:0;flex:1}
.eif-card .t{font-size:13px;font-weight:500;line-height:1.5;display:-webkit-box;-webkit-line-clamp:3;
-webkit-box-orient:vertical;overflow:hidden}
.eif-card .m{margin-top:7px;display:flex;align-items:center;gap:6px;flex-wrap:wrap;font-size:11px;color:var(--ink3)}

.card{background:var(--panel);border:1px solid var(--line);border-radius:16px;box-shadow:var(--sh-sm);overflow:hidden}
.tools{display:flex;flex-wrap:wrap;align-items:center;gap:8px;padding:12px 16px;border-bottom:1px solid var(--line);
background:linear-gradient(#fbfcff,#f7f9fd)}
.chip{font:inherit;font-size:12px;color:var(--ink2);background:#fff;border:1px solid var(--line);border-radius:999px;
padding:4px 12px;cursor:pointer;transition:.15s}
.chip:hover{border-color:#c9d6ea;color:var(--ink)}
.chip.on{background:var(--ink);border-color:var(--ink);color:#fff;box-shadow:0 6px 14px -8px rgba(11,18,32,.7)}
.search{flex:1;min-width:190px;font:inherit;font-size:12.5px;color:var(--ink);background:#fff;border:1px solid var(--line);
border-radius:9px;padding:6px 11px;outline:none;transition:.15s}
.search:focus{border-color:#b9cdf0;box-shadow:0 0 0 3px rgba(29,78,216,.09)}

.group+.group{border-top:1px solid var(--line)}
.group-h{display:flex;align-items:center;gap:8px;padding:10px 18px;background:#fafcff;border-bottom:1px solid var(--line2)}
.group-h .org{font-size:11.5px;font-weight:600;letter-spacing:.04em;color:#fff;padding:2px 9px;border-radius:7px}
.group-h .cn{font-size:12px;color:var(--ink2)}
.group-h .n{margin-left:auto;font-size:11.5px;color:var(--ink3);font-variant-numeric:tabular-nums}

.row{position:relative;display:flex;gap:14px;padding:13px 18px 13px 20px;border-top:1px solid var(--line2);
align-items:flex-start;transition:background .15s}
.group-h+.row,.card>.row:first-child{border-top:0}
.row::before{content:"";position:absolute;left:0;top:13px;bottom:13px;width:3px;border-radius:0 3px 3px 0;
background:var(--c,#cbd5e1);opacity:0;transition:opacity .15s}
.row:hover{background:#fafcff}
.row:hover::before{opacity:1}
.row-main{flex:1;min-width:0}
.row-title{display:block;font-size:13.5px;font-weight:500;line-height:1.55;color:var(--ink);text-decoration:none}
.row-title:hover{color:var(--accent)}
.row-meta{display:flex;flex-wrap:wrap;align-items:center;gap:6px;margin-top:6px}
.badge{font-size:10.5px;font-weight:600;letter-spacing:.04em;color:#fff;background:var(--c);padding:1px 7px;border-radius:6px}
.ai-tag{font-size:10.5px;color:#7c3aed;background:#f3efff;border:1px solid #e2d8fb;padding:0 6px;border-radius:6px}
.list-tag{font-size:10.5px;color:#0f766e;background:#effcf9;border:1px solid #c8ece4;padding:0 6px;border-radius:6px}
.new-tag{display:inline-block;font-size:10px;font-weight:700;color:#b91c1c;background:#fcebeb;
border:1px solid #f09595;padding:0 6px;border-radius:5px;letter-spacing:.5px;vertical-align:middle}
.cal{overflow:hidden}
.cal-h,.cal-r{display:grid;grid-template-columns:112px 1fr 128px;gap:14px;align-items:baseline;padding:10px 15px}
.cal-h{font-size:11.5px;letter-spacing:.04em;color:var(--ink3);background:#f8fafc;border-bottom:1px solid var(--line)}
.cal-r{border-bottom:1px solid var(--line)}
.cal-r:last-child{border-bottom:0}
.cal-d{font-size:13px;font-weight:600;color:var(--ink);font-variant-numeric:tabular-nums}
.cal-d small{display:block;margin-top:2px;font-size:11px;font-weight:400;color:var(--ink3)}
.cal-t{font-size:13px;line-height:1.55;color:var(--ink);text-decoration:none}
.cal-t:hover{color:#0f766e}
.cal-res{font-size:11.5px;color:var(--ink3);font-variant-numeric:tabular-nums}
.kind{font-size:11.5px;color:var(--ink2);background:#f4f7fb;border:1px solid var(--line);padding:0 7px;border-radius:6px}
.tag{font-size:11px;color:var(--ink3);border:1px solid var(--line);background:#fff;padding:0 7px;border-radius:6px}
.eif{font-size:11.5px;padding:0 7px;border-radius:6px;border:1px solid;font-variant-numeric:tabular-nums}
.eif.hot{background:var(--hotbg);color:var(--hot);border-color:#fbd7c2}
.eif.warn{background:var(--warnbg);color:var(--warn);border-color:#f6e3ab}
.eif.ok{background:var(--okbg);color:var(--okc);border-color:#b7ece0}
.eif.past,.eif.n{background:#f4f7fb;color:var(--ink3);border-color:var(--line)}
.src{font-size:11.5px;color:var(--ink3)}
.row-side{flex:none;width:112px;text-align:right}
.pub{display:block;font-size:11.5px;color:var(--ink3);font-variant-numeric:tabular-nums}
.st{display:inline-block;margin-top:4px;font-size:11px;color:var(--ink3);border:1px solid var(--line);
border-radius:6px;padding:0 6px;background:#fff}
.st.new{color:var(--accent);background:var(--accent-bg);border-color:#d6e2fd}

table{width:100%;border-collapse:collapse}
th{text-align:left;font-size:11px;font-weight:600;letter-spacing:.06em;text-transform:uppercase;color:var(--ink3);
background:#fafcff;padding:9px 18px;border-bottom:1px solid var(--line)}
td{padding:9px 18px;border-top:1px solid var(--line2);font-size:12.5px;color:var(--ink2)}
td:last-child{text-align:right;width:84px;color:var(--ink3);font-variant-numeric:tabular-nums}
.dot{display:inline-block;width:6px;height:6px;border-radius:50%;margin-right:6px;vertical-align:1px}
.dot.ok{background:#10b981}.dot.bad{background:#ef4444}.dot.mid{background:#f59e0b}
.ok-s{color:var(--okc)}.bad-s{color:#b91c1c}

.foot{margin-top:26px;display:grid;grid-template-columns:1.55fr 1fr;gap:12px}
.foot-box{background:var(--panel);border:1px solid var(--line);border-radius:14px;padding:16px 18px;
font-size:12px;color:var(--ink2);line-height:1.75;box-shadow:var(--sh-sm)}
.foot-box h3{margin:0 0 6px;font-size:12px;font-weight:600;color:var(--ink)}
.foot-box b{color:var(--ink)}
.foot-meta dl{margin:0;display:grid;grid-template-columns:auto 1fr;gap:5px 12px;font-size:12px}
.foot-meta dt{color:var(--ink3)}
.foot-meta dd{margin:0;text-align:right;font-variant-numeric:tabular-nums}
.empty{padding:30px;text-align:center;color:var(--ink3);font-size:13px}
.arch{display:flex;flex-wrap:wrap;gap:8px;padding:16px 18px}
.arch-l{font-size:12px;font-variant-numeric:tabular-nums;color:var(--ink2);background:#f4f7fb;border:1px solid var(--line);border-radius:8px;padding:4px 11px;text-decoration:none;transition:all .15s}
.arch-l:hover{color:var(--accent);border-color:var(--accent);background:#fff}

.zh{margin-top:2px;font-size:12px;color:var(--ink2)}
.eif-card .tz{margin-top:2px;font-size:12px;color:var(--ink2)}
.eif-card .tz:empty{display:none}

.ai-card{padding:18px 20px}
.ai-overall{font-size:13.5px;line-height:1.8;color:var(--ink);border-left:3px solid var(--accent);
padding:2px 0 2px 14px;margin-bottom:14px}
.ai-p{margin:0 0 12px}
.ai-p:last-child{margin-bottom:0}
.ai-p b{color:var(--accent);font-weight:700}
.ai-points{display:grid;gap:10px}
.ai-point{display:flex;gap:12px;padding:12px 14px;border:1px solid var(--line);border-radius:12px;
background:#fbfcff;text-decoration:none;color:inherit;transition:border-color .15s,background .15s}
.ai-point:hover{border-color:#cfdcf0;background:#f6f9ff}
.ai-no{flex:none;width:24px;height:24px;border-radius:8px;background:var(--accent-bg);color:var(--accent);
font-size:12px;font-weight:600;display:flex;align-items:center;justify-content:center;margin-top:1px}
.ai-body{min-width:0;display:flex;flex-direction:column;gap:3px}
.ai-org{align-self:flex-start;font-size:10.5px;font-weight:600;letter-spacing:.04em;color:#fff;
padding:1px 7px;border-radius:6px}
.ai-zh{font-size:13px;font-weight:500;color:var(--ink)}
.ai-title{font-size:12px;color:var(--ink3);line-height:1.5}
.ai-why{font-size:12.5px;color:var(--ink2);line-height:1.7}
.ai-note{margin-top:12px;padding-top:10px;border-top:1px dashed var(--line);font-size:11.5px;color:var(--ink3)}

@media(max-width:760px){
  .wrap{padding:18px 14px 56px}
  .hero{padding:22px 18px;border-radius:16px}
  .stats{grid-template-columns:repeat(2,1fr)}
  .sec-h .note{display:none}
  .row-side{display:none}
  .cal-h{display:none}
  .cal-r{grid-template-columns:1fr;gap:3px;padding:11px 14px}
  .cal-d{display:flex;gap:8px;align-items:baseline}
  .cal-d small{display:inline;margin:0}
  .cal-res{font-size:11px}
  .foot{grid-template-columns:1fr}
  .nav{top:8px}
}
@media print{body{background:#fff}.nav{display:none}.hero{box-shadow:none}.card,.eif-card,.foot-box{box-shadow:none}}
"""

JS = """
(function(){
  var box=document.getElementById('fresh')||document;
  var chips=[].slice.call(box.querySelectorAll('.chip[data-org]'));
  var rows=[].slice.call(box.querySelectorAll('.row[data-org]'));
  var q=document.getElementById('q');
  var hint=document.getElementById('fempty');
  var cur='ALL';
  function apply(){
    var kw=(q&&q.value||'').trim().toLowerCase();
    var shown=0;
    rows.forEach(function(r){
      var okOrg = cur==='ALL' || r.dataset.org===cur;
      var okKw = !kw || (r.dataset.text||'').indexOf(kw)>=0;
      var vis = okOrg&&okKw;
      r.style.display = vis?'':'none';
      if(vis) shown++;
    });
    [].slice.call(box.querySelectorAll('.group')).forEach(function(g){
      var vis=[].slice.call(g.querySelectorAll('.row')).some(function(r){return r.style.display!=='none';});
      g.style.display=vis?'':'none';
    });
    if(hint) hint.style.display=(!shown&&rows.length)?'':'none';
  }
  chips.forEach(function(c){c.addEventListener('click',function(){
    chips.forEach(function(x){x.classList.remove('on')});c.classList.add('on');cur=c.dataset.org;apply();});});
  if(q){
    q.addEventListener('input',apply);
    document.addEventListener('keydown',function(e){
      if(e.key==='/'&&document.activeElement!==q){e.preventDefault();q.focus();}
      else if(e.key==='Escape'&&document.activeElement===q){q.value='';apply();q.blur();}
    });
  }
})();
"""

_EIF_GENERIC = ("生效", "施行", "实施", "将于", "年生效", "规定", "要求", "规范", "规则",
                "新规", "指南", "修正", "船舶", "海事", "海运", "国际")


def _sig_terms(it):
    """取标题/中文映照里去掉通用规范词后的汉字二元组，用于判断是否同一事件。"""
    txt = (it.get("title") or "") + " " + (it.get("title_zh") or "")
    cjk = "".join(ch for ch in txt if "\u4e00" <= ch <= "\u9fa5")
    grams = {cjk[i:i + 2] for i in range(max(0, len(cjk) - 1))}
    return {g for g in grams if not any(g in w or w in g for w in _EIF_GENERIC)}


def _same_event(x, y):
    """同一事件判定：同一天生效且显著词重合≥2，或标题/中文映照高度相似。"""
    if x.get("eif") and x.get("eif") == y.get("eif"):
        if len(_sig_terms(x) & _sig_terms(y)) >= 2:
            return True
        if len(_en_terms(x.get("title", "")) & _en_terms(y.get("title", ""))) >= 2:
            return True
    xs = [t for t in (x.get("title"), x.get("title_zh")) if t]
    ys = [t for t in (y.get("title"), y.get("title_zh")) if t]
    return any(similar(a, b) for a in xs for b in ys)


def render(ledger, fresh, health, ai=None):
    # 03 区放本期抓到的全部条目：新条目带 NEW 徽标，往期条目本期再次被抓到的也一并列出
    # （双周窗口内"有动向"就值得看，否则新增太少）；已结案/清单早已生效的不进。
    # 04 持续跟踪改为"本期没再出现"的旧条目，与 03 互斥不重复。
    fresh = [i for i in fresh if not i.get("suppress") and not i.get("closed")]
    fresh.sort(key=lambda x: (-x["score"], x["pub"] or "", x["title"]))
    new_cnt = sum(1 for i in fresh if i.get("status", "本期新增") == "本期新增")
    follow_cnt = len(fresh) - new_cnt
    today_s = TODAY.isoformat()
    with_eif = [i for i in ledger.values() if i.get("eif")]
    upcoming = sorted((i for i in with_eif if (date.fromisoformat(i["eif"]) - TODAY).days >= 0),
                      key=lambda x: (x["eif"], -x["score"]))
    # 同一事件多源收录时只保留一张卡（否则同一条约中英文两条会各占一格）
    _shown = []
    deduped = []
    for it in upcoming:
        if any(_same_event(it, s) for s in _shown):
            continue
        _shown.append(it)
        deduped.append(it)
    upcoming = deduped
    soon90 = [i for i in upcoming if (date.fromisoformat(i["eif"]) - TODAY).days <= 90]
    tracked_all = [i for i in ledger.values()
                   if i.get("last_seen", "") < today_s]
    closed_cnt = sum(1 for i in tracked_all if i.get("closed"))
    tracked = [i for i in tracked_all if not i.get("closed")]
    tracked.sort(key=lambda x: (-x["score"], x.get("last_seen", "")))
    track_note = "往期收录 · 本期未再现"
    if closed_cnt:
        track_note += f" · 已结案 {closed_cnt} 条"

    by_org = {}
    for it in fresh:
        by_org.setdefault(it["org"], []).append(it)
    groups_html = ""
    for org in ORG_ORDER + [o for o in by_org if o not in ORG_ORDER]:
        if org not in by_org:
            continue
        rows = "".join(item_row(i) for i in by_org[org])
        label = by_org[org][0]["org_cn"]
        groups_html += f"""      <div class="group">
        <div class="group-h"><span class="org" style="background:{ORG_COLOR.get(org,'#475569')}">{esc(org)}</span>
          <span class="cn">{esc(label)}</span><span class="n">{len(by_org[org])} 条</span></div>
{rows}
      </div>
"""

    eif_html = ""
    for it in upcoming:
        d = (date.fromisoformat(it["eif"]) - TODAY).days
        prec = it.get("eif_prec")
        day_txt = it["eif"][:4] + " 年" if prec == "year" else (it["eif"][:7] if prec == "month" else it["eif"])
        color = ORG_COLOR.get(it["org"], "#475569")
        src_tag = ('<span class="ai-tag">AI 识别</span>' if it.get("eif_src") == "ai"
                   else '<span class="list-tag">官方清单</span>' if it.get("eif_src") == "list"
                   else "")
        eif_html += f"""      <a class="eif-card" href="{esc(it['link'])}" target="_blank" rel="noopener">
        <div class="dn {eta_class(d)}"><b>{d}</b><i>天后</i></div>
        <div class="body">
          <div class="t">{esc(it['title'][:100])}</div>
          <div class="tz">{esc(it.get('title_zh') or '')}</div>
          <div class="m"><span class="badge" style="--c:{color}">{esc(it['org'])}</span><span>{esc(day_txt)}</span>{src_tag}</div>
        </div>
      </a>
"""
    if not eif_html:
        eif_html = '<div class="empty">本期没有从公开信息中识别出明确的生效日期，见下方条目。</div>'

    rows_tracked = "".join(item_row(i) for i in tracked[:40])
    if not rows_tracked:
        rows_tracked = '<div class="empty">上期条目已全部在本期重复出现，暂无跨期跟踪对象。</div>'

    health_rows = ""
    for h in health:
        ok = h["status"] == "OK"
        cls = "ok-s" if ok else ("bad-s" if "失败" in h["status"] else "")
        dot = "ok" if ok else ("bad" if "失败" in h["status"] else "mid")
        health_rows += (f'<tr><td><span class="dot {dot}"></span>{esc(h["name"])}</td>'
                        f"<td class='{cls}'>{esc(h['status'])}</td>"
                        f"<td>{h['count']}</td></tr>")

    orgs = [o for o in ORG_ORDER if o in by_org]
    chips = "".join(f'<button class="chip" data-org="{o}">{o}</button>' for o in orgs)
    ok_src = sum(1 for h in health if h["status"] == "OK")

    # 官方生效日期清单：IMO 这类「日期表」源，日期由官方给定，按生效日整表铺开。
    # 新闻源里挖出来的日期是单条线索，这里给的是完整年度节奏，两者互补。
    cal_block = ""
    cal_items = [i for i in ledger.values() if i.get("eif_src") == "list" and i.get("eif")]
    if cal_items:
        cal_items.sort(key=lambda x: (x["eif"], x.get("title", "")), reverse=True)
        cal_rows = ""
        for it in cal_items:
            d = (date.fromisoformat(it["eif"]) - TODAY).days
            if d >= 0:
                rel = f"还有 {d} 天"
            else:
                rel = f"已生效 {abs(d)} 天"
            res = ""
            m = re.search(r"((?:MSC|MEPC)\.?\s*\d+\s*\(\s*\d+\s*\))", it.get("summary", ""))
            if m:
                res = re.sub(r"\s+", "", m.group(1))
            cal_rows += (
                f'        <div class="cal-r">'
                f'<div class="cal-d">{esc(it["eif"])}<small>{rel}</small></div>'
                f'<a class="cal-t" href="{esc(it["link"])}" target="_blank" rel="noopener">{esc(it["title"])}</a>'
                f'<div class="cal-res">{esc(res)}</div></div>\n')
        cal_block = (f'  <section class="sec" id="cal">\n'
                     f'    <div class="sec-h"><span class="num">06</span><h2>官方生效日期清单</h2>'
                     f'<span class="note">IMO 公约修正案 · 共 {len(cal_items)} 项</span></div>\n'
                     f'    <p class="lead">来自 IMO「Amendments to IMO instruments」官方表，'
                     f'日期由组织方直接给出，不经过正文推断。已生效的条目留在这里作为规则索引，'
                     f'未生效的会同时出现在上方倒计时。</p>\n'
                     f'    <div class="card cal">\n'
                     f'      <div class="cal-h"><span>生效日</span><span>修正内容</span><span>决议号</span></div>\n'
                     f'{cal_rows}    </div>\n'
                     f'  </section>\n')

    # 往期报告入口：扫描归档目录（本期文件在渲染之后才写入，不会出现在链接里）
    arch_block = ""
    try:
        issues = sorted(ARCHIVE.glob("*.html")) if ARCHIVE.exists() else []
    except Exception:  # noqa: BLE001
        issues = []
    if issues:
        arch_links = "".join(f'<a class="arch-l" href="archive/{p.name}">{p.stem}</a>'
                             for p in reversed(issues))
        arch_block = (f'  <section class="sec" id="arch">\n'
                      f'    <div class="sec-h"><span class="num">07</span><h2>往期报告</h2>'
                      f'<span class="note">共 {len(issues)} 期存档</span></div>\n'
                      f'    <div class="card arch">{arch_links}</div>\n'
                      f'  </section>\n')

    ai_section = ""
    if ai:
        points_html = ""
        for n, p in enumerate(ai.get("points", []), 1):
            zh = f'<span class="ai-zh">{esc(p["title_zh"])}</span>' if p.get("title_zh") else ""
            points_html += f"""        <a class="ai-point" href="{esc(p['link'])}" target="_blank" rel="noopener">
          <span class="ai-no">{n}</span>
          <span class="ai-body"><span class="ai-org" style="background:{ORG_COLOR.get(p['org'], '#475569')}">{esc(p['org'])}</span>
            {zh}<span class="ai-title">{esc(p['title'])}</span>
            <span class="ai-why">{esc(p['why'])}</span></span>
        </a>
"""
        if not points_html:
            points_html = '<div class="empty">本期没有选出重点条目。</div>'
        # 四段式长文按空行拆段，段首【小标题】加粗
        paras = [p.strip() for p in (ai.get("overall") or "").split("\n\n") if p.strip()]
        paras_html = "".join(
            "<p class='ai-p'>" + re.sub(r"(【[^】]{2,12}】)", r"<b>\1</b>", esc(p)) + "</p>"
            for p in paras) or "<p class='ai-p'>（本期无解读）</p>"
        ai_section = f"""
  <section class="sec" id="ai">
    <div class="sec-h"><span class="num">02</span><h2>AI 本期解读</h2><span class="note">DeepSeek 生成 · 仅供参考</span></div>
    <p class="lead">由 AI 基于本期条目与台账倒计时自动归纳主线、生效节点与关注建议；结论务必回原文核对。</p>
    <div class="card ai-card">
      <div class="ai-overall">{paras_html}</div>
{points_html}      <div class="ai-note">解读由 DeepSeek（{esc(ai.get('model', ''))}）自动生成，可能存在误读，不构成规范解释或合规结论。</div>
    </div>
  </section>
"""

    return f"""<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="color-scheme" content="light">
<title>规范雷达 · {TODAY.isoformat()} 期</title>
<style>{CSS}</style>
</head>
<body>
<div class="wrap" id="top">

  <header class="hero">
    <div class="hero-top">
      <span>Class Rules Radar</span>
      <span class="issue">第 {TODAY.isoformat()} 期</span>
    </div>
    <h1>规范雷达 · 船级社规范与强制文件改版动态</h1>
    <div class="ai-sys-sign"><span class="l1">绿色船舶合规与绿能改装决策AI辅助支持系统</span><span class="l2">技术中心低碳技术研发室出品</span></div>
    <p class="hero-sub">覆盖 CCS / DNV / ABS / LR / BV / IMO 六方公开信息 · 自动采集 · 只做线索整理，不做法律判断</p>
    <div class="stats">
      <div class="stat"><i>本期抓取</i><b>{len(fresh)}<small>条</small></b></div>
      <div class="stat"><i>90 天内生效</i><b>{len(soon90)}<small>条</small></b></div>
      <div class="stat"><i>一年内生效</i><b>{sum(1 for i in upcoming if (date.fromisoformat(i["eif"]) - TODAY).days <= 365)}<small>条</small></b></div>
      <div class="stat"><i>台账累计</i><b>{len(ledger)}<small>条</small></b></div>
    </div>
  </header>

  <nav class="nav">
    <a href="#eif">生效倒计时</a>
    <a href="#ai">AI 解读</a>
    <a href="#fresh">本期动态</a>
    <a href="#track">持续跟踪</a>
    <a href="#cal">生效清单</a>
    <a href="#health">抓取状态</a>
    <span class="nav-sp"></span>
    <span class="nav-meta">{ok_src}/{len(health)} 源正常</span>
  </nav>

  <section class="sec" id="eif">
    <div class="sec-h"><span class="num">01</span><h2>生效倒计时</h2><span class="note">按生效日期排序</span></div>
    <p class="lead">规范改版真正需要动作的是「哪天开始适用」。尚未生效的条目按剩余天数排开：30 天内标红、90 天内标黄。已生效或无法确认明确日期的条目不进本区，见下方各章节。</p>
    <div class="eif-grid">
{eif_html}    </div>
  </section>
{ai_section}
  <section class="sec" id="fresh">
    <div class="sec-h"><span class="num">03</span><h2>本期动态</h2><span class="note">新增 {new_cnt} 条（标 NEW） · 往期动向 {follow_cnt} 条 · 按机构分组</span></div>
    <p class="lead">本期新抓取的条目标 NEW；双周窗口内再次被抓到的往期条目一并列出，便于看到同一条规范的持续进展。点标题跳原文，列表只做线索整理，具体条款需回原文核对。</p>
    <div class="card">
      <div class="tools">
        <button class="chip on" data-org="ALL">全部</button>
        {chips}
        <input class="search" id="q" placeholder="筛选关键词，例：ammonia / 消防 / entry into force">
      </div>
{groups_html if groups_html else '<div class="empty">本期没有抓到条目，可查看抓取状态排查数据源。</div>'}
      <div class="empty" id="fempty" style="display:none">没有匹配的条目，换个关键词试试。</div>
    </div>
  </section>

  <section class="sec" id="track">
    <div class="sec-h"><span class="num">04</span><h2>持续跟踪</h2><span class="note">{track_note}</span></div>
    <p class="lead">同一事项在多期出现即留在台账里，直到 120 天不再出现才自动清理，避免「看过就丢」。</p>
    <div class="card">
{rows_tracked}
    </div>
  </section>

  <section class="sec" id="health">
    <div class="sec-h"><span class="num">05</span><h2>抓取状态</h2><span class="note">每期公开 · 失败不隐藏</span></div>
    <div class="card">
      <table>
        <thead><tr><th>数据源</th><th>状态</th><th>条目</th></tr></thead>
        <tbody>{health_rows}</tbody>
      </table>
    </div>
  </section>

{cal_block}{arch_block}
  <footer class="foot">
    <div class="foot-box">
      <h3>使用说明</h3>
      本报告为<b>公开信息线索汇总</b>，自动采集自船级社官网与公开新闻源，不构成规范解释或合规结论。
      生效日期由标题/摘要正则识别，可能存在偏差，<b>执行前必须以船级社原文或通函为准</b>。
      不涉及任何公司内部资料；条目链接均指向公开发布页面。
    </div>
    <div class="foot-box foot-meta">
      <h3>本期信息</h3>
      <dl>
        <dt>期次</dt><dd>{TODAY.isoformat()}</dd>
        <dt>本期抓取</dt><dd>{len(fresh)}（新增 {new_cnt}）</dd>
        <dt>台账累计</dt><dd>{len(ledger)}</dd>
        <dt>数据源</dt><dd>{ok_src}/{len(health)}</dd>
      </dl>
    </div>
  </footer>

</div>
<script>{JS}</script>
</body>
</html>
"""


def write_runlog(health, fresh):
    log = load_json(RUNLOG_FILE, [])
    log.append({"date": TODAY.isoformat(), "ts": NOW.isoformat(timespec="seconds"),
                "collected": len(fresh), "sources": health})
    RUNLOG_FILE.parent.mkdir(parents=True, exist_ok=True)
    RUNLOG_FILE.write_text(json.dumps(log[-90:], ensure_ascii=False, indent=1), encoding="utf-8")


def backfill_eif(ledger):
    """对台账里还没有生效日期的条目重跑一遍正则（规则改进后老条目自动受益，零成本）。"""
    n = 0
    # 先复核历史上"正文抓取"写进来的日期：早于发布日附近的一律是文章发布日期，剔掉
    fixed = 0
    for v in ledger.values():
        if v.get("eif_src") != "page" or not v.get("eif"):
            continue
        try:
            if v.get("pub") and date.fromisoformat(v["eif"]) <= date.fromisoformat(v["pub"][:10]) + timedelta(days=3):
                for f in ("eif", "eif_prec", "eif_src"):
                    v.pop(f, None)
                fixed += 1
        except ValueError:
            continue
    if fixed:
        print(f"[校验] 剔除 {fixed} 条误判为生效日期的文章发布日期")
    for v in ledger.values():
        if v.get("eif"):
            continue
        eif, prec = find_eif((v.get("title") or "") + " " + (v.get("summary") or ""), ref=v.get("pub"))
        if not eif:
            veif = eif_from_version(v.get("title") or "")
            if veif:
                eif, prec = veif, "month"
        if eif:
            v["eif"] = eif.isoformat()
            v["eif_prec"] = prec
            v["eif_src"] = "re2"
            v["score"] = score({**v, "eif": eif})
            n += 1
    if n:
        save_ledger(ledger)
        print(f"[回填] 正则补出生效日期 {n} 条")


RE_TRIG = re.compile(r"(enters?\s+into\s+force|entry\s+into\s+force|take[s]?\s+effect|effective|"
                     r"will\s+apply|applicable\s+from|生效|施行|实施)", re.I)


def find_eif_scoped(text, ref=None):
    """正文专用：只在含生效触发词的句子里找日期。

    文章页里散落着发布日、评论时间、版权年份，直接全文找必然误判；
    改成逐句判定后，只有 "enters into force on 1 January 2027" 这类句子才算数。
    """
    best = (None, "")
    pub = ref if isinstance(ref, date) else None
    for s in re.split(r"(?<=[\.!\?。！？;；])\s+", text):
        if len(s) > 500:
            s = s[:500]
        if not RE_TRIG.search(s):
            continue
        eif, prec = find_eif(s, ref)
        if not eif:
            continue
        if pub and eif <= pub + timedelta(days=3):
            continue
        if best[0] is None or eif > best[0]:
            best = (eif, prec)
    return best


def _page_text(raw):
    """从 HTML 粗取正文文本：去脚本/样式/标签，压空白。"""
    s = raw.decode("utf-8", "ignore") if isinstance(raw, bytes) else str(raw)
    s = re.sub(r"(?is)<(script|style|noscript|svg)[^>]*>.*?</\1>", " ", s)
    s = re.sub(r"(?s)<[^>]+>", " ", s)
    s = unescape(s)
    return re.sub(r"\s+", " ", s)[:20000]


def resolve_link(url):
    """Google News 编码链接尝试解析成发布方真实地址，失败原样返回。"""
    if "news.google.com" not in (url or ""):
        return url
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept-Language": "en-US,en;q=0.9"})
    px = proxies()
    opener = urllib.request.build_opener(
        urllib.request.ProxyHandler(px) if px else urllib.request.ProxyHandler({}))
    try:
        with opener.open(req, timeout=15) as r:
            final = r.geturl()
        if "news.google.com" not in final:
            return final
    except Exception:  # noqa: BLE001
        pass
    return url


def deep_fetch_dates(ledger, limit=10):
    """没识别到日期的条目，抓原文正文再找一遍日期（Google News 链接先尝试解跳转）。

    列表页 RSS 的描述往往只有标题+来源名，光靠标题找日期必然漏；真正写明
    "enters into force on ..." 的句子基本都在正文里。
    """
    cands = [v for v in ledger.values() if not v.get("eif")]
    cands.sort(key=lambda x: -x.get("score", 0))
    n = tried = skipped = 0
    for v in cands[:limit]:
        try:
            link = resolve_link(v.get("link") or "")
            if "news.google.com" in link:
                skipped += 1
                continue
            tried += 1
            st, raw = fetch(link, timeout=20, retries=0)
            if st != 200 or not raw:
                continue
            text = _page_text(raw)
            eif, prec = find_eif_scoped(text, ref=v.get("pub"))
            if not eif:
                continue
            v.update({"eif": eif.isoformat(), "eif_prec": prec, "eif_src": "page"})
            v["score"] = score({**v, "eif": eif})
            n += 1
            print(f"  + 正文挖到 {eif}（{prec}）| {v['title'][:55]}")
        except Exception as e:  # noqa: BLE001
            print(f"    ! 正文抓取异常 {type(e).__name__}: {str(e)[:60]}")
            continue
    if n:
        save_ledger(ledger)
    print(f"[正文] 尝试抓正文 {tried} 篇（Google News 编码链接跳过 {skipped} 条），挖出生效日期 {n} 条")
    return n


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--offline-test", action="store_true")
    args = ap.parse_args()
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:  # noqa: BLE001
        pass

    cfg = load_json(CONFIG, {"sources": []})
    print(f"[规范雷达] {TODAY} 开始采集，{len(cfg['sources'])} 个数据源")
    fresh, health = collect(cfg, offline=args.offline_test)
    ledger, fresh = merge_ledger(fresh)
    backfill_eif(ledger)
    if not args.offline_test:
        deep_fetch_dates(ledger)
    ai = None if args.offline_test else ai_enhance(fresh, ledger)
    if ai:
        # AI 中文映照写入后再并一轮：合并判据依赖 title_zh，前两轮合并时英文条还没有中文题，
        # 这轮补上才能把"英文原题 + 中文转述"当期彻底归并
        if _consolidate(ledger):
            save_ledger(ledger)

    OUTPUT.mkdir(parents=True, exist_ok=True)
    ARCHIVE.mkdir(parents=True, exist_ok=True)
    html = render(ledger, fresh, health, ai)
    (OUTPUT / "index.html").write_text(html, encoding="utf-8")
    (ARCHIVE / f"{TODAY.isoformat()}.html").write_text(html, encoding="utf-8")
    write_runlog(health, fresh)

    ok = sum(1 for h in health if h["status"] == "OK")
    print(f"[规范雷达] 完成：有效源 {ok}/{len(health)}，本期 {len(fresh)} 条，台账 {len(ledger)} 条")
    print(f"  报告 -> {OUTPUT / 'index.html'}")


if __name__ == "__main__":
    main()
