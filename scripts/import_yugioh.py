#!/usr/bin/env python3
"""Import Yu-Gi-Oh! card data (OCG/TCG) into this repository.

Only text data is stored: names, card text, stats, types, archetypes, ban-list status.
No card images. Card names and text are (c) Studio Dice/SHUEISHA, TV TOKYO, KONAMI.

Data sources (all community projects, none affiliated with Konami):

* YAML Yugi (https://github.com/DawnbrandBots/yaml-yugi): the main source. Official card
  names and text in English and Japanese, stats, archetypes, ban-list status.
* ygocdb (https://ygocdb.com, 百鸽): the Simplified Chinese names and text, in the
  community translation Chinese players use in YGOPro (not the official Master Duel one,
  which YAML Yugi has). Matched to YAML Yugi by Konami id, else by the Japanese name.
* Project Ignis (https://github.com/ProjectIgnis), the EDOPro simulator:
  - BabelCDB/cards.cdb (SQLite): the 32 "effect categories" the simulator tags every card
    with (destroy, draw, special summon, ...), and the tokens (YAML Yugi has none);
  - CardScripts/official/c<password>.lua: every card's effect implemented in Lua against
    the simulator's rules engine (https://github.com/edo9300/ygopro-core). The scripts are
    not copied here (AGPL-3.0, about 120 MB); the snapshot only records which cards have one.

Steps (run from the repository root):

    # Download the raw files into DIR (default: a temporary directory) and write
    # data/yugioh/cards.json and data/yugioh/STATS.md.
    python3 scripts/import_yugioh.py fetch [--raw-dir DIR]

    # Or rebuild the snapshot from raw files downloaded earlier with `fetch --raw-dir DIR`.
    python3 scripts/import_yugioh.py snapshot --raw-dir DIR

`fetch` needs network access and the `git` command (to list the Lua script files without
downloading them).
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import re
import sqlite3
import statistics
import subprocess
import sys
import tempfile
import urllib.request
import zipfile
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data" / "yugioh"
SNAPSHOT = DATA_DIR / "cards.json"
STATS_OUT = DATA_DIR / "STATS.md"

YAML_YUGI_URL = "https://dawnbrandbots.github.io/yaml-yugi/cards.json"
YGOCDB_URL = "https://ygocdb.com/api/v0/cards.zip"
BABEL_REPO = "https://github.com/ProjectIgnis/BabelCDB.git"
SCRIPTS_REPO = "https://github.com/ProjectIgnis/CardScripts.git"
BABEL_RAW = "https://raw.githubusercontent.com/ProjectIgnis/BabelCDB/{commit}/cards.cdb"
SCRIPT_URL = "https://github.com/ProjectIgnis/CardScripts/blob/{commit}/official/c{{password}}.lua"

# Raw file names inside --raw-dir.
RAW_YAML = "yaml-yugi.cards.json"
RAW_CDB = "ignis.cards.cdb"
RAW_YGOCDB = "ygocdb.cards.zip"
RAW_SCRIPTS = "ignis.official-scripts.txt"
RAW_META = "meta.json"

LANGS = ("en", "ja", "zh-CN")  # names; zh-CN from ygocdb, the rest from YAML Yugi
TEXT_LANGS = ("en", "zh-CN")   # card text and pendulum effects; likewise

# The 32 effect categories of BabelCDB's `datas.category` column, as defined by Project
# Ignis for the deck editor's "Effect" filter (DataEditorX's cardinfo_english.txt).
# These are not the CATEGORY_* constants of the Lua scripts.
CDB_CATEGORIES = [
    "Destroy Monster", "Destroy S/T", "Destroy Deck", "Destroy Hand",
    "Send to GY", "Send to Hand", "Send to Deck", "Banish",
    "Draw", "Search", "Change ATK/DEF", "Change Level/Rank",
    "Position", "Piercing", "Direct Attack", "Multi Attack",
    "Negate Activation", "Negate Effect", "Damage LP", "Recover LP",
    "Special Summon", "Non-effect", "Token-related", "Fusion-related",
    "Ritual-related", "Synchro-related", "Xyz-related", "Link-related",
    "Counter-related", "Gamble", "Control", "Move Zones",
]

# Bit masks of BabelCDB's `datas` columns (the RACE_*, ATTRIBUTE_* and TYPE_* constants
# of CardScripts/constant.lua); only used for tokens, which YAML Yugi does not have.
CDB_RACES = [
    "Warrior", "Spellcaster", "Fairy", "Fiend", "Zombie", "Machine", "Aqua", "Pyro",
    "Rock", "Winged Beast", "Plant", "Insect", "Thunder", "Dragon", "Beast", "Beast-Warrior",
    "Dinosaur", "Fish", "Sea Serpent", "Reptile", "Psychic", "Divine-Beast", "Creator God",
    "Wyrm", "Cyberse", "Illusion", "Cyborg", "Magical Knight", "High Dragon",
    "Omega Psychic", "Celestial Warrior", "Galaxy",
]
CDB_ATTRIBUTES = ["EARTH", "WATER", "FIRE", "WIND", "LIGHT", "DARK", "DIVINE"]
CDB_TYPE_TOKEN = 0x4000
CDB_TYPE_TUNER = 0x1000


def bits(value: int, names: list[str]) -> list[str]:
    return [name for i, name in enumerate(names) if value >> i & 1]


# ---------------------------------------------------------------------------
# Download
# ---------------------------------------------------------------------------

def download(url: str, dest: Path) -> None:
    req = urllib.request.Request(url, headers={"User-Agent": "card-data-import/1.0"})
    with urllib.request.urlopen(req, timeout=600) as resp:
        dest.write_bytes(resp.read())
    print(f"downloaded {url} -> {dest.name} ({dest.stat().st_size:,} bytes)")


def head_commit(repo: str) -> str:
    out = subprocess.run(["git", "ls-remote", repo, "HEAD"], check=True,
                         capture_output=True, text=True).stdout
    return out.split()[0]


def list_scripts(repo: str, commit: str, work: Path) -> list[str]:
    """Names of the files in official/ at `commit`, via a tree-only clone (under 1 MB)."""
    clone = work / "CardScripts-tree"
    subprocess.run(["git", "clone", "-q", "--filter=blob:none", "--no-checkout", repo,
                    str(clone)], check=True)
    out = subprocess.run(["git", "-C", str(clone), "ls-tree", "--name-only", commit,
                          "official/"], check=True, capture_output=True, text=True).stdout
    return sorted(Path(p).name for p in out.split())


def cmd_fetch(args) -> None:
    if args.raw_dir:
        raw = Path(args.raw_dir)
        raw.mkdir(parents=True, exist_ok=True)
        build(raw, fetch_into=True)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            build(Path(tmp), fetch_into=True)


def build(raw: Path, fetch_into: bool) -> None:
    if fetch_into:
        babel = head_commit(BABEL_REPO)
        scripts = head_commit(SCRIPTS_REPO)
        download(YAML_YUGI_URL, raw / RAW_YAML)
        download(YGOCDB_URL, raw / RAW_YGOCDB)
        download(BABEL_RAW.format(commit=babel), raw / RAW_CDB)
        names = list_scripts(SCRIPTS_REPO, scripts, raw)
        (raw / RAW_SCRIPTS).write_text("\n".join(names) + "\n", "utf-8")
        meta = {"date": datetime.date.today().isoformat(),
                "BabelCDB": babel, "CardScripts": scripts}
        (raw / RAW_META).write_text(json.dumps(meta, indent=2) + "\n", "utf-8")
    write_snapshot(raw)


def cmd_snapshot(args) -> None:
    build(Path(args.raw_dir), fetch_into=False)


# ---------------------------------------------------------------------------
# Snapshot
# ---------------------------------------------------------------------------

RUBY = re.compile(r"<ruby>(.*?)<rt>.*?</rt></ruby>")


def plain_ja(s: str) -> str:
    """Drop the furigana of YAML Yugi's Japanese names: <ruby>青眼<rt>ブルーアイズ</rt></ruby>."""
    return RUBY.sub(r"\1", s)


def langs(d: dict | None, keys: tuple[str, ...]) -> dict:
    d = d or {}
    out = {}
    for k in keys:
        v = d.get(k)
        if v:
            out[k] = plain_ja(v) if k == "ja" else v
    return out


class Ygocdb:
    """ygocdb's cards, looked up by Konami id ("cid") or, failing that, by a Japanese name
    that only one entry has."""

    def __init__(self, path: Path):
        with zipfile.ZipFile(path) as z:
            data = json.loads(z.read("cards.json"))
        entries = [v for v in data.values() if v.get("cn_name")]
        self.by_cid = {v["cid"]: v for v in entries}
        self.by_ja: dict[str, list[dict]] = defaultdict(list)
        for v in entries:
            if v.get("jp_name"):
                self.by_ja[v["jp_name"]].append(v)

    def find(self, c: dict) -> dict | None:
        if c.get("konami_id") in self.by_cid:
            return self.by_cid[c["konami_id"]]
        same = self.by_ja.get(plain_ja((c.get("name") or {}).get("ja") or ""), [])
        return same[0] if len(same) == 1 else None


def zh(s: str) -> str:
    return s.replace("\r\n", "\n").strip()


def trim_card(c: dict, cdb: dict[int, tuple], scripts: set[int], ygocdb: Ygocdb) -> dict:
    out: dict = {}
    if c.get("password") is not None:
        out["password"] = c["password"]
    out["konamiId"] = c.get("konami_id")
    out["cardType"] = c["card_type"]                        # Monster / Spell / Trap
    if c.get("property"):
        out["property"] = c["property"]                     # Normal / Quick-Play / Counter ...
    if c.get("monster_type_line"):
        out["typeLine"] = [t.strip() for t in c["monster_type_line"].split("/")]  # ["Dragon", "Effect"]
    for src, dst in (("attribute", "attribute"), ("level", "level"), ("rank", "rank"),
                     ("link_arrows", "linkArrows"), ("pendulum_scale", "scale"),
                     ("atk", "atk"), ("def", "def"), ("materials", "materials"),
                     ("series", "archetypes")):
        if c.get(src) is not None:
            out[dst] = c[src]
    cn = ygocdb.find(c)
    out["name"] = langs(c.get("name"), ("en", "ja"))
    text = langs(c.get("text"), ("en",))
    pend = langs(c.get("pendulum_effect"), ("en",))
    if cn:
        out["name"]["zh-CN"] = cn["cn_name"]
        if cn["text"].get("desc"):
            text["zh-CN"] = zh(cn["text"]["desc"])
        if cn["text"].get("pdesc"):
            pend["zh-CN"] = zh(cn["text"]["pdesc"])
    if text:
        out["text"] = text
    if pend:
        out["pendulumEffect"] = pend
    reg = {k: v for k, v in (c.get("limit_regulation") or {}).items()
           if k in ("tcg", "ocg") and v}
    if reg:
        out["banlist"] = reg
    pw = c.get("password")
    if pw in cdb:
        cats = bits(cdb[pw][0], CDB_CATEGORIES)
        if cats:
            out["categories"] = cats
    if pw in scripts:
        out["script"] = True
    return out


def trim_token(row: tuple) -> dict:
    pw, alias, typ, atk, df, level, race, attr, name, desc = row
    out = {"password": pw}
    if alias:
        out["alias"] = alias
    out["name"] = {"en": name}
    out["typeLine"] = bits(race, CDB_RACES) + ["Token"] + (["Tuner"] if typ & CDB_TYPE_TUNER else [])
    attrs = bits(attr, CDB_ATTRIBUTES)
    if attrs:                      # some tokens take the attribute of the card that makes them
        out["attribute"] = attrs[0]
    out["level"] = level & 0xFF
    # -2 means "?" in the simulator's database.
    out["atk"] = "?" if atk == -2 else atk
    out["def"] = "?" if df == -2 else df
    if desc:
        out["text"] = {"en": desc}
    return out


def sha256(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def write_snapshot(raw: Path) -> None:
    cards = json.loads((raw / RAW_YAML).read_text("utf-8"))
    meta = json.loads((raw / RAW_META).read_text("utf-8"))
    con = sqlite3.connect(raw / RAW_CDB)
    cdb = {r[0]: r[1:] for r in con.execute("select id, category from datas")}
    token_rows = con.execute(
        "select d.id, d.alias, d.type, d.atk, d.def, d.level, d.race, d.attribute, t.name, t.desc"
        " from datas d join texts t using(id) where (d.type & ?) != 0 order by d.id",
        (CDB_TYPE_TOKEN,)).fetchall()
    scripts = {int(m.group(1)) for line in (raw / RAW_SCRIPTS).read_text("utf-8").split()
               if (m := re.fullmatch(r"c(\d+)\.lua", line))}

    def key(c: dict) -> tuple:
        return (c.get("konami_id") is None, c.get("konami_id") or 0, c.get("password") or 0,
                c["name"].get("en", ""))
    cards.sort(key=key)
    ygocdb = Ygocdb(raw / RAW_YGOCDB)
    rows = [trim_card(c, cdb, scripts, ygocdb) for c in cards]
    tokens = [trim_token(r) for r in token_rows]

    header = {
        "source": "YAML Yugi (https://github.com/DawnbrandBots/yaml-yugi), ygocdb (https://ygocdb.com, "
                  "Simplified Chinese) and Project Ignis (https://github.com/ProjectIgnis); "
                  "community projects, not affiliated with Konami",
        "copyright": "Card names and text (c) Studio Dice/SHUEISHA, TV TOKYO, KONAMI",
        "date": meta["date"],
        "urls": {
            "cards": YAML_YUGI_URL,
            "zh-CN": YGOCDB_URL,
            "categories_and_tokens": BABEL_RAW.format(commit=meta["BabelCDB"]),
            "scripts": f"https://github.com/ProjectIgnis/CardScripts/tree/{meta['CardScripts']}/official",
        },
        "sha256": {"cards": sha256(raw / RAW_YAML), "zh-CN": sha256(raw / RAW_YGOCDB),
                   "categories_and_tokens": sha256(raw / RAW_CDB)},
        "script_url": SCRIPT_URL.format(commit=meta["CardScripts"]),
        "count": len(rows),
        "token_count": len(tokens),
    }
    lines = ["{"]
    for k, v in header.items():
        lines.append(f"  {json.dumps(k)}: {json.dumps(v, ensure_ascii=False)},")

    def block(items: list[dict]) -> str:
        return ",\n".join("    " + json.dumps(i, ensure_ascii=False, separators=(",", ":"))
                          for i in items)
    lines += ['  "cards": [', block(rows), "  ],", '  "tokens": [', block(tokens), "  ]", "}"]
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    SNAPSHOT.write_text("\n".join(lines) + "\n", "utf-8")
    print(f"wrote {SNAPSHOT.relative_to(ROOT)}: {len(rows)} cards, {len(tokens)} tokens")
    STATS_OUT.write_text(render_stats(header, rows, tokens), "utf-8")
    print(f"wrote {STATS_OUT.relative_to(ROOT)}")


# ---------------------------------------------------------------------------
# Statistics
# ---------------------------------------------------------------------------

EXTRA = ("Fusion", "Synchro", "Xyz", "Link")


def kind(c: dict) -> str:
    if c["cardType"] != "Monster":
        return f'{c.get("property", "?")} {c["cardType"]}'
    tl = c.get("typeLine", [])
    for k in EXTRA + ("Ritual",):
        if k in tl:
            return f"{k} Monster"
    return "Normal Monster" if "Normal" in tl else "Effect Monster (main deck)"


def table(header: tuple[str, ...], rows: list[tuple]) -> list[str]:
    out = ["| " + " | ".join(header) + " |", "|" + "---|" * len(header)]
    out += ["| " + " | ".join(str(x) for x in r) + " |" for r in rows]
    return out


def render_stats(header: dict, cards: list[dict], tokens: list[dict]) -> str:
    n = len(cards)
    out = [
        "# 游戏王卡牌数据统计",
        "",
        "**由 `scripts/import_yugioh.py` 生成，请不要手动修改。**",
        "",
        f"数据日期 {header['date']}：{n} 张卡（OCG/TCG，含尚未发售的预发布卡），{len(tokens)} 个衍生物（token）。",
        "",
        "## 卡牌种类",
        "",
    ]
    kinds = Counter(kind(c) for c in cards)
    out += table(("种类", "张数"), kinds.most_common())
    out += ["", "怪兽卡的其他类型（一张卡可以有多个）：", ""]
    sub = Counter(t for c in cards if c["cardType"] == "Monster"
                  for t in c.get("typeLine", [])[1:]
                  if t not in EXTRA + ("Ritual", "Normal", "Effect"))
    out += table(("类型", "张数"), sub.most_common())

    out += ["", "## 数据完整度", ""]
    def count(pred) -> int:
        return sum(1 for c in cards if pred(c))
    effect_cards = [c for c in cards if "Normal" not in c.get("typeLine", [])
                    or "Pendulum" in c.get("typeLine", [])]
    rows = [
        ("有密码（password）", count(lambda c: "password" in c)),
        ("有英文名 / 日文名 / 简体中文名（中文来自百鸽）",
         " / ".join(str(count(lambda c, l=l: l in c["name"])) for l in LANGS)),
        ("有英文 / 简体中文效果文本",
         " / ".join(str(count(lambda c, l=l: l in c.get("text", {}))) for l in TEXT_LANGS)),
        ("有 Project Ignis 的 Lua 效果脚本", count(lambda c: c.get("script"))),
        ("其中：非通常怪兽的卡（需要脚本）", f'{sum(1 for c in effect_cards if c.get("script"))} / {len(effect_cards)}'),
        ("有效果分类（categories）", count(lambda c: "categories" in c)),
        ("有字段（archetype）", count(lambda c: "archetypes" in c)),
    ]
    out += table(("项目", "张数"), rows)

    out += ["", "## 效果文本长度（英文，字符数）", ""]
    def lens(cs):
        return [len(c.get("text", {}).get("en", "")) + len(c.get("pendulumEffect", {}).get("en", ""))
                for c in cs]
    ls = lens(effect_cards)
    out += table(("范围", "中位数", "平均", "90% 分位", "最长"),
                 [("非通常怪兽的卡", statistics.median(ls), round(statistics.mean(ls)),
                   sorted(ls)[int(len(ls) * 0.9)], max(ls))])

    out += ["", "## 效果分类（Project Ignis 给每张卡标的 32 个分类）", "",
            "相当于炉石数据里的机制标签，可以用来挑选先实现哪些效果。", ""]
    cats = Counter(cat for c in cards for cat in c.get("categories", []))
    out += table(("分类", "张数"), [(k, cats[k]) for k in CDB_CATEGORIES])

    out += ["", "## 禁限卡表", ""]
    for fmt in ("tcg", "ocg"):
        st = Counter(c.get("banlist", {}).get(fmt) for c in cards)
        st.pop("Unlimited", None)
        st.pop(None, None)
        out.append(f"- {fmt.upper()}：" + "，".join(f"{k} {v}" for k, v in st.most_common()))
    return "\n".join(out) + "\n"


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    f = sub.add_parser("fetch", help="download the sources and write the snapshot")
    f.add_argument("--raw-dir", help="keep the raw downloads in this directory")
    f.set_defaults(func=cmd_fetch)
    s = sub.add_parser("snapshot", help="write the snapshot from raw files downloaded earlier")
    s.add_argument("--raw-dir", required=True)
    s.set_defaults(func=cmd_snapshot)
    args = p.parse_args()
    args.func(args)


if __name__ == "__main__":
    sys.exit(main())
