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

    # Turn the cards the Lean model can express into YuGiOh/RealCards.lean, and write
    # data/yugioh/COVERAGE.md. Needs only data/yugioh/cards.json.
    python3 scripts/import_yugioh.py generate

`fetch` needs network access and the `git` command (to list the Lua script files without
downloading them).
"""

from __future__ import annotations

import argparse
import datetime
import functools
import hashlib
import json
import re
import sqlite3
import statistics
import subprocess
import sys
import tempfile
import unicodedata
import urllib.request
import zipfile
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data" / "yugioh"
SNAPSHOT = DATA_DIR / "cards.json"
STATS_OUT = DATA_DIR / "STATS.md"
COVERAGE_OUT = DATA_DIR / "COVERAGE.md"
LEAN_OUT = ROOT / "YuGiOh" / "RealCards.lean"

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
CDB_TYPE_NORMAL = 0x10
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
        # YAML Yugi leaves "Normal" out of a few Normal Monsters' type lines (["Dragon"]);
        # Project Ignis's type bits say which ones they are.
        pw = c.get("password")
        if len(out["typeLine"]) == 1 and pw in cdb and cdb[pw][1] & CDB_TYPE_NORMAL:
            out["typeLine"].append("Normal")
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
    cdb = {r[0]: r[1:] for r in con.execute("select id, category, type from datas")}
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


# ---------------------------------------------------------------------------
# generate: the cards the Lean model (YuGiOh/Basic.lean) can express exactly

# Effect monsters qualify only if every sentence of their English text is one of these.
# Older printings word the same ability differently; all variants found in the data are here.
KEYWORD_SENTENCES = {
    # Des Wombat (`State.unhurt`): EFFECT_CHANGE_DAMAGE to 0 for REASON_EFFECT on its controller, from any source
    "You take no effect damage.": "noEffectDamage",
    "If this card attacks a Defense Position monster, inflict piercing battle damage to your opponent.":
        "piercing",
    "If this card attacks a Defense Position monster, inflict piercing battle damage.": "piercing",
    # Darkness Destroyer (EFFECT_PIERCE; also "Cannot be Special Summoned." and "can attack twice").
    "If this card attacks a Defense Position monster, inflict piercing Battle Damage to your opponent.": "piercing",
    "During battle between this attacking card and a Defense Position monster whose DEF is lower "
    "than the ATK of this card, inflict the difference as Battle Damage to your opponent.": "piercing",
    "This card can attack directly.": "directAttack",
    "This card can attack your opponent directly.": "directAttack",
    "This monster can attack your opponent's Life Points directly.": "directAttack",
    "This monster may attack your opponent's Life Points directly.": "directAttack",
    "This card can attack your opponent's Life Points directly even if there is a monster on "
    "your opponent's side of the field.": "directAttack",
    "This card can make a second attack during each Battle Phase.": "doubleAttack",
    "This card can attack twice during each Battle Phase.": "doubleAttack",
    "This card can attack twice during the same Battle Phase.": "doubleAttack",
    "This card can attack twice during the same turn.": "doubleAttack",
    "Can make a second attack during each Battle Phase.": "doubleAttack",
    # `MonsterSpec.attackAll` (`State.allows`): EFFECT_ATTACK_ALL with value 1. `field::get_attack_target`: after the
    # attacks EFFECT_EXTRA_ATTACK allows, a monster it has not attacked yet (`card::announced_cards`), if it has not
    # attacked directly. Asura Priest, Elemental HERO Wildedge.
    "Can attack all monsters your opponent controls once each.": "attackAll",
    "Can attack all monsters your opponent controls, once each.": "attackAll",
    "This card can attack all monsters your opponent controls once each.": "attackAll",
    "This card can attack all monsters your opponent controls, once each.": "attackAll",
    # `MonsterSpec.sweeps`: the value function of EFFECT_ATTACK_ALL is `IsSummonType(SUMMON_TYPE_SPECIAL)`. Raidraptor -
    # Rise Falcon, Stardust Charge Warrior
    "This card can attack all Special Summoned monsters your opponent controls, once each.":
        "attackAll := true, sweeps := .special",
    "Can attack all Special Summoned monsters your opponent controls, once each.":
        "attackAll := true, sweeps := .special",
    # `MonsterSpec.twiceFoe` (`State.maxAttacks`): EFFECT_EXTRA_ATTACK with the condition
    # `Duel.GetFieldGroupCount(tp,0,LOCATION_MZONE)>0`. Helios Trice Megistus.
    "After this card attacks, if your opponent controls a monster, this card can make a second attack in a row.":
        "twiceFoe",
    # `MonsterSpec.rerun` (`State.rerun`): a Continuous EVENT_DAMAGE_STEP_END effect of the attacking card, whose attack
    # target was in Defense Position (`GetBattlePosition`): `IsChainAttackable()`, then `Duel.ChainAttack()`. Twin-Sword
    # Marauder.
    "Once per Battle Phase, if this card attacks a Defense Position monster, it can make a second attack in a row.":
        "rerun := some {}",
    # `MonsterSpec.combo` (`State.markCombo`, `Monster.maxAttacks`): a Continuous EVENT_CHAINING effect in the Monster
    # Zone (EFFECT_FLAG_CANNOT_DISABLE) registers a flag if `Duel.GetCurrentChain()>1` in the turn player's Main
    # Phase 1; while it has the flag, EFFECT_EXTRA_ATTACK gives 1 more attack (negated with the monster's effects).
    # The flag has RESETS_STANDARD (it is lost when the monster turns face-down). Combo Fighter, Combo Master.
    "If a Chain (of 2 or more Links) occurred in your Main Phase 1, this card can attack twice during the Battle "
    "Phase this turn.": "combo",
    # `MonsterSpec.noBattleDamage` (`Monster.battleDamage`): the controller of this card takes no battle damage from
    # the battles it is in (ygopro `EFFECT_AVOID_BATTLE_DAMAGE` with value 1). Amazoness Fighter, Fortress Warrior.
    "You take no battle damage from attacks involving this card.": "noBattleDamage",
    "You take no battle damage from battles involving this card.": "noBattleDamage",
    "You take no Battle Damage from battles involving this card.": "noBattleDamage",
    "Battle Damage to this card's controller from a battle involving this card becomes 0.": "noBattleDamage",
    # `MonsterSpec.halfTakes` (`Monster.takes`): EFFECT_CHANGE_INVOLVING_BATTLE_DAMAGE with aux.ChangeBattleDamage(0,
    # HALF_DAMAGE), the damage the controller of this card takes. Photon Circle.
    "Any Battle Damage you take from battles involving this card is halved.": "halfTakes",
    # `MonsterSpec.halfDeals` (`Monster.deals`): the same with player 1, the damage to the opponent. Susa Soldier.
    "The Battle Damage this card inflicts to your opponent's Life Points is halved.": "halfDeals",
    # `MonsterSpec.atkNeed` (`State.atkNeedOk`, `Player.lone`): EFFECT_CANNOT_ATTACK while
    # `Duel.GetFieldGroupCount(tp,LOCATION_ONFIELD,0)>1 or Duel.GetFieldGroupCount(tp,LOCATION_HAND,0)>0`.
    "This card can only attack if this card is the only card on your side of the field and if you also have no cards "
    "in your hand.": "atkNeed := some .lone",
    # `MonsterSpec.noRevive` (`Card.canRevive`): EFFECT_SPSUMMON_CONDITION with the range LOCATION_GRAVE. Dark Ruler
    # Ha Des.
    "Cannot be Special Summoned from the GY.": "noRevive",
    # `MonsterSpec.noDeals` (`Monster.deals`, `Monster.takes`): EFFECT_NO_BATTLE_DAMAGE. Machine Lord Ür
    "If this card attacks or is attacked, your opponent takes no battle damage.": "noDeals",
    # `MonsterSpec.onlyDirect` (`State.attack`): EFFECT_DIRECT_ATTACK with EFFECT_CANNOT_SELECT_BATTLE_TARGET (value
    # aux.TRUE): the card cannot attack a monster. Inaba White Rabbit.
    "This monster attacks your opponent's Life Points directly.": "directAttack := true, onlyDirect := true",
    # `MonsterSpec.noDirect` (`Monster.directBarred`): EFFECT_CANNOT_DIRECT_ATTACK on the card itself, for Number 17:
    # Leviathan Dragon with `GetOverlayCount()==0`. Zombyra the Dark.
    "Cannot attack directly.": "noDirect := some .always",
    "Cannot attack directly unless it has material.": "noDirect := some .bare",
    # `MonsterSpec.noSynchro` (`ExtraKind.matsOk`): EFFECT_CANNOT_BE_SYNCHRO_MATERIAL with the value 1, also while the
    # card's effects are negated. Kagetokage, Kagemucha Knight, Photon Papilloperative's relatives do not have it
    "Cannot be used as Synchro Material.": "noSynchro",
    "This card cannot be used as a Synchro Material Monster.": "noSynchro",
    # `MonsterSpec.noTraps` (`State.trapLock`, `State.trapsOff`): Jinzo's two sentences are one ability in its script
    # (`EFFECT_CANNOT_TRIGGER` and `EFFECT_DISABLE` on Traps in the Spell & Trap Zones, `NegateEffect` of the resolving
    # Trap Cards); no monster in the data has only one of them.
    "Trap Cards, and their effects on the field, cannot be activated.": "noTraps",
    "Negate all Trap effects on the field.": "noTraps",
    # `MonsterSpec.foeNoTrapsInBattle` (`State.trapLock`): `EFFECT_CANNOT_ACTIVATE` for the opponent on the activation
    # of Trap Cards from `PHASE_BATTLE_START` to `PHASE_BATTLE`. Pitch-Black Warwolf, Mirage Dragon.
    "Your opponent cannot activate Trap Cards during the Battle Phase.": "foeNoTrapsInBattle",
    # `MonsterSpec.sumNoTraps` (`State.noTrapChain`, `State.trapLock`): on `EVENT_SUMMON_SUCCESS` (Normal Summons only)
    # `Duel.SetChainLimitTillChainEnd` forbids the activation of Trap Cards by both players until the chain ends.
    # Eagle Eye, Tactical Espionage Expert, Invasion of Flames, Creeping Doom Manta.
    "When this card is Normal Summoned successfully, no Trap Cards can be activated.": "sumNoTraps",
    # `MonsterSpec.defAfterAttack` (`State.endDamageStep`): `EVENT_DAMAGE_STEP_END` while this card is the attacker
    # and still relates to the battle; it becomes face-up Defense Position if it is in Attack Position.
    # Spear Dragon, Axe Dragonute, Photon Crusher.
    "If this card attacks, it is changed to Defense Position at the end of the Damage Step.": "defAfterAttack",
    # `MonsterSpec.mustAttack` (`State.mustAttack`, `State.mustReplay`): EFFECT_MUST_ATTACK. The Karakuri monsters.
    "This card must attack if able.": "mustAttack",
    "This card must attack, if able.": "mustAttack",
    # `MonsterSpec.defAtBattleEnd` (`State.endBattlePhase`): `EVENT_PHASE+PHASE_BATTLE` if `GetAttackedCount()>0`
    # (counted on entering the Damage Step, `Monster.battled`). The `EFFECT_CANNOT_CHANGE_POSITION` that follows changes
    # nothing in this turn: a monster that attacked cannot change its position by hand anyway.
    # Goblin Attack Force, Goblin Elite Attack Force.
    "If this card attacks, it is changed to Defense Position at the end of the Battle Phase, and its battle position "
    "cannot be changed until the End Phase of your next turn.": "defAtBattleEnd",
    "If this card attacks, it is changed to Defense Position at the end of the Battle Phase, and its battle position "
    "cannot be changed until the end of your next turn.": "defAtBattleEnd",
    "If this card attacks, it is changed to Defense Position at the end of the Battle Phase.": "defAtBattleEnd",
    # `MonsterSpec.noSTOnAttack` (`State.stLock`): `EFFECT_CANNOT_ACTIVATE` for the opponent on `EFFECT_TYPE_ACTIVATE`
    # (card activations, not monster effects) while `Duel.GetAttacker()==e:GetHandler()`; ygopro keeps `core.attacker`
    # after the attack until the next attack declaration or the end of the Battle Phase (`State.lastAttacker`).
    # Ancient Gear Golem, Ancient Gear Soldier.
    "If this card attacks, your opponent cannot activate any Spell/Trap Cards until the end of the Damage Step.":
        "noSTOnAttack",
    # `MonsterSpec.lateAttack` (`Monster.normalUp`, `State.attackBlocked`): on `EVENT_SUMMON_SUCCESS` (Normal Summons
    # only, not Sets or Special Summons) the card gets `EFFECT_CANNOT_ATTACK` until the End Phase; it is disabled with
    # the card's effects. Tardy Orc.
    "This card cannot attack the turn it is Normal Summoned.": "lateAttack",
    # `MonsterSpec.steady` (`Monster.steady`): `EFFECT_CANNOT_CHANGE_CONTROL` with EFFECT_FLAG_SINGLE_RANGE in the
    # Monster Zone: face-up and not negated (`IsControlerCanBeChanged` and `field::get_control` skip it). Mataza the
    # Zapper, Botanical Lion, Horus the Black Flame Dragon LV4, Blindly Loyal Goblin.
    "Control of this face-up card on the field cannot switch.": "steady",
    "Control of this face-up card cannot switch.": "steady",
    "As long as this card remains face-up on the field, control of this card cannot switch.": "steady",
    # `MonsterSpec.lockAttack` (`State.monsterBlocked`): `EFFECT_CANNOT_ATTACK` on the opponent's monsters with
    # `STATUS_SUMMON_TURN`, `STATUS_FLIP_SUMMON_TURN` or `STATUS_SPSUMMON_TURN` (Lua `IsStatus` is true for any of the
    # bits; `MonsterFilter.fresh`, `Monster.fresh`; a Set monster has `STATUS_SUMMON_TURN` too). Big-Tusked Mammoth.
    "Monsters your opponent controls cannot attack the turn they are Summoned.":
        "lockAttack := some { f := { side := some .opp, fresh := true }, hard := true }",
}
KEYWORD_ZH = {"noEffectDamage": "自己不受效果伤害", "piercing": "贯穿", "directAttack": "直接攻击", "doubleAttack": "两次攻击",
              "noBattleDamage": "这张卡进行的战斗中自己不受战斗伤害", "noSpecial": "不能特殊召唤", "nomi": "不能通常召唤",
              "noSynchro": "不能作为同调素材",
              "freeSet": "不用解放作召唤的方法也能盖放", "noSpDeck": "不能从卡组特殊召唤", "spOnce": "1 回合只能有 1 次特殊召唤",
              "halfTakes": "这张卡进行的战斗中自己受到的战斗伤害变成一半", "halfDeals": "给与对方的战斗伤害变成一半",
              "directAttack := true, onlyDirect := true": "只能直接攻击",
              "noDirect := some .always": "不能直接攻击", "noDirect := some .bare": "没有超量素材的场合不能直接攻击",
              "noTraps": "陷阱卡不能发动，场上的陷阱卡的效果无效", "foeNoTrapsInBattle": "战斗阶段中对方不能发动陷阱卡",
              "sumNoTraps": "召唤成功时陷阱卡不能发动", "defAfterAttack": "攻击的场合伤害步骤结束时变成守备表示",
              "defAtBattleEnd": "攻击的场合战斗阶段结束时变成守备表示",
              "mustAttack": "可以攻击的场合必须作出攻击",
              "attackAll": "可以向对方场上的全部怪兽各作 1 次攻击",
              "attackAll := true, sweeps := .special": "可以向对方场上的特殊召唤的怪兽全部各作 1 次攻击",
              "twiceFoe": "攻击后对方场上有怪兽的场合，只再 1 次可以继续攻击",
              "rerun := some {}": "向守备表示怪兽攻击的场合，只再 1 次可以继续攻击",
              "noDeals": "这张卡进行的战斗中对方不受战斗伤害", "noRevive": "不能从墓地特殊召唤",
              "atkNeed := some .lone": "自己场上只有这张卡、自己没有手卡的场合才能攻击",
              "combo": "自己的主要阶段 1 有 2 环以上的连锁发生过的场合，这回合可以攻击 2 次",
              "noSTOnAttack": "这张卡攻击的场合，对方直到伤害步骤结束时魔法·陷阱卡不能发动",
              "lateAttack": "这张卡在通常召唤的回合不能攻击", "steady": "控制权不能变更",
              "lockAttack := some { f := { side := some .opp, fresh := true }, hard := true }":
                  "对方场上的怪兽在召唤·反转召唤·特殊召唤的回合不能攻击"}

# "Destroy the 1 Attack Position monster on the field with the highest ATK (your choice, if tied)." and the like
# (`Effect.destroyTop`, `Top`): the scripts take the matching monsters at resolution, `GetMaxGroup` (`GetMinGroup`) of
# their ATK or DEF, and let the activator `Select` 1 only if several are tied (`if tg:GetCount()>1`); the target
# function needs a matching monster (`IsExistingMatchingCard`). Hammer Shot (`IsPosition(POS_FACEUP_ATTACK)` on both
# fields), Widespread Ruin (`IsFaceup() and IsAttackPos()` on the opponent's field), Smashing Ground (`IsFaceup() and
# IsDefenseAbove(0)`: a Link Monster has no DEF), Fissure (`IsFaceup()`, the lowest ATK).
TOP_DESTROY = (r"Destroy the 1 (Attack Position|face-up) monster (on the field|your opponent controls) "
               r"(?:that has |with )the (highest|lowest) (ATK|DEF) \(your choice, if tied\)\.")


def top_effect(m: re.Match) -> str:
    """The `Effect.destroyTop` of a text matched with TOP_DESTROY."""
    fields = ([("mine", "true")] if m[2] == "on the field" else []) + \
        ([("atkPos", "true")] if m[1] == "Attack Position" else []) + \
        ([("dfn", "true")] if m[4] == "DEF" else []) + ([("low", "true")] if m[3] == "lowest" else [])
    return ".destroyTop {" + (" " + ", ".join(f"{k} := {v}" for k, v in fields) + " }" if fields else "}")


# "... cannot activate Spell/Trap Cards" and the like (`Gag`): what cannot be activated. The activation of a card
# (`re:IsHasType(EFFECT_TYPE_ACTIVATE)` with the card type in the scripts) and the activation of an effect are apart:
# "Spell Cards" does not stop the effects of Spells (a GY effect, `GraveFx`), "cards or effects" (a value of 1) stops
# everything.
GAGS = {"cards or effects": ("spells traps quickPlays counters monsters spellFx", "魔法·陷阱·怪兽的效果"),
        "Spell Cards": ("spells", "魔法卡"), "Trap Cards": ("traps", "陷阱卡"),
        "Quick-Play Spell Cards": ("quickPlays", "速攻魔法卡"), "Counter Trap Cards": ("counters", "反击陷阱卡"),
        "Spell/Trap Cards": ("spells traps", "魔法·陷阱卡"), "monster effects": ("monsters", "怪兽的效果")}
GAG_RE = (r"(?:any )?(?P<gag>cards or effects|(?:Quick-Play )?Spell Cards|(?:Counter )?Trap Cards|"
          r"Spell(?:/| or )Trap Cards|monster effects)")


def gag_rec(x: str) -> str:
    """The `Gag` of what GAG_RE matched."""
    return "{ " + ", ".join(f"{k} := true" for k in GAGS[x.replace(" or Trap", "/Trap")][0].split()) + " }"


def gag_zh(x: str) -> str:
    """GAG_RE in Chinese."""
    return GAGS[x.replace(" or Trap", "/Trap")][1]


# "Your opponent cannot activate cards or effects in response to this card's (effect's) activation." (`Card.limit`,
# `IgnAbility.limit`, `ChainLimit`): `Duel.SetChainLimit` in the target function, only for the next Chain Link.
RESPONSE = (rf"(?P<who>Your opponent|Neither player) can(?:not)? activate {GAG_RE} in response to this "
            r"(?P<it>card|effect)'s activation\.")
RESPONSE_ALL = r"Cards and effects cannot be activated in response to this (?P<it>card|effect)'s activation\."
# Night Beam, Fire Formation - Gyokkou (`ChainLimit.aimed`, `State.jammed`): the chain limit is a function of the target
RESPONSE_AIMED = "Your opponent cannot activate the targeted card in response to this card's activation."
# "..., also for the rest of this turn after this card resolves, your opponent takes no damage." (`Card.mercy`):
# EFFECT_CHANGE_DAMAGE with the value 0 on the opponent at the end of the operation, whatever became of the target. Dark
# Ruler No More, Card of Demise, Edge of the Ring.
MERCY = r", also,? for the rest of this turn after this card resolves, your opponent takes no damage\."


def response_of(text: str, it: str) -> tuple[str, str]:
    """The text without a RESPONSE sentence about "this card's activation" or "this effect's activation" (`it`), and
    its `ChainLimit` ("" for none)."""
    if (m := re.search(r"(?:^|(?<=\. ))" + RESPONSE, text)) and m["it"] == it:
        both, g = m["who"] == "Neither player", gag_rec(m["gag"])
    elif (m := re.search(r"(?:^|(?<=\. ))" + RESPONSE_ALL, text)) and m["it"] == it:
        both, g = True, gag_rec("cards or effects")
    elif it == "card" and RESPONSE_AIMED in text:
        return " ".join(x for x in sentences(text) if x != RESPONSE_AIMED), "{ aimed := true }"
    else:
        return text, ""
    return (text[:m.start()] + text[m.end():].lstrip()).strip(), "{ " + (f"mine := {g}, " if both else "") + \
        f"opp := {g} }}"


def limit_zh(limit: str) -> str:
    """A `ChainLimit` in Chinese."""
    if "aimed" in limit:
        return "作为对象的卡不能对应发动"
    g = next((x for x in GAGS if limit.endswith(f"opp := {gag_rec(x)} }}")), "")
    return ("双方" if "mine := " in limit else "对方") + f"不能对应发动{gag_zh(g)}" if g else ""


# Normal and Quick-Play Spells qualify only if their whole English text matches one of these
# templates; the second item gives the `Effect` (see YuGiOh/Basic.lean).
SPELL_TEMPLATES = [
    # "Your opponent cannot activate Trap Cards this turn." (`Effect.gag`, `Player.gags`): EFFECT_CANNOT_ACTIVATE on the
    # player until the End Phase (Naturia: with `Card.ifControl`). Barkion's Bark, Landoise's Luminous Moss ("The
    # opponent's Effect Monsters cannot activate their effects": `re:IsActiveType(TYPE_MONSTER)`), Penalty Game!'s
    # second effect.
    (rf"Your opponent cannot activate {GAG_RE} this turn\.", lambda m: f".gag false true {gag_rec(m['gag'])}"),
    (r"The opponent's Effect Monsters cannot activate their effects this turn\.",
     lambda m: f".gag false true {gag_rec('monster effects')}"),
    # Penalty Game!'s first effect: only the opponent's next turn is changed
    (r"Your opponent cannot draw during their next Draw Phase\.", lambda m: ".nothing"),
    # Cold Feet: the player of the card, cards and effects (`re:IsActiveType(TYPE_SPELL+TYPE_TRAP)`); the model has no
    # action to Set a Spell or Trap
    (r"You cannot activate, Set, or use the effects of any Spell/Trap Cards this turn\.",
     lambda m: ".gag true false { spells := true, traps := true, spellFx := true }"),
    (TOP_DESTROY, top_effect),
    (r"Draw (\d+) cards?\.", lambda m: f".draw {m[1]}"),
    # Drawing and discarding. Graceful Charity (`Effect.drawDiscard`): the script needs `IsPlayerCanDraw(tp,3)` and
    # discards only if it drew all 3 (`if Duel.Draw(p,d,REASON_EFFECT)==3`); the cards to discard are chosen from the
    # hand after drawing. Upstart Goblin and The Gift of Greed (`Effect.draws`): the drawing player must be able to
    # draw that many; the opponent gains LP only if a card was drawn (`if Duel.Draw(...)>0`). Card Destruction
    # (`Effect.handReset none`): the hands must not both be empty (not counting Card Destruction itself) and you must
    # be able to draw as many as your hand; each player draws as many as they discarded. Reckless Greed: skipping the
    # next Draw Phases is beyond the modeled turn. In ygopro a player who must draw from a too-small Deck loses; the
    # model draws what is left (see the simplifications in YuGiOh/Basic.lean).
    (r"Draw (\d+) cards?, then discard (\d+) cards?\.", lambda m: f".drawDiscard {m[1]} {m[2]}"),
    # Allure of Darkness, Common Charity (`Effect.drawBanish`; the hand is sent to the GY by the effect, not discarded)
    (r"Draw (\d+) cards, then banish 1 (DARK monster|Normal Monster) from your hand, or, if you do not have any in "
     r"your hand, send your entire hand to the GY\.",
     lambda m: f".drawBanish {m[1]} {cost_filter(m[2])}"),
    (r"Draw (\d+) cards?, then your opponent gains (\d+) LP\.", lambda m: f".draws {m[1]} 0 {m[2]}"),
    (r"Your opponent draws (\d+) cards?\.", lambda m: f".draws 0 {m[1]} 0"),
    (r"Both players discard as many cards as possible from their hands, then each player draws the same number of "
     r"cards they discarded\.", lambda m: ".handReset none"),
    (r"Draw (\d+) cards and skip your next \d+ Draw Phases\.", lambda m: f".draw {m[1]}"),
    (r"(?:Increase your Life Points by (\d+) points|Gain (\d+) LP)\.", lambda m: f".gainLP {m[1] or m[2]}"),
    (r"Inflict (\d+) (?:points of )?damage to your opponent(?:'s Life Points)?\.",
     lambda m: f".damage {m[1]} 0"),
    (r"Decrease your opponent's Life Points by (\d+) points\.", lambda m: f".damage {m[1]} 0"),
    (r"Inflict (\d+) points of damage to your opponent's Life Points and (\d+) points of damage "
     r"to your Life Points\.", lambda m: f".damage {m[1]} {m[2]}"),
    (r"Destroy all monsters on the field\.", lambda m: ".destroyMonsters true true"),
    (r"Destroy all monsters your opponent controls\.", lambda m: ".destroyMonsters false true"),
    # Lightning Storm (`Effect.massRemoval` as in Mirror Force: the script needs one such monster)
    (r"Destroy all Attack Position monsters your opponent controls\.", lambda m: ".massRemoval true false"),
    (r"Target 1 face-up monster on the field; change that target to face-down Defense Position\.",
     lambda m: ".toFaceDown"),
    # "all" (`HideWho.all`, no target; at least one such monster to activate it): Book of Eclipse (what it does in the
    # End Phase is after the part of the turn the model covers), Legendary Wind-Up Key
    (r"Change all face-up monsters on the field to face-down Defense Position\.",
     lambda m: ".toFaceDown { who := .all true true }"),
    (r'Change all face-up ("[^"]+") monsters you control to face-down Defense Position\.',
     lambda m: f".toFaceDown {{ who := .all true false, f := {lean_filter(None, series='some ' + m[1])} }}"),
    (r"Target 1 Defense Position monster your opponent controls; change that target to Attack "
     r"Position\.", lambda m: ".toAttack"),
    # Changing battle positions (`Effect.positions` for all monsters, `Effect.repos` for a target; `PosMap` says what
    # each position becomes). The scripts only change monsters that can change (`IsCanChangePosition`: not Link
    # Monsters) and need one that would change: Windstorm of Etaqua and Zero Gravity swap face-up monsters
    # (`ChangePosition(g, POS_FACEUP_DEFENSE, 0, POS_FACEUP_ATTACK, 0)`), Earthquake and No Entry!! change Attack
    # Position monsters to Defense Position, Desert Sunlight changes your Attack Position and face-down monsters to
    # face-up Defense Position (flipping them face-up), Block Attack and Book of Taiyou change a target.
    (r"Change the battle positions of all face-up monsters your opponent controls\.",
     lambda m: ".positions false true { atk := true, dfn := true }"),
    (r"Change the battle positions of all face-up monsters on the field\.",
     lambda m: ".positions true true { atk := true, dfn := true }"),
    (r"Change all (?:face-up monsters on the field|Attack Position monsters) to Defense Position\.",
     lambda m: ".positions true true { atk := true }"),
    (r"All monsters on your side of the field are changed to face-up Defense Position\.",
     lambda m: ".positions true false { atk := true, down := some false }"),
    (r"Target 1 face-up Attack Position monster your opponent controls; change that target to face-up Defense "
     r"Position\.", lambda m: ".repos false true { atk := true }"),
    (r"Target 1 face-down monster on the field; change that target to face-up Attack Position\.",
     lambda m: ".repos true true { down := some true }"),
    # Old texts whose first sentence is the cost (in the scripts: `DiscardHand` in `SetCost`): Card Rotator flips the
    # opponent's face-down monsters to face-up Attack Position and swaps the face-up ones; Darkness Approaches
    # targets a face-up monster (`EFFECT_FLAG_CARD_TARGET`) like Book of Moon.
    (r"Send 1 card from your hand to the Graveyard\. Change the battle positions of all monsters your opponent "
     r"controls\. \(Face-down Defense Position monsters are flipped to face-up Attack Position\.\)",
     lambda m: (".positions false true { atk := true, dfn := true, down := some true }", ".discard 1")),
    (r"Discard 2 cards from your hand\. Select 1 face-up monster and change it to face-down Defense Position\.",
     lambda m: (".toFaceDown", ".discard 2")),
    (r"Target 1 monster in either GY; Special Summon it\.", lambda m: ".reborn false"),
    (r"Destroy all Spell and Trap Cards on the field\.", lambda m: ".destroySpellTraps true true"),
    (r"Destroy all (?:Spells and Traps|Spell and Trap Cards) your opponent controls\.",
     lambda m: ".destroySpellTraps false true"),
    # Sweeps without a target (`Effect.sweep`): the scripts' `filter` on LOCATION_SZONE or LOCATION_ONFIELD, at least
    # one such card but the activated one (`aux.ExceptThisCard`) when activating and all of them on resolution. "Set"
    # is `IsFacedown`; Disarmament's `IsType(TYPE_EQUIP)` has no face-up check. Gryphon's Feather Duster gains LP for
    # the cards `Duel.Destroy` destroyed. Final Destiny (old text: the first sentence is the cost, `DiscardHand` in
    # `SetCost`), Jurrac Impact, Ojama Delta Hurricane!!, Xyz Burst, Spell Purification, Malice Dispersion.
    (r"Destroy all Equip Cards on the field\.", lambda m: ".sweep { f := { sort := .spell (some .equip) } }"),
    (r"Destroy all face-up Continuous (Spell|Trap)s on the field\.",
     lambda m: f".sweep {{ faceDown := false, f := {{ sort := .{m[1].lower()} (some .continuous) }} }}"),
    (r"Destroy all Set Spell and Trap Cards your opponent controls\.",
     lambda m: ".sweep { mine := false, faceUp := false }"),
    (r"Destroy all Set cards your opponent controls\.",
     lambda m: ".sweep { mine := false, monsters := true, faceUp := false }"),
    (r"Destroy all cards your opponent controls\.", lambda m: ".sweep { mine := false, monsters := true }"),
    (r"Destroy all cards on the field\.", lambda m: ".sweep { monsters := true }"),
    (r"Discard (\d+) cards from your hand\. Destroy all cards on the field\.",
     lambda m: (".sweep { monsters := true }", f".discard {m[1]}")),
    (r"Destroy all Spell and Trap Cards on your side of the field\. Increase your Life Points by the number of "
     r"destroyed cards x (\d+) points\.", lambda m: f".sweep {{ opp := false, gain := {m[1]} }}"),
    # "Return all Set Spells and Traps on the field to the hand." (`Effect.bounceSets`): Hey, Trunade!. Face-up cards
    # too (they can be activated again, `Effect.units`) or monsters: `Sweep.back`. Giant Trunade, Sound the
    # Retreat!, Burst Return (`c:IsFaceup() and c:IsSetCard(0x3008) and not c:IsCode(58932615)`)
    (r"Return all Set Spells and Traps on the field to the hand\.", lambda m: ".bounceSets true true"),
    (r"Return all Spell and Trap Cards on the field to the hand\.", lambda m: sweep_back()),
    (r"Return all monsters you control to the hand\.", lambda m: sweep_back("opp := false", MONSTERS_ONLY)),
    (r'Return all face-up "([^"]+)" monsters on the field to the hand, except "([^"]+)"\.',
     lambda m: sweep_back("faceDown := false", MONSTERS_ONLY, f"mon := some {series_monsters(m[1])[:-2]}, notNames := "
                          f"[{name_zh(m[2])}] }}")),
    (r"Target 1 Spell/Trap on the field; destroy that target\.",
     lambda m: ".removeSpellTrap false"),
    (r"Pay (\d+) LP, then target 1 Spell/Trap on the field; banish it\.",
     lambda m: (".removeSpellTrap true", f".payLP {m[1]}")),
]

# `Sweep.back`: "return all ... to the hand", "shuffle all ... into the Deck"
MONSTERS_ONLY = "monsters := true, f := {}"


def sweep_back(*fields: str, deck: bool = False) -> str:
    """The `Effect.sweep` (or `TrigEffect.sweep`) that returns the cards to the hand or the Deck."""
    return ".sweep { " + ", ".join((*fields, f"back := some {'true' if deck else 'false'}")) + " }"


# Normal and Counter Traps: the second item gives the `Trigger` and the `Effect`, and optionally
# the `Cost`. As for spells, the whole English text must match.
ATTACK = r"(?:When|If) an opponent's monster declares an attack: "
FOE_ATTACKERS = "mon := some { defense := some false }"
TRAP_TEMPLATES = [
    (ATTACK + TOP_DESTROY, lambda m: ("(.attack false)", top_effect(m))),
    (ATTACK + r"Destroy all your opponent's Attack Position monsters\.",
     lambda m: ("(.attack false)", ".massRemoval true false")),
    # Storming Mirror Force, Drowning Mirror Force (a direct attack): `c:IsAttackPos()`, at least one
    (ATTACK + r"Return all your opponent's Attack Position monsters to the hand\.",
     lambda m: ("(.attack false)", sweep_back("mine := false", MONSTERS_ONLY, FOE_ATTACKERS))),
    (r"When an opponent's monster declares a direct attack: Shuffle all your opponent's Attack Position monsters into "
     r"the Deck\.", lambda m: ("(.attack true)", sweep_back("mine := false", MONSTERS_ONLY, FOE_ATTACKERS, deck=True))),
    # A Major Upset: the Tributed monster is face-up and in Attack Position, the others are face-up with
    # `IsSummonType(SUMMON_TYPE_SPECIAL)`, of either player
    (r"Tribute 1 face-up Attack Position Level (\d+) or lower monster; return all Level (\d+) or higher Special "
     r"Summoned monsters to the hand\.",
     lambda m: (".free", sweep_back("faceDown := false", MONSTERS_ONLY,
                                    f"mon := some {{ minLevel := {m[2]}, came := .special }}"),
                f".tribute 1 {{ minLevel := 1, maxLevel := {m[1]}, defense := some false }}")),
    # End of the Battle Phase (`Effect.noAttacks` with `over`: `Duel.SkipPhase`). D - Fortune
    (r"When your opponent declares a direct attack: Banish 1 (\"[^\"]+\") monster from your (?:GY|Graveyard); end the "
     r"Battle Phase\.",
     lambda m: ("(.attack true)", ".noAttacks true", f".banishGY 1 {strict_filter(m[1])}")),
    # Heraldry Change (the first half; `FOLLOWS`)
    (ATTACK + r"Special Summon 1 (\"[^\"]+\") monster from your hand\.",
     lambda m: ("(.attack false)", f".summonCard .hand {strict_filter(m[1])} none")),
    # Kid Guard (the first half; `FOLLOWS`): any "Hero Kid" of yours, no target
    (ATTACK + r"Tribute 1 (\"[^\"]+\"); negate the attack\.",
     lambda m: ("(.attack false)", ".negateAttack false .none false", spell_tribute("1", m[1]))),
    # "When a monster declares an attack" (`Trigger.attack` with no side): the turn player's own attack too. Jelly
    # Cannon (a face-down target too), Orcustrated Attack
    (r"When a monster declares an attack: Target 1 monster on the field; shuffle it into the Deck\.",
     lambda m: ("(.attack false none)", ".bounceCards [{ spellTraps := false }] false true")),
    (r'When a monster declares an attack: Tribute 1 "([^"]+)" or "([^"]+)" monster, then target 1 monster your '
     r"opponent controls; banish it\.",
     lambda m: ("(.attack false none)", destroy_target(None, "monster", "your opponent controls", verb="banish"),
                f".tribute 1 {{ series := {series_one(m[1])}, orSeries := {series_one(m[2])}, faceDown := true }}")),
    # Quaking Mirror Force and Floodgate Trap Hole (`HideWho.fresh`: `Duel.SetTargetCard(eg)` without
    # EFFECT_FLAG_CARD_TARGET, the Summoned monsters still face-up): EFFECT_CANNOT_CHANGE_POSITION on the monsters
    # turned face-down (`Hide.stuck`)
    (ATTACK + r"Change all your opponent's Attack Position monsters to face-down Defense Position\. Monsters changed "
     r"to face-down Defense Position by this effect cannot change their battle positions\.",
     lambda m: ("(.attack false)", ".toFaceDown { who := .all false true, f := { defense := some false }, "
                "stuck := true }")),
    (r"When your opponent Summons a monster\(s\): Change that monster\(s\) to face-down Defense Position\. Monsters "
     r"changed to face-down Defense Position by this effect cannot change their battle positions\.",
     lambda m: ("(.summon 0 true)", ".toFaceDown { who := .fresh, stuck := true }")),
    (ATTACK + r"Banish all Defense Position monsters your opponent controls\.",
     lambda m: ("(.attack false)", ".massRemoval false true")),
    # Malevolent Catastrophe: as Heavy Storm (the script's `aux.ExceptThisCard`: the activated card left the field)
    (ATTACK + r"Destroy all Spells and Traps on the field\.",
     lambda m: ("(.attack false)", ".destroySpellTraps true true")),
    # Radiant Mirror Force: the condition counts face-up Attack Position monsters (`Effect.massRemoval`'s `min`)
    (r"When an opponent's monster declares an attack while they control (\d+) or more Attack Position monsters: "
     r"Destroy all Attack Position monsters your opponent controls\.",
     lambda m: ("(.attack false)", f".massRemoval true false {m[1]}")),
    # Blazing Mirror Force: half the destroyed monsters' original ATK to yourself, then as much to the opponent
    (ATTACK + r"Destroy as many Attack Position monsters your opponent controls as possible, and if you do, take "
     r"damage equal to half the combined original ATK of those destroyed monsters, then inflict damage to your "
     r"opponent equal to the damage you took\.", lambda m: ("(.attack false)", ".massRemoval true false 1 true")),
    # Wall of Disruption (`Effect.weaken`): counts every monster the opponent controls, face-down ones included
    (ATTACK + r"All Attack Position monsters your opponent currently controls lose (\d+) ATK for each monster they "
     r"control\.", lambda m: ("(.attack false)", f".weaken {m[1]} true (some {{ opp := true, need := false }})")),
    # Poseidon Wave (`Reward.tally`): the script counts face-up monsters only
    (ATTACK + r"Target the attacking monster; negate the attack, and if you do, inflict (\d+) damage to your "
     r"opponent for each Fish, Sea Serpent, or Aqua-Type monster you control\.",
     lambda m: ("(.attack false)", f".negateAttack false (.tally {m[1]} {{ f := some {{ races := [.fish, .seaSerpent, "
                ".aqua] }, mine := true, faceUp := true, need := false })")),
    (ATTACK + r"Target (?:the|that) attacking monster; destroy that target\.",
     lambda m: ("(.attack false)", ".removeAttacker false 0")),
    (ATTACK + r"Target (?:the|that) attacking monster; banish that target\.",
     lambda m: ("(.attack false)", ".removeAttacker true 0")),
    (ATTACK + r"Target the attacking monster; negate the attack, and if you do, inflict damage to "
     r"your opponent equal to its ATK\.", lambda m: ("(.attack false)", ".negateAttack false .damage")),
    (ATTACK + r"Target the attacking monster; negate the attack, then end the Battle Phase\.",
     lambda m: ("(.attack false)", ".negateAttack true .none")),
    (ATTACK + r"Target the attacking monster; negate that attack, and if you do, gain LP equal to "
     r"that target's ATK\.", lambda m: ("(.attack false)", ".negateAttack false .heal")),
    (r"When an opponent's monster declares a direct attack: Destroy it, then inflict (\d+) damage to "
     r"your opponent\.", lambda m: ("(.attack true)", f".removeAttacker false {m[1]} false")),
    # Trap Hole checks again at resolution that the monster is face-up with enough ATK (`Effect.destroySummoned`)
    (r"When your opponent Normal or Flip Summons a monster with (\d+) or more ATK: Target that "
     r"monster; destroy that target\.", lambda m: (f"(.summon {m[1]})", f".destroySummoned {m[1]}")),
    # Bottomless Trap Hole also answers Synchro, Xyz, Link, Pendulum Summons and summon procedures, for all the Summoned
    # monsters (`Duel.SetTargetCard(eg)`, but without EFFECT_FLAG_CARD_TARGET: it does not target); it destroys those
    # still face-up with enough ATK, then banishes them
    (r"When your opponent Summons a monster\(s\) with (\d+) or more ATK: Destroy that monster\(s\) with \1 or "
     r"more ATK, and if you do, banish it\.",
     lambda m: (f"(.summon {m[1]} true)", f".destroySummoned {m[1]} true false")),
    # Torrential Tribute: either player's Summons, destroys every monster on the field
    (r"When a monster\(s\) is Summoned: Destroy all monsters on the field\.",
     lambda m: ("(.summon 0 true true)", ".destroyMonsters true true")),
    (r"Your opponent cannot declare an attack this turn\.", lambda m: (".free", ".noAttacks")),
    (r"You take no battle damage this turn\. Your monsters cannot be destroyed by battle this turn\.",
     lambda m: (".free", ".waboku")),
    (r"When a Trap Card is activated: Pay (\d+) LP; negate the activation, and if you do, destroy "
     r"it\.", lambda m: (".trapActivated", ".negateActivation {}", f".payLP {m[1]}")),
    (r"When your opponent activates a Spell/Trap Card: Your opponent draws 1 card, also negate the "
     r"Spell/Trap activation, and if you do, destroy it\.",
     lambda m: (".oppSpellTrap", ".negateActivation { bribe := true }")),
    (r"When your opponent activates a monster effect: Your opponent draws 1 card, also negate the "
     r"activation, and if you do, destroy it\.",
     lambda m: ("(.monsterEffect true)", ".negateActivation { bribe := true }")),
    (r"When a monster effect is activated: Discard 1 card; negate the activation, and if you do, destroy "
     r"that monster\.", lambda m: ("(.monsterEffect false)", ".negateActivation {}", ".discard 1")),
    (r"When a Spell Card is activated: Discard 1 card; negate the activation, and if you do, destroy it\.",
     lambda m: (".spellActivated", ".negateActivation {}", ".discard 1")),
    (r"When a monster effect is activated that activates when a monster is Normal Summoned: Negate the "
     r"activation, and if you do, destroy that monster\.",
     lambda m: (".summonEffect", ".negateActivation {}")),
]

# Counter Traps that negate other activations and destroy the card (`Effect.negateActivation`), with a timing
# the older triggers above do not have (`Trigger.chaining`, `Chaining`): which activations (ygopro's
# `re:IsHasType(EFFECT_TYPE_ACTIVATE)` with the activated card's type: `Link.card`, Pendulum Scales included; or
# `re:IsActiveType(TYPE_MONSTER)`), whose (`rp==1-tp`) and when (`ph>PHASE_MAIN1 and ph<PHASE_MAIN2`; Trap Jammer
# `ph>=PHASE_BATTLE_START and ph<=PHASE_DAMAGE`, not during damage calculation). "..., while you control ...:" is
# `Card.ifControl` (`classify_trap`). The timing text with its separator, the `Trigger` and its Chinese.
CHAINING = [
    (r"When your opponent activates a Trap Card during the Battle Phase: ",
     "(.chaining { opp := true, card := some { sort := .trap none }, battle := true, notCalc := true })",
     "战斗阶段（伤害计算时除外）对方发动陷阱卡时"),
    (r"Activate only when your opponent activates a Continuous Spell Card\. ",
     "(.chaining { opp := true, card := some { sort := .spell (some .continuous) } })", "对方发动永续魔法卡时"),
    (r"Activate only when your opponent activates a Continuous Trap Card\. ",
     "(.chaining { opp := true, card := some { sort := .trap (some .continuous) } })", "对方发动永续陷阱卡时"),
    (r"When a Spell/Trap Card is activated: ", "(.chaining { card := some { sort := .any } })", "魔法、陷阱卡发动时"),
    (r"Activate only during the Battle Phase, when the effect of an opponent's Effect Monster is activated\. ",
     "(.chaining { opp := true, monster := true, battle := true })", "战斗阶段对方发动怪兽的效果时"),
    (r"During the Battle Phase, when a Spell/Trap Card, or monster effect, is activated: ",
     "(.chaining { card := some { sort := .any }, monster := true, battle := true })",
     "战斗阶段魔法、陷阱卡、怪兽的效果发动时"),
    (r"When a Spell/Trap Card, or monster effect, is activated: ",
     "(.chaining { card := some { sort := .any }, monster := true })", "魔法、陷阱卡、怪兽的效果发动时"),
    (r"When your opponent activates a Spell/Trap Card, or monster effect: ",
     "(.chaining { opp := true, card := some { sort := .any }, monster := true })", "对方发动魔法、陷阱卡、怪兽的效果时"),
    (r"When a monster effect is activated: ", "(.monsterEffect false)", None),
    (r"When your opponent activates a Spell/Trap Card: ", ".oppSpellTrap", None),
]
# "..., that targets ..." (`Chaining.aims`, `State.shotAt`): the targets of the last link (CHAININFO_TARGET_CARDS) that
# are on the field when it is negated; "exactly 1 ... (and no other cards)" (`GetCount()==1`). Riryoku Field (a
# face-down monster too), Tutan Mask, Dark Illusion, Xyz Reflect
AIMING = [
    (r"When a Spell Card that targets exactly 1 monster on the field \(and no other cards\) is activated: ",
     "(.chaining { card := some { sort := .spell none }, aims := some (.mon { faceDown := true } true) })",
     "只以场上 1 只怪兽为对象的魔法卡发动时"),
    (r"When a Spell/Trap Card is activated that targets exactly 1 Zombie monster on the field \(and no other cards\): ",
     "(.chaining { card := some { sort := .any }, aims := some (.mon { races := [.zombie] } true) })",
     "只以场上 1 只表侧表示的不死族怪兽为对象的魔法、陷阱卡发动时"),
    (r"When a Spell/Trap Card, or monster effect, is activated that targets a DARK monster on the field: ",
     "(.chaining { card := some { sort := .any }, monster := true, aims := some (.mon { attrs := [.dark] }) })",
     "以场上表侧表示的暗属性怪兽为对象的魔法、陷阱卡、怪兽的效果发动时"),
    (r"When a Spell Card, Trap Card, or monster effect is activated that targets a face-up Xyz Monster\(s\) on the "
     r"field: ",
     "(.chaining { card := some { sort := .any }, monster := true, aims := some (.mon { type := some .xyz }) })",
     "以场上表侧表示的超量怪兽为对象的魔法、陷阱卡、怪兽的效果发动时"),
]
CHAINING += AIMING
CHAINING_ZH = {t: zh for _, t, zh in CHAINING if zh}
NEG_DESTROY = (r"Negate the activation(?: and the effect of the card)?,? and (?:if you do, )?destroy "
               r"(?:it|that card)\.")
TRAP_TEMPLATES += [(w + NEG_DESTROY, lambda m, t=t: (t, ".negateActivation {}")) for w, t, _ in CHAINING]
# Armor Break, Counter Counter: no timing written, only what they negate.
TRAP_TEMPLATES += [
    (r"Negate the activation of an Equip Spell Card and destroy it\.",
     lambda m: ("(.chaining { card := some { sort := .spell (some .equip) } })", ".negateActivation {}")),
    (r"Negate the activation of a Counter Trap Card, and destroy it\.",
     lambda m: ("(.chaining { card := some { sort := .trap (some .counter) } })", ".negateActivation {}")),
]
CHAINING_ZH["(.chaining { card := some { sort := .spell (some .equip) } })"] = "装备魔法卡发动时"
CHAINING_ZH["(.chaining { card := some { sort := .trap (some .counter) } })"] = "反击陷阱卡发动时"
# Red Gardna (HAND_TRAP_CONDS)
CHAINING_ANY = "(.chaining { opp := true, card := some { sort := .any }, monster := true, other := true })"
CHAINING_ZH[CHAINING_ANY] = "对方把卡或者卡的效果发动时"

# "target 1 card / monster / Spell / Trap in your opponent's GY; banish it" (`Effect.banishGrave`): the kind of card.
GRAVE_WHAT = r"(card|monster|Spell/Trap(?: Card)?|Spell(?: Card)?|Trap(?: Card)?)"
BANISH_TARGET = r"; banish (?:it|that target)\."


def grave_filter(noun: str) -> str:
    """The `CardFilter` of a card in the GY matched with GRAVE_WHAT."""
    noun = noun.removesuffix(" Card")
    return {"card": "{ sort := .any }", "monster": "{}", "Spell/Trap": "{ sort := .spellTrap }",
            "Spell": "{ sort := .spell none }", "Trap": "{ sort := .trap none }"}[noun]


# Effect Monsters whose whole text is one of these quick effects from the hand ("hand traps"):
# the `Trigger` and the `Effect`. D.D. Crow can be activated at any time (`Trigger.free`), also by the turn player
# with no chain (`State.timingOk`).
HAND_TRAP_TEMPLATES = [
    (r"\(Quick Effect\): You can discard this card to the (?:GY|Graveyard), then target 1 " + GRAVE_WHAT +
     r" in your opponent's (?:GY|Graveyard)" + BANISH_TARGET,
     lambda m: (".free", f".banishGrave {grave_filter(m[1])}")),
    (r"During damage calculation, if your opponent's monster attacks \(Quick Effect\): You can "
     r"discard this card; you take no battle damage from that battle\.",
     lambda m: (".damageCalc", ".noBattleDamage")),
    (r"When an opponent's monster declares a direct attack \(Quick Effect\): You can discard this "
     r"card; negate the attack, then end the Battle Phase\.",
     lambda m: ("(.attack true)", ".negateAttack true .none false")),
]

# Types and Attributes as written in effect texts, and the Lean constructors (`Race`, `Attribute`).
RACE_LEAN = {
    "Aqua": "aqua", "Beast": "beast", "Beast-Warrior": "beastWarrior", "Creator God": "creatorGod",
    "Cyberse": "cyberse", "Dinosaur": "dinosaur", "Divine-Beast": "divineBeast", "Dragon": "dragon",
    "Fairy": "fairy", "Fiend": "fiend", "Fish": "fish", "Illusion": "illusion", "Insect": "insect",
    "Machine": "machine", "Plant": "plant", "Psychic": "psychic", "Pyro": "pyro", "Reptile": "reptile",
    "Rock": "rock", "Sea Serpent": "seaSerpent", "Spellcaster": "spellcaster", "Thunder": "thunder",
    "Warrior": "warrior", "Winged Beast": "wingedBeast", "Wyrm": "wyrm", "Zombie": "zombie",
}
ATTR_LEAN = {"DARK": "dark", "DIVINE": "divine", "EARTH": "earth", "FIRE": "fire", "LIGHT": "light",
             "WATER": "water", "WIND": "wind"}
RACE_RE = "(?:" + "|".join(re.escape(r) for r in sorted(RACE_LEAN, key=len, reverse=True)) + ")"
RACES_RE = rf"{RACE_RE}(?:-Type)?(?:(?:, and |, or |, | and | or ){RACE_RE}(?:-Type)?)*"
ATTR_RE = "(?:" + "|".join(ATTR_LEAN) + ")"


def lean_filter(who: str | None = None, **extra: str) -> str:
    """A `MonsterFilter` for the Types and the Attributes named in `who` (None: any monster)."""
    fields = []
    if who and "Gemini" in who:
        if who.strip() != "Gemini":
            raise Unsupported(who)
        extra = {"type": "some .gemini"} | extra
    elif who:
        attrs = re.findall(ATTR_RE, who)
        if attrs:
            fields.append("attrs := [" + ", ".join("." + ATTR_LEAN[a] for a in attrs) + "]")
        races = re.findall(RACE_RE, who)
        if races and "races" not in extra:
            fields.append("races := [" + ", ".join("." + RACE_LEAN[r] for r in races) + "]")
        if not attrs and not races:
            raise Unsupported(who)
    fields += [f"{k} := {v}" for k, v in extra.items()]
    return "{ " + ", ".join(fields) + " }" if fields else "{}"


class Unsupported(Exception):
    """Raised by a template's result when the matched text turns out not to be expressible."""


SERIES: set[str] = set()  # every archetype in the data, filled in by `generate`
ZH_BY_EN: dict[str, str] = {}  # filled in by `generate`, for "Special Summon 1 "Blue-Eyes White Dragon""
SORT_BY_EN: dict[str, str] = {}  # filled in by `generate`: the card type ("Monster", "Spell", "Trap") of each name


def card_filter(who: str = "", **extra: str) -> str:
    """A `CardFilter` for the Attribute, the Types and the archetype ("Elemental HERO", in quotes) named in
    `who`, plus the fields in `extra`. A quoted name that is not an archetype raises `Unsupported`. Two archetypes
    ("Photon" or "Galaxy", `CardFilter.orSeries`) are `Card.IsSetCard` with two codes."""
    fields = []
    series = re.findall(r'"([^"]+)"', who)
    if series:
        two = re.search(r'"[^"]+" or "[^"]+"', who) is not None
        if len(series) != 1 + two or any(x not in SERIES for x in series):
            raise Unsupported(who)
        who = re.sub(r'"[^"]+"(?: or "[^"]+")?', "", who)
    attrs = re.findall(ATTR_RE, who)
    if attrs:
        fields.append("attrs := [" + ", ".join("." + ATTR_LEAN[a] for a in attrs) + "]")
    races = re.findall(RACE_RE, who)
    if races:
        fields.append("races := [" + ", ".join("." + RACE_LEAN[r] for r in races) + "]")
    if series:
        fields += [f"{k} := some {json.dumps(x, ensure_ascii=False)}" for k, x in zip(("series", "orSeries"), series)]
    if re.search(r"\bGemini\b", who):
        extra = {"only": "some .gemini"} | extra
    if marks := re.search("«([^»]+)»", who):        # KIND_WORDS
        more = dict(x.split(" ", 1) for x in marks[1].split(", "))
        if more.keys() & extra.keys():
            raise Unsupported(who)
        extra = more | extra
    fields += [f"{k} := {v}" for k, v in extra.items()]
    return "{ " + ", ".join(fields) + " }" if fields else "{}"


WHO_RE = rf'(?:{ATTR_RE} )?(?:{RACES_RE} )?(?:"[^"]+"(?: or "[^"]+")? )?(?:Gemini )?(?:«[^»]+» )?'


def strict_filter(who: str, **extra: str) -> str:
    """`card_filter` for a `who` made only of an Attribute, Types and an archetype ("EARTH", "Winged Beast-Type",
    "\"Gem-Knight\""); any other word raises `Unsupported`."""
    who = who.strip()
    if who and not re.fullmatch(WHO_RE, who + " "):
        raise Unsupported(who)
    return card_filter(who, **extra)


def name_filter(en: str) -> str:
    """The `CardFilter` of the card named `en` (by its Chinese name; a Spell or Trap also by its sort, since the
    default `CardFilter.sort` is a monster); an unknown name raises `Unsupported`."""
    if en not in ZH_BY_EN:
        raise Unsupported(en)
    sort = {"Spell": ", sort := .spell none", "Trap": ", sort := .trap none"}.get(SORT_BY_EN.get(en), "")
    return f"{{ name := some {json.dumps(ZH_BY_EN[en], ensure_ascii=False)}{sort} }}"


def fusion_slots(line: str) -> list[str]:
    """The materials of a Fusion Monster, one `CardFilter` per material: ""Blue-Eyes White Dragon" + ...",
    "1 "Gem-Knight" monster + 1 Rock monster", "1 "Metalfoes" monster + 1 monster with 2500 or less ATK",
    "2 Normal Monsters"."""
    slots = []
    for part in line.split(" + "):
        m = re.fullmatch(r'"([^"]+)"', part)
        if m:
            slots.append(name_filter(m[1]))
            continue
        m = re.fullmatch(r"(\d+) (.*?)(monsters?|(?:Normal|Fusion|Ritual|Synchro|Xyz|Link) Monsters?)"
                         r"(?: with (\d+) or less (ATK|DEF))?", part)
        if not m:
            raise Unsupported(part)
        extra = stat_limit(m[4], m[5]) if m[4] else {}
        if m[3].startswith("Normal"):
            extra["normal"] = "true"
        elif m[3][0].isupper():     # Naturia Barkion: "2 EARTH Synchro Monsters"
            extra["how"] = f"some .{m[3].split()[0].lower()}"
        slots += [strict_filter(m[2], **extra)] * int(m[1])
    return slots


SYNCHRO_RE = (r'(?:1 (?P<tw>.*?)Tuner|"(?P<tn>[^"]+)") \+ (?P<n>[12]\+|1 or more|1) '
              r"(?:Level (?P<nl>\d+) )?non-Tuner(?:s|(?: (?P<nw>.*?))? monsters?)")
# "2 Level 8 Normal Monsters" (Thunder End Dragon: `Card.IsXyzType(TYPE_NORMAL)`)
XYZ_RE = r"(?P<n>\d+)(?P<more>\+| or more)? Level (?P<lv>\d+) (?P<who>.*?)(?:monsters|(?P<normal>Normal Monsters))"
# "1 non-FIRE "Sky Striker Ace" monster", "2 LIGHT and/or DARK monsters"
LINK_RE = (rf"(?P<n>\d+)(?P<more>\+| or more)? (?:Level (?P<lv>\d+) or lower )?(?:non-(?P<not>{ATTR_RE}) |"
           rf"(?P<a1>{ATTR_RE}) and/or (?P<a2>{ATTR_RE}) )?(?P<who>.*?)monsters?")


# 数据里的连接标记（箭头符号）对应的 `Arrow`
ARROWS = {"↖": "topLeft", "⬆": "top", "↗": "topRight", "⬅": "left", "➡": "right",
          "↙": "bottomLeft", "⬇": "bottom", "↘": "bottomRight"}


def link_rank(c: dict) -> str:
    """A Link Monster's Link Rating with its arrows, e.g. `LINK-2（↙↘）`."""
    arrows = c.get("linkArrows", [])
    return f'LINK-{len(arrows)}（{"".join(arrows)}）'


def extra_kind(c: dict, line: str) -> str:
    """The `ExtraKind` of an Extra Deck monster with the materials `line`, or raises `Unsupported`."""
    tl = c["typeLine"]
    if "Fusion" in tl:
        return f'.fusion [{", ".join(fusion_slots(line))}]'
    if "Synchro" in tl:
        m = re.fullmatch(SYNCHRO_RE, line)
        if not m:
            raise Unsupported(line)
        tuner = name_filter(m["tn"]) if m["tn"] else strict_filter(m["tw"])
        other = strict_filter(m["nw"] or "", **({"minLevel": m["nl"], "maxLevel": m["nl"]} if m["nl"] else {}))
        return f'.synchro {tuner} {other} {"false" if m["n"] == "1" else "true"}' \
            + (" 2" if m["n"] == "2+" else "")
    if "Xyz" in tl:
        m = re.fullmatch(XYZ_RE, line)
        if not m:
            raise Unsupported(line)
        return (f'.xyz {c["rank"]} {m["lv"]} {m["n"]} {"true" if m["more"] else "false"} '
                f'{strict_filter(m["who"], **({"normal": "true"} if m["normal"] else {}))}')
    m = re.fullmatch(LINK_RE, line)
    if not m:
        raise Unsupported(line)
    extra = {"maxLevel": m["lv"]} if m["lv"] else {}
    if m["not"]:
        extra["notAttrs"] = f"[.{ATTR_LEAN[m['not']]}]"
    if m["a1"]:
        extra["attrs"] = f"[.{ATTR_LEAN[m['a1']]}, .{ATTR_LEAN[m['a2']]}]"
    arrows = ", ".join("." + ARROWS[a] for a in c["linkArrows"])
    return (f'.link [{arrows}] {m["n"]} {"true" if m["more"] else "false"} '
            f'{strict_filter(m["who"], **extra)}')


def trig(when: str, effect: str, optional: bool = False, once: bool = False, can_miss: bool = False,
         cond: str = ".free") -> dict:
    return {"when": when, "effect": effect, "optional": optional, "once": once, "canMiss": can_miss, "cond": cond}


def when_can_miss(m: re.Match) -> bool:
    """An optional "When ...: You can" trigger can miss the timing; an "If ...: You can" one cannot."""
    return m[0].startswith("When")


def stat_limit(m_value: str, m_stat: str) -> dict:
    return {"maxAtk" if m_stat == "ATK" else "maxDef": f"some {m_value}"}


def level_is(m_level: str | None) -> dict:
    """"Level 3 monster" (None: no Level given)."""
    return {"minLevel": m_level, "maxLevel": m_level} if m_level else {}


def level_upto(m_level: str | None, m_or_lower: str | None) -> dict:
    """"Level 4 or lower monster", "Level 10 monster" (None: no Level given)."""
    return {"maxLevel": m_level} if m_level and m_or_lower else level_is(m_level)


# The Position of a Special Summon, before the last word "Position". "face-down Defense" is Defense Position with
# `SummonFrom.down` (`SummonFrom.posOf`: a monster in Defense Position is face-down); "Attack Position or face-down
# Defense" either Position with `SummonFrom.down`; "face-up or face-down Defense" is `some .faceDown` without it.
SUM_POS = (r"(?:face-up )?Attack Position or face-down Defense|face-up (?:Defense Position )?or face-down Defense|"
           r"(?:face-up )?Attack|(?:face-up |face-down )?Defense")


def summon_pos(m_pos: str | None) -> str:
    """The `pos` of `Effect.summonCard` for SUM_POS (None: Attack Position or face-up Defense Position)."""
    pos = m_pos or ""
    if " or " in pos:
        return "none" if "Attack" in pos else "(some .faceDown)"
    return {"Attack": "(some .attack)", "Defense": "(some .defense)"}.get(pos.split(" ")[-1], "none")


def summon_down(m_pos: str | None) -> bool:
    """The `down` of `SummonFrom` for SUM_POS."""
    return m_pos == "face-down Defense" or "Attack Position or" in (m_pos or "")


# ", but negate its effects" / ", but its effects are negated" / ", but it has its effects negated" after a Special
# Summon: the monster's effects are negated while it stays face-up on the field (`Monster.negate`; the scripts register
# EFFECT_DISABLE and EFFECT_DISABLE_EFFECT with RESET_EVENT+RESETS_STANDARD on the summoned monster).
NEGATED = r"(?P<neg>, but (?:negate its effects|its effects are negated|it has its effects negated))"
NEGATED_SRC = {".hand": "{ fromHand := true, negate := true }", ".deck": "{ fromDeck := true, negate := true }",
               ".handOrDeck": "{ fromHand := true, fromDeck := true, negate := true }"}
# What a Special Summon by an effect adds about the monster: "but it cannot attack (this turn)"
# (`AtkLimit.noAttack`: the scripts register EFFECT_CANNOT_ATTACK on it with RESETS_STANDARD, so it goes away when
# the monster leaves the field or turns face-down, and not when its effects are negated), "but it cannot attack
# directly this turn"
# (`AtkLimit.noDirect`, EFFECT_CANNOT_DIRECT_ATTACK), "but its effects are negated" (`Monster.negate`). Destroying it or
# returning it to the hand during the End Phase is after the turn the model covers.
END_LEAVE = r"(?:destroy it|return it to the hand) during the End Phase(?: of this turn)?"
# "it cannot be used as (a) Synchro Material" (`AtkLimit.noSynchro`, EFFECT_CANNOT_BE_SYNCHRO_MATERIAL on it with
# RESETS_STANDARD): Tour Guide From the Underworld, Chaos Goddess. "banish it when it leaves the field"
# (`SummonFrom.out`, EFFECT_LEAVE_FIELD_REDIRECT): Shiranui Spiritmaster, Aspischool.
NO_SYNCHRO = r"it cannot be used as (?:a )?Synchro Material"
SUMMON_TAIL = (r"(?:, but (?:(?:it|that (?:monster|target)) cannot (?:declare an )?attack(?P<direct> directly)?"
               r"(?P<limit>)(?: this turn)?|"
               rf"(?P<neg>its effects are negated|negate its effects)|(?P<nsa>{NO_SYNCHRO})|{END_LEAVE}|"
               r"(?P<out>banish it when it leaves the field))"
               rf"(?:, also (?:{END_LEAVE}|(?P<nsb>{NO_SYNCHRO})))?)?")
SUMMON_SRC = {"hand": (".hand", ("fromHand",)), "Deck": (".deck", ("fromDeck",)),
              "hand or Deck": (".handOrDeck", ("fromHand", "fromDeck")),
              "hand or GY": (".handOrGrave", ("fromHand", "fromGrave")),
              "Deck or GY": (".deckOrGrave", ("fromDeck", "fromGrave")),
              "hand, Deck or GY": ("{ fromHand := true, fromDeck := true, fromGrave := true }",
                                   ("fromHand", "fromDeck", "fromGrave"))}


def summon_limit(m: re.Match) -> str | None:
    """The `AtkLimit` of a text matched with SUMMON_TAIL (None: no limit)."""
    if m["nsa"] or m["nsb"]:
        if m["limit"] is not None:
            raise Unsupported(m[0])
        return ".noSynchro"
    if m["limit"] is None:
        return None
    return ".noDirect" if m["direct"] else ".noAttack"


def summon_from(m: re.Match, src: str, ritual: bool = False, pos: str | None = None) -> str:
    """The `SummonFrom` of a Special Summon from `src` ("hand or Deck") whose text ends with SUMMON_TAIL, in the
    Position `pos` (or the group "pos") of SUM_POS."""
    short, fields = SUMMON_SRC[src]
    extra = (["negate := true"] if m["neg"] else []) + ([f"limit := {summon_limit(m)}"] if summon_limit(m) else []) \
        + (["ritual := true"] if ritual else []) \
        + (["down := true"] if summon_down(pos or m.groupdict().get("pos")) else []) + ["out := true"] * bool(m["out"])
    return "{ " + ", ".join([f"{k} := true" for k in fields] + extra) + " }" if extra else short


# Normal and Quick-Play Spells that add a card from the Deck to the hand or Special Summon a monster from
# the hand (the card is chosen at resolution, see `State.choiceRef` in YuGiOh/Rules.lean).
SPELL_LEVEL = r"(?:Level (\d+) (?:or (lower|higher) )?)?"
# an archetype in quotes, or two: "Elemental HERO" monster, "Photon" or "Galaxy" monster
# A "Gemini monster" goes with them ("Level 4 or lower Gemini monster", `SpecCond.gemini`, `MonType.gemini`).
SERIES_RE = r'(?: ?"[^"]+"(?: or "[^"]+")?)?(?: ?Gemini)?(?: ?«[^»]+»)?'
SPELL_WHO = rf"((?:{ATTR_RE} )?(?:{RACES_RE})?{SERIES_RE}) ?(monster|Normal Monster)"
# What a search can pick (`CardSort`): any "card", a "Spell/Trap", a "(Field/Equip/Ritual/...) Spell", a
# "(Normal/Continuous/Counter) Trap", a "monster" or a "Normal Monster"; "Card" may follow ("Equip Spell Card").
NOUN_RE = (r"(card|Spell/Trap(?: Card)?|(?:(?:Normal|Quick-Play|Continuous|Equip|Field|Ritual) )?Spell(?: Card)?"
           r"|(?:(?:Normal|Continuous|Counter) )?Trap(?: Card)?|monster|Normal Monster)")
SEARCH_WHO = rf"((?:{ATTR_RE} )?(?:{RACES_RE})?{SERIES_RE}) ?{NOUN_RE}"
SPELL_TYPE_LEAN = {"Normal": "normal", "Quick-Play": "quick", "Continuous": "continuous", "Equip": "equip",
                   "Field": "field", "Ritual": "ritual"}
TRAP_TYPE_LEAN = {"Normal": "normal", "Continuous": "continuous", "Counter": "counter"}
# ", except "Celtic Guardian", "...", or "The Reliable Guardian"" at the end of a search or a Special Summon:
# cards with these names cannot be picked (`CardFilter.except`, by their Chinese names).
EXCEPT = r'(?:,? except (?P<exc>"[^"]+"(?:(?:,|, or| or) "[^"]+")*))?'


def excepts(m: re.Match) -> dict:
    """The `except` field for the names matched by EXCEPT; a name that is no card raises `Unsupported`."""
    names = re.findall(r'"([^"]+)"', m.groupdict().get("exc") or "")
    if not names:
        return {}
    if any(n not in ZH_BY_EN for n in names):
        raise Unsupported(names)
    return {"except": "[" + ", ".join(json.dumps(ZH_BY_EN[n], ensure_ascii=False) for n in names) + "]"}


def search_filter(who: str, noun: str, **extra: str) -> str:
    """The `CardFilter` of "1 `who` `noun`": the archetype in `who` goes with any noun, but an Attribute, a
    Type or a Level (`extra`) only with "monster" ("1 Level 4 "Toon" card" raises `Unsupported`)."""
    noun = noun.removesuffix(" Card")
    if noun == "monster":
        return card_filter(who, **extra)
    if noun == "Normal Monster":
        return card_filter(who, **extra, normal="true")
    exc = {k: v for k, v in extra.items() if k == "except"}
    if len(exc) < len(extra) or re.sub(r'"[^"]+"(?: or "[^"]+")?', "", who).strip():
        raise Unsupported(f"{who} {noun}")
    if noun == "card":
        sort = ".any"
    elif noun == "Spell/Trap":
        sort = ".spellTrap"
    elif noun.endswith("Trap"):
        t = noun.removesuffix("Trap").strip()
        sort = f".trap (some .{TRAP_TYPE_LEAN[t]})" if t else ".trap none"
    else:
        t = noun.removesuffix("Spell").strip()
        sort = f".spell (some .{SPELL_TYPE_LEAN[t]})" if t else ".spell none"
    return card_filter(who, sort=sort, **exc)


def spell_filter(m: re.Match) -> str:
    """The `CardFilter` of a search or summon spell matched with SPELL_LEVEL and SEARCH_WHO or SPELL_WHO."""
    extra = {}
    if m[1] and m[2]:
        extra["minLevel" if m[2] == "higher" else "maxLevel"] = m[1]
    elif m[1]:
        extra = {"minLevel": m[1], "maxLevel": m[1]}
    return search_filter(m[3], m[4], **extra, **excepts(m))


# Fusion Summons by an effect (`Effect.fusion`): "Fusion Summon 1 "Shaddoll" Fusion Monster from your Extra Deck, using
# monsters from your hand or field." and what it says about the materials (`Melt`): where they come from and where they
# go (`Stock`), "including a Dragon monster" (`Melt.need`), "including this card" (`Melt.me`), how many, and the other
# places that can be used under a condition ("If your opponent controls a monster that was Special Summoned from the
# Extra Deck, you can also use monsters in your Deck as Fusion Material."). The Fusion Monster and the materials are
# chosen at resolution. Destroying (banishing) the monster in the End Phase is after the turn the model covers.
FUSION_WHO = (rf"(?:Level (?P<lv>\d+) or (?P<hl>higher|lower) ?)?(?P<w>(?:{ATTR_RE}(?: or {ATTR_RE})? )?"
              rf'(?:{RACE_RE}(?:-Type)?(?:(?:, or| or|,|\/| and\/or) {RACE_RE}(?:-Type)?)* )?'
              r'(?:"[^"]+"(?: or "[^"]+")? )?)')
FUSION_LISTS = (r'that (?:mentions|lists) (?:(?P<set>an? )"(?P<ls>[^"]+)" monster|"(?P<ln>[^"]+)") as (?:Fusion )?'
                r"[Mm]aterial")
# The places, as the texts name them. "either field" and "either player's GY": the opponent's too
FUSION_PLACES = {
    "hand": ("hand",), "field": ("field",), "side of the field": ("field",), "Deck": ("deck",), "GY": ("grave",),
    "Graveyard": ("grave",), "Extra Deck": ("extra",), "banishment": ("banished",), "either field": ("field", "foe"),
    "either player's GY": ("grave", "foeGrave"), "from among your cards on the field": ("field",),
    "in your GY": ("grave",), "your face-up banished cards": ("banished",)}
FUSION_AS = r",? as (?:the |its )?(?:Fusion )?[Mm]aterials?(?:\(s\))?"


def fusion_places(x: str) -> list[str]:
    """The `MatSrc`s of "hand, field, and/or GY"."""
    out = []
    for y in re.split(r",? and/or (?!Fairy)|,? or |, ", x):
        y = y.strip()
        for k in (y, y.removeprefix("your ")):
            if k in FUSION_PLACES:
                out += FUSION_PLACES[k]
                break
        else:
            raise Unsupported(x)
    return out


def fusion_who(x: str, **extra: str) -> str:
    """The `CardFilter` of "Level 8 or higher", "DARK Machine", "Fiend or Fairy", "\"HERO\"" (Fusion) monsters."""
    m = re.fullmatch(FUSION_WHO, x.strip() + " " if x.strip() else "")
    if not m:
        raise Unsupported(x)
    if m["lv"]:
        extra = {"minLevel" if m["hl"] == "higher" else "maxLevel": m["lv"]} | extra
    return card_filter(m["w"].replace(" and/or ", " or "), **extra)


def fusion_target(x: str) -> str:
    """The `CardFilter` of the Fusion Monster: "\"Shaddoll\" Fusion Monster", "\"Cyberdark Dragon\"", "Fusion Monster
    that lists a "Cyber Dragon" monster as material" (`aux.IsMaterialListSetCard`), "that mentions "Fallen of Albaz" as
    material" (`aux.IsMaterialListCode`)."""
    if x.startswith('"') and x.endswith('"') and x.count('"') == 2:
        return name_filter(x.strip('"'))
    extra = {}
    if m := re.search(rf" {FUSION_LISTS}$", x):
        x = x[:m.start()]
        if m["set"]:
            if m["ls"] not in SERIES:
                raise Unsupported(x)
            name, series = ZH_BY_EN.get(m["ls"], ""), m["ls"]
        elif m["ln"] in ZH_BY_EN:
            name, series = ZH_BY_EN[m["ln"]], ""
        else:
            raise Unsupported(x)
        extra = {"only": f"some (.lists {json.dumps(name, ensure_ascii=False)} "
                         f"{json.dumps(series, ensure_ascii=False)})"}
    m = re.fullmatch(r"(.*?) ?(?:Fusion Monster|monster)", x)
    if not m:
        raise Unsupported(x)
    return fusion_who(m[1], **extra)


def fusion_mats(x: str) -> tuple[str, int, int]:
    """The `CardFilter` of the materials "3 or more monsters", "only Zombie monsters", "Fusion Materials mentioned on
    it, that are all Link Monsters", and how many of them at least and at most."""
    if m := re.fullmatch(r"(?:the |its |your )?(?:Fusion )?[Mm]aterials?(?:\(s\))?(?: (?:mentioned|listed) on it)?"
                         r"(?P<link>, that are all Link Monsters,?)?", x):
        return "{ how := some .link }" if m["link"] else "{}", 0, 99
    if re.fullmatch(r'1 each of "[^"]+"(?:, "[^"]+")*,? and "[^"]+"', x):
        return "{}", 0, 99      # Cyberdark Impact!: the materials of the one Fusion Monster it can Summon
    m = re.fullmatch(r"(?:only |(?P<n>\d+)(?P<more> or more)? |(?P<up>up to) (?P<u>\d+) )?(?P<w>.*?) ?"
                     r"(?P<k>[Mm]onsters?|Link Monsters?)", x)
    if not m:
        raise Unsupported(x)
    who = m["w"]
    if m["k"].startswith("Link") or who.split()[-1:] == ["Link"]:
        # Cynet Fusion: "1 Cyberse Link Monster"
        who = who.removesuffix("Link").strip()
        f = card_filter(who, how="some .link") if who else "{ how := some .link }"
    else:
        f = fusion_who(who)
    if m["u"]:
        return f, 0, int(m["u"])
    return f, int(m["n"] or 0), 99 if m["more"] or not m["n"] else int(m["n"])


def fusion_need(x: str) -> dict[str, str]:
    """The `Melt` fields of "including `x`"."""
    if x in ("this card", "this card you control", "this card on the field", "this card you control as material"):
        return {"me": "true"}
    m = re.fullmatch(r"(?:an? |(?P<n>\d+) or more )?(?P<w>.+?)(?P<mine> you control)?", x)
    w, names = m["w"], re.fullmatch(r'"([^"]+)"(?: or "([^"]+)")?', m["w"])
    if names:
        zh = [name_zh(y) for y in names.groups() if y]
        f = "{ name := some " + zh[0] + (f", orName := some {zh[1]}" if len(zh) > 1 else "") + " }"
    elif w == "Normal Monster":
        f = card_filter(normal="true")
    elif y := re.fullmatch(r"(.+) monsters?", w):
        f = fusion_who(y[1])
    else:
        raise Unsupported(x)
    return {"need": f"some {f}"} | ({"needs": m["n"]} if m["n"] else {}) | ({"mine": "true"} if m["mine"] else {})


# "If ..., you can also use ... as material": the conditions (`Stock.ifs`). The scripts count face-down monsters too
# (`GetFieldGroupCount`); a monster that was turned face-down is no longer one "Special Summoned from the Extra Deck"
# (`IsSummonLocation(LOCATION_EXTRA)`; turning it face-down clears the location in `summon_info`)
FUSION_IF = {
    "your opponent controls a monster": "{ foe := true, faceDown := true }",
    "your opponent controls a monster that was Special Summoned from the Extra Deck":
    "{ foe := true, came := .extra }",
    "your opponent controls a monster that was Special Summoned from the Extra Deck, and you do not":
    "{ foe := true, came := .extra }, { came := .extra, no := true }",
    "you control no monsters in the Extra Monster Zone": "{ faceDown := true, no := true, emz := some true }",
    "your opponent controls 2 or more monsters and you control no monsters":
    "{ foe := true, faceDown := true, count := 2 }, { faceDown := true, no := true }"}
FUSION_KEYED = (r"you use (?:(?P<two>\"[^\"]+\"(?: or \"[^\"]+\")?)(?P<own> you control)?|"
                r"your (?P<ser>\"[^\"]+\") monster) as (?:Fusion )?[Mm]aterial"
                r"(?P<from> from your hand, field, or by banishing itself from your GY)?")


def fusion_cond(x: str) -> dict[str, str]:
    """The `Stock` fields of the condition `x` of "If `x`, you can also use ... as material"."""
    if x in FUSION_IF:
        return {"ifs": f"[{FUSION_IF[x]}]"}
    # Ghost Fusion: `Duel.GetLP(tp)<Duel.GetLP(1-tp)`
    if x == "your LP are lower than your opponent's":
        return {"behind": "true"}
    # Face Card Fusion (one of the three is enough)
    if m := re.fullmatch(r'you control (?:any )?"([^"]+)", "([^"]+)", or "([^"]+)"', x):
        return {"ifs": "[" + ", ".join(f"{{ filter := {name_filter(y)} }}" for y in m.groups()) + "]", "any": "true"}
    if m := re.fullmatch(r"(?:Fusion )?Summoning an? (.+?)(?: Fusion)? [Mm]onster this way", x):
        return {"as": f"some {fusion_who(m[1])}"}
    m = re.fullmatch(FUSION_KEYED, x)
    if not m or (m["two"] and not m["own"] and not m["from"]):
        raise Unsupported(x)
    if m["ser"]:
        return {"key": f"some {fusion_who(m['ser'])}", "keyAt": "[.hand, .field]"}
    return {"key": fusion_need(m["two"])["need"]} | ({"keyAt": "[.hand, .field, .grave]"} if m["from"] else {})


FUSION_ONLY = (r"Only (?P<w>.+?) [Mm]onsters can be used as Fusion Materials? for (?:a Fusion Summon using )?this "
               r"(?:card's )?effect\.")
FUSION_ALSO = (r"(?:If (?P<if>.+?), y|Y)ou can (?:also )?(?P<verb>use|banish|send|shuffle) (?P<what>.+?)"
               r"(?: from (?P<from>your (?:(?!as (?:Fusion )?[Mm]at|into the Deck|to the GY)[^.])+?)|"
               r" in (?P<in>your .+?)| (?P<foe>your opponent controls))(?: (?P<to>into the Deck|to the GY))?"
               rf"(?:{FUSION_AS})?(?:, if (?P<if2>you .+?))?\.")
# The first sentence: who, and how
FUSION_BY = (r"(?P<who>.+?) from your Extra Deck(?P<lists> that .+? as (?:Fusion )?[Mm]aterial)?"
             r"(?:, except \"(?P<ex>[^\"]+)\")?,? "
             r"(?P<how>(?:using|by banishing|by shuffling) .+?)"
             r"(?P<limit>, but it cannot attack(?P<direct> directly)?(?: this turn)?)?"
             r"(?:, but (?:destroy|banish) it during the End Phase(?: of the next turn)?)?\.")
FUSION_HOW = [
    (r"using (?P<what>.+?) (?P<ctl>you control|(?:from|on) either field)", ".grave"),
    (r"using (?P<what>.+?) from your (?P<from>.+)", ".grave"),
    (r"by banishing (?P<what>.+?) from (?P<ctl>either field)", ".banish"),
    (r"by banishing (?P<what>.+?) from your (?P<from>.+)", ".banish"),
    (r"by shuffling your (?P<ctl>banished) (?P<what>.+?) into your Deck", ".deck"),
    (r"by shuffling (?P<what>.+?) from your (?P<from>.+?),? into (?:the|your) Deck", ".deck"),
    (r"by shuffling (?P<what>.+?) into (?:the|your) Deck,? (?P<from>from among .+)", ".deck")]
FUSION_CTL = {"you control": ["field"], "either field": ["field", "foe"], "from either field": ["field", "foe"],
              "on either field": ["field", "foe"], "banished": ["banished"]}


FUSION_ALONE = ", but you cannot use other monsters you control as material"


def stock_lean(srcs: list[str], **fields: str) -> str:
    """A `Stock` as a Lean structure instance."""
    return "{ srcs := [" + ", ".join("." + x for x in srcs) + "]" + \
        "".join(f", {k} := {v}" for k, v in fields.items() if v) + " }"


def fuse(text: str, trig: bool = False, calls: str = "") -> str:
    """The `Effect.fusion` (`trig`: the `TrigEffect.fusion`) of `text`, which is what comes after "Fusion Summon 1 ".
    `calls`: only of a monster that must be Special Summoned with the card of that name (`Melt.calls`)."""
    first, *more = sentences(text)
    more = [x for x in more if x != "Destroy it during the End Phase."]
    m = re.fullmatch(FUSION_BY, first)
    if not m:
        raise Unsupported(text)
    who = fusion_target(m["who"] + (m["lists"] or ""))
    if m["ex"]:
        who = ("{" if who == "{}" else who.removesuffix(" }") + ",") + f" except := [{name_zh(m['ex'])}] }}"
    how, melt = m["how"], {}
    # Fallen of Albaz: of the monsters on your own field only itself
    alone = how.endswith(FUSION_ALONE)
    how = how.removesuffix(FUSION_ALONE)
    # "using this card you control and other monsters from your hand or field": Dyna Base
    how, me = re.subn(r"^(using|by banishing) this card (?:you control|on the field) and (?:other )?(?=monsters )",
                      r"\1 ", how)
    if me:
        melt = {"me": "true"}
    elif x := re.search(rf",? including (.+?)(?:{FUSION_AS})?$", how):
        how, melt = how[:x.start()], fusion_need(x[1])
    how = re.sub(rf"{FUSION_AS}$", "", how)
    for pat, to in FUSION_HOW:
        if x := re.fullmatch(pat, how):
            break
    else:
        raise Unsupported(how)
    d = x.groupdict()
    f, least, most = fusion_mats(d["what"])
    srcs = FUSION_CTL[d["ctl"]] if d.get("ctl") else fusion_places(d["from"].replace(" and/or either field",
                                                                                     ", either field"))
    if least and d["what"].endswith("s") is (least == most == 1):
        raise Unsupported(how)
    stocks = []
    for x in more:
        if y := re.fullmatch(FUSION_ONLY, x):
            if f != "{}":
                raise Unsupported(x)
            f = fusion_who(y["w"])
            continue
        y = re.fullmatch(FUSION_ALSO, x)
        if not y or (y["if"] and y["if2"]):
            raise Unsupported(x)
        g, lo, hi = fusion_mats(y["what"])
        if y["foe"]:
            also = ["foe"]
        else:
            also = fusion_places((y["from"] or y["in"]).replace("field and/or either player's GY",
                                                                 "field, either player's GY").removeprefix("your "))
        dest = {"use": to, "banish": ".banish", "send": ".grave", "shuffle": ".deck"}[y["verb"]]
        if lo > 1 or (y["to"] or "") != {"send": "to the GY", "shuffle": "into the Deck"}.get(y["verb"], ""):
            raise Unsupported(x)
        cond = y["if"] or y["if2"]
        stocks.append((also, {"to": dest if dest != ".grave" else "", "f": g if g != "{}" else "",
                              "most": str(hi) if hi < 99 else ""} | (fusion_cond(cond) if cond else {})))
    if set(srcs) & {x for s, _ in stocks for x in s}:
        raise Unsupported(text)
    stocks.insert(0, (srcs, {"to": to if to != ".grave" else "", "f": f if f != "{}" else ""}))
    if alone:
        if (srcs, melt, len(stocks)) != (["field", "foe"], {"me": "true"}, 1):
            raise Unsupported(text)
        stocks = [(["field"], {"most": "1"}), (["foe"], {})]
    if stocks[0] != (["hand", "field"], {"to": "", "f": ""}) or len(stocks) > 1:
        melt = {"stocks": "[" + ", ".join(stock_lean(s, **fs) for s, fs in stocks) + "]"} | melt
    if least:
        melt["least"] = str(least)
    if most < 99:
        melt["most"] = str(most)
    if m["limit"]:
        melt["lim"] = ".noDirect" if m["direct"] else ".noAttack"
    if kind := {"Trap": ".trap", "Monster": ".monster"}.get(SORT_BY_EN.get(THIS_CARD[0])):
        melt["kind"] = kind
    if calls:
        if who != "{}":
            raise Unsupported(text)
        who = f"{{ only := some (.heeds {name_zh(calls)}) }}"
    # Monsters that "Must be Special Summoned with "Dark Fusion"" (`MonsterSpec.only`)
    if calls or THIS_CARD[0] == "Dark Fusion":
        melt["calls"] = f"some {name_zh(calls or THIS_CARD[0])}"
    # A card that Fusion Summons with itself from the hand or the GY (`Melt.self` is a monster on the field)
    if melt.get("me") and (kind != ".monster" or "field" not in srcs):
        raise Unsupported(text)
    return f".fusion {who}" + (" { " + ", ".join(f"{k} := {v}" for k, v in melt.items()) + " }" if melt else
                               " {}" if trig else "")


SPELL_TEMPLATES += [
    # Dark Calling
    (r'Fusion Summon 1 (Fusion Monster from your Extra Deck), that must be Special Summoned with "([^"]+)"(, by '
     r'[^.]+\.) \(This is treated as a Fusion Summon with "\2"\.\)', lambda m: fuse(m[1] + m[3], calls=m[2])),
    (r"Fusion Summon 1 ([^●]+)", lambda m: fuse(m[1])),
    # Double Fusion; Dinomorphia Domain
    (r"Pay (?:(\d+)|half your) LP; Fusion Summon 1 ([^●]+)",
     lambda m: (fuse(m[2]), f".payLP {m[1]}" if m[1] else ".halfLP")),
]

# Ritual Spells (`Effect.ritual`, `SpellType.ritual`): "This card is used to Ritual Summon "X". You must also Tribute
# monsters from your hand or field whose total Levels equal N or more." (three wordings; ygopro:
# `aux.AddRitualProcGreaterCode`: the total at least the Ritual Monster's Level and no monster that is not needed) for
# a Ritual Monster the model has (`RITUAL_OK`, filled in by `generate`), and "This card can be used to Ritual Summon
# any DARK Ritual Monster. You must also Tribute monsters from your hand or field whose total Levels exactly equal the
# Level of the Ritual Monster you Ritual Summon." (`aux.AddRitualProcEqual2` with an Attribute filter).
RITUAL_OK: set[str] = set()


def ritual_named(en: str, level: str) -> str:
    if en not in RITUAL_OK or RITUAL_OK_LEVEL.get(en) != int(level):
        raise Unsupported(en)
    return f".ritual {name_filter(en)} false"


RITUAL_OK_LEVEL: dict[str, int] = {}


def ritual_two(a: str, b: str) -> str:
    """`Effect.ritual` for one of two named Ritual Monsters (`CardFilter.orName`), of which the model must have one."""
    if not {a, b} & RITUAL_OK or not {a, b} <= ZH_BY_EN.keys():
        raise Unsupported(a)
    names = [json.dumps(ZH_BY_EN[x], ensure_ascii=False) for x in (a, b)]
    return f".ritual {{ name := some {names[0]}, orName := some {names[1]} }} true"


RITUAL_TEMPLATES = [
    (r'This card is used to Ritual Summon "([^"]+)"\. You must also (?:Tribute monsters (?:from your hand or field '
     r'|from the field or your hand )?whose total Levels equal (\d+) or more(?: from the field or your hand)?|offer '
     r'monsters whose total Level Stars equal (\d+) or more as a Tribute from the field or your hand)\.',
     lambda m: ritual_named(m[1], m[2] or m[3])),
    (rf"This card can be used to Ritual Summon any ({ATTR_RE}) Ritual Monster\. You must also Tribute monsters from "
     r"your hand or field whose total Levels exactly equal the Level of the Ritual Monster you Ritual Summon\.",
     lambda m: f".ritual {card_filter(m[1])} true"),
    # End of the World: `aux.AddRitualProcEqual2Code2(c,code1,code2)`
    (r'This card is used to Ritual Summon "([^"]+)" or "([^"]+)"\. You must also Tribute monsters from your hand or '
     r"field whose total Levels exactly equal the Level of the Ritual Monster you Ritual Summon\.",
     lambda m: ritual_two(m[1], m[2])),
]

SPELL_TEMPLATES += [
    (rf"Add 1 {SPELL_LEVEL}{SEARCH_WHO} from your Deck to your hand{EXCEPT}\.",
     lambda m: f".search {spell_filter(m)} false false"),
    (rf"Special Summon 1 {SPELL_LEVEL}{SPELL_WHO} from your hand(?: in (face-up Attack|Defense) Position)?\.",
     lambda m: f".summonCard .hand {spell_filter(m)} {summon_pos((m[5] or '').removeprefix('face-up '))}"),
    # "from your hand or Deck" (`SummonFrom.handOrDeck`): the monster is chosen at resolution from either.
    # Emergency Teleport banishes it during the End Phase, after the turn the model covers.
    (rf"Special Summon 1 {SPELL_LEVEL}{SPELL_WHO} from your hand or Deck"
     r"(?:, but banish it during the End Phase of this turn)?\.",
     lambda m: f".summonCard .handOrDeck {spell_filter(m)} none"),
]
# "Special Summon 1 "Rokket" monster from your Deck, but it cannot attack, also destroy it during the End Phase."
# (SUMMON_TAIL): Quick Launch, Fake Hero, Vampire Awakening, Onslaught of the Fire Kings (negated), Play of the Tistina
# (hand or GY, in Defense Position). Ritual Foregone and Aquamirror Illusion Special Summon a Ritual Monster from the
# hand without a Ritual Summon (`SummonFrom.ritual`: the scripts' `Duel.SpecialSummon(tc,0,tp,tp,false,true,
# POS_FACEUP)`, the `true` is `nolimit`). Tribute Doll's monster "that can be Normal Summoned/Set" is
# `SpecCond.summonable` (`IsSummonableCard`).
SUMMON_BUT = (rf"Special Summon 1 {SPELL_LEVEL}{SPELL_WHO} from your (hand or Deck|hand or GY|Deck or GY|hand|Deck)"
              rf"(?: in ({SUM_POS}) Position)?{SUMMON_TAIL}\.")
RITUAL_CALL = (rf"Special Summon 1 (?P<ser>{SERIES_RE}) ?Ritual Monster from your hand(?:{SUMMON_TAIL}\.|"
               r"(?P<old>\. It cannot attack, and is returned to the hand during the End Phase\.))")


def summon_but(m: re.Match) -> str:
    """The `Effect.summonCard` of a text matched with SUMMON_BUT."""
    return f".summonCard {summon_from(m, m[5], pos=m[6])} {spell_filter(m)} {summon_pos(m[6])}"


def ritual_call(m: re.Match) -> str:
    """The `Effect.summonCard` of a text matched with RITUAL_CALL."""
    if not m["old"] and summon_limit(m) != ".noAttack":
        raise Unsupported(m[0])
    src = "{ fromHand := true, limit := .noAttack, ritual := true }"
    return f".summonCard {src} {card_filter(m['ser'], how='some .ritual')} none"


SPELL_TEMPLATES += [
    (SUMMON_BUT, summon_but),
    (RITUAL_CALL, ritual_call),
    (rf"Pay (?P<lp>\d+) LP; {RITUAL_CALL}", lambda m: (ritual_call(m), f".payLP {m['lp']}")),
    # `Effect.swarm`: 1 to `ft` (the free Main Monster Zones) of them, POS_FACEUP; needs a free zone and one of them.
    # Madolchepalooza.
    (r'Special Summon any number of "([^"]+)" monsters from your hand, but shuffle them into the Deck during the End '
     r"Phase\.", lambda m: ".swarm { f := " + card_filter(f'"{m[1]}"') + ", fromHand := true }"),
    (r"Special Summon 1 Level (\d+) monster from your hand that can be Normal Summoned/Set\. It cannot attack this "
     r"turn\.",
     lambda m: (".summonCard { fromHand := true, limit := .noAttack } "
                f"{card_filter(**level_is(m[1]), only='some .summonable')} none")),
]
TRAP_TEMPLATES += [
    # Flamvell Counter: `c:IsDefense(200)`, `c:IsAbleToRemoveAsCost()`
    (rf"When a Spell/Trap Card is activated: Banish 1 ({ATTR_RE}) monster with (\d+) DEF from your GY; negate the "
     r"activation, and if you do, destroy it\.",
     lambda m: ("(.chaining { card := some { sort := .any } })", ".negateActivation {}",
                f".banishGY 1 {strict_filter(m[1], maxDef='some ' + m[2], minDef=m[2])}")),
    (SUMMON_BUT, lambda m: (".free", summon_but(m))),
    (RITUAL_CALL, lambda m: (".free", ritual_call(m))),
    # Slip Summon: EVENT_SUMMON_SUCCESS and EVENT_FLIP_SUMMON_SUCCESS with `ep~=tp`, EVENT_SPSUMMON_SUCCESS with a
    # monster the opponent Summoned; no check of the Summoned monster itself
    (rf"Activate only when your opponent Summons a monster\. Special Summon 1 {SPELL_LEVEL}{SPELL_WHO} from your hand "
     r"in face-up Defense Position\. Return it to the owner's hand during the End Phase\.",
     lambda m: ("(.summon 0 true)", f".summonCard .hand {spell_filter(m)} (some .defense)")),
]
# "Special Summon 1 Fusion Monster from your Extra Deck" without materials (`Effect.fromExtra`): Instant Fusion and
# Ready Fusion are treated as a Fusion Summon (SUMMON_TYPE_FUSION: a monster that must be Fusion Summoned is fine),
# Ready Fusion only for a monster without effects (`SpecCond.plain`: `not c:IsType(TYPE_EFFECT)`); Cybernetic
# Revolution is not (`Duel.SpecialSummonStep(tc,0,...,false,false,...)`), only for a monster that lists a "Cyber
# Dragon" monster as material (`SpecCond.lists`, `aux.IsMaterialListSetCard`), which cannot attack directly.
SPELL_TEMPLATES += [
    (rf"Pay (\d+) LP; Special Summon 1 Level (\d+) or lower (non-Effect )?Fusion Monster from your Extra Deck, but it "
     r"cannot attack, also (?:it is destroyed|destroy it) during the End Phase\. \(This is treated as a Fusion "
     r"Summon\.\)",
     lambda m: (".fromExtra " + card_filter(maxLevel=m[2], **({"only": "some .plain"} if m[3] else {}))
                + " { fus := true, lim := .noAttack }", f".payLP {m[1]}")),
    (r'Special Summon 1 Fusion Monster from your Extra Deck that lists a "([^"]+)" monster as material, but it cannot '
     r"attack directly, and is destroyed during the End Phase of the next turn\.",
     lambda m: f".fromExtra {card_filter(only=f'some ({lists_material(m[1])})')} {{ lim := .noDirect }}"),
]

# "Target 1 Rank 4 Xyz Monster you control; Special Summon from your Extra Deck, 1 "Number C" monster that is 1 Rank
# higher than that monster you control, by using it as the Xyz Material." (`Call.rank`, `RankUp`, `State.riseOver`):
# treated as an Xyz Summon (`SpecialSummon(sc,SUMMON_TYPE_XYZ,...)`, `CompleteProcedure`), the materials of the target
# go along (`Duel.Overlay`). The scripts check on activation that a monster to Summon is there
# (`Card.IsCanBeXyzMaterial`, `GetLocationCountFromEx(tp,tp,mc,c)`), and on resolution that the target is face-up, still
# theirs and not unaffected by the card. "a different (original) name": `IsCode`, `IsOriginalCodeRule`; "the same Type
# (and Attribute)": `IsRace(rc)`, `IsAttribute(att)`; "the highest Rank": `GetMaxGroup(Card.GetRank)` of the face-up Xyz
# Monsters. Rank-Up-Magic Limited Barian's Force, Raid Force, Skip Force, Astral Force, Bug Signal, Eternal Galaxy,
# Hieratic Seal of Creation, Noble Arms - Excaliburn.
RANK_AS = (r", by using (?:it|that target) as (?:the )?(?:Xyz )?[Mm]aterial(?:\. \(This (?:Special Summon )?is treated "
           r"as an Xyz Summon\. (?:Transfer its materials to|Xyz Materials attached to (?:that target|it) also become "
           r"Xyz Materials on) the Summoned monster\.\)| \(this is treated as an Xyz Summon, transfer its materials to "
           r"the Summoned monster\)\.)")
RANK_TO = (r"(?: that is (?P<n>\d) Ranks? higher(?P<either> or lower)? than that (?:target|monster you control)|"
           r"(?P<ren> with a different (?:original )?name)|"
           r" with the same Type(?P<attr> and Attribute)? as that monster you control,? but (?P<m>\d) Ranks? higher)")
RANK_UP = (rf"Target (?:1|the 1) (?:face-up )?(?:Rank (?P<rk>\d+) )?(?P<ta>{WHO_RE})?Xyz Monster you control"
           r"(?:(?P<top> with the highest Rank \(your choice, if tied\))|(?P<bare> with no material))?; "
           r"Special Summon from your Extra Deck, 1 "
           rf'(?P<sw>(?:{WHO_RE}|"[^"]+" or "[^"]+" ))?(?:Xyz Monster|monster){RANK_TO}{RANK_AS}')


def rank_up(m: re.Match) -> str:
    """The `Effect.fromExtra` of RANK_UP."""
    rk = ({"minRank": m["rk"], "maxRank": f"some {m['rk']}"} if m["rk"] else {}) \
        | ({"noMats": "true"} if m["bare"] else {})
    fields = [f"aim := some {boost_filter(m['ta'] or '', type='some .xyz', **rk)}"]
    n = m["n"] or m["m"]
    if n != "1":
        fields.append(f"step := some {n}" if n else "step := none")
    fields += [f"{k} := true" for k, on in (("either", m["either"]), ("race", m["m"]), ("attr", m["attr"]),
                                           ("rename", m["ren"]), ("top", m["top"])) if on]
    if kind := {"Trap": ".trap", "Monster": ".monster"}.get(SORT_BY_EN.get(THIS_CARD[0])):
        fields.append(f"kind := {kind}")
    sw = (m["sw"] or "").strip()
    return f".fromExtra {card_filter(sw, how='some .xyz')} {{ rank := some {{ {', '.join(fields)} }} }}"


SPELL_TEMPLATES += [(RANK_UP, rank_up)]
# Attaching cards to an Xyz Monster as material (`More.stack`, `Stack`; `Duel.Overlay`): "Target 1 "Time Thief" Xyz
# Monster you control; attach 1 "Time Thief" card from your hand or Deck to it as material." The target is looked at
# again on resolution (`IsRelateToEffect`, face-up, `IsImmuneToEffect`). What is attached:
# * "this card" of a Spell or Trap: `CancelToGrave` and `Duel.Overlay` (`Under.me`, `Card.hangs`): Overlay Regen; in the
#   GY, this card there (`Under.grave`, `GraveFx.stay`): Xyz Agent;
# * cards of the hand or the Deck that are chosen on resolution and must be there when the effect is activated
#   (`Under.pick`): Numbers Overlay Boost, Bug Matrix, Time Thief Flyback; "1 card from your opponent's GY"
#   (`Under.foeGrave`), not a target.
STACK_ON = (rf"[Tt]arget 1 (?:face-up )?(?P<so>other )?(?P<sf>{WHO_RE})?Xyz Monster (?P<sw>you control|on the field)"
            r"(?P<sn> (?:that has|with) no (?:Xyz )?[Mm]aterials?)?; attach ")
STACK_AS = r" to (?:it|that (?:face-up )?(?:Xyz )?[Mm]onster),? as (?:an )?(?:Xyz )?[Mm]aterials?\."
STACK_ME = STACK_ON + r"this card(?: from the (?:GY|Graveyard))?" + STACK_AS
STACK = (STACK_ON + r"(?:(?P<sa>\d+) (?P<sc>[^;]+?) from your (?P<sh>hand or Deck|hand|Deck)|1 card from your "
         r"opponent's (?:GY|Graveyard))" + STACK_AS)


def stack(m: re.Match, what: str = "") -> str:
    """The `Effect.more` of STACK, or of STACK_ME with what `Under` it is (`what`)."""
    extra = ({"side": "some .mine"} if m["sw"] == "you control" else {}) | {"type": "some .xyz"} \
        | ({"others": "true"} if m["so"] else {}) | ({"noMats": "true"} if m["sn"] else {})
    if not what and m["sa"]:
        f, where = cost_filter(m["sc"]), {"hand": "", "Deck": " false true", "hand or Deck": " true true"}[m["sh"]]
        if "Deck" in m["sh"] and m["sa"] != "1":
            raise Unsupported(m[0])
        what = f"(.pick {f}" + (f" {m['sa']}" if where or m["sa"] != "1" else "") + where + ")"
    return f".more (.stack {{ f := {boost_filter(m['sf'] or '', **extra)}, what := {what or '.foeGrave'} }})"


# A face-up monster itself (`Under.field`: its own materials go to the GY by the rules, `Duel.SendtoGrave(og,
# REASON_RULE)`): Xyz Import targets one monster of each player (`Stack.pairs`); its script compares the ATK only on
# activation, and looks at the controllers again on resolution. The material on a monster of the opponent
# (`Under.steal`, not a target): Overlay Eater, Xyz Revenge.
STEAL = r"1 Xyz Material from a monster your opponent controls and attach it to "
STACK_FOE = (r"Target 1 Xyz Monster you control and 1 monster your opponent controls with ATK less than or equal to "
             r"it; attach that opponent's monster to your monster as material\.")
SPELL_TEMPLATES += [
    (STACK_ME, lambda m: stack(m, ".me")),
    (STACK, stack),
    (STACK_FOE, lambda m: ".more (.stack { f := { side := some .mine, type := some .xyz }, "
     "what := .field { side := some .opp } })"),
]
# Detaching materials by an effect (`More.strip`, `Strip`; `Duel.RemoveOverlayCard` or a choice among the overlay
# cards), of any monster that has one, a face-down one too: Space Cyclone, Xyz Gift ("from a monster you control" in
# the text, from any of them in its script)
STRIP_ANY = ".more (.strip { f := { faceDown := true } })"
STRIP_MINE = "{ side := some .mine, faceDown := true }"
SPELL_TEMPLATES += [
    (r"Detach 1 Xyz Material from a monster\.", lambda m: STRIP_ANY),
    (r"Detach (\d) Xyz Materials from a monster you control\.",
     lambda m: f".more (.strip {{ f := {STRIP_MINE}, n := {m[1]} }})"),
]
# The same as a cost (`Cost.detach`: `Duel.RemoveOverlayCard(tp,1,0,1,1,REASON_COST)`): Xyz Energy, Utopian Aura
# (the face-up Xyz Monsters at resolution, `Ward`; the script needs one when it is activated)
SPELL_TEMPLATES += [
    (r"Detach (\d) Xyz Material you control to target 1 face-up monster your opponent controls; destroy that target\.",
     lambda m: (".destroyMonster { side := some .opp }", f".detach {m[1]}")),
]
TRAP_TEMPLATES += [
    (r"Detach (\d) material from a monster you control; face-up Xyz Monsters you currently control cannot be destroyed "
     r"by card effects until the end of this turn\.",
     lambda m: (".free", ".ward (.now { type := some .xyz }) [{ destroy := true }]",
                f".detach {m[1]}")),
]
# "You can detach 1 material from this card; Special Summon from your Extra Deck, 1 "The Phantom Knights", "Raidraptor",
# or "Xyz Dragon" Xyz Monster that is 1 Rank higher or lower than this card, by using this face-up card you control as
# material, but destroy it during your opponent's next End Phase (this is treated as an Xyz Summon, transfer this card's
# materials)." (`RankUp.aim` is `none`: no target, this card itself; `RankUp.series`). The opponent's End Phase is after
# the turn the model covers. Raider's Knight
RANK_UP_ME = (r"Special Summon from your Extra Deck, 1 (?P<sr>\"[^\"]+\"(?:, \"[^\"]+\")*,? or \"[^\"]+\") Xyz Monster "
              r"that is (?P<n>\d) Ranks? higher(?P<either> or lower)? than this card, by using this face-up card you "
              r"control as material(?:, but destroy it during your opponent's next End Phase)? \(this is treated as an "
              r"Xyz Summon, transfer this card's materials\)\.")


def rank_up_me(m: re.Match) -> str:
    """The `TrigEffect.fromExtra` of RANK_UP_ME."""
    fields = ([f"step := some {m['n']}"] if m["n"] != "1" else []) + (["either := true"] if m["either"] else []) \
        + ["series := [" + ", ".join(re.findall(r'"[^"]+"', m["sr"])) + "]", "kind := .monster"]
    return f".fromExtra {{ how := some .xyz }} {{ rank := some {{ {', '.join(fields)} }} }}"


def lists_material(en: str) -> str:
    """`SpecCond.lists`: the card named `en` or a monster of the archetype `en` as a Fusion Material."""
    if en not in ZH_BY_EN or en not in SERIES:
        raise Unsupported(en)
    return f".lists {json.dumps(ZH_BY_EN[en], ensure_ascii=False)} {json.dumps(en, ensure_ascii=False)}"


# "from your hand or GY" / "from your Deck or GY" (`SummonFrom.handOrGrave`, `.deckOrGrave`): a monster in the
# GY can be picked too (not a Link Monster, which needs a zone). Dark Magic Veil pays LP as its cost.
GRAVE_SRC = {"hand": ".handOrGrave", "Deck": ".deckOrGrave"}
SPELL_TEMPLATES += [
    (rf"(?:Pay (\d+) LP; )?Special Summon 1 {SPELL_LEVEL}{SPELL_WHO} from your (hand|Deck) or (?:GY|Graveyard)\.",
     lambda m: (f".summonCard {GRAVE_SRC[m[6]]} "
                f"{search_filter(m[4], m[5], **({'minLevel' if m[3] == 'higher' else 'maxLevel': m[2]} if m[2] else {}))}"
                " none", f".payLP {m[1]}" if m[1] else None)),
]
# "Send 1 monster from your Deck to the GY." (`Effect.dump`): the card is chosen at resolution. The scripts need a
# matching card in the Deck to activate (`IsExistingMatchingCard(...,tp,LOCATION_DECK,0,1,nil)`), choose it with
# `SelectMatchingCard` when the effect resolves and send it with `SendtoGrave(g,REASON_EFFECT)`. Foolish Burial,
# Foolish Burial Goods (a Spell/Trap; "You can only activate 1 ... per turn" is `Card.once`).
SPELL_TEMPLATES += [
    (rf"Send 1 {SPELL_LEVEL}{SEARCH_WHO} from your Deck to the (?:GY|Graveyard){EXCEPT}\.",
     lambda m: f".dump {spell_filter(m)}"),
]
# "from your Deck or GY" (`Effect.search` with `fromGrave`, Emblem of Dragon Destroyer): the named card in the GY can be
# picked too.
SPELL_TEMPLATES += [
    (r'Add 1 "([^"]+)" from your Deck or (?:GY|Graveyard) to your hand\.',
     lambda m: f".search {name_filter(m[1])} false true"),
    # Primite Fusion's GY effect
    (rf"Add 1 {SPELL_LEVEL}{SEARCH_WHO} from your Deck or (?:GY|Graveyard) to your hand\.",
     lambda m: f".search {spell_filter(m)} false true"),
]
# "target 1 ... in your GY; add it to your hand" (`Effect.recover`): the cost ("Discard 2 cards, then", "Send 2 Spells
# from your hand to the GY, then", `Cost.discard`) is paid before the target is chosen, so a discarded card can be
# the target. A card that can target a Spell/Trap without a discard cost spends `Player.effectsLeft` (`Card.fee`: two
# such cards could add each other back forever).
RECOVER_COST = r"(?:(?:Discard (\d+) cards?|Send (\d+) Spells? from your hand to the (?:GY|Graveyard)), then t|T)"


def recover_spell(m: re.Match) -> tuple[str, str | None]:
    """The `Effect` and the `Cost` of a spell matched with RECOVER_COST, SPELL_LEVEL and SEARCH_WHO."""
    extra = {}
    if m[3] and m[4]:
        extra["minLevel" if m[4] == "higher" else "maxLevel"] = m[3]
    elif m[3]:
        extra = {"minLevel": m[3], "maxLevel": m[3]}
    effect = f".recover {search_filter(m[5], m[6], **extra)}"
    if m[1]:
        return effect, f".discard {m[1]}"
    if m[2]:
        return effect, f".discard {m[2]} {{ sort := .spell none }}"
    return effect, None


# Several cards in the GY as targets (`Effect.graves`, `TrigEffect.graves`, `Graves`), and the single ones no other
# template has: "target 5 monsters in your GY; shuffle all 5 into the Deck", "target up to 2 cards in your opponent's
# GY; banish them", "Target 1 "HERO" monster and 1 "Change" Quick-Play Spell Card in your Graveyard; add them to your
# hand." What the scripts have in common: `IsExistingTarget` and `SelectTarget` with LOCATION_GRAVE of the player
# (`gvs`; "the GY(s)", "any GY(s)", "either GY": both), `IsAbleToHand`/`IsAbleToDeck` (Extra Deck monsters go back to
# the Extra Deck) and, at resolution, the targets still there (`IsRelateToEffect`). "all 5", "both": nothing happens
# unless all of them are still there (`tg:FilterCount(Card.IsRelateToEffect,nil,e)~=5`, `Graves.all`).
GRAVES = (r'arget (?P<gvu>up to )?(?P<gvw>\d (?:[^;."]|"[^"]+")+?) (?:in|from) '
          r"(?P<gvs>your|your opponent's|their|the|any|either(?: player's)?) (?:GYs?|Graveyards?)(?:\(s\))?"
          r"(?P<gvd> with different names)?(?P<gvx>,? except [^;]+)?(?:;|\.|,? and) "
          r"(?P<gva>(?:[Aa]dd|[Rr]eturn|[Ss]huffle|[Bb]anish) (?P<gvt>it|them|both(?: those)?(?: targets)?|"
          r"all \d(?: targets)?|those (?:targets|monsters|cards)|that target(?:\(s\))?)"
          r"(?P<gvb> to (?:your|the) hand| (?:in)?to (?:the|your) (?:Extra )?Deck(?:\(s\))?|))\.")
GRAVES_PICK = "(?:[Tt]|[Ss]elec)" + GRAVES.replace("arget ", "(?:arget|t) ", 1)


def graves_item(what: str) -> tuple[str, int]:
    """The `CardFilter` and the number of one kind of targets of GRAVES ("2 DARK monsters with 0 DEF", "3 non-Effect
    Monsters with 1500 or less ATK", "1 "Change" Quick-Play Spell Card", "1 "Polymerization"")."""
    text = re.sub(r"\b([Cc]ard|[Mm]onster|Spell|Trap)s\b", r"\1", what[2:]).replace("Monster Card", "monster")
    if m := re.fullmatch(r'"([^"]+)"', text):
        return name_filter(m[1]), int(what[0])
    m = re.fullmatch(
        rf"(?:Level (?P<lv>\d+) (?P<lo>or lower |or higher )?)?(?P<ne>non-Effect )?(?P<who>(?:{ATTR_RE} )?"
        rf"(?:{RACES_RE})?{SERIES_RE}) ?"
        rf"(?:(?P<how>Fusion|Synchro|Xyz|Link|Ritual|Effect) Monster|(?P<noun>{NOUN_RE}|Monster))"
        r"(?: with (?P<sv>\d+)(?P<sl> or less)? (?P<st>ATK|DEF))?", text)
    if not m or (m["sv"] not in (None, "0") and not m["sl"]):
        raise Unsupported(f"in the GY: {what}")
    extra = trig_extra(m)
    if m["how"]:
        extra |= {"only": f"some .{m['how'].lower()}"} if m["how"] in ("Ritual", "Effect") else \
            {"how": f"some .{m['how'].lower()}"}
    if m["ne"]:
        extra["only"] = "some .plain"
    noun = "monster" if m["how"] or m["noun"] == "Monster" else m["noun"]
    return search_filter(m["who"], noun, **extra), int(what[0])


def graves_effect(m: re.Match) -> str:
    """The `Effect` (also `TrigEffect`) of a text matched with GRAVES."""
    act = m["gva"].lower()
    to = "banish" if act.startswith("banish") and not m["gvb"] else "hand" if m["gvb"].endswith("hand") else \
        "deck" if m["gvb"].endswith(("Deck", "Deck(s)")) else None
    side = {"your": "mine", "your opponent's": "opp", "their": "opp"}.get(m["gvs"])
    what, differ = m["gvw"], bool(m["gvd"])
    if to is None or (to == "hand") != (m["gvb"].endswith("hand")) or (to == "hand" and side != "mine"):
        raise Unsupported(m[0])
    if what.endswith(" with different names"):
        what, differ = what.removesuffix(" with different names"), True
    items = [graves_item(x) for x in re.split(r" and (?=\d )", what)]
    if m["gvx"]:
        if len(items) > 1:
            raise Unsupported(m[0])
        f = items[0][0]
        if re.fullmatch(r",? except Link Monsters?", m["gvx"]) and "only :=" not in f:
            more = "only := some .noLink"
        elif re.fullmatch(EXCEPT, m["gvx"]) and "except :=" not in f:
            more = "except := " + excepts(re.fullmatch(EXCEPT, m["gvx"]))["except"]
        else:
            raise Unsupported(m[0])
        items = [("{ " + more + " }" if f == "{}" else f.removesuffix(" }") + f", {more} }}", items[0][1])]
    if items[0][1] == 1 and len(items) == 1 and to == "hand" and not differ:
        return f".recover {items[0][0]}"
    # Wroughtweiler's script wants both targets still there (`GetCount()==2`), which the text does not say; the scripts
    # of the other cards that add several cards to the hand (Mask Charge, Salvage) take those that are left
    both = m["gvt"].startswith(("all", "both")) or THIS_CARD[0] == "Wroughtweiler"
    return (".graves { fs := [" + ", ".join(f"({f}, {n})" for f, n in items) + "]" + ", up := true" * bool(m["gvu"])
            + {"mine": "", "opp": ", side := some .opp", None: ", side := none"}[side]
            + (f", to := .{to}" if to != "hand" else "") + ", all := true" * both
            + ", differ := true" * differ + " }")


def graves_spell(m: re.Match) -> tuple[str, str | None]:
    """The `Effect` and the `Cost` of a spell matched with GRAVES behind a discard cost."""
    return graves_effect(m), f".discard {m['gvn']}" if m["gvn"] else None


SPELL_TEMPLATES += [
    (rf"{RECOVER_COST}arget 1 {SPELL_LEVEL}{SEARCH_WHO} in your (?:GY|Graveyard); add (?:it|that target) to your "
     r"hand\.", recover_spell),
    # Mausoleum of the Emperor ... "Discard 1 card, then target 1 "Earthbound Immortal" monster and 1 Field Spell"
    (r"(?:Discard (?P<gvn>\d+) cards?, then t|T)" + GRAVES, graves_spell),
    # Old wordings (the scripts target the cards, EFFECT_FLAG_CARD_TARGET): Recycling Batteries, ...
    (r"Add (?P<gvw>\d [^;.]+?) from your Graveyard to your (?P<gvk>hand|Deck and shuffle it)\.",
     lambda m: graves_old(m["gvw"], "hand" if m["gvk"] == "hand" else "deck", False)),
    (r"Return up to (?P<gvw>\d [^;.]+?) from your Graveyard to your Deck\.",
     lambda m: graves_old(m["gvw"], "deck", True)),
    # Gishki Photomirror ... (`Cost.pick` with `reveal`)
    (r"Reveal 1 Ritual Spell Card in your hand to target (?P<gvw>2 [^;.]+?) in your Graveyard; "
     r"return them to the hand\.",
     lambda m: (graves_old(m["gvw"], "hand", False),
                ".pick { f := { sort := .spell (some .ritual) }, hand := true, how := .reveal }")),
]


def graves_old(what: str, to: str, up: bool) -> str:
    """`Effect.graves` of the cards `what` in the own GY, for the old wordings."""
    f, n = graves_item(what)
    return f".graves {{ fs := [({f}, {n})]" + ", up := true" * up + (", to := .deck" if to == "deck" else "") + " }"


# World Reassembly destroys the monster during the End Phase of the next turn, after the turn the model covers.
TRAP_TEMPLATES += [
    (rf"Special Summon 1 {SPELL_LEVEL}{SPELL_WHO} from your hand or Deck, but destroy it during the End Phase "
     r"of the next turn\.",
     lambda m: (".free", f".summonCard .handOrDeck {spell_filter(m)} none")),
]
# Hidden Soldiers: when the opponent Normal or Flip Summons, Special Summon from your own hand (no face-up check on
# the Summoned monster: `ep~=tp` is the whole condition; the target needs a zone and a monster in the hand)
TRAP_TEMPLATES += [
    (rf"When your opponent Normal or Flip Summons a monster: Special Summon 1 {SPELL_LEVEL}{SPELL_WHO} from your "
     r"hand\.", lambda m: ("(.summon 0)", f".summonCard .hand {spell_filter(m)} none")),
]
# "from your Deck" (`SummonFrom.deck`): Reinforce Truth, which cannot be activated after the Battle Phase was entered
# (`Card.oath`, see `oath_of`).
DECK_SUMMON = rf"Special Summon 1 {SPELL_LEVEL}{SPELL_WHO} from (?:your|the) Deck\."
SPELL_TEMPLATES += [(DECK_SUMMON, lambda m: f".summonCard .deck {spell_filter(m)} none")]
# Painful Decision (`More.dupe`: the two cards have the same name, so one choice is enough)
SPELL_TEMPLATES += [
    (r"Send 1 ([^.,]*?Monster) from your Deck to the GY, and if you do, add 1 monster with the same name from your "
     r"Deck to your hand\.", lambda m: f".more (.dupe {cost_filter(m[1])})")]
TRAP_TEMPLATES += [(DECK_SUMMON, lambda m: (".free", f".summonCard .deck {spell_filter(m)} none"))]
# "Banish 1 ... from your hand; draw 2 cards." (`Cost.banish`, chosen like a discard): Cards for Black Feathers.
SPELL_TEMPLATES += [
    (rf"Banish (\d+) {SEARCH_WHO} from your hand; draw (\d+) cards?\.",
     lambda m: (f".draw {m[4]}", f".banish {m[1]} {search_filter(m[2], m[3])}")),
]
# "Shuffle 3 Pendulum Monsters into the Deck, from your GY and/or face-up from your Extra Deck, then draw 2 cards."
# (`Effect.refill`): Pot of Riches.
SPELL_TEMPLATES += [
    (r"Shuffle 3 Pendulum Monsters into the Deck, from your GY and/or face-up from your Extra Deck, then draw 2 "
     r"cards\.", lambda m: ".refill"),
]
# "Target 1 ... monster in your GY; Special Summon it." (`Effect.reborn` with a `CardFilter`, own GY only): Heraldry
# Reborn, Silver's Cry, Red-Eyes Spirit. Swing of Memories and Return of the Six Samurai destroy it during the End
# Phase, after the turn the model covers. "in (face-up) Defense Position" (`dfn`, POS_FACEUP_DEFENSE; a Link Monster
# cannot be picked): Back to the Front, Surface.
REBORN = (rf"Target 1 {SPELL_LEVEL}{SPELL_WHO} in your (?:GY|Graveyard); Special Summon (?:it|that target)"
          rf"(?P<dfn> in (?:face-up )?Defense Position)?{SUMMON_TAIL}"
          r"\.(?: Destroy it during the End Phase of this turn\.)?")
# Two old wordings of the same effect (`EFFECT_FLAG_CARD_TARGET` in the scripts): Junk Box, Wattkeeper
REBORN_OLD = (rf"Select (?:and Special Summon 1 {SPELL_LEVEL}{SPELL_WHO} from your (?:GY|Graveyard)\.|"
              rf"1 {SPELL_LEVEL}{SPELL_WHO} in your (?:GY|Graveyard)\. Special Summon that monster from the "
              r"(?:GY|Graveyard)\.) Destroy it during the End Phase\.")


def reborn_effect(m: re.Match) -> str:
    """The `Effect.reborn` of a spell or trap matched with REBORN. Silent Doom ("in Defense Position, but it cannot
    attack", POS_FACEUP_DEFENSE), Iron Call ("but its effects are negated")."""
    f = spell_filter(m)
    if m["out"]:
        raise Unsupported(m[0])
    lim = f" (lim := {summon_limit(m)})" if summon_limit(m) else ""
    neg = " (neg := true)" if m["neg"] else ""
    if m["dfn"]:
        return f".reborn true {f} true{neg}{lim}"
    return ".reborn true" if f == "{}" and not neg and not lim else f".reborn true {f}{neg}{lim}"


def reborn_old(m: re.Match) -> str:
    """The `Effect.reborn` of a spell or trap matched with REBORN_OLD."""
    k = 1 if m[4] else 5
    return f".reborn true {search_filter(m[k + 2], m[k + 3], **level_upto(m[k], m[k + 1]))}"


SPELL_TEMPLATES += [(REBORN, reborn_effect), (REBORN_OLD, reborn_old)]
TRAP_TEMPLATES += [
    # Burst Rebirth, Premature Return (`POS_FACEDOWN_DEFENSE`, `Effect.reborn` with `down`)
    (r"Pay (\d+) Life Points, then target 1 monster in your Graveyard; Special Summon that target in face-down Defense "
     r"Position\.", lambda m: (".free", ".reborn true {} true (down := true)", f".payLP {m[1]}")),
    (r"Banish 1 card from your hand, then target 1 of your banished monsters; Special Summon it in face-down Defense "
     r"Position\.",
     lambda m: (".free", ".reborn true {} true (pile := .banished) (down := true)", ".banish 1 { sort := .any }")),
    (REBORN, lambda m: (".free", reborn_effect(m))), (REBORN_OLD, lambda m: (".free", reborn_old(m))),
    # Storm Dragon's Return: any banished monster, of either player (LOCATION_REMOVED on both sides)
    (r"Target 1 banished monster; Special Summon it to your field, but return it to the hand during the End Phase\.",
     lambda m: (".free", ".reborn false (pile := .banished)")),
]
# "Target 1 of your banished Dragon-Type monsters; add that target to your hand." (`Effect.recover` with
# `Pile.banished`, `Ref.banished`; the scripts' `IsFaceup` holds for every banished card in the model): Dragoncarnation
# (whose script checks the Type again on resolution, which cannot change in the model), Light of Redemption ("Pay 800
# Life Points, then", `Cost.payLP`), Chaos Seed ("LIGHT or DARK Warrior-Type", after "If you control both LIGHT and
# DARK monster(s):", `FIELD_COND_RE`). Only monsters, so two such cards cannot add each other back forever.
BAN_WHO = rf"((?:{ATTR_RE}(?: or {ATTR_RE})? )?(?:{RACES_RE})?)"
SPELL_TEMPLATES += [
    (rf"(?:Pay (\d+) Life Points, then t|You can t|T)arget 1 of your banished {BAN_WHO} ?monsters; add (?:it|that "
     r"target) to your hand\.",
     lambda m: (f".recover {card_filter(m[2])} .banished",) + ((f".payLP {m[1]}",) if m[1] else ())),
]
# "Target 1 of your Level 5 or lower Psychic monsters that is banished or in your GY; Special Summon it."
# (`Effect.reborn` with `Pile.both`: a monster in the GY or a banished one, the scripts' `IsFaceupEx`, POS_FACEUP):
# Emergency Apport; "Target 1 Dinosaur monster that is banished or in either GY; Special Summon it to your field."
# (either player's, `own` false), Supersoaring.
REBORN_BOTH = (rf"Target 1 (of your )?{SPELL_LEVEL}((?:{ATTR_RE} )?(?:{RACES_RE})?) ?monsters? that is banished or in "
               r"(your|either) (?:GY|Graveyard); Special Summon (?:it|that target)(?: to your field)?\.")


def reborn_both(m: re.Match) -> str:
    """The `Effect.reborn` of a spell or trap matched with REBORN_BOTH."""
    if bool(m[1]) != (m[5] == "your"):
        raise Unsupported(m[0])
    extra = {}
    if m[2] and m[3]:
        extra["minLevel" if m[3] == "higher" else "maxLevel"] = m[2]
    elif m[2]:
        extra = {"minLevel": m[2], "maxLevel": m[2]}
    return f".reborn {'true' if m[1] else 'false'} {card_filter(m[4], **extra)} (pile := .both)"


SPELL_TEMPLATES += [(REBORN_BOTH, reborn_both)]
# De-Spell (`FieldFilter.peek`, see PEEK)
SPELL_TEMPLATES += [
    (r"Target 1 face-up Spell, or 1 Set Spell/Trap, on the field; destroy that target if it is a Spell\. \(If the "
     r"target is Set, reveal it\.\)",
     lambda m: ".destroyCards [{ monsters := false, card := some { sort := .spell none }, peek := true }] false"),
]
# Destroying cards on the field. "Destroy all [face-up] Warrior monsters on the field." (`Effect.destroyMonsters` with a
# `MonsterFilter`): a Type or an Attribute is only known for face-up monsters, so face-down ones are not destroyed and
# do not count (Warrior Elimination, Breath of Light, Acid Rain). "..., and if you do, inflict 300 damage to your
# opponent for each monster destroyed." is the damage per destroyed monster (`burn`, Thunder Crash: "Destroy all
# monsters you control", the face-down ones too, as `aux.TRUE` in its script). With no place it is the field (Needle
# Ceiling: "Destroy all face-up monsters.", LOCATION_MZONE on both sides).
DESTROY_ALL = (rf"Destroy all (face-up )?((?:{ATTR_RE} )?(?:{RACES_RE})?) ?monsters(?: (on the field|your opponent "
               r"controls|you control))?(?:, and if you do, inflict (\d+) damage to your opponent for each monster "
               r"destroyed)?\.")


def destroy_all(m: re.Match) -> str:
    """The `Effect.destroyMonsters` of a spell matched with DESTROY_ALL."""
    who = m[2].strip() or None
    f = lean_filter(who, **({} if who or m[1] else {"faceDown": "true"}))
    sides = {"on the field": "true true", "your opponent controls": "false true",
             "you control": "true false"}[m[3] or "on the field"]
    return f".destroyMonsters {sides} {f}" + (f" {m[4]}" if m[4] else "")


# "Destroy as many WATER monsters on the field as possible, then inflict 500 damage to your opponent for each WATER
# monster destroyed and sent to the Graveyard by this effect." (Diamond Dust): face-up ones (its script's filter), and
# only those that went to the GY count (`grave`: not Tokens, not Pendulum Monsters; `GetOperatedGroup` filtered by
# `IsLocation(LOCATION_GRAVE)`).
DESTROY_BURN_GY = (rf"Destroy as many ({ATTR_RE}) monsters on the field as possible, then inflict (\d+) damage to "
                   r"your opponent for each \1 monster destroyed and sent to the Graveyard by this effect\.")


def destroy_burn_gy(m: re.Match) -> str:
    """The `Effect.destroyMonsters` of a text matched with DESTROY_BURN_GY."""
    return f".destroyMonsters true true {lean_filter(m[1])} {m[2]} true"


# "target 1 [face-up |Set ]card/monster/Spell/Trap on the field / your opponent controls / you control; destroy it".
# A monster of either face on the field or the opponent's is `destroyMonster` (as in the older templates); a face-up or
# Set one, a card and a Spell/Trap limited to a side or a face are `destroyCard` with a `FieldFilter`, which checks the
# face again at resolution (a Set card flipped face-up in response to Granmarg the Rock Monarch is not destroyed).
# "; banish it" instead of "; destroy it" is always `destroyCard` with `banish` (Dark Core: "1 face-up monster on the
# field", the face checked again too). "you control" (Oops!: "1 card you control") is `side := some .mine`.
FIELD_WHAT = r"(face-up |Set )?(card|monster|Spell/Trap(?: Card)?) (on the field|your opponent controls|you control)"
DESTROY_WHAT = FIELD_WHAT + r"; (destroy|banish) (?:it|that target)\."
# "...; destroy it, and if you do, draw 1 card." (`Effect.destroyCard` with `draw`): Fish Depth Charge, Expendable Dai.
DESTROY_DRAW_WHAT = FIELD_WHAT + r"; destroy (?:it|that target), and if you do, draw (\d+) cards?\."


# a Set Spell/Trap of the opponent (`Effect.jam`)
JAM_FOE = "{ monsters := false, side := some .opp, faceUp := false }"


def field_filter(m_face: str | None, m_noun: str, m_where: str) -> str:
    """The `FieldFilter` of a target matched with FIELD_WHAT."""
    face = (m_face or "").strip()
    fields = []
    if m_noun == "monster":
        fields.append("spellTraps := false")
    if m_noun.startswith("Spell/Trap"):
        fields.append("monsters := false")
    if m_where == "your opponent controls":
        fields.append("side := some .opp")
    if m_where == "you control":
        fields.append("side := some .mine")
    if face:
        fields.append("faceDown := false" if face == "face-up" else "faceUp := false")
    return "{ " + ", ".join(fields) + " }" if fields else "{}"


def destroy_target(m_face: str | None, m_noun: str, m_where: str, trigger: bool = False, verb: str = "destroy",
                   draw: str | None = None) -> str:
    """The `Effect` (or with `trigger` the `TrigEffect`) of a target matched with DESTROY_WHAT (`verb` is its last
    group: "destroy" or "banish"), or with DESTROY_DRAW_WHAT (`draw` cards drawn if it is destroyed, only `destroyCard`
    has it)."""
    opp = m_where == "your opponent controls"
    mine = m_where == "you control"
    face = (m_face or "").strip()
    banish = verb == "banish"
    if draw:
        return f".destroyCard {field_filter(m_face, m_noun, m_where)} false {draw}"
    if m_noun == "monster" and not face and not banish and not mine:
        return ".destroyMonster " + lean_filter(None, **({"side": "some .opp"} if opp else {}), faceDown="true")
    spell_trap = m_noun.startswith("Spell/Trap")
    if spell_trap and not face and not opp and not mine and not banish:
        return ".destroySpellTrap" if trigger else ".removeSpellTrap false"
    return ".destroyCard " + field_filter(m_face, m_noun, m_where) + (" true" if banish else "")


# The cost is paid before the target is chosen: "Discard 1 card, then target" (Tribute to The Doomed, Raigeki Break),
# "Pay 500 LP, then target" (Twister). "Tribute 1 Fish monster, then target" (Fish Depth Charge, Expendable Dai:
# `Cost.tribute`, the target chosen after the Tribute, as their scripts' `desfilter` keeps a target that is not the
# Tributed monster or a card equipped to it, and never the activated card itself).
# "Tribute 1 "Elemental HERO Bladedge" to target" (Edge Hammer)
DESTROY_COST = r"(?:(?:Discard (\d+) cards?|Pay (\d+) LP|Tribute (\d+) (.+?))(?:, then| to) t|T)arget 1 "


def destroy_spell(m: re.Match, draw: bool = False) -> tuple[str, str | None]:
    """The `Effect` and the `Cost` of a spell or trap matched with DESTROY_COST and DESTROY_WHAT (DESTROY_DRAW_WHAT
    with `draw`)."""
    cost = f".discard {m[1]}" if m[1] else f".payLP {m[2]}" if m[2] else spell_tribute(m[3], m[4]) if m[3] else None
    if draw:
        return destroy_target(m[5], m[6], m[7], draw=m[8]), cost
    return destroy_target(m[5], m[6], m[7], verb=m[8]), cost


SPELL_TEMPLATES += [(DESTROY_ALL, destroy_all), (DESTROY_BURN_GY, destroy_burn_gy),
                    # Ancient Gear Explosive (a face-up one)
                    (r'Target 1 ("[^"]+") monster you control; destroy it\.',
                     lambda m: f".destroyMonster {strict_filter(m[1], side='some .mine')}"),
                    (DESTROY_COST + DESTROY_WHAT, destroy_spell),
                    (DESTROY_COST + DESTROY_DRAW_WHAT, lambda m: destroy_spell(m, draw=True))]
TRAP_TEMPLATES += [(DESTROY_COST + DESTROY_WHAT, lambda m: (".free",) + destroy_spell(m)),
                   (DESTROY_COST + DESTROY_DRAW_WHAT, lambda m: (".free",) + destroy_spell(m, draw=True)),
                   (DESTROY_BURN_GY, lambda m: (".free", destroy_burn_gy(m)))]

# A monster target in a Battle Position: "Target 1 Defense Position monster on the field; destroy that target." (Shield
# Crush; White Ninja's FLIP), "target 1 Attack Position monster your opponent controls; destroy that target." (Cyber
# Gymnast, Elemental HERO Plasma Vice): `MonsterFilter.defense`, a Defense Position monster face-up or face-down. The
# scripts check the position again at resolution (`IsDefensePos`, `IsPosition(POS_FACEUP_ATTACK)`, `IsAttackPos`), as
# `MonsterFilter.stillOk` does.
POS_DESTROY = r"(Defense|Attack) Position monster (on the field|your opponent controls); destroy (?:it|that target)\."


def destroy_pos(m_pos: str, m_where: str) -> str:
    """The `Effect.destroyMonster` of a target matched with POS_DESTROY."""
    dfn = m_pos == "Defense"
    fields = {"side": "some .opp"} if m_where == "your opponent controls" else {}
    if dfn:
        fields["faceDown"] = "true"
    return ".destroyMonster " + lean_filter(None, **fields, defense=f"some {'true' if dfn else 'false'}")


# A face-up monster of one kind: "Destroy 1 face-up Fusion Monster on the field." (Anti-Fusion Device, Ritual Sealing:
# their scripts target it) and "Target 1 face-up Xyz Monster on the field that has no Xyz Material; destroy that
# target." (Galaxy Storm): `MonsterFilter.type` (and `noMats`). The scripts check again at resolution only that it is
# still face-up (`MonsterFilter.stillOk`).
TYPE_DESTROY = (r"(?:Destroy 1 face-up (Fusion|Ritual|Xyz) Monster on the field|Target 1 face-up (Fusion|Ritual|Xyz) "
                r"Monster on the field( that has no Xyz Material)?; destroy (?:it|that target))\.")


def destroy_type(m: re.Match) -> str:
    """The `Effect.destroyMonster` of a text matched with TYPE_DESTROY."""
    extra = {"noMats": "true"} if m[3] else {}
    return ".destroyMonster " + lean_filter(None, type="some ." + (m[1] or m[2]).lower(), **extra)


SPELL_TEMPLATES += [(r"Target 1 " + POS_DESTROY, lambda m: destroy_pos(m[1], m[2])), (TYPE_DESTROY, destroy_type)]
TRAP_TEMPLATES += [(r"Target 1 " + POS_DESTROY, lambda m: (".free", destroy_pos(m[1], m[2]))),
                   (TYPE_DESTROY, lambda m: (".free", destroy_type(m)))]

# Several targets destroyed together (`Effect.destroyCards`, one `FieldFilter` per target in the order the scripts
# select them; the targets still there at resolution are destroyed, as `IsRelateToEffect` in the scripts):
# "Target 1 Spell/Trap you control and 1 Spell/Trap your opponent controls; destroy them." (Double Cyclone), "Target 1
# monster you control and 1 card your opponent controls; destroy them." (Final Bringer of the End Times), "Tribute 1
# Winged Beast monster, then target 2 cards on the field; destroy them." (Icarus Attack: the targets are chosen after
# the Tribute, as for DESTROY_COST), "Discard 1 card, then target up to 2 Spells/Traps on the field; destroy them."
# (Twin Twisters, Heavy Storm Duster: `upTo`, 1 or 2 targets).
MULTI_NOUN = r"(cards|monsters|Spells/Traps)"
DESTROY_MULTI = (r"(?:(?:Discard (\d+) cards?|Tribute (\d+) (.+?)), then t|T)arget (?:1 " + FIELD_WHAT + r" and 1 " +
                 FIELD_WHAT + r"|(up to )?(2) " + MULTI_NOUN + r" on the field); destroy (?:them|those targets)\.")


def destroy_multi(m: re.Match) -> tuple[str, str | None]:
    """The `Effect.destroyCards` and the `Cost` of a spell or trap matched with DESTROY_MULTI."""
    cost = f".discard {m[1]}" if m[1] else spell_tribute(m[2], m[3]) if m[2] else None
    if m[5]:
        fs = [field_filter(m[4], m[5], m[6]), field_filter(m[7], m[8], m[9])]
    else:
        noun = {"cards": "card", "monsters": "monster", "Spells/Traps": "Spell/Trap"}[m[12]]
        fs = [field_filter(None, noun, "on the field")] * int(m[11])
    return f".destroyCards [{', '.join(fs)}]" + (" true" if m[10] else ""), cost


SPELL_TEMPLATES += [(DESTROY_MULTI, destroy_multi)]
TRAP_TEMPLATES += [(DESTROY_MULTI, lambda m: (".free",) + destroy_multi(m))]

# "target 1 ... on the field / your opponent controls / you control; return it to the hand" (`Effect.bounce`, the same
# `FieldFilter` as `destroy_target`): Compulsory Evacuation Device ("1 monster on the field"). Returning a face-up
# Spell/Trap to the hand grows the budget by 30 (see YuGiOh/TurnBound.lean), so a card that can target one must have a
# discard cost (`CardKind.effect?`); Spiritualism ("1 Spell/Trap your opponent controls") and Vivid Tail ("1 card you
# control") have none and are left out. Monster effects that return cards to the hand are in BIG_DOES; "return
# all" cards (Giant Trunade, Storming Mirror Force) are not modeled.
BOUNCE_WHAT = FIELD_WHAT + r"; return (?:it|that target) to the (?:owner's )?hand\."


def bounce_spell(m: re.Match) -> tuple[str, str | None]:
    """The `Effect` and the `Cost` of a spell or trap matched with DESTROY_COST and BOUNCE_WHAT (no card with a
    Tribute cost is covered)."""
    if m[3]:
        raise Unsupported("bounce with a Tribute cost")
    face_up_st = m[6] != "monster" and (m[5] or "").strip() != "Set"
    if face_up_st and not m[1]:
        raise Unsupported(f"bounce {m[6]} without a discard cost")
    cost = f".discard {m[1]}" if m[1] else f".payLP {m[2]}" if m[2] else None
    return ".bounce " + field_filter(m[5], m[6], m[7]), cost


SPELL_TEMPLATES += [(DESTROY_COST + BOUNCE_WHAT, bounce_spell)]
TRAP_TEMPLATES += [(DESTROY_COST + BOUNCE_WHAT, lambda m: (".free",) + bounce_spell(m))]

# "Target 1 face-up monster on the field; it gains 700 ATK until the end of this turn." and the like (`Effect.pump`,
# `Pump`): Rush Recklessly, Shield Spear ("ATK/DEF": both), Inspiration ("you control"), Rising Energy ("Discard 1 card,
# then target": the cost is paid first), Aqua Jet ("Fish, Sea Serpent, or Aqua-Type"; without "until the end of this
# turn" the change lasts while the monster stays face-up on the field, the same within the modeled turn), Mask of
# Weakness ("1 attacking monster; that target loses 700 ATK"). The scripts check the Type when the target is chosen and
# only `IsRelateToEffect` and `IsFaceup` at resolution. They can also be activated in the Damage Step up to damage
# calculation (EFFECT_FLAG_DAMAGE_STEP, `aux.dscon`); the model has no window there (see YuGiOh/Basic.lean).
RACES_OR_RE = rf"{RACE_RE}(?:-Type)?(?:(?:, and |, or |, | and | or ){RACE_RE}(?:-Type)?)*"
PUMP_WHAT = (rf"(?:face-up (?:({ATTR_RE}|{RACES_OR_RE}|\"[^\"]+\") )?monster "
             r"(on the field|you control|your opponent controls)"
             r"|(attacking) monster); (?:it|that target) (gains|loses) (\d+) ATK(/DEF)?"
             r"(?: until the (?:end of this turn|End Phase))?\.")
PUMP = r"(?:Discard (\d+) cards?, then t|T)arget 1 " + PUMP_WHAT


def pump_spell(m: re.Match) -> tuple[str, str | None]:
    """The `Effect` and the `Cost` of a spell or trap matched with PUMP."""
    side = {"you control": {"side": "some .mine"}, "your opponent controls": {"side": "some .opp"}}.get(m[3], {})
    f = series_monsters(m[2].strip('"')).removesuffix(" }") + "".join(f", {k} := {v}" for k, v in side.items()) + " }" \
        if (m[2] or "").startswith('"') else lean_filter(m[2], **side)
    fields = ([f"f := {f}"] if f != "{}" else []) + (["attacking := true"] if m[4] else []) + \
        (["up := false"] if m[5] == "loses" else []) + [f"n := {m[6]}"] + (["dfn := true"] if m[7] else [])
    return ".pump { " + ", ".join(fields) + " }", f".discard {m[1]}" if m[1] else None


SPELL_TEMPLATES += [(PUMP, pump_spell)]
TRAP_TEMPLATES += [(PUMP, lambda m: (".free",) + pump_spell(m))]
# "Target 1 face-up monster on the field; until the end of this turn, that target gains 400 ATK, but its effects are
# negated." (`Pump.negate`: `Monster.negate` while it stays face-up on the field): Forbidden Chalice. The script also
# negates the target's effects already on the chain (`Duel.NegateRelatedChain`; in the model a chain link of a monster
# whose effects are negated does nothing, `State.monNegated`).
PUMP_NEGATE = (r"Target 1 face-up monster on the field; until the end of this turn, that target gains (\d+) ATK, but its "
               r"effects are negated\.")
SPELL_TEMPLATES += [
    (PUMP_NEGATE, lambda m: f".pump {{ n := {m[1]}, negate := true }}"),
    # Runaway Karakuri
    (r'Select 1 face-up ("[^"]+") monster on the field\. Until the End Phase, it gains (\d+) ATK but its effect\(s\) '
     r"is negated\.", lambda m: f".pump {{ f := {boost_filter(m[1])}, n := {m[2]}, negate := true }}"),
]
# Wonder Clover (`Pump.twice`, `Pump.solo`): `Duel.IsAbleToEnterBP()`, a cost that sends a Level 4 Plant from the hand
# (REASON_COST alone: `Card.sendCost`), a target that is a face-up monster you control without EFFECT_EXTRA_ATTACK
# (`State.maxAttacks` below 2), and an operation that only needs `IsRelateToEffect` (also a face-down target gets the
# attack). The target function registers an oath (EFFECT_CANNOT_ATTACK for your other monsters, `Player.attackOnly`)
# that a negated activation takes back; the model records it at resolution, also when the target is gone (then no
# monster of yours can attack, like the oath's `GetFieldID` check).
TWICE_SOLO = (rf"Select 1 face-up monster you control and send 1 Level (\d+) ({RACE_RE})(?:-Type)? monster from "
              r"your hand to the Graveyard\. During this turn, the selected monster can attack twice, but other "
              r"monsters you control cannot declare an attack\.")
# Diffusion Wave-Motion (`Pump.wave`): EFFECT_MUST_ATTACK, EFFECT_ATTACK_ALL and a Continuous EVENT_BATTLED effect on
# the target, EFFECT_CANNOT_ATTACK for the other monsters, all only if the target is still face-up and yours;
# `Duel.IsAbleToEnterBP()`. The destroyed monsters also get EFFECT_CANNOT_TRIGGER (`State.barred`).
WAVE = (rf"Pay (\d+) LP, then target 1 Level (\d+) or higher ({RACE_RE}) monster you control; this turn, it must "
        r"attack all monsters your opponent controls once each, also other monsters you control cannot attack\. The "
        r"effects of monsters destroyed by these attacks cannot activate and are negated\.")
SPELL_TEMPLATES += [(WAVE, lambda m: (
    f".pump {{ f := {{ races := [.{RACE_LEAN[m[3]]}], side := some .mine, minLevel := {m[2]} }}, n := 0, "
    "wave := true }", f".payLP {m[1]}"))]
SPELL_TEMPLATES += [(TWICE_SOLO, lambda m: (
    ".pump { f := { side := some .mine }, n := 0, twice := true, solo := true }",
    hand_cost("1", f"Level {m[1]} {m[2]} monster")))]

# Counter Traps that negate a Summon ("When a monster(s) would be Summoned: ... negate the Summon, and if you do,
# destroy that monster(s)."; `Trigger.summoning`, `Effect.negateSummon`). The model opens the window at the moment of
# the Summon (`Event.summoning`) only when the opponent has such a card Set (`State.negatable`), and only for chain
# link 1 (ygopro's `aux.NegateSummonCondition`). "OR a Spell/Trap Card is activated" and the like are the other
# timing of Solemn Judgment, Solemn Warning, Solemn Strike, ... (`SumWhen.alt`), handled like
# `Effect.negateActivation`. A condition on the activating player's field in the middle of the timing ("...,
# while you control an "X-Saber" monster:", Saber Hole) is handled in `classify_trap`; Champion's Vigilance ("a Level
# 7 or higher Normal Monster") is left out.
SUM_KINDS = {"Summoned": {}, "Normal or Special Summoned": {"flip": "false"},
             "Special Summoned": {"normal": "false", "flip": "false"}}
SUM_ALT = {"a Spell/Trap Card is activated": ".spellTrap", "a monster effect is activated": ".monster",
           "when a Spell/Trap Card, or monster effect, is activated that includes an effect that Special Summons "
           "a monster(s)": ".summons"}
SUM_COST = r"(Pay half your LP|Pay (\d+) LP|Tribute 1 (.+?)|Discard 1 (.+?))"
NEG_TRIBUTE = rf'(?:"([^"]+)" )?(?:({ATTR_RE}) )?(?:({RACE_RE})(?:-Type)? )?monster'


def sum_when(kinds: dict[str, str], **extra: str) -> str:
    """A `SumWhen`: the kinds of Summon (`SUM_KINDS`) and the other fields that are not the default."""
    fields = [f"{k} := {v}" for k, v in {**kinds, **extra}.items()]
    return "{ " + ", ".join(fields) + " }" if fields else "{}"


def sum_cost(m: re.Match, i: int) -> str | None:
    """The `Cost` matched with SUM_COST starting at group `i` (None: no cost)."""
    if not m[i]:
        return None
    if m[i] == "Pay half your LP":
        return ".halfLP"
    if m[i + 1]:
        return f".payLP {m[i + 1]}"
    if m[i + 2]:
        t = re.fullmatch(NEG_TRIBUTE, m[i + 2])
        if not t:
            raise Unsupported(f"tribute {m[i + 2]}")
        fields = ([f"races := [.{RACE_LEAN[t[3]]}]"] if t[3] else []) + \
            ([f"attrs := [.{ATTR_LEAN[t[2]]}]"] if t[2] else [])
        if t[1]:
            if t[1] not in SERIES:
                raise Unsupported(t[1])
            fields.append(f"series := some {json.dumps(t[1], ensure_ascii=False)}")
        # "Tribute 1 monster" can Tribute a face-down one (ygopro's `CheckReleaseGroup`)
        return ".tribute 1 { " + ", ".join(fields + ["faceDown := true"]) + " }"
    who = m[i + 3].removesuffix(" monster")
    return f".discard 1 {strict_filter(who)}"


def negate_summon(m: re.Match) -> tuple[str, ...]:
    """Trigger, Effect and Cost of a Counter Trap matched with NEGATE_SUMMON."""
    kinds = SUM_KINDS[m[2]]
    extra = {"alt": SUM_ALT[m[3]]} if m[3] else {}
    trig = f"(.summoning {sum_when(kinds, **extra)})"
    cost = sum_cost(m, 4)
    return (trig, ".negateSummon {} .destroy") + ((cost,) if cost else ())


NEGATE_SUMMON = (r"When a monster(\(s\))? would be (Summoned|Normal or Special Summoned|Special Summoned)"
                 r"(?:,? (?:OR|or) (" + "|".join(re.escape(a) for a in SUM_ALT) + r"))?: (?:" + SUM_COST +
                 r"; n|N)egate the Summon(?: or activation)?, and if you do, destroy (?:that monster\(s\)|that card|it)"
                 r"\.")
TRAP_TEMPLATES += [
    (NEGATE_SUMMON, negate_summon),
    # Drytron Meteor Shower (its condition: `classify_trap`): `Fate.deck`
    (r"When your opponent Normal or Special Summons a monster\(s\): Negate the Summon, and if you do, shuffle that "
     r"monster into the Deck\.",
     lambda m: (f"(.summoning {sum_when(SUM_KINDS['Normal or Special Summoned'], opp='true')})",
                ".negateSummon {} .deck")),
    (r"When your opponent would Special Summon exactly 1 monster: Negate the Special Summon, and if you do, "
     r"destroy it\.",
     lambda m: (f"(.summoning {sum_when(SUM_KINDS['Special Summoned'], opp='true', single='true')})",
                ".negateSummon {} .destroy")),
    (r"When your opponent would (Summon|Normal or Special Summon) a monster\(s\): " + SUM_COST +
     r"; negate the Summon, and if you do, destroy that monster\(s\)\.",
     lambda m: (f"(.summoning {sum_when(SUM_KINDS[m[1] + 'ed'], opp='true')})", ".negateSummon {} .destroy") +
     ((sum_cost(m, 2),) if m[2] else ())),
    (rf"When a ({ATTR_RE}) or ({ATTR_RE}) monster\(s\) would be Summoned: " + SUM_COST +
     r"; negate the Summon of the \1 and \2 monster\(s\), and if you do, banish it\.",
     lambda m: ("(.summoning {})", f".negateSummon {{ attrs := [.{ATTR_LEAN[m[1]]}, .{ATTR_LEAN[m[2]]}] }} .banish") +
     ((sum_cost(m, 3),) if m[3] else ())),
    (r"Negate the Normal Summon or Flip Summon of a monster and return it to its owner's hand\.",
     lambda m: (f"(.summoning {sum_when({'special': 'false'})})", ".negateSummon {} .hand")),
]

# "Discard 1 Level 8 monster; draw 2 cards." and "Send 1 card from your hand to the GY; add ...": a cost from the hand
# (`Cost.discard` with a `CardFilter`; sending a card from the hand to the GY is handled like a discard) in front of an
# effect that a spell without a cost can have (the rest of the text, matched with the templates above). Trade-In
# ("Level 8": exactly that Level), Destiny Draw, Lightning Vortex, Cynet Mining, Resonator Command, Speedroid Scratch.
# A cost the model has no filter for is left out (Cards of Consonance: "Dragon Tuner with 1000 or less ATK").
HAND_COST = r"(?:Discard (\d+) (.+?)|Send (\d+) (.+?) from your hand to the (?:GY|Graveyard)); (.+)"
COST_WHO = rf"(?:Level (\d+) (?:or (lower|higher) )?)?{SEARCH_WHO}"

# A hand cost that sends cards from the hand to the GY instead of discarding them (`Card.sendCost`,
# `IgnAbility.send`): the scripts send them with REASON_COST alone, without REASON_DISCARD, so their "If this card is
# discarded" effects do not trigger. Card Rotator, Cynet Mining, Speedroid Scratch, Spell Reproduction, Destiny HERO -
# Dunker, Strategist of the Ice Barrier, Koalo-Koala.
SEND_COST = r"\b[Ss]end \d+ .+? from your hand to the (?:GY|Graveyard)\b"


def send_cost(text: str, cost: str | None) -> bool:
    """Whether the hand cost `cost` of a card with text `text` sends the cards instead of discarding them."""
    return bool(cost) and cost.startswith(".discard") and re.search(SEND_COST, text) is not None


def cost_filter(what: str) -> str:
    """The `CardFilter` of the cards of a cost "`n` `what`" ("card", "Level 8 monster", "\"Destiny HERO\" card",
    "DARK monsters")."""
    if what == "Tuner monster":
        return "{ only := some .tuner }"
    m = re.fullmatch(COST_WHO, re.sub(r"\b([Cc]ard|monster)s\b", r"\1", what))
    if not m:
        raise Unsupported(f"cost {what}")
    extra = {}
    if m[1] and m[2]:
        extra["minLevel" if m[2] == "higher" else "maxLevel"] = m[1]
    elif m[1]:
        extra = {"minLevel": m[1], "maxLevel": m[1]}
    return search_filter(m[3], m[4], **extra)


def hand_cost(n: str, what: str) -> str:
    """The `Cost.discard` of "Discard `n` `what`" ("card", "Level 8 monster", "\"Destiny HERO\" card")."""
    f = cost_filter(what)
    return f".discard {n}" if f == "{ sort := .any }" else f".discard {n} {f}"


def hand_cost_spell(m: re.Match) -> tuple[str, str]:
    """The `Effect` and the `Cost` of a text matched with HAND_COST: the rest must be the whole text of a spell
    without a cost."""
    rest = m[5][0].upper() + m[5][1:]
    r = match_template([t for t in SPELL_TEMPLATES if t[0] != HAND_COST], rest)
    if r is None or isinstance(r, dict) or (len(as_tuple(r)) > 1 and as_tuple(r)[1]):
        raise Unsupported(f"after a hand cost: {rest}")
    if as_tuple(r)[0].startswith((".summonCard .hand", ".summonCard { fromHand")):
        # One for One: the script looks for the monster to Special Summon among the cards other than the one sent as
        # the cost (`IsExistingMatchingCard(c2295440.filter,...,1,c,e,tp)`); the model checks before paying the cost
        raise Unsupported(f"a hand cost before a Special Summon from the hand: {rest}")
    return as_tuple(r)[0], hand_cost(m[1] or m[3], m[2] or m[4])


SPELL_TEMPLATES += [(HAND_COST, hand_cost_spell)]

# "Banish 3 "Gagaga" monsters from your GY; draw 2 cards." (`Cost.banishGY`): banishing cards you choose from your own
# GY as the cost (the scripts: `SelectMatchingCard` from LOCATION_GRAVE, then `Remove(g,POS_FACEUP,REASON_COST)`), in
# front of an effect that a spell without a cost can have (the rest of the text). Gagagadraw, Creeping Darkness, Deep
# Sea Aria, Reptilianne Spawn. "If you have 7 or more DARK monsters in your GY: Banish 5 DARK monsters from your GY"
# (a condition on the same kind of cards, `need`): The Beginning of the End. On a chain (Traps, Quick-Play Spells) the
# links below keep their targets in the GY (`State.chainShift`).
GY_COST = (r"(?:If you have (\d+) or more (.+?) in your (?:GY|Graveyard): )?"
           r"Banish (\d+) (.+?) from your (?:GY|Graveyard); (.+)")


def gy_cost_spell(m: re.Match) -> tuple[str, str]:
    """The `Effect` and the `Cost` of a text matched with GY_COST: the rest must be the whole text of a spell without
    a cost."""
    rest = m[5][0].upper() + m[5][1:]
    r = match_template([t for t in SPELL_TEMPLATES if t[0] not in (HAND_COST, GY_COST)], rest)
    if r is None or isinstance(r, dict) or (len(as_tuple(r)) > 1 and as_tuple(r)[1]):
        raise Unsupported(f"after a GY cost: {rest}")
    f = cost_filter(m[4])
    need = ""
    if m[1]:
        if cost_filter(m[2]) != f or int(m[1]) < int(m[3]):
            raise Unsupported(f"GY condition {m[1]} {m[2]}")
        need = f" {m[1]}"
    return as_tuple(r)[0], f".banishGY {m[3]} {f}{need}"


SPELL_TEMPLATES += [(GY_COST, gy_cost_spell)]

# "Banish 10 cards from the top of your Deck, face-down; draw 2 cards." (`Cost.banishTop`; the Deck must have the
# cards to banish and to draw, as in the script: `GetFieldGroupCount(tp,LOCATION_DECK,0)>=12`): Pot of Desires.
SPELL_TEMPLATES += [
    (r"Banish (\d+) cards from the top of your Deck, face-down; draw (\d+) cards\.",
     lambda m: (f".draw {m[2]}", f".banishTop {m[1]} {int(m[1]) + int(m[2])}")),
]
# "Send the top 5 cards of your Deck to the GY." (`Effect.mill` with `need`): Needlebug Nest, whose script needs the
# cards (`IsPlayerCanDiscardDeck(tp,5)`) and sends them with `Duel.DiscardDeck` (as many as there are on resolution).
SPELL_TEMPLATES += [
    (r"Send the top (\d+) cards of your Deck to the (?:GY|Graveyard)\.", lambda m: f".mill {m[1]} 0 true"),
]
# "Send the top 3 cards of your Deck to the GY; add 1 ..." (`Cost.mill`): Charge of the Light Brigade. The cost needs
# the cards (`IsPlayerCanDiscardDeckAsCost(tp,3)`) and is paid after both `chk==0` checks, so the card to add must be
# in the Deck before the cost is paid and may be sent to the GY by it (then nothing is added). Only an effect with no
# target after it: the model checks the targets before the cost (Battlin' Boxing Spirits targets a card that the
# cost may have sent to the GY), and Hidden Armory adds an Equip Spell from the GY, which the model does not do.
MILL_COST = r"Send the top (\d+ cards|card) of your Deck to the (?:GY|Graveyard); (.+)"


def mill_cost_spell(m: re.Match) -> tuple[str, str]:
    """The `Effect` and the `Cost` of a text matched with MILL_COST."""
    rest = m[2][0].upper() + m[2][1:]
    r = match_template([t for t in SPELL_TEMPLATES if t[0] not in (HAND_COST, TRIBUTE_COST, MILL_COST)], rest)
    if r is None or isinstance(r, dict) or (len(as_tuple(r)) > 1 and as_tuple(r)[1]) or \
            not as_tuple(r)[0].startswith(NO_TARGET):
        raise Unsupported(f"after a Deck cost: {rest}")
    return as_tuple(r)[0], f".mill {1 if m[1] == 'card' else m[1].split()[0]}"

# Life Points becoming a number (`Effect.lp`, `LPFx`; ygopro's `Duel.SetLP`, neither damage nor gaining LP). Trading
# Places needs your LP to be higher than your opponent's (the `chk==0` of its `target`) and switches them only if it
# still is on resolution. Loss Time needs your opponent's LP to be 4000 or more and yours not already 1000 less (its
# `condition`), checked again on resolution. Life Equalizer and Heroic Gift come after their activation condition
# (`LP_CONDS`): Heroic Gift does nothing if their LP is already 8000 (`if Duel.GetLP(1-tp)==8000 then return end`) and
# needs 2 cards in the Deck (`IsPlayerCanDraw(tp,2)`). Hope for Escape draws 1 card per 2000 of difference on
# resolution (`math.floor(s/2000)`) and needs that many cards in the Deck after paying its cost (its `target` computes
# `Duel.GetLP(tp)-cost`). Ancient Leaf pays 2000 LP to draw 2 after its condition ("If you have 9000 or more ...").
SPELL_TEMPLATES += [
    (r"If your LP is higher than your opponent's, switch your LP with your opponent\.", lambda m: ".lp .swap"),
    (r"If your opponent's LP is (\d+) or higher, your LP become (\d+) less than theirs\.",
     lambda m: f".lp (.trail {m[2]} {m[1]})"),
    (r"Both players' Life Points become (\d+)\.", lambda m: f".lp (.both {m[1]})"),
    (r"Make their Life Points (\d+), and if you do, draw (\d+) cards\.", lambda m: f".lp (.reset {m[1]} {m[2]})"),
    (r"Pay (\d+) LP; draw 1 card for every (\d+) points difference between your LP and your opponent's\.",
     lambda m: (f".lp (.drawGap {m[2]})", f".payLP {m[1]}")),
    (r"you can pay (\d+) Life Points to draw (\d+) cards\.", lambda m: (f".draw {m[2]}", f".payLP {m[1]}")),
]

# "Tribute 1 Reptile monster; Special Summon 1 Dinosaur monster from your hand." (`Cost.tribute`): Tributing monsters
# you control as the cost, in front of an effect without a target that a spell without a cost can have (drawing,
# Special Summoning or adding from the Deck, gaining LP, Special Summoning Tokens): Advance Draw, Ultra Evolution Pill,
# Evo-Instant; "Tribute 1 Plant-Type monster." in older texts (Bamboo Scrap, a cost in its ygopro script). A face-down
# monster can be Tributed unless the text says "face-up" (its Type and Attribute still count, as in ygopro).
# Spiritual Fire Art - Kurenai inflicts damage equal to the Tributed monster's original ATK (`atkDamage`). An effect
# with a target is left out: the model chooses targets after the cost is paid, and no such card is covered yet.
TRIBUTE_COST = r"Tribute (\d+) (.+?)(?: you control)?[;.] (.+)"
TRIBUTE_WHO = (rf'(face-up )?(?:Level (\d+)( or higher)? )?((?:{ATTR_RE} )?(?:{RACES_RE})?(?:Gemini)?) ?(?:"([^"]+)" )?'
               r"monsters?")
NO_TARGET = (".draw ", ".summonCard ", ".search ", ".dump ", ".gainLP ", ".tokens ", ".sweep ", ".fromExtra ")
TRIBUTE_ATK = "Inflict damage to your opponent equal to that monster's original ATK."


def spell_tribute(n: str, what: str, atk: bool = False) -> str:
    """The `Cost.tribute` of "Tribute `n` `what`" ("face-up Level 8 or higher monster", "Reptile monster",
    "WIND Spellcaster monster": both the Attribute and the Type, Majespecter Cyclone)."""
    m = re.fullmatch(TRIBUTE_WHO, what)
    if not m:
        nm = re.fullmatch(r'"([^"]+)"', what)
        if nm and nm[1] in ZH_BY_EN and SORT_BY_EN.get(nm[1]) == "Monster":  # 'Tribute 1 "Cyber Dragon"'
            names = json.dumps(ZH_BY_EN[nm[1]], ensure_ascii=False)
            return f".tribute {n} " + lean_filter(names=f"[{names}]", faceDown="true") + (" true" if atk else "")
        raise Unsupported(f"tribute {what}")
    who = m[4].strip() or None
    extra = {"races": "[" + ", ".join("." + RACE_LEAN[r] for r in re.findall(RACE_RE, who)) + "]"} \
        if who and re.search(ATTR_RE, who) and re.search(RACE_RE, who) else {}
    if m[5]:    # "Tribute 1 "Utopia" monster": Release, Reverse, Burst
        if m[5] not in SERIES:
            raise Unsupported(f"tribute {what}")
        extra["series"] = f"some {json.dumps(m[5], ensure_ascii=False)}"
    if m[2]:
        extra["minLevel"] = m[2]
        if not m[3]:
            extra["maxLevel"] = m[2]
    if not m[1]:
        extra["faceDown"] = "true"
    return f".tribute {n} {lean_filter(who, **extra)}" + (" true" if atk else "")


def tribute_cost_spell(m: re.Match) -> tuple[str, str]:
    """The `Effect` and the `Cost` of a text matched with TRIBUTE_COST."""
    rest = m[3][0].upper() + m[3][1:]
    if rest == TRIBUTE_ATK and m[1] == "1":
        return ".damage 0 0", spell_tribute(m[1], m[2], atk=True)
    r = match_template([t for t in SPELL_TEMPLATES if t[0] not in (HAND_COST, TRIBUTE_COST)], rest)
    if r is None or isinstance(r, dict) or (len(as_tuple(r)) > 1 and as_tuple(r)[1]) or \
            not as_tuple(r)[0].startswith(NO_TARGET):
        raise Unsupported(f"after a tribute cost: {rest}")
    return as_tuple(r)[0], spell_tribute(m[1], m[2])


SPELL_TEMPLATES += [
    # Majespecter Storm (`Effect.bounceCards` with `deck`, a face-down target too)
    (r"Tribute (\d+) (.+?), then target 1 monster your opponent controls; shuffle it into the Deck\.",
     lambda m: (".bounceCards [{ spellTraps := false, side := some .opp }] false true", spell_tribute(m[1], m[2]))),
    (TRIBUTE_COST, tribute_cost_spell), (MILL_COST, mill_cost_spell),
    # Gemini Spark (a target chosen after the Tribute, not an Equip Card of the Tributed monster, which is gone then)
    (r"Tribute (\d+) (.+?), then target 1 " + DESTROY_DRAW_WHAT,
     lambda m: (destroy_target(m[3], m[4], m[5], draw=m[6]), spell_tribute(m[1], m[2]))),
    # Get Out!: `IsSummonLocation(LOCATION_EXTRA)`, both targets on activation, on resolution the ones that are left
    (r"Target 2 monsters your opponent controls that were Special Summoned from the Extra Deck; shuffle them into the "
     r"Deck\.",
     lambda m: ".bounceCards [" + ", ".join(["{ spellTraps := false, side := some .opp, came := .extra }"] * 2)
     + "] false true"),
    # Unleash Your Power! (`Effect.rouse`): no target, but only the monsters that were there when it was activated (the
    # script uses `SetTargetCard` and `IsRelateToEffect`); the End Phase sentence is left out (`in_turn`)
    (r"All Gemini monsters that were on your side of the field when this card was activated are treated as Effect "
     r"Monsters, and gain their effect\(s\)\.", lambda m: ".rouse"),
]

# "Send 1 face-up "Six Samurai" monster you control to the GY, then target ..." (`Cost.tribute` with `send`): cards on
# your field sent to the GY as the cost. It is not a Tribute (`SelectMatchingCard` with `IsAbleToGraveAsCost`, then
# `SendtoGrave(g,REASON_COST)`: neither REASON_RELEASE nor REASON_DESTROY), so a monster that cannot be Tributed can be
# sent and a Token or a Pendulum Monster cannot (`Monster.payable`). The scripts look for a face-up monster whenever the
# text names an archetype, an Attribute or a Type, "face-up" in the text or not (Orbital Bombardment: `IsFaceup()`);
# a plain "1 monster" can be face-down. White Elephant's Gift, Cunning of the Six Samurai, Secret Skills of the Six
# Samurai, Orbital Bombardment, Fire Lake of the Burning Abyss, Gift of the Martyr (`atkDamage`: its script needs a
# printed ATK above 0, `Cost.ok`). Spells and Traps on your field, never the activated card itself (`Cost.sendST`):
# Parallel Twister, Magic Planter ("face-up Continuous Trap", `up`), Abyss-strom ("face-up "Umi"": its script sends
# every face-up one, and there is at most one), Emergency Provisions ("any number", `more`: the LP are per card).
SEND_FIELD = (r"Send (\d+|any number of) (.+?) (?:you control|from your side of the field) to the (?:GY|Graveyard)"
              r"(?:;| to activate this card\.|, then) (.+)")
SEND_WHO = rf'(?P<up>face-up )?(?:(?P<nofx>non-Effect) |(?P<attr>{ATTR_RE}) )?(?:"(?P<ser>[^"]+)" )?[Mm]onsters?'
SEND_ATK = ("Target 1 face-up monster you control; it gains ATK equal to the original ATK of the sent monster until "
            "the end of this turn.")


def send_filter(what: str, others: bool = False) -> str:
    """The `MonsterFilter` of the monsters sent from the field to the GY as a cost ("face-up "Six Samurai" monster")."""
    m = re.fullmatch(SEND_WHO, what)
    if not m or (m["ser"] and m["ser"] not in SERIES):
        raise Unsupported(f"send {what}")
    extra = {"series": f"some {json.dumps(m['ser'], ensure_ascii=False)}"} if m["ser"] else {}
    if m["nofx"]:
        extra["noFx"] = "true"
    if not (m["up"] or m["nofx"] or m["attr"] or m["ser"]):
        extra["faceDown"] = "true"
    if others:
        extra["others"] = "true"
    return lean_filter(m["attr"], **extra)


def send_field_cost(n: str, what: str, atk: bool = False) -> str:
    """The `Cost.sendST` or the `Cost.tribute` (with `send`) of "Send `n` `what` you control to the GY"."""
    if what in ("other Spell/Trap Card", "other Spells/Traps"):
        more = n == "any number of"
        return f".sendST {'1' if more else n} {{ sort := .spellTrap }}" + (" false true" if more else "")
    if what == "face-up Continuous Trap":
        return f".sendST {n} {{ sort := .trap (some .continuous) }} true"
    named = re.fullmatch(r'face-up "([^"]+)"', what)
    if named and SORT_BY_EN.get(named[1]) == "Spell":
        return f".sendST {n} {name_filter(named[1])} true"
    if not n.isdigit():
        raise Unsupported(f"send {n} {what}")
    return f".tribute {n} {send_filter(what)} {'true' if atk else 'false'} true"


# What follows the cost: an effect that a spell without a cost can have, or one of these. A target is chosen after the
# cost is paid (the monster just sent can be the one that is Special Summoned from the GY), but there has to be one
# before (`chk==0` with `IsExistingTarget`).
SEND_THEN = [
    (r'Target 1 ("[^"]+") monster in either player\'s (?:GY|Graveyard); Special Summon (?:it|that target)\.',
     lambda m: f".reborn false {strict_filter(m[1])}"),
    (r'Target 1 of your banished ("[^"]+") monsters; Special Summon (?:it|that target)\.',
     lambda m: f".reborn true {strict_filter(m[1])} (pile := .banished)"),
    (r"Destroy 1 Spell or Trap Card on the field\.", lambda m: destroy_target(None, "Spell/Trap Card", "on the field")),
    (r"Target up to (\d) cards on the field; destroy (?:them|those targets)\.",
     lambda m: f".destroyCards [{', '.join([field_filter(None, 'card', 'on the field')] * int(m[1]))}] true"),
    (r"Send all Spell and Trap cards on the field to the (?:GY|Graveyard)\.", lambda m: ".sweep { send := true }"),
    (re.escape(SEND_ATK), lambda m: ".pump { f := { side := some .mine }, n := 0 }"),
    (r"Gain (\d+) LP for each card sent to the (?:GY|Graveyard) this way\.", lambda m: f".gainLP {m[1]}"),
]


def send_field_spell(m: re.Match) -> tuple[str, str]:
    """The `Effect` and the `Cost` of a text matched with SEND_FIELD."""
    rest = m[3][0].upper() + m[3][1:]
    if m[1] == "any number of" and "for each card sent" not in rest:
        raise Unsupported(f"after sending any number of cards: {rest}")
    cost = send_field_cost(m[1], m[2], atk=rest == SEND_ATK)
    for pat, f in SEND_THEN:
        if x := re.fullmatch(pat, rest):
            return f(x), cost
    r = match_template([t for t in SPELL_TEMPLATES if t[0] not in (HAND_COST, TRIBUTE_COST, SEND_FIELD)], rest)
    if r is None or isinstance(r, dict) or (len(as_tuple(r)) > 1 and as_tuple(r)[1]) or \
            not as_tuple(r)[0].startswith(NO_TARGET + (".destroyCard ", ".removeSpellTrap ")):
        raise Unsupported(f"after a cost sent from the field: {rest}")
    return as_tuple(r)[0], cost


# "Send 1 Level 9 monster from your hand or face-up field to the GY; draw 2 cards." (`Cost.pick`): a card chosen from
# the hand, the field or the Deck as the cost. The scripts: `SelectMatchingCard(tp,filter,tp,LOCATION_HAND+
# LOCATION_MZONE,0,1,1,nil)` with `(c:IsLocation(LOCATION_HAND) or c:IsFaceup())` in the filter, then
# `SendtoGrave(g,REASON_COST)` or `Remove(g,POS_FACEUP,REASON_COST)`; "card" instead of "monster" looks at
# LOCATION_ONFIELD. "from your hand or field" (Dark Factory of More Production) takes a face-down monster too.
# Sacred Sword of Seven Stars, Kuji-Kiri Curse, Dodododraw, Orcustrated Return, Vendread Charge, Floowandereeze and the
# Advent of Adventure, Rock Bombardment and Steelswarm Origin's trap (from the Deck), Red-Eyes Insight (hand or Deck).
PICK_FROM = {
    "your hand or face-up field": "hand := true, field := true",
    "your hand and/or face-up field": "hand := true, field := true",
    "your hand or face-up from your field": "hand := true, field := true",
    "your hand or face-up from your side of the field": "hand := true, field := true",
    "your hand or field": "hand := true, field := true, down := true",
    "your hand or Deck": "hand := true, deck := true",
    "your Deck": "deck := true",
}
PICK_COST = (r"(?P<pv>[Ss]end|[Bb]anish) (?:a total of )?(?P<pn>\d+) (?P<pw>[^;:]+?) from "
             rf"(?P<ps>{'|'.join(sorted(PICK_FROM, key=len, reverse=True))})(?: to the (?:GY|Graveyard))?"
             r'(?:, except "(?P<px>[^"]+)")?')


def pick_cost(m: re.Match) -> str:
    """The `Cost.pick` of a text matched with PICK_COST."""
    if (m["pv"].lower() == "send") != ("to the G" in m[0]):
        raise Unsupported(m[0])
    # "a total of 2 "Fire Fist" / "Fire Formation" cards": `IsSetCard` with two codes
    f = cost_filter(re.sub(r'(?<=") / (?=")', " or ", m["pw"]))
    if m["px"]:
        if m["px"] not in ZH_BY_EN:
            raise Unsupported(m["px"])
        f = f"{{ {f[2:-2]}, except := [{json.dumps(ZH_BY_EN[m['px']], ensure_ascii=False)}] }}"
    how = ", how := .banish" if m["pv"].lower() == "banish" else ""
    n = f"n := {m['pn']}, " if m["pn"] != "1" else ""
    return f".pick {{ {n}f := {f}, {PICK_FROM[m['ps']]}{how} }}"


PICK_SPELL = PICK_COST + r"(?:; | to (?=target 1 ))(?P<rest>.+)"


def pick_spell(m: re.Match) -> tuple[str, str]:
    """The `Effect` and the `Cost` of a text matched with PICK_SPELL: the rest must be the whole text of a spell without
    a cost."""
    rest = m["rest"][0].upper() + m["rest"][1:]
    r = match_template([t for t in SPELL_TEMPLATES if t[0] not in (HAND_COST, GY_COST, SEND_FIELD, PICK_SPELL)], rest)
    if r is None or isinstance(r, dict) or (len(as_tuple(r)) > 1 and as_tuple(r)[1]):
        raise Unsupported(f"after a cost from the hand, the field or the Deck: {rest}")
    e = as_tuple(r)[0]
    # The script chooses a target after the cost, too, but there has to be one before: a card on the field that is paid
    # can be the only target, a cost from the Deck cannot
    if "field := true" in PICK_FROM[m["ps"]] and not e.startswith(NO_TARGET):
        raise Unsupported(f"a target after a cost from the field: {rest}")
    return e, pick_cost(m)


SPELL_TEMPLATES.insert(0, (PICK_SPELL, pick_spell))
TRAP_TEMPLATES.insert(0, (PICK_SPELL, lambda m: (".free",) + pick_spell(m)))

# A target sent to the GY (`Effect.sendMonster`, `Send`): not destroyed. Black-Winged Strafe (a Defense Position
# monster, not checked again at resolution: only `IsRelateToEffect`), Self-Mummification (your own monster, face-down
# too, which must still be yours at resolution: `Send.still`). Weighbridge: the opponent chooses the monster that stays
# (`Effect.foeKeep`; `Duel.SendtoGrave(sg,REASON_RULE,1-tp)`).
SPELL_TEMPLATES += [
    (SEND_FIELD, send_field_spell),
    (r'Send (\d+) ("[^"]+" monster) from your hand to the (?:GY|Graveyard) to select 1 Defense Position monster your '
     r"opponent controls\. Send that monster to the (?:GY|Graveyard)\.",
     lambda m: (".sendMonster { f := { side := some .opp, defense := some true, faceDown := true } }",
                hand_cost(m[1], m[2]))),
    (r"Select 1 monster you control, and send it to the (?:GY|Graveyard)\.",
     lambda m: ".sendMonster { f := { side := some .mine, faceDown := true }, still := true }"),
]
TRAP_TEMPLATES += [
    (SEND_FIELD, lambda m: (".free",) + send_field_spell(m)),
    (r"If your opponent controls (\d+) or more monsters than you do: Your opponent must send monsters they control to "
     r"the GY so they only control 1 monster\.", lambda m: (".free", f".foeKeep {m[1]}")),
]

# **A monster as the measure of the one that is Special Summoned** (`Tie`, `Card.tie`: the monster that left as the
# cost; `Kin.tie`: the target of the first half). The cost and the summon of "Tribute 1 monster; Special Summon 1 Insect
# monster from your Deck whose Level is 1 higher than the Tributed monster had on the field." are read apart
# (`tie_cost`, TIE_THEN). The scripts choose the cost only among monsters for which there is something to Summon and
# which leave a zone for it (`State.tieOk`), remember what matters of it (`e:SetLabel(rg:GetFirst():GetLevel())`), and
# on resolution only look at the zones again. The Level on the field is the current one (`GetLevel`), "original" the
# printed one (`Tie.orig`: `GetOriginalLevel`; Transmodify looks at the monster in the GY). Mutamorphosis: its script
# takes the current Level although the text says "original Level"; the model follows the text.
TIE_COST = r"(?P<c>(?:Tribute|Send|Discard) 1 [^;]+); "
TIE_KIND = r"(face-up )?(Fusion|Synchro|Effect)(?: or (Synchro))? Monster"


def tie_cost(x: str) -> str:
    """The `Cost` of `x` ("Tribute 1 face-up monster", matched by TIE_COST)."""
    if x == "Discard 1 monster":
        return ".discard 1 {}"
    if m := re.fullmatch(r"Send 1 (face-up )?monster you control to the (?:GY|Graveyard)"
                         rf"(?:, whose original Type is ({RACE_RE}(?:, {RACE_RE})*,? or {RACE_RE}))?", x):
        races = "[" + ", ".join("." + RACE_LEAN[r] for r in re.findall(RACE_RE, m[2])) + "]" if m[2] else ""
        extra = ({"races": races} if races else {}) | ({} if m[1] else {"faceDown": "true"})
        return f".tribute 1 {lean_filter(**extra)} false true"
    if not x.startswith("Tribute 1 "):
        raise Unsupported(x)
    who = x.removeprefix("Tribute 1 ")
    if m := re.fullmatch(TIE_KIND, who):
        extra = {"type": f"some .{m[2].lower()}"} | ({"orType": f"some .{m[3].lower()}"} if m[3] else {}) \
            | ({} if m[1] else {"faceDown": "true"})
        return f".tribute 1 {lean_filter(**extra)}"
    return spell_tribute("1", who)


def tie_filter(who: str) -> str:
    """The `CardFilter` of "monster", "Insect monster", ""Infernity" monster", "Fusion Monster", "Tuner monster"."""
    for kind, field in (("Fusion Monster", {"how": "some .fusion"}), ("Pendulum Monster", {"only": "some .pendulum"}),
                        ("Tuner monster", {"only": "some .tuner"}), ("non-Effect Monster", {"only": "some .plain"})):
        if who == kind:
            return card_filter(**field)
    if not who.endswith("monster"):
        raise Unsupported(who)
    return strict_filter(who.removesuffix("monster"))


def tie_lean(**fields: str) -> str:
    """A `Tie`."""
    return "{ " + ", ".join(f"{k} := {v}" for k, v in fields.items()) + " }"


ORIG = {"orig": "true"}
KIND_SAME = {"race": "some true", "attr": "some true"}
TIE_THEN = [
    # Hatching
    (r"Special Summon 1 (?P<w>[^,;.]+?) from your Deck whose Level is (?P<k>\d+) higher than the Tributed monster had "
     r"on the field\.", lambda m: (f".summonCard .deck {tie_filter(m['w'])} none", {"lv": f"some (.up {m['k']})"})),
    # Metamorphosis (`Effect.fromExtra`)
    (r"Special Summon 1 (?P<w>Fusion Monster) from your Extra Deck with the same Level as the Tributed monster\.",
     lambda m: (f".fromExtra {tie_filter(m['w'])}", {"lv": "some (.up 0)"})),
    # Swallow's Nest; Mutamorphosis (the End Phase is after the turn the model covers); Infernity Paranoia
    (r"Special Summon 1 (?P<w>[^,;.]+?) from your Deck with the same Level the Tributed monster had on the field\.",
     lambda m: (f".summonCard .deck {tie_filter(m['w'])} none", {"lv": "some (.up 0)"})),
    (r"Special Summon 1 (?P<w>monster) from your Deck with the same Level as the Tributed monster's original Level, "
     r"but return it to the hand during the End Phase\.",
     lambda m: (f".summonCard .deck {tie_filter(m['w'])} none", {"lv": "some (.up 0)"} | ORIG)),
    (r"Special Summon 1 (?P<w>[^,;.]+?) from your Deck or GY with the same Level but a different name, but negate its "
     r"effects\.",
     lambda m: (f".summonCard {{ fromDeck := true, fromGrave := true, negate := true }} {tie_filter(m['w'])} none",
                {"lv": "some (.up 0)", "name": "some false"})),
    # Transmodify, Downbeat, Tuner's High (a discard)
    (r"Special Summon from your Deck, 1 (?P<w>[^,;.]+?) with the same (?:original )?Type and Attribute(?: as that "
     r"monster "
     r"in the GY| that the Tributed monster had on the field)?, but (?P<k>\d+) Level (?P<d>higher|lower)(?: than the "
     r"discarded monster had in hand)?\.",
     lambda m: (f".summonCard .deck {tie_filter(m['w'])} none",
                {"lv": f"some (.{'up' if m['d'] == 'higher' else 'down'} {m['k']})"} | ORIG | KIND_SAME)),
    # Pendulum Rising
    (r"Special Summon from your Deck, 1 (?P<w>Pendulum Monster) with the same Level as the sent monster's original "
     r"Level, but destroy it during the End Phase\.",
     lambda m: (f".summonCard .deck {tie_filter(m['w'])} none", {"lv": "some (.up 0)"} | ORIG)),
    # Tyrant Farm
    (r"Special Summon 1 (?P<w>non-Effect Monster) with the same original Type/Attribute from your (?:GY|Graveyard)\.",
     lambda m: (f".summonCard {{ fromGrave := true }} {tie_filter(m['w'])} none", ORIG | KIND_SAME)),
    # Cattle Call
    (r"Special Summon 1 monster from your Extra Deck with the same original Type, but it cannot attack, its effects "
     r"are negated, also it is destroyed during the End Phase\.",
     lambda m: (".fromExtra {} { negate := true, lim := .noAttack }", ORIG | {"race": "some true"})),
]


def tied_spell(make):
    """The result of a template TIE_COST + TIE_THEN with the builder `make`."""
    def f(m: re.Match) -> dict:
        effect, tie = make(m)
        return {"effect": effect, "cost": tie_cost(m["c"]), "tie": tie_lean(**tie), "send": False}
    return f


# "calls" (`SummonFrom.calls`, `Call.calls`, `Melt.calls`): the cards that can Special Summon a monster that "must be
# Special Summoned with "X"" (ONLY_WITH_RE, `MonsterSpec.only`), by the Chinese name of X. Such a monster has been
# Summoned properly then (`CompleteProcedure`).
def calls_lean(en: str) -> str:
    """`calls := some "<name>"` for the card named `en`."""
    return f"calls := some {name_zh(en)}"


TIED_TEMPLATES = [(TIE_COST + pat, tied_spell(make)) for pat, make in TIE_THEN] + [
    # Synchro Change (old wording: the banished monster is the cost, `Duel.Remove(rg,POS_FACEUP,REASON_COST)`)
    (r"Remove from play 1 face-up Synchro Monster you control\. Special Summon 1 Synchro Monster from your Extra Deck "
     r"whose Level is the same as the removed monster's\. Its effect\(s\) is negated\.",
     lambda m: {"effect": ".fromExtra { how := some .synchro } { negate := true }", "send": False,
                "cost": ".pick { f := { how := some .synchro }, field := true, how := .banish }",
                "tie": tie_lean(lv="some (.up 0)")}),
    # Knight's Title, Release Restraint, Elegant Egotist (its condition is `cond_of`'s)
    (r'Tribute 1 (?P<up>face-up )?"(?P<n>[^"]+)"; Special Summon 1 "(?P<x>[^"]+)" from your (?P<src>hand, Deck or '
     r"(?:GY|Graveyard)|hand or Deck)\.",
     lambda m: {"effect": f".summonCard {{ fromHand := true, fromDeck := true"
                          f"{', fromGrave := true' if ', Deck' in m['src'] else ''}, {calls_lean(THIS_CARD[0])} }} "
                          f"{name_filter(m['x'])} none", "send": False,
                "cost": f".tribute 1 {{ names := [{name_zh(m['n'])}]{'' if m['up'] else ', faceDown := true'} }}"}),
    (r'Special Summon 1 "(?P<x>[^"]+)" or "(?P<y>[^"]+)" from your hand or Deck\.',
     lambda m: {"effect": f".summonCard {{ fromHand := true, fromDeck := true, {calls_lean(THIS_CARD[0])} }} "
                          f"{{ name := some {name_zh(m['x'])}, orName := some {name_zh(m['y'])} }} none",
                "send": False, "cost": None}),
    # Clear New World: `Duel.Destroy(tc,REASON_EFFECT)>0`, then a monster from the Deck (`Follow.mate`: on activation
    # there has to be one for the target, and a zone when it is gone)
    (r"Target 1 face-up monster you control; destroy it, and if you do, Special Summon 1 monster from your Deck in "
     r"Defense Position, with a different original Type and Attribute, whose Level is lower than that monster's "
     r"original Level, but negate its effects\.",
     lambda m: {"effect": ".destroyMonster { side := some .mine }", "send": False, "cost": None,
                "follow": "{ did := .gone, next := .pick (.summonCard { fromDeck := true, negate := true } {} "
                          "(some .defense)) false (.tie "
                          + tie_lean(lv="some (.most 1)", orig="true", race="some false", attr="some false")
                          + "), mate := true }"}),
    # Mask Change, Mask Change II, Form Change: `Duel.SendtoGrave(tc,REASON_EFFECT)==0` (Form Change returns it to the
    # Extra Deck), then `Duel.SpecialSummon(sg,0,tp,tp,false,true,POS_FACEUP)` and `CompleteProcedure`. Mask Change can
    # only target a face-up monster in its script, in spite of "(its original Attribute, if face-down)".
    (r'Target 1 "(?P<s>[^"]+)" monster you control; send it to the GY, also, after that, if it left the field by this '
     r'effect, Special Summon 1 "(?P<x>[^"]+)" monster from your Extra Deck with the same Attribute that the sent '
     r"monster had when it was on the field \(its original Attribute, if face-down\)\.",
     lambda m: {"effect": f".sendMonster {{ f := {lean_filter(side='some .mine', series=series_lean(m['s']))} }}",
                "send": False, "cost": None,
                "follow": mask_follow(m["x"], THIS_CARD[0], attr="some true")}),
    (r"Discard 1 card, then target 1 face-up monster you control that has a Level; send it to the GY, also, after "
     r"that, "
     r'if it left the field by this effect, Special Summon from your Extra Deck, 1 "(?P<x>[^"]+)" monster with the '
     r'same '
     r"Attribute, but a higher Level than, the Attribute/Level the monster had when it was on the field \(its original "
     r'Attribute/Level, if face-down\)\. \(This is treated as a Special Summon with "(?P<c>[^"]+)"\.\)',
     lambda m: {"effect": ".sendMonster { f := { side := some .mine, minLevel := 1 } }", "send": False,
                "cost": ".discard 1 { sort := .any }",
                "follow": mask_follow(m["x"], m["c"], lv="some (.least 1)", attr="some true")}),
    (r'Target 1 "(?P<s>[^"]+)" Fusion Monster you control; return it to the Extra Deck, then Special Summon from your '
     r'Extra Deck, 1 "(?P<x>[^"]+)" monster with the same Level as that monster\'s original Level, but with a '
     r'different name\. \(This Special Summon is treated as a Special Summon with "(?P<c>[^"]+)"\.\)',
     lambda m: {"effect": f".bounce {{ spellTraps := false, side := some .mine, faceDown := false, card := some "
                          f"{{ series := {series_lean(m['s'])}, how := some .fusion }} }}", "send": False, "cost": None,
                "follow": mask_follow(m["x"], m["c"], lv="some (.up 0)", orig="true", name="some false")}),
]


def series_lean(en: str) -> str:
    """`some "<archetype>"`; a name that is no archetype raises `Unsupported`."""
    if en not in SERIES:
        raise Unsupported(en)
    return f"some {json.dumps(en, ensure_ascii=False)}"


def mask_follow(series: str, card: str, **tie: str) -> str:
    """The `Follow` of Mask Change and the like: an Extra Deck monster of the archetype `series`, Special Summoned as
    with the card named `card`, tied to the target that has left the field."""
    return (f"{{ did := .gone, wait := true, next := .pick (.fromExtra {{ series := {series_lean(series)} }} "
            f"{{ {calls_lean(card)} }}) false (.tie {tie_lean(**tie)}), mate := true }}")


SPELL_TEMPLATES[:0] = TIED_TEMPLATES
TRAP_TEMPLATES[:0] = [
    # Assault Mode Activate: `c.assault_name==tcode` (the name in front of "/Assault Mode"),
    # `Duel.SpecialSummon(tc,0,tp, tp,false,true,POS_FACEUP_ATTACK)` and `CompleteProcedure`
    (r'Tribute 1 Synchro Monster; Special Summon 1 "/Assault Mode" monster, whose name includes the Tributed '
     r'monster\'s '
     r"name, from your Deck in Attack Position\.",
     lambda m: {"trigger": ".free", "effect": f".summonCard {{ fromDeck := true, {calls_lean(THIS_CARD[0])} }} "
                                              "{ series := some \"/Assault Mode\" } (some .attack)", "send": False,
                "cost": ".tribute 1 { type := some .synchro, faceDown := true }",
                "tie": tie_lean(suffix="some \"/爆裂体\"")}),
    # Beast Soul Swap, Zenmairch: no check on activation for a monster to Summon (no `Follow.mate`)
    (rf"Target 1 (?P<w>{RACE_RE})(?:-Type)? monster you control; return it to the hand, and if you do, Special Summon "
     rf"1 "
     r"(?P=w)(?:-Type)? monster from your hand with the same Level as the monster that was returned to the hand\.",
     lambda m: {"trigger": ".free", "effect": f".bounce {{ spellTraps := false, side := some .mine, faceDown := false, "
                                              f"card := some {{ races := [.{RACE_LEAN[m['w']]}], minLevel := 1 }} }}",
                "send": False, "cost": None,
                "follow": f"{{ did := .handed, next := .pick (.summonCard .hand {strict_filter(m['w'])} none) false "
                          f"(.tie {tie_lean(lv='some (.up 0)')}) }}"}),
    (r'Target 1 face-up Level (?P<k>\d+) or lower (?P<w>"[^"]+") monster you control: Return that target to the hand '
     r"\(no matter its Level\), then Special Summon 1 (?P=w) monster from the hand with the same Level as the returned "
     r"monster's\.",
     lambda m: {"trigger": ".free", "effect": ".bounce { spellTraps := false, side := some .mine, faceDown := false, "
                                              f"card := some {strict_filter(m['w'], maxLevel=m['k'])} }}",
                "send": False, "cost": None,
                "follow": f"{{ did := .handed, wait := true, next := .pick (.summonCard .hand {strict_filter(m['w'])} "
                          f"none) false (.tie {tie_lean(lv='some (.up 0)', orig='true')}) }}"}),
    # A Rival Appears! (`More.aim`, as in AIM_FOLLOWS)
    (r"Select 1 face-up monster your opponent controls\. Special Summon 1 monster from your hand that has the same "
     r"Level as the selected monster\.",
     lambda m: {"trigger": ".free", "effect": ".more (.aim { side := some .opp })", "send": False, "cost": None,
                "follow": "{ did := .still, next := .pick (.summonCard .hand {} none) false (.tie "
                          + tie_lean(lv="some (.up 0)") + "), room := true, mate := true }"}),
]
# The first half "Target 1 Machine monster you control with 500 or less ATK" of the cards that only look at their target
# (`More.aim`); the second half is in FOLLOWS (AIM_FOLLOWS).
AIM_WHO = (rf"1 (?:face-up )?(?P<w>(?:{RACE_RE} )?(?:\"[^\"]+\" )?)monster (?P<side>you control|your opponent controls)"
           r"(?: with (?P<cap>\d+) or less ATK)?(?P<oth>, except this card)?")


def aim(m: re.Match, **more: str) -> str:
    """The `More.aim` of a text matched with AIM_WHO."""
    s = re.findall(r'"([^"]+)"', m["w"])
    who = re.sub(r'"[^"]+"', "", m["w"]).strip() or None
    extra = {"side": "some .mine" if m["side"] == "you control" else "some .opp"} \
        | ({"series": series_lean(s[0])} if s else {}) | ({"others": "true"} if m["oth"] else {}) | more
    return f".more (.aim {lean_filter(who, **extra)}" + (f" (some {m['cap']})" if m["cap"] else "") + ")"


SPELL_TEMPLATES += [(rf"Target {AIM_WHO}\.", aim)]

# "Target 1 monster your opponent controls; take control of it until the End Phase." (`Effect.control`): Change of
# Heart; Brain Control ("Pay 800 LP, then target 1 face-up monster your opponent controls that can be Normal
# Summoned/Set": `TakeIf.summonable`, not an Extra Deck monster; Ritual Monsters and monsters that cannot be Normal
# Summoned are not in the model). "until the End Phase" is beyond the modeled turn. The ygopro scripts check that the
# monster can still be moved (a free zone) when it is targeted, and take control of it only if it is still there (and
# still face-up for Brain Control) on resolution. Mind Control (`TakeHow.bound`): EFFECT_CANNOT_ATTACK,
# EFFECT_UNRELEASABLE_SUM and EFFECT_UNRELEASABLE_NONSUM on the monster until the End Phase. Shien's Spy
# (`TakeHow.give`): the other way round, a face-up monster you control goes to your opponent (`GetControl(tc,1-tp)`,
# not checked again on resolution).
CONTROL_SPELL = (r"(?:Pay (\d+) LP, then t|T)arget 1 (face-up )?monster your opponent controls( that can be Normal "
                 r"Summoned/Set)?; take control of (?:it|that target) until the End Phase\.")


# Special Summoned monsters (`MonsterFilter.came`), face-down ones too (`IsSummonType(SUMMON_TYPE_SPECIAL)`): Special
# Hurricane, Faustian Bargain (a target of either player, sent to the GY; its second half is in FOLLOWS). Summoned from
# the Extra Deck (`IsSummonLocation(LOCATION_EXTRA)`, face-up): Oath of Companionship
SPELL_TEMPLATES += [
    (r"Discard 1 card from your hand\. Destroy all Special Summoned monsters on the field\.",
     lambda m: (".destroyMonsters true true { came := .special, faceDown := true }", ".discard 1")),
    (r"Target 1 Special Summoned monster on either field; send it to the GY\.",
     lambda m: ".sendMonster { f := { came := .special, faceDown := true } }"),
    (r"Target 1 face-up monster your opponent controls that was Special Summoned from the Extra Deck; take control of "
     r"it until the End Phase\.", lambda m: ".control { came := .extra }"),
]


def control_spell(m: re.Match) -> tuple[str, str | None]:
    """The `Effect` and the `Cost` of a spell matched with CONTROL_SPELL."""
    f = lean_filter(None) if m[2] else lean_filter(None, faceDown="true")
    return ".control " + f + (" { only := .summonable }" if m[3] else ""), (f".payLP {m[1]}" if m[1] else None)


SPELL_TEMPLATES += [
    (CONTROL_SPELL, control_spell),
    (r"Target 1 monster your opponent controls; until the End Phase, take control of that target, but it cannot "
     r"declare an attack or be Tributed\.", lambda m: ".control { faceDown := true } { how := .bound }"),
    (r"Target 1 face-up monster you control; give control of it to your opponent until the End Phase of this turn\.",
     lambda m: ".control {} { how := .give }"),
    # Synchro Control (Quick-Play), after its condition (NO_SYNCHRO); checked again on resolution (face-up)
    (r"Pay (\d+) Life Points and select 1 face-up Synchro Monster your opponent controls\. Take control of the "
     r"selected monster until the End Phase of your turn\.",
     lambda m: (".control { type := some .synchro }", f".payLP {m[1]}")),
    # Owner's Seal (`Effect.returnAll`): a monster on the field whose controller is not its owner must be there when it
    # is activated; the other monsters, and the ones it does not affect, stay where they are.
    (r"Return control of all monsters on the field to their owners\.", lambda m: ".returnAll"),
]
# Switcheroroo (`Effect.swapAll`): as many monsters as the opponent (at least 1), all able to change
# control, and room on both fields; the scripts check the numbers and the room again on resolution (`Duel.SwapControl`
# with two groups fails as a whole).
TRAP_TEMPLATES += [
    (r"If you control the same number of monsters as your opponent, switch control of all those monsters\.",
     lambda m: (".free", ".swapAll")),
]

# Creature Swap, Creature Seizure (`Effect.trade`, then `Effect.cede`): nothing is targeted; on resolution the
# activating player selects one of their monsters, then the opponent one of theirs, and `Duel.SwapControl` switches
# them. Each monster must be able to change control and leave room on its own field (`State.tradable`); Creature
# Seizure's script does not check the room for the opponent's monster (`loose`), and only takes a face-up Normal
# Monster (a Token too: `IsType(TYPE_NORMAL)`) of the activating player. Creature Swap's monsters cannot change their
# positions this turn.
SPELL_TEMPLATES += [
    (r"Each player chooses 1 monster they control and switches control of those monsters with each other\. Those "
     r"monsters cannot change their battle positions for the rest of this turn\.",
     lambda m: ".trade { faceDown := true } false true"),
    (r"Each player gives their opponent control of 1 of their monsters \(controller's choice\)\. You must choose a "
     r"face-up Normal Monster\.", lambda m: ".trade { type := some .normal } true"),
]

# "Each player draws 1 card, then each player discards 1 card." (`Effect.deal`, then `Effect.dealt`): each player
# chooses from their own hand on resolution. Dark World Dealings: both draw first, then the activating player
# discards, then the opponent; a player who drew nothing does not discard. Hand Destruction: the turn player chooses
# first (`turn`), both choices are sent to the GY together (sent by an effect, not discarded: `discard := false`),
# then each draws 2; both hands (not counting Hand Destruction itself) must have 2 cards on activation and on
# resolution. Present Card (`Effect.foeReset`): the opponent needs a hand and must be able to draw 5; nothing is drawn
# if the hand has become empty by resolution. "Each player sends the top card of their Deck to the GY" is
# `Effect.mill` for both, and both Decks need a card (`IsPlayerCanDiscardDeck`). Arsenal Robber (`Effect.foeDump`):
# the opponent selects the card; activation only needs a card in their Deck.
SPELL_TEMPLATES += [
    (r"Each player draws 1 card, then each player discards (\d+) cards?\.",
     lambda m: f".deal {{ first := 1, lose := {m[1]} }}"),
    (r"Each player sends (\d+) cards from their hand to the GY, then draws (\d+) cards\.",
     lambda m: f".deal {{ lose := {m[1]}, discard := false, last := {m[2]}, turn := true }}"),
    (r"Your opponent discards their entire hand, then draws (\d+) cards\.", lambda m: f".foeReset {m[1]}"),
    (r"Each player sends the top card of their Deck to the (?:GY|Graveyard)\.", lambda m: ".mill 1 1 true"),
    (r"Your opponent selects 1 Equip Spell Card from his/her Deck and sends it to the Graveyard\.",
     lambda m: ".foeDump { sort := .spell (some .equip) } true"),
]

# "Target 1 monster your opponent controls and 1 "T.G." monster you control; switch control of both monsters."
# (`Effect.swap`, `State.swapPair`): both targets must be able to change control, and each field must have room for the
# monster it gets once its own target is gone. `Duel.SwapControl` does nothing on resolution unless both are still on
# the field with different controllers. A target is face-up unless the text only says "1 monster"; Psychic Jumper's must
# still be face-up on resolution (`up`), and their battle positions cannot be changed this turn (`stuck`). TG1-EM1,
# Xyz Reversal, Packet Swap; as an ignition effect Reeze, Whirlwind of Gusto and Psychic Jumper (IGNITION_TEMPLATES).
SWAP_ONE = r'1 ((?:[^;,]*? )?[Mm]onster) (you control|your opponent controls)(?:, except "([^"]+)")?'
SWAP = (rf"[Tt]arget {SWAP_ONE} and {SWAP_ONE}; switch control of (?:both monsters|those monsters|both those targets)"
        r"(, and if you do, their battle positions cannot be changed this turn)?\.")


def swap_filter(what: str, exc: str | None) -> str:
    """The `MonsterFilter` of one target of SWAP ("face-up Xyz Monster", "\"T.G.\" monster")."""
    if what == "monster":
        return "{ faceDown := true }"
    m = re.fullmatch(rf'(?:face-up )?(?:(non-)?(Link|Xyz) )?((?:{RACE_RE})(?:-Type)? )?(?:"([^"]+)" )?[Mm]onster', what)
    if not m or (m[4] and m[4] not in SERIES):
        raise Unsupported(what)
    extra = {}
    if m[4]:
        extra["series"] = "some " + json.dumps(m[4], ensure_ascii=False)
    if m[2]:
        extra["notType" if m[1] else "type"] = f"some .{m[2].lower()}"
    if exc:
        extra["notNames"] = "[" + json.dumps(ZH_BY_EN[exc], ensure_ascii=False) + "]"
    return lean_filter(m[3], **extra)


def swap_effect(m: re.Match, k: int = 1) -> str:
    """The `Effect.swap` (or `TrigEffect.swap`) of a SWAP match whose first group is `m[k]`."""
    a, b = (m[k], m[k + 1], m[k + 2]), (m[k + 3], m[k + 4], m[k + 5])
    if {a[1], b[1]} != {"you control", "your opponent controls"}:
        raise Unsupported(m[0])
    mine, opp = (a, b) if a[1] == "you control" else (b, a)
    return f".swap {swap_filter(mine[0], mine[2])} {swap_filter(opp[0], opp[2])}" + (" true true" if m[k + 6] else "")


SPELL_TEMPLATES += [(SWAP, swap_effect)]
TRAP_TEMPLATES += [(SWAP, lambda m: (".free", swap_effect(m)))]

# Effect Monsters whose whole text is one ignition effect activated from the hand (`Trigger.main` in
# `MonsterSpec.handTrap`, Spell Speed 1: your Main Phase, open state): "You can discard this card to add 1 "Necrovalley"
# from your Deck to your hand." (Gravekeeper's Commandant), "You can send this card from your hand to the GY to add ..."
# (Garbage Ogre), "You can discard this card to the GY, then target 1 Machine or Dragon monster your opponent controls;
# take control of that target until the End Phase." (Electric Virus). The ygopro scripts (EFFECT_TYPE_IGNITION,
# `SetRange(LOCATION_HAND)`) send this card from the hand to the GY as the cost (REASON_COST+REASON_DISCARD, or
# REASON_COST for Garbage Ogre), add the first matching card of the Deck (`Effect.search` with a card name), or take
# control of a face-up monster of those Types (checked again on resolution) until the End Phase, beyond the modeled
# turn.
HAND_IGNITION_COST = r"You can (?:discard this card|send this card from your hand)(?: to the (?:GY|Graveyard))?"
HAND_IGNITION_TEMPLATES = [
    (HAND_IGNITION_COST + r'(?:; | to )add 1 "([^"]+)" from your Deck to your hand\.',
     lambda m: (".main", f".search {name_filter(m[1])} false false")),
    (HAND_IGNITION_COST + rf", then target 1 ((?:{ATTR_RE} )?{RACES_RE}) monster your opponent controls; take control "
     r"of that target until the End Phase\.",
     lambda m: (".main", ".control " + lean_filter(m[1]))),
    # Flamvell Baby (REASON_COST, not a discard)
    (HAND_IGNITION_COST + rf", then target 1 ({ATTR_RE}|{RACES_RE}) monster you control; that target gains (\d+) ATK\.",
     lambda m: (".main", f".pump {{ f := {lean_filter(m[1], side='some .mine')}, n := {m[2]} }}")),
    # Level changes (`SetStat.lv`, REASON_COST, not a discard): Noisy Gnat, and Silent Strider, whose script wants a
    # monster of Level 2 or higher
    (HAND_IGNITION_COST + r" to target 1 face-up monster on the field; increase that target's Level by (\d+), until "
     r"the End Phase\.",
     lambda m: (".main", ".setStat { who := (.one { minLevel := 1 }), val := .same, atk := false, "
                f"lv := some (.op (.up {m[1]})) }}")),
    (HAND_IGNITION_COST + r" to reduce the Level of 1 monster on the field by 1, until the End Phase\.",
     lambda m: (".main", ".setStat { who := (.one { minLevel := 2 }), val := .same, atk := false, "
                "lv := some (.op (.down 1)) }")),
    # Bujingi Swallow: `Duel.IsAbleToEnterBP()`, a target without EFFECT_EXTRA_ATTACK, and the oath of Wonder
    # Clover (`Pump.solo`, see TWICE_SOLO)
    (r"During your Main Phase 1: " + HAND_IGNITION_COST + r', then target 1 (?P<s>"[^"]+") monster you control; it can '
     r"make a second attack during each Battle Phase this turn\. Other monsters cannot attack during the turn you "
     r"activate this effect\.",
     lambda m: (".main", f".pump {{ f := {flux_who(m['s'], side='some .mine')}, n := 0, twice := true, "
                "solo := true }")),
    # "add 1 "Neo Space" from your Deck or Graveyard to your hand" (Neo Space Conductor), "add 1 "X" monster from your
    # Deck (or Graveyard) to your hand, except "This card"": `Effect.search`, chosen on resolution
    (HAND_IGNITION_COST + r'(?:; | to )add 1 "([^"]+)" from your Deck or (?:GY|Graveyard) to your hand\.',
     lambda m: (".main", f".search {name_filter(m[1])} false true")),
    # Nauya, the Ogdoadic Remnant (REASON_COST, not a discard)
    (HAND_IGNITION_COST + rf"; send 1 (?P<w>(?:{ATTR_RE} )?(?:{RACES_RE})?) ?monster from your Deck to the "
     r"(?:GY|Graveyard)\.", lambda m: (".main", f".dump {card_filter(m['w'])}")),
]
# The same with a condition on the field (`Card.ifControl`, looked at when the effect is activated): Fabled Grimro,
# Chronomaly Crystal Skull (from the Deck or the GY). (trigger, effect, condition)
HAND_IGNITION_CONDS = [
    (r"If (?P<if>you control an? [^:]+): " + HAND_IGNITION_COST + r'; add 1 (?P<w>"[^"]+") monster from your Deck'
     r'(?P<gy> or (?:GY|Graveyard))? to your hand, except (?P<ex>"[^"]+")\.',
     lambda m: (".main", f".search {card_filter(m['w'], **{'except': f'[{name_zh(m['ex'])}]'})} false "
                f"{'true' if m['gy'] else 'false'}", field_cond(m["if"]))),
]
# ... and with another card of the hand in the cost (`MonsterSpec.handCost`): Neo Kaiser Glider discards both.
# (trigger, effect, cost)
HAND_IGNITION_COSTS = [
    (r"You can discard this card and 1 (?P<c>monster), then (?P<rest>target 1 .+)",
     lambda m: (".main", hand_reborn(m["rest"]), f".discard 1 {cost_filter(m['c'])}")),
]


def hand_reborn(x: str) -> str:
    """The `Effect.reborn` of "target 1 Dragon Normal Monster in your GY; Special Summon it." (BIG_DOES)."""
    e = match_template(TRIG_DOES, x)
    if not e or not (m := re.fullmatch(r"\.reborn (\{.*?\}) (true|false)", e)):
        raise Unsupported(x)
    return f".reborn true {m[1]}" + (" true" if m[2] == "true" else "")


# "Special Summon 4 "Sheep Tokens" (Beast/EARTH/Level 1/ATK 0/DEF 0) in Defense Position." (`Effect.tokens`):
# Scapegoat, Stray Lambs, One-Time Passcode; "to your opponent's side of the field" (Bamboo Scrap). "They cannot be
# Tributed for a Tribute Summon." (`TokenSpec.noTribute`). The ygopro scripts check that there are enough free Main
# Monster Zones on that side when the card is activated, and Summon none of them if there are not on resolution.
# The Token's stats must be those of the Token in the card data (`TOKENS`); its name is the Chinese one in the card
# text (「羊衍生物」, `TOKEN_ZH`), which is also its name in ygopro's card database. Tokens Summoned in Attack
# Position or in either position are left out: a Token in Attack Position could attack this turn.
TOKENS: dict[str, dict] = {}  # English Token name -> its entry in the snapshot's "tokens", filled in by `generate`
TOKEN_ZH: dict[str, str] = {}  # English Token name -> its Chinese name, filled in by `generate`
# The archetypes of a Token (the ones in its name; the card data has none for Tokens, ygopro's card database agrees). A
# Token with the name of an archetype that is not here raises `Unsupported`.
TOKEN_SERIES = {"Sky Striker Ace Token": ["Sky Striker", "Sky Striker Ace"], "Shiranui Token": ["Shiranui"]}
TOKEN_SPELL = (rf'Special Summon ([1-5]) "([^"]+? Token)s?" \(({RACE_RE})(?:-Type)?/({ATTR_RE})/Level (\d+)/ATK (\d+)/'
               r"DEF (\d+)\)( to your opponent's (?:side of the )?field)? in Defense Position\."
               r"( (?:They|These Tokens|This Token) cannot be Tributed for a Tribute Summon\.)?")


def token_spec_of(en: str, race: str, attr: str, level: str, atk: str, dfn: str, no_tribute: bool) -> str:
    """The `TokenSpec` of the Token named `en` with the stats in the text, checked against the card data."""
    t = TOKENS.get(en)
    stats = (race, attr, int(level), int(atk), int(dfn))
    if t is None or (t["typeLine"][0], t.get("attribute"), t.get("level"), t.get("atk"), t.get("def")) != stats:
        raise Unsupported(f"token {en}")
    series = TOKEN_SERIES.get(en, [])
    if not series and any(re.search(rf"(?<!\w){re.escape(a)}(?!\w)", en) for a in SERIES):
        raise Unsupported(f"archetype of the token {en}")
    name = json.dumps(TOKEN_ZH.get(en, en), ensure_ascii=False)
    return (f"{{ name := {name}, level := {level}, atk := {atk}, dfn := {dfn}, race := .{RACE_LEAN[race]}, "
            f"attr := .{ATTR_LEAN[attr]}" + (", noTribute := true" if no_tribute else "")
            + (f", series := {json.dumps(series)}" if series else "") + " }")


def token_spec(m: re.Match) -> str:
    """The `TokenSpec` of the Token named in a text matched with TOKEN_SPELL."""
    return token_spec_of(m[2], m[3], m[4], m[5], m[6], m[7], bool(m[9]))


def token_spell(m: re.Match) -> str:
    """The `Effect` of a spell matched with TOKEN_SPELL."""
    return f".tokens {token_spec(m)} {m[1]}" + (" true" if m[8] else "")


SPELL_TEMPLATES += [
    (TOKEN_SPELL, token_spell),
    # Sky Striker Mecha - Hornet Drones: EFFECT_UNRELEASABLE_SUM and EFFECT_UNRELEASABLE_NONSUM on the Token
    # (`TokenSpec.noRelease`), the Spells in the GY are counted on resolution (`TokenSpec.rise`)
    (TOKEN_SPELL.split(r"\.( (?:They|")[0] + r", which cannot be Tributed, and if you have (?P<rn>\d+) or more Spells "
     r"in your GY when this effect resolves, the Token's ATK/DEF become (?P<rv>\d+) instead\.",
     lambda m: ".tokens " + token_spec_of(m[2], m[3], m[4], m[5], m[6], m[7], False).removesuffix(" }")
     + f", noRelease := true, rise := some ({spells_gy(m['rn'])}, {m['rv']}) }} {m[1]}" + (" true" if m[8] else "")),
]
# "Inflict 500 damage to your opponent for each monster they control." and "Gain 300 LP for each monster on the
# field." (`Effect.tally`, `Tally`): the scripts count again in the operation (`Duel.GetFieldGroupCount(1-tp,
# LOCATION_MZONE,0)*500`), so the count is taken on resolution. Spells and Traps need a card to count when they are
# activated (`GetFieldGroupCount(...)>0`, `IsExistingMatchingCard` in `chk==0`): Restructer Revolution, Just Desserts,
# Thunder Short, Secret Barrel (`0xe`: the hand and the field), Cemetary Bomb, D.D. Dynamite, Solar Ray, Gift of The
# Mystical Elf, Elemental Recharge, Psychic Rejuvenation; so does Neo-Spacian Air Hummingbird's ignition effect. FLIP
# effects do not (`if chk==0 then return true end`): Princess of Tsurugi, Des Koala, Creepy Coney. "Monsters they
# control" counts face-down ones too (`GetFieldGroupCount`); "Spell and Trap Card on your opponent's side of the field"
# is `LOCATION_SZONE` (Field Spells and cards in the Pendulum Zones too, all in `Player.spellTraps`); "face-up Normal
# Monster you control, except Tokens" checks `TYPE_NORMAL` and not `TYPE_TOKEN` (`Tally.noTokens`).
TALLY_WHAT = [
    (r"card in (?:your opponent's|their) hand", {"oppHand": "true"}),
    (r"monster (?:they control|your opponent controls)", {"opp": "true"}),
    (r"monster on the field", {"mine": "true", "opp": "true"}),
    (r"card in their hand and for each card they control", {"opp": "true", "oppSpellTraps": "true", "oppHand": "true"}),
    (r"card in their (?:GY|Graveyard)", {"oppGrave": "true"}),
    (r"of their (?:removed from play|banished) cards", {"oppBanished": "true"}),
    (r"Spell and Trap Card on your opponent's side of the field", {"oppSpellTraps": "true"}),
    (r"card (?:your opponent|they) controls?", {"opp": "true", "oppSpellTraps": "true"}),
]
TALLY_FACE_UP = (rf'face-up (Normal|{ATTR_RE}|{RACE_RE}(?:-Type)?|"[^"]+") [Mm]onster (?:you control|on your side of '
                 r"the field)(, except Tokens)?")
# Cards in your own GY (`Tally.myGrave`): "Pyro-Type monster in your Graveyard" (Flamvell Fiend: `Card.IsRace` on the GY
# counts only monsters), "Spell Card in your Graveyard" (Magical Explosion: `Card.IsType` with `TYPE_SPELL`).
TALLY_MY_GRAVE = rf"(?:({RACE_RE})(?:-Type)? monster|(Spell) Card) in your (?:GY|Graveyard)"
TALLY_FIELDS = ["f", "mine", "opp", "faceUp", "noTokens", "oppSpellTraps", "oppHand", "oppGrave", "oppBanished",
                "myGrave", "need"]


def tally(n: str, what: str, gain: bool = False, need: bool = True) -> str:
    """The `Effect.tally` (or `TrigEffect.tally`) giving `n` for each card counted as `what` says."""
    fields = next((dict(f) for pat, f in TALLY_WHAT if re.fullmatch(pat, what)), None)
    m = re.fullmatch(TALLY_FACE_UP, what)
    if m:
        f = card_filter(normal="true") if m[1] == "Normal" else card_filter(m[1])
        fields = {"f": f"some {f}", "mine": "true", "faceUp": "true"} | ({"noTokens": "true"} if m[2] else {})
    m = re.fullmatch(TALLY_MY_GRAVE, what)
    if m:
        fields = {"myGrave": f"some {card_filter(m[1])}" if m[1] else "some { sort := .spell none }"}
    if fields is None:
        raise Unsupported(what)
    if not need:
        fields["need"] = "false"
    t = "{ " + ", ".join(f"{k} := {fields[k]}" for k in TALLY_FIELDS if k in fields) + " }"
    return f".tally {n} {t}" + (" true" if gain else "")


# What only says when an ATK change ends, all of them after this turn's Battle Phase and Main Phase 2: "until the end of
# this turn", "until the End Phase", "until your next Standby Phase".
IN_TURN = (r"(?:,? until (?:the end of (?:this|the) turn|the End Phase|your next Standby Phase)"
           r"| while face-up in the Monster Zone)?")
# An ATK change of every matching monster (`Effect.raise`, `Raise`): the scripts take the face-up monsters at resolution
# (`Duel.GetMatchingGroup` with `IsFaceup`) and give each of them an EFFECT_UPDATE_ATTACK of the same value, counted
# before the changes; it is not lost when the monster's effects are negated. A spell needs a matching monster when it is
# activated (`chk==0`, `Raise.need`), and Raging Mad Plants a Plant in the GY; the mandatory triggers of monsters are
# activated anyway. The Big March of Animals and Raging Mad Plants can also be activated in the Damage Step (as in
# PUMP).
RAISE_WHO = rf'(?:non-{ATTR_RE}|(?:{ATTR_RE} )?(?:{RACES_OR_RE})?(?: ?"[^"]+")?|Level \d+ or lower)'
RAISE = (rf"(?P<opt>[Aa]ll) (?:face-up )?(?P<rw>{RAISE_WHO}) ?monsters (?P<ra>you (?:currently )?control|"
         r"your opponent (?:currently )?controls|(?:currently )?on the field) (?P<rd>gain|lose) (?P<rn>\d+) "
         rf"ATK(?P<rf>(?: and |/)DEF)?(?: for each (?P<rp>[^,.]+?))?{IN_TURN}\.")
RAISE_PER = [
    (r"monster currently on the field", {"mine": "true", "opp": "true"}),
    (r"(?P<w>.*?) ?monster you (?:currently )?control", {"mine": "true", "faceUp": "true"}),
    (r"(?P<w>.*?) ?monster (?:currently )?in your (?:GY|Graveyard)", {}),
]


def series_monsters(name: str) -> str:
    """The `MonsterFilter` of the monsters of an archetype."""
    if name not in SERIES:
        raise Unsupported(name)
    return f"{{ series := some {json.dumps(name, ensure_ascii=False)} }}"


def raise_filter(who: str, **extra: str) -> str:
    """The `MonsterFilter` of RAISE's `rw`."""
    m = re.fullmatch(rf"non-({ATTR_RE})", who)
    if m:
        return lean_filter(None, notAttrs=f"[.{ATTR_LEAN[m[1]]}]", **extra)
    m = re.fullmatch(r"Level (\d+) or lower", who)
    if m:
        return lean_filter(None, minLevel="1", maxLevel=m[1], **extra)
    m = re.fullmatch(r'"([^"]+)"', who)
    if m:
        return series_monsters(m[1])
    if '"' in who:
        raise Unsupported(who)
    return lean_filter(who or None, **extra)


def raise_effect(m: re.Match, need: bool = False) -> str:
    """The `Effect.raise` (or `TrigEffect.raise`) of a RAISE match."""
    f = raise_filter(m["rw"].strip())
    side = {"mine := true, opp := true": m["ra"].endswith("on the field"),
            "mine := false, opp := true": m["ra"].startswith("your opponent")}
    fields = [k for k, v in side.items() if v] + ([f"f := {f}"] if f != "{}" else []) + \
        (["up := false"] if m["rd"] == "lose" else []) + [f"n := {m['rn']}"]
    if m["rp"]:
        for pat, places in RAISE_PER:
            p = re.fullmatch(pat, m["rp"])
            if p:
                w = p.groupdict().get("w") or ""
                g = strict_filter(w)
                per = {"myGrave": f"some {g}"} if not places else \
                    places | ({"f": f"some {g}"} if g != "{}" else {})
                break
        else:
            raise Unsupported(m["rp"])
        if not need or places:
            per["need"] = "false"
        fields.append("per := some { " + ", ".join(f"{k} := {per[k]}" for k in TALLY_FIELDS if k in per) + " }")
    return ".raise { " + ", ".join(fields + (["dfn := true"] if m["rf"] else [])
                                   + (["need := true"] if need else [])) + " }"


# Raging Mad Plants destroys your Plants during the End Phase, after the turn the model covers.
RAISE_END = r"(?: During the End Phase, destroy all Plant-Type monsters you control\.)?"
SPELL_TEMPLATES += [(RAISE + RAISE_END, lambda m: raise_effect(m, need=True))]
TRAP_TEMPLATES += [(RAISE + RAISE_END, lambda m: (".free", raise_effect(m, need=True)))]

# "Its ATK becomes 0", "halve its ATK", "double its ATK", "its ATK becomes double its original ATK" and the like
# (`Effect.setStat`, `SetStat`): EFFECT_SET_ATTACK_FINAL (and EFFECT_SET_DEFENSE_FINAL) with a value computed at
# resolution (`math.ceil` for a half); what raised or lowered the ATK before does not count any more, what comes later
# does. "Its original ATK becomes halved" (Shrink) is EFFECT_SET_BASE_ATTACK_FINAL: the other changes still count. The
# change ends in an End Phase, in a later turn or never (SET_TIME), the same within the modeled turn. What the scripts
# check and the texts do not say is in SET_SCRIPT. Shrink, Micro Ray, Massivemorph, D2 Shield, Heroic Chance, Nordic
# Relic Megingjord ("Aesir" or "Nordic": `MonsterFilter.orSeries`).
SET_ITS = r"(?:[Ii]ts|[Tt]hat target's)"
SET_ST = r"(?:ATK/DEF|ATK and DEF|ATK|DEF)"
SET_CH = (rf"(?P<ch>(?:[Cc]hange|[Hh]alve|[Dd]ouble) {SET_ITS} {SET_ST}(?: to \d+)?"
          rf"|{SET_ITS} (?:original )?{SET_ST} (?:becomes? (?:\d+|halved|half its current {SET_ST}|"
          rf"double its (?:current|original) {SET_ST})|(?:is|are) (?:halved|doubled)))")
SET_VALS = [
    # Shadow of the Six Samurai - Shien (`SetVal.origTo`: EFFECT_SET_BASE_ATTACK_FINAL)
    (rf"{SET_ITS} original (ATK) becomes (\d+)", lambda m: f"(.origTo {m[2]})"),
    (rf"[Cc]hange {SET_ITS} (.+) to (\d+)", lambda m: f"(.const {m[2]})"),
    (rf"{SET_ITS} (.+) becomes? (\d+)", lambda m: f"(.const {m[2]})"),
    (rf"[Hh]alve {SET_ITS} (.+)|{SET_ITS} (.+) (?:is|are) halved|{SET_ITS} (.+) becomes? half its current \3",
     lambda m: ".half"),
    (rf"[Dd]ouble {SET_ITS} (.+)|{SET_ITS} (.+) (?:is|are) doubled|{SET_ITS} (.+) becomes? double its current \3",
     lambda m: ".double"),
    (rf"{SET_ITS} original (ATK) becomes halved", lambda m: ".halfOrig"),
    (rf"{SET_ITS} (.+) becomes? double its original \1", lambda m: "(.orig 2)"),
]
SET_WHO = (rf'(?:face-up )?(?P<sa>Defense Position )?(?P<sw>{ATTR_RE}|{RACES_OR_RE}|"[^"]+"(?: or "[^"]+")?|) ?monster '
           r"(?P<sf>on the field|you control|your opponent controls)")
SET_TIME = rf"(?:{IN_TURN}|,? until the end of your (?:opponent's )?turn)"


def set_stat(who: str, val: str, stat: str = "ATK", **flags: bool) -> str:
    """The `Effect.setStat` (or `TrigEffect.setStat`) of the monsters `who` (`SetWho`) whose `stat` becomes `val`."""
    fields = [f"who := {who}", f"val := {val}"] + (["atk := false"] if stat == "DEF" else []) + \
        (["dfn := true"] if stat != "ATK" else []) + [f"{k} := true" for k, v in flags.items() if v]
    return ".setStat { " + ", ".join(fields) + " }"


def set_target(m: re.Match) -> str:
    """The `SetWho.one` of a SET_WHO match."""
    fields = {"you control": {"side": "some .mine"}, "your opponent controls": {"side": "some .opp"}}.get(m["sf"], {})
    s = re.findall(r'"([^"]+)"', m["sw"])
    for k, x in zip(("series", "orSeries"), s):
        fields[k] = series_monsters(x).removeprefix("{ series := ").removesuffix(" }")
    if m["sa"]:
        fields["defense"] = "some true"
    return f"(.one {lean_filter(None if s else m['sw'] or None, **fields)})"


def set_one(m: re.Match, **flags: bool) -> str:
    """The `Effect.setStat` of a target matched with SET_WHO and a change matched with SET_CH."""
    for pat, val in SET_VALS:
        x = re.fullmatch(pat, m["ch"])
        if x:
            return set_stat(set_target(m), val(x), next(g for g in x.groups() if g), **flags)
    raise Unsupported(m["ch"])


# What else happens to the target: Hero Heart lets it attack twice (EFFECT_EXTRA_ATTACK, `SetStat.twice`); Massivemorph
# and Heroic Chance forbid its direct attacks (EFFECT_CANNOT_DIRECT_ATTACK, `SetStat.noDirect`); Leodrake's Mane and
# Magical Musket - Cross-Domination negate its effects (`SetStat.negate`). Overwind returns it to the hand during the
# End Phase, after the turn the model covers.
SET_TAIL = (rf"{SET_TIME}(?P<tw>, but it can attack twice during this turn's Battle Phase)?"
            r"(?P<nd>, but it cannot attack (?:your opponent )?directly(?: this turn)?)?"
            r"(?P<ng>, (?:also it has its effects negated|and its effects are negated))?(?:, until the End Phase)?"
            r"(?:, and it returns to the hand during the End Phase)?\.")
SPELL_TEMPLATES += [
    (rf"(?:Target|Select) 1 {SET_WHO}(?:;|\.) (?:until the end of this turn, |this turn, )?{SET_CH}{SET_TAIL}",
     lambda m: set_one(m, negate=bool(m["ng"]), twice=bool(m["tw"]), noDirect=bool(m["nd"]))),
    # Every matching monster (`SetWho.all`): the scripts need one when the card is activated and take the face-up ones
    # at resolution. Reverse Glasses, Limiter Removal (it destroys the monsters during the End Phase, PHASE_SENTENCE)
    # and Ghost of a Grudge (GRAVE_CONDS), whose script needs a monster with more than 0 ATK.
    (rf"Halve the ATK of all face-up monsters currently on the field{SET_TIME}\.",
     lambda m: set_stat("(.all true true {} true)", ".half")),
    (rf"Double the ATK of all (?P<w>{RACES_OR_RE}) monsters you currently control{SET_TIME}\.",
     lambda m: set_stat(f"(.all true false {lean_filter(m['w'])} true)", ".double")),
    (r"The ATK of all monsters your opponent currently controls become 0\.",
     lambda m: set_stat("(.all false true {} true)", "(.const 0)", nonzero=True)),
    # Shield & Sword: EFFECT_SET_BASE_ATTACK_FINAL and EFFECT_SET_BASE_DEFENSE_FINAL; only monsters with a DEF
    # (`IsDefenseAbove(0)`)
    (rf"Switch the original ATK and DEF of all face-up monsters currently on the field{SET_TIME}\.",
     lambda m: set_stat("(.all true true {} true)", ".swapOrig", "ATK/DEF")),
]
# Protection this turn that comes with an ATK change (`SetStat.ward`): Half Shut (EFFECT_SET_ATTACK_FINAL with half of
# the current ATK and EFFECT_INDESTRUCTABLE_BATTLE), Pianissimo (EFFECT_SET_BASE_ATTACK_FINAL,
# EFFECT_INDESTRUCTABLE_BATTLE and _EFFECT; not a monster it already applies to, `c:GetFlagEffect(70899775)==0`, when
# targeting and at resolution: `SetStat.fresh`).
SPELL_TEMPLATES += [
    (rf"Target 1 {SET_WHO}; it cannot be destroyed by battle this turn, also its ATK is halved until the end of this "
     r"turn\.", lambda m: set_stat(set_target(m), ".half").removesuffix(" }") + ", ward := some { battle := true } }"),
    (rf"Target 1 {SET_WHO}; this turn, that face-up monster's original ATK becomes (\d+), also that face-up monster "
     r"cannot be destroyed by battle or card effects\.",
     lambda m: set_stat(set_target(m), f"(.origTo {m[m.lastindex]})").removesuffix(" }")
     + ", ward := some { battle := true, destroy := true }, fresh := true }"),
]
# "This turn, ... cannot be destroyed ..." (`Effect.ward`): effects of the player (EFFECT_TYPE_FIELD registered with
# `Duel.RegisterEffect`, RESET_PHASE+PHASE_END), so also on monsters that come later (`WardFor.field`). Aegis of the
# Ocean Dragon Lord; Gagagaguard also protects face-down monsters from card effects (EFFECT_FLAG_SET_AVAILABLE; a
# face-down monster is flipped face-up before it could be destroyed by battle).
WARD_TURN = "[{ battle := true, destroy := true }]"
TRAP_TEMPLATES += [
    (rf"Until the End Phase, face-up Level (\d+) or lower ({ATTR_RE}) monsters you control cannot be destroyed by "
     r"battle or by card effects\.",
     lambda m: (".free", f".ward (.field {lean_filter(m[2], minLevel='1', maxLevel=m[1])}) {WARD_TURN}")),
]
SPELL_TEMPLATES += [
    (r"This turn, monsters you control cannot be destroyed by battle or by card effects\.",
     lambda m: f".ward (.field {{ faceDown := true }}) {WARD_TURN}"),
]
# "... is unaffected by ... effects (this turn)" (`Immune`, see `State.immuneTo` in YuGiOh/Rules.lean):
# EFFECT_IMMUNE_EFFECT with a value function on the effect that would apply: `te:IsActiveType(...)` (`Immune.kinds`),
# `te:GetOwnerPlayer()` against the owner of the effect ("your opponent's ...", `Immune.foe`), and usually
# `te:GetOwner()~=e:GetOwner()`: the effect that gives it still applies ("other"; the model applies the change and the
# immunity together). For "all" kinds the monster's own effects still apply to it (`Source.id`).
# The scripts register it on the monster until the end of the turn (Forbidden Lance also -800 ATK; March Towards
# Ragnarok, Divine Dragon Knight Felgrand also EFFECT_DISABLE), on the face-up monsters at resolution (`Raise`),
# as a continuous effect of a monster (EFFECT_TYPE_SINGLE, or EFFECT_TYPE_FIELD on a group; `MonsterSpec.exempts`)
# or of a Continuous Spell or Trap (`Aura.exempt`).
# "You take no (effect) damage this turn." (`Effect.relief`, `Relief.hurt`, `NoHurt`): EFFECT_CHANGE_DAMAGE to 0 on the
# player until the end of the turn. Hallowed Life Barrier (only damage from the opponent, `rp`;
# EFFECT_INDESTRUCTABLE_BATTLE with EFFECT_FLAG_IGNORE_IMMUNE on your monsters, `Relief.calm`), Synchro Barrier,
# Raidraptor - Readiness (the protection is an effect of the player), Pikeru's Circle of Enchantment (`{ battle :=
# false }`: only effect damage).
SPELL_TEMPLATES += [
    (r"You take no effect damage until the end of this turn\.",
     lambda m: ".relief { hurt := some { battle := false } }"),
    (r"You take no damage this turn\.", lambda m: ".relief { hurt := some {} }"),
    # Inferno Fire Blast (`Effect.halfHurt` with `whole`): the original ATK, a face-up target with `IsCode` and
    # `GetBaseAttack()>0`
    (r'Target 1 "(?P<nm>[^"]+)" in your Monster Zone; inflict damage to your opponent equal to the original ATK of '
     r'that "(?P=nm)"\.',
     lambda m: f".halfHurt {lean_filter(None, side='some .mine', names='[' + name_zh(m['nm']) + ']')} true"),
    # Proof of Powerlessness: `c:IsFaceup() and c:IsLevelBelow(5)`, at least one when it is activated
    (r"Destroy all face-up Level (\d+) or lower monsters your opponent controls\.",
     lambda m: f".destroyMonsters false true {{ minLevel := 1, maxLevel := {m[1]} }}"),
    # Misfortune, the same as Edge of the Ring
    (r"Select 1 face-up monster your opponent controls\. Inflict damage to your opponent equal to half that monster's "
     r"original ATK\.", lambda m: ".halfHurt { side := some .opp }"),
    # Edge of the Ring (`Effect.halfHurt`): `c:GetBaseAttack()>0` when it is activated; half of it, rounded down
    (r"Target 1 face-up monster your opponent controls; inflict damage to your opponent equal to half of the original "
     r"ATK of that monster\.", lambda m: ".halfHurt { side := some .opp }"),
    # Card of Demise (`Effect.drawTo`): able to draw when it is activated
    (r"Draw until you have (\d+) cards in your hand\.", lambda m: f".drawTo {m[1]} true"),
    # Dark Ruler No More: `aux.NegateMonsterFilter` (`Raise.live`), at least one of them when it is activated
    (r"Negate the effects of face-up monsters your opponent currently controls, until the end of this turn\.",
     lambda m: ".raise { mine := false, opp := true, n := 0, need := true, negate := true, live := true }"),
    # Tuner's Barrier: only face-up at resolution
    (r"Select 1 face-up Tuner monster you control\. That monster cannot be destroyed by battle or by card effects, "
     r"until the End Phase of the next turn\.",
     lambda m: f".ward (.one {{ type := some .tuner, side := some .mine }} false) {WARD_TURN}"),
]
TRAP_TEMPLATES += [
    (r"Discard 1 card; you take no damage from your opponent's cards this turn, also your monsters cannot be destroyed "
     r"by battle this turn\.", lambda m: (".free", ".relief { hurt := some { foe := true }, calm := true }",
                                         ".discard 1")),
    (r"Tribute 1 Synchro Monster you control\. You do not take any damage until the End Phase of the next turn\.",
     lambda m: (".free", ".relief { hurt := some {} }", ".tribute 1 { type := some .synchro, faceDown := true }")),
    (r'This turn, "([^"]+)" monsters you control cannot be destroyed by battle\.',
     lambda m: (".free", f".ward (.field {series_monsters(m[1])}) [{{ battle := true }}]")),
]
# Quick effects from the hand of the same family: Hanewata (effect damage only), Barrier Resonator (the Tuner is not
# checked again at resolution, `IsRelateToEffect`; EFFECT_AVOID_BATTLE_DAMAGE on it: `Ward.calm`)
CALM_WARD = "[{ battle := true, calm := true }]"
HAND_TRAP_TEMPLATES += [
    (r"\(Quick Effect\): You can discard this card; you take no effect damage this turn\.",
     lambda m: (".free", ".relief { hurt := some { battle := false } }")),
    (r"\(Quick Effect\): You can send this card from your hand to the GY, then target 1 Tuner you control; this turn, "
     r"it cannot be destroyed by battle, also you take no battle damage from attacks involving it\.",
     lambda m: (".free", f".ward (.one {{ type := some .tuner, side := some .mine }} false) {CALM_WARD}")),
]
# Thunder Dragondark, Thunder Dragonmatrix (the target is not checked again: `IsRelateToEffect` and `IsFaceup`)
HAND_TRAP_TEMPLATES += [
    (r'\(Quick Effect\): You can discard this card; add 1 "([^"]+)" from your Deck to your hand\.',
     lambda m: (".free", f".search {name_filter(m[1])} false false")),
    (rf"\(Quick Effect\): You can discard this card, then target 1 ({RACE_RE}) monster you control; it gains (\d+) "
     r"ATK\.", lambda m: (".free", f".pump {{ f := {lean_filter(m[1], side='some .mine')}, n := {m[2]} }}")),
]
IMMUNE_BY = {
    "the effects of Trap Cards": "[.trap]", "other Trap Cards": "[.trap]", "Trap effects": "[.trap]",
    "any Spell Cards": "[.spell]", "Spell effects": "[.spell]", "other Spell effects": "[.spell]",
    "the effects of Spell Cards": "[.spell]", "your opponent's Spell Cards": "[.spell]",
    "your opponent's Spell effects": "[.spell]",
    "Spell/Trap effects": "[.spell, .trap]", "other Spell/Trap effects": "[.spell, .trap]",
    "Spell/Trap Cards and effects": "[.spell, .trap]", "the effects of other Spells/Traps": "[.spell, .trap]",
    "your opponent's Spell/Trap effects": "[.spell, .trap]", "other monster effects": "[.monster]",
    "your opponent's Trap effects": "[.trap]",
    "other monsters' effects": "[.monster]",
    "all other card effects": "", "other card effects": "", "other cards' effects": "", "card effects": "",
    "your opponent's card effects": ""}
IMMUNE_RE = "|".join(re.escape(x) for x in sorted(IMMUNE_BY, key=len, reverse=True))
IMMUNE_KIND_ZH = {"[.trap]": "陷阱卡的", "[.spell]": "魔法卡的", "[.spell, .trap]": "魔法·陷阱卡的",
                  "[.monster]": "怪兽的", "": ""}


def immune_rec(by: str) -> str:
    """The `Immune` of a phrase of IMMUNE_BY."""
    fields = (["foe := true"] if by.startswith("your opponent's") else []) + \
        ([f"kinds := {IMMUNE_BY[by]}"] if IMMUNE_BY[by] else [])
    return "{ " + ", ".join(fields) + " }" if fields else "{}"


def immune_zh(by: str) -> str:
    """"不受……的效果影响"."""
    kind = IMMUNE_KIND_ZH[IMMUNE_BY[by]]
    whose = "对方的" if by.startswith("your opponent's") else "" if kind else "其他卡的"
    return f"不受{whose}{kind}效果影响"


def immune_pump(by: str, f: str = "{}", *more: str) -> str:
    """The `Effect.pump` of a target that is only unaffected by effects (and `more`)."""
    fields = ([f"f := {f}"] if f != "{}" else []) + (["n := 0"] if not any(x.startswith("n := ") for x in more) else [])
    return ".pump { " + ", ".join(fields + list(more) + [f"immune := some {immune_rec(by)}"]) + " }"


def series_one(name: str) -> str:
    """`some "<archetype>"`."""
    return series_monsters(name).removeprefix("{ series := ").removesuffix(" }")


def series_mine(name: str) -> str:
    """The `MonsterFilter` of your own monsters of an archetype."""
    return series_monsters(name).removesuffix(" }") + ", side := some .mine }"


SPELL_TEMPLATES += [
    # Forbidden Lance (EFFECT_FLAG_DAMAGE_STEP as in PUMP)
    (r"Target 1 face-up monster on the field; until the end of this turn, that target loses (\d+) ATK, but is "
     rf"unaffected by ({IMMUNE_RE})\.", lambda m: immune_pump(m[2], "{}", "up := false", f"n := {m[1]}")),
    # Infestation Pandemic: `Duel.IsExistingMatchingCard` when it is activated (`Raise.need`)
    (rf'All face-up "([^"]+)" monsters you currently control are unaffected by ({IMMUNE_RE}) this turn\.',
     lambda m: f".raise {{ f := {series_monsters(m[1])}, n := 0, need := true, immune := some {immune_rec(m[2])} }}"),
    # Crusadia Power
    (rf'Target 1 ("[^"]+") monster you control; that (?:"[^"]+") monster is unaffected by ({IMMUNE_RE}) this turn, '
     r"except its own\.", lambda m: immune_pump(m[2], series_mine(m[1].strip('"')))),
    # March Towards Ragnarok (`tc` keeps the immunity while its effects are negated: `effect::reset` ignores
    # RESET_DISABLE when the owner of the effect is another card)
    (rf'Target 1 ("[^"]+") monster you control; until the end of this turn, its effects are negated, also that face-up '
     rf"monster is unaffected by ({IMMUNE_RE})\.",
     lambda m: immune_pump(m[2], series_mine(m[1].strip('"')), "negate := true")),
]
TRAP_TEMPLATES += [
    # Melodious Illusion: `tc:IsControler(tp)` at resolution (no effect of the model changes the control in between);
    # EFFECT_EXTRA_ATTACK without a condition on the target or on the Phase (`Pump.anyTime`)
    (rf'Target 1 ("[^"]+") monster you control; this turn, that face-up monster you control is unaffected by '
     rf"({IMMUNE_RE}), and it can make a second attack during each Battle Phase\.",
     lambda m: (".free", immune_pump(m[2], series_mine(m[1].strip('"')), "twice := true", "anyTime := true"))),
    # Black Illusion: `c:IsAttackAbove(2000)` when it is activated and at resolution (`Raise.minAtk`)
    (rf"Until the end of this turn, all ({ATTR_RE}) ({RACE_RE})(?:-Type)? monsters with (\d+) or more ATK you "
     rf"currently control cannot be destroyed by battle, their effects are negated, also they are unaffected by "
     rf"({IMMUNE_RE})\.",
     lambda m: (".free", f".raise {{ f := {lean_filter(m[1], races=f'[.{RACE_LEAN[m[2]]}]')}, n := 0, need := true, "
                f"minAtk := {m[3]}, negate := true, ward := some {{ battle := true }}, "
                f"immune := some {immune_rec(m[4])} }}")),
    # Dinomist Rush (it is destroyed during the End Phase, after the turn the model covers)
    (rf'Special Summon 1 ("[^"]+") monster from your Deck, and if you do, it is unaffected by ({IMMUNE_RE})'
     r"(?:, also destroy it during the End Phase)?\.",
     lambda m: (".free", f".summonCard {{ fromDeck := true, immune := some {immune_rec(m[2])} }} "
                f"{strict_filter(m[1])} none")),
]
# Aqua Story - Urashima (EFFECT_FLAG_DAMAGE_STEP as in PUMP): "Target 1 monster" is `Card.IsFaceup` in the script; a
# Trap (`classify_trap` reads its condition, `cond_of`, and then the Spell templates)
SPELL_TEMPLATES += [
    (rf"Target 1 monster on the field; until the end of this turn, its effects are negated, its ATK/DEF become (\d+), "
     rf"also it is unaffected by ({IMMUNE_RE})\.",
     lambda m: set_stat("(.one {})", f"(.const {m[1]})", "ATK/DEF", negate=True).removesuffix(" }")
     + f", immune := some {immune_rec(m[2])} }}"),
]
# Red Gardna: from the hand (sent to the GY as the cost, not discarded) when the opponent activates any card or effect
# (EVENT_CHAINING with `ep~=tp`), with a face-up "Red Dragon Archfiend" monster; `aux.indoval`, face-down monsters too.
HAND_TRAP_CONDS = [
    (r"During either player's turn, when your opponent activates a card or effect while (you control an? \"[^\"]+\" "
     r"monster): You can send this card from your hand to the (?:GY|Graveyard); this turn, monsters you control cannot "
     r"be destroyed by your opponent's card effects\.",
     lambda m: (CHAINING_ANY, ".ward (.field { faceDown := true }) [{ destroy := true, foe := true }]",
                field_cond(m[1]))),
    # Heroic Challenger - Swordshield: EFFECT_AVOID_BATTLE_DAMAGE and EFFECT_INDESTRUCTABLE_BATTLE, both effects of the
    # player
    (r'During either player\'s turn, if (you control a face-up ("[^"]+") monster): You can send this card from your '
     r"hand to the (?:GY|Graveyard); for the rest of this turn, you take no Battle Damage and \2 monsters you control "
     r"cannot be destroyed by battle\.",
     lambda m: (".free", f".relief {{ avoid := true, field := some ({series_monsters(m[2].strip(chr(34)))}, "
                "{ battle := true }) }", field_cond(m[1]))),
]
HAND_TRAP_TEMPLATES += [
    # Blackwing - Damascus the Polar Night, Aleister the Invoker (`Effect.pump`), Destiny HERO - Blade Master (all of
    # them that are face-up at resolution); in the damage step before the calculation too in ygopro (`aux.dscon`)
    (r'During either player\'s turn: You can discard this card to target 1 "([^"]+)" monster you control; it gains '
     r"(\d+) ATK until the End Phase\.",
     lambda m: (".free", f".pump {{ f := {series_mine(m[1])}, n := {m[2]} }}")),
    (r"\(Quick Effect\): You can send this card from your hand to the GY, then target 1 (Fusion) Monster you control; "
     r"it gains (\d+) ATK/DEF until the end of this turn\.",
     lambda m: (".free", f".pump {{ f := {{ type := some .fusion, side := some .mine }}, n := {m[2]}, dfn := true }}")),
    (r'During your opponent\'s Battle Phase \(Quick Effect\): You can discard this card; all "([^"]+)" monsters you '
     r"currently control gain (\d+) ATK until the end of this turn\.",
     lambda m: ("(.foeTurn true)", f".raise {{ f := {series_monsters(m[1])}, n := {m[2]}, need := true }}")),
    # Effect Veiler (`Trigger.foeTurn`, MUTE)
    (r"During your opponent's Main Phase \(Quick Effect\): You can send this card from your hand to the GY, then "
     r"target 1 Effect Monster your opponent controls; negate the effects of that face-up monster your opponent "
     r"controls, until the end of this turn\.",
     lambda m: ("(.foeTurn false)", ".pump { f := { side := some .opp, fx := true }, n := 0, negate := true }")),
]
HAND_TRAP_CONDS += [
    # Bujingi Crow: `Duel.NegateAttack()`, then half the ATK of the attacker (`math.floor`), no target; sent, not
    # discarded (`Card.sendCost`)
    (rf"When a ({RACE_RE})-Type (\"[^\"]+\") monster you control is targeted for an attack by an opponent's monster: "
     r"You can send this card from your hand to the (?:GY|Graveyard); negate the attack, and if you do, inflict damage "
     r"to your opponent equal to half the attacker's ATK\.",
     lambda m: (f"(.targeted {lean_filter(m[1], series=series_one(m[2].strip(chr(34))))})",
                ".negateAttack false .half false", ("", ", sendCost := true", ""))),
    # Rose Archer: `IsExistingMatchingCard` of a face-up Plant monster when it is activated
    (r"When your opponent activates a Trap Card while (you control an? [A-Z][a-z]+ monster) \(Quick Effect\): You can "
     r"send this card from your hand to the GY; negate the activation, and if you do, destroy it\.",
     lambda m: (".oppTrap", ".negateActivation {}", field_cond(m[1]))),
]
# Quick effects from the hand with other hand cards as a part of the cost (`MonsterSpec.handCost`), sent to the GY and
# not discarded (`Card.sendCost`): Herald of Purple / Green / Orange Light. (Trigger, Effect, Cost)
HAND_TRAP_COSTS = [
    (r"When your opponent activates a (Trap Card|Spell Card|monster effect) \(Quick Effect\): You can send this card "
     r"and 1 other (Fairy) monster from your hand to the GY; negate the activation, and if you do, destroy it\.",
     lambda m: ({"Trap Card": ".oppTrap", "Spell Card": ".oppSpell", "monster effect": "(.monsterEffect true)"}[m[1]],
                ".negateActivation {}", f".discard 1 {cost_filter(m[2] + ' monster')}")),
]
# "When a face-up "Destiny HERO" monster you control is targeted for an attack: ..." (`Trigger.targeted`):
# EVENT_BE_BATTLE_TARGET, raised at the attack declaration and again when the attack target is chosen anew (a replay),
# with a condition on the attacked monster (`eg:GetFirst()`, always face-up). D - Counter, Wall of Thorns, Froggy
# Forcefield, Karakuri Klock; Mirror Mail (both battling monsters must still be on the field and face-up at resolution)
TARGETED = (r"(?:When|Activate only when) an? (?P<fu>face-up )?(?P<dfn>Defense Position )?(?:(?P<who>\"[^\"]+\"|"
            rf"{RACE_RE}(?:-Type)?|Synchro) )?monster(?P<you> you control)?(?:, except \"Frog the Jam\",)? is "
            r"(?:targeted for an attack: |selected as an attack target\. )")


# "..., then switch the attack target to that monster and conduct damage calculation" (`Lure`): `Duel.CalculateDamage`
# (`Lure.now`) or `Duel.ChangeAttackTarget`, on the monster the same effect Special Summoned, if the attacking monster
# can still attack and is not unaffected; "then ..., and if you do, the attacking monster's ATK becomes half its
# current ATK" is `Lure.half`, "This card cannot be destroyed by that battle" `Lure.safe`
LURE_NOW = "{ now := true }"
LURE_HALF = "{ half := true }"
LURE_HALF_RE = (r", then change the attack target to it, and if you do, the attacking monster's ATK becomes half its "
                r"current ATK\.")


def targeted(m: re.Match) -> str:
    """The `Trigger.targeted` of a TARGETED match. "except "Frog the Jam"" (now Slime Toad) says nothing: that card is
    no "Frog" card."""
    who = m["who"]
    extra = {"defense": "some true"} if m["dfn"] else {}
    if who == "Synchro":
        extra, who = {"type": "some .synchro"} | extra, None
    if who and who[0] == '"':
        f = series_monsters(who.strip('"'))
        f = f.removesuffix(" }") + "".join(f", {k} := {v}" for k, v in extra.items()) + " }"
    else:
        f = lean_filter(who, **extra)
    return f"(.targeted {f})"


TRAP_TEMPLATES += [
    (TARGETED + r"Its ATK becomes equal to that of the attacking monster\.",
     lambda m: (targeted(m), set_stat(".attacked", ".same", copy=True))),
    (TARGETED + r"Destroy the attacking monster\.", lambda m: (targeted(m), ".removeAttacker false 0")),
    # Chaos Burst: any monster of yours can be Tributed, the attacked one too
    (r"When your opponent's monster declares an attack: Tribute 1 monster, then target the attacking monster; destroy "
     r"that target, then inflict (\d+) damage to your opponent\.",
     lambda m: ("(.attack false)", f".removeAttacker false {m[1]}", ".tribute 1 { faceDown := true }")),
    (TARGETED + r"Destroy all Attack Position monsters your opponent controls\.",
     lambda m: (targeted(m), ".massRemoval true false")),
    (TARGETED + r"Destroy all face-up monsters your opponent controls\.",
     lambda m: (targeted(m), ".destroyMonsters false true {}")),
    # The attacking monster, and the attacked one too, destroyed (`Effect.smite`). Hate Buster: at resolution the
    # attacking monster can still attack and the attacked one is face-up, the damage only if the attacking monster is
    # gone (`a:GetAttack()` off the field: the printed ATK). Clay Charge: both, then 800 whatever was destroyed
    (TARGETED + r"Target the opponent's attacking monster and that monster you control; destroy both targets, and if "
     r"you do, inflict damage to your opponent equal to the original ATK of the opponent's destroyed monster\.",
     lambda m: (targeted(m), ".smite { both := true, live := true, orig := 1 }")),
    (r'When an ("[^"]+") you control is targeted for an attack \(even if it is face-down, but reveal it to your '
     r"opponent in that case\): Destroy the attacking monster and that \1, and inflict (\d+) damage to your opponent\.",
     lambda m: (f"(.targeted {{ names := [{name_zh(m[1])}], faceDown := true }})",
                f".smite {{ both := true, burn := {m[2]} }}")),
    # Trap Hole of Spikes: STATUS_SUMMON_TURN or STATUS_SPSUMMON_TURN (not a Flip Summon), no target
    (r"When an opponent's monster that was Normal or Special Summoned this turn declares an attack: Destroy that "
     r"attacking monster, and if you do, inflict damage to your opponent equal to half the original ATK of that "
     r"monster\.", lambda m: ("(.attack false)", ".smite { aim := false, fresh := true, orig := 2 }")),
    # Enchanted Javelin: any attack of the opponent; the ATK at resolution, if it is still face-up
    (r"Increase your Life Points by the ATK of 1 attacking monster\.",
     lambda m: ("(.attack false)", ".smite { kill := false, heal := true }")),
    # The attack target changed (`Effect.redirect`; `Duel.ChangeAttackTarget`). Call of the Earthbound: the player
    # chooses at resolution, a direct attack only if the monster could attack directly. Doble Passe: the damage comes
    # first, and the attack changes only if it was dealt; the direct attack of the next turn is left out
    (r"When an opponent's monster declares an attack: You choose the target of the attack\.",
     lambda m: ("(.attack false)", ".redirect .free")),
    (r"When an opponent's monster declares an attack on a face-up Attack Position monster you control: Make your "
     r"opponent's attack a direct attack instead and inflict damage to your opponent equal to the ATK of the attack "
     r"target you control\. Also, that monster you control can attack your opponent directly during your next turn\.",
     lambda m: ("(.attack false)", ".redirect (.direct true)")),
    # Evolutionary Bridge: also when a face-down monster is attacked (`d:IsControler(tp)`)
    (r"When a monster you control is targeted for an attack: Target 1 (\"[^\"]+\") monster in your (?:GY|Graveyard); "
     r"Special Summon that target, then switch the attack target to that monster and conduct damage calculation\.",
     lambda m: ("(.targeted { faceDown := true })", f".reborn true {strict_filter(m[1])}", None, LURE_NOW)),
]
# What the scripts check besides the texts, by password: only a monster whose ATK is above 0 can be targeted
# (`SetStat.nonzero`: `aux.nzatk`, `c:GetAttack()>0`), and it is checked again at resolution (`SetStat.again`).
# Catnipped Kitty (`aux.nzdef`: its DEF); Sea Koala, Lunalight Crimson Fox; Ice Princess Zereort, Mist Bird Clausolas;
# Dark Rebellion Xyz Dragon, Gearspring Spirit; Cybernetic Magician (not a monster whose ATK is 2000:
# `not c:IsAttack(2000)`).
# A change that a monster's own effect gives to itself without EFFECT_FLAG_CANNOT_DISABLE is lost when its effects are
# negated (`SetStat.own`): Cybernetic Magician and Number 94 when they target themselves, Hurricane the Tornado.
SET_SCRIPT = {
    13183454: "nonzero := true, again := true", 15240238: "nonzero := true, again := true",
    16195942: "nonzero := true", 45458027: "nonzero := true", 87685879: "nonzero := true",
    94919024: "nonzero := true", 96501677: "nonzero := true", 59023523: "nonzero := true, own := true",
    36442179: "own := true", 62070231: "own := true",
}


def set_script(c: dict, x):
    """`x` (a classified card, or a part of one) with the SET_SCRIPT fields of the card `c` in its `setStat`."""
    more = SET_SCRIPT.get(c.get("password"))
    if more is None or x is None:
        return x
    if isinstance(x, str):
        y = x.replace(".setStat { ", f".setStat {{ {more}, ")
        for rows in (KEYWORD_ZH_DYN, BURY_ROWS):
            if x in rows:
                rows[y] = rows[x]
        return y
    if isinstance(x, dict):
        return {k: set_script(c, v) for k, v in x.items()}
    return type(x)(set_script(c, v) for v in x) if isinstance(x, (list, tuple)) else x


TALLY_DAMAGE = r"Inflict (\d+) (?:points of )?damage to your opponent(?:'s Life Points)? for each (.+)\."
TALLY_GAIN = r"Gain (\d+) (?:LP|Life Points) for each (.+)\."
SPELL_TEMPLATES += [(TALLY_DAMAGE, lambda m: tally(m[1], m[2])), (TALLY_GAIN, lambda m: tally(m[1], m[2], gain=True))]

# Traps activated after a monster the activating player controlled was destroyed by battle (`Trigger.battleDestroyed`,
# ygopro `EVENT_BATTLE_DESTROYED`, in the Damage Step after the damage calculation; see `State.lostReady`). "and sent
# to the GY" is the scripts' `IsLocation(LOCATION_GRAVE)` (Tokens and Pendulum Monsters do not count); Byroad Sacrifice
# checks only `IsPreviousControler(tp)`. Hero Signal, Destiny Signal and Byroad Sacrifice need a free Main Monster Zone
# and a monster to Summon when activated (`Effect.summonCard`, chosen on resolution, in either position: `POS_FACEUP`);
# Option Hunter gains the destroyed monster's original ATK (`GetBaseAttack`, fixed when activated: `Effect.lost`); Black
# Thunder counts the cards the opponent controls on resolution and needs one when activated (`LOCATION_ONFIELD`).
# Black Wing Revenge is left out: its Tokens are Summoned in either position (`POS_FACEUP`, see TOKEN_SPELL).
BATTLE_LOST = (rf"(?:When|Activate only when) an? ({WHO_RE})monster you control is destroyed by battle and sent to the "
               r"(?:GY|Graveyard)(?::|\.) (.*)")
BATTLE_LOST_ANY = r"Activate only if a monster on your side of the field is destroyed by battle\. (.*)"
BATTLE_LOST_EFFECTS = [
    (rf"Special Summon 1 {SPELL_LEVEL}{SPELL_WHO} from your hand or Deck\.",
     lambda m: f".summonCard .handOrDeck {spell_filter(m)} none"),
    (r'Special Summon 1 "([^"]+)" from your hand\.', lambda m: f".summonCard .hand {name_filter(m[1])} none"),
    (r"Gain Life Points equal to the original ATK of the destroyed monster\.", lambda m: ".lost (.atk false) true"),
    # Liberty at Last!: still face-up on resolution (`c:IsFaceup() and c:IsRelateToEffect(e)`)
    (r"Target 2 face-up monsters on the field; shuffle those targets into the Deck\.",
     lambda m: ".bounceCards [" + ", ".join(["{ spellTraps := false, faceDown := false }"] * 2) + "] false true"),
    (TALLY_DAMAGE, lambda m: tally(m[1], m[2])),
]


def battle_lost(f: str, grave: bool, rest: str) -> tuple[str, str]:
    """The `Trigger.battleDestroyed` and the `Effect` of a trap matched with BATTLE_LOST or BATTLE_LOST_ANY."""
    effect = match_template(BATTLE_LOST_EFFECTS, rest)
    if effect is None:
        raise Unsupported(rest)
    return f"(.battleDestroyed {f} {'true' if grave else 'false'})", effect


TRAP_TEMPLATES += [
    (BATTLE_LOST, lambda m: battle_lost(strict_filter(m[1]), True, m[2])),
    (BATTLE_LOST_ANY, lambda m: battle_lost("{}", False, m[1])),
]

# Traps activated during damage calculation (`Event.damageCalc`, ygopro `EVENT_PRE_DAMAGE_CALCULATE`). Nutrient Z
# (`Trigger.hurt`): `Duel.GetBattleDamage(tp)>=2000` in either player's turn (`State.hurtAtLeast`), then gains the LP
# before the damage. Defense Draw (`Effect.shieldDraw`): the opponent's turn and `Duel.GetBattleDamage(tp)>0` (as
# Kuriboh, `State.takesBattleDamage`), `Duel.IsPlayerCanDraw(tp,1)`; it registers EFFECT_AVOID_BATTLE_DAMAGE, then
# draws. Half Counter (`Pump.attacked`, `Pump.half`): targets the attack target you control while the attacker is on
# the field, and adds `math.ceil` of half the attacker's `GetBaseAttack()` on resolution until the end of the turn
# (`State.pumpBy`). Prideful Roar (an LP cost equal to an ATK difference) and Spirit Force (a Warrior Tuner from the GY)
# are left out.
TRAP_TEMPLATES += [
    (r"During damage calculation, when you are about to take (\d+) or more battle damage: Gain (\d+) LP first\.",
     lambda m: (f"(.hurt {m[1]})", f".gainLP {m[2]}")),
    (r"During your opponent's turn, at damage calculation: Make the battle damage you take from this battle 0, and "
     r"if you do, draw (\d+) cards?\.", lambda m: (".damageCalc", f".shieldDraw {m[1]}")),
    (r"During damage calculation, if a monster you control is being attacked: Target that monster you control; that "
     r"target gains ATK equal to half the original ATK of the attacking monster, until the end of this turn\.",
     lambda m: (".damageCalc", ".pump { f := { side := some .mine }, n := 0, attacked := true, half := true }")),
]


# Effect Monsters whose whole text is one trigger effect (`TrigAbility`). Optional "When ...: You can"
# triggers can miss the timing (`canMiss`, see `Pend.misses` in YuGiOh/Rules.lean): mandatory ones and
# optional "If ...: You can" ones cannot.
BATTLE_DESTROYED = r"(?:When|If) this card is destroyed by battle and sent to the (?:GY|Graveyard)(?::|,) "
# "a monster" and "an opponent's monster" are the same event (EVENT_BATTLE_DESTROYING: only the opponent's monsters
# battle this card)
DESTROYS_BY_BATTLE = (r"(?:When|If) this card destroys (?:a|an opponent's) monster by battle"
                      r"( and sends it to the (?:GY|Graveyard))?: ")
# A stat of the monster this card destroyed by battle (`FoeStat`): its ATK (half of it), DEF, or Level x n. It has left
# the field, so `GetAttack`, `GetBaseAttack`, `GetDefense` and `GetLevel` are all the printed values.
FOE_STAT = (r"(?:(?P<half>half )?(?:the (?:original )?ATK of (?:the destroyed monster|that monster)"
            r"|(?:the destroyed monster's|that monster's) (?:original )?ATK)"
            r"|(?P<dfn>the (?:original )?DEF of (?:the destroyed monster|that monster)"
            r"|(?:the destroyed monster's|that monster's) (?:original )?DEF)"
            r"|(?P<top>the original ATK or DEF \(whichever is higher\) of that monster)"
            r"|the (?:original )?Level of (?:the destroyed monster|that monster)(?: in the (?:GY|Graveyard))?"
            r" x (?P<x>\d+)(?: points)?)(?: in the (?:GY|Graveyard))?")


def foe_stat(m: re.Match) -> str:
    """The `FoeStat` of a FOE_STAT match."""
    if m["x"]:
        return f"(.level {m['x']})"
    if m["dfn"]:
        return ".dfn"
    if m["top"]:  # Evil HERO Inferno Wing
        return ".top"
    return f"(.atk {'true' if m['half'] else 'false'})"
BATTLE_DAMAGE = (r"(?:When|If) this card inflicts [Bb]attle [Dd]amage to your opponent(?:'s Life Points)?"
                 r"( by a direct attack)?(?::|,) ")


def battle_damage(m: re.Match) -> str:
    """The `TrigWhen.battleDamage` of a text starting with BATTLE_DAMAGE."""
    return f"(.battleDamage {'true' if m[1] else 'false'})"


MON_WHO = rf"((?:{ATTR_RE} )?(?:{RACES_RE})?{SERIES_RE}) ?"
# The activation condition of a Normal Summon trigger (`TrigCond`): group 1 is the condition, group 2 the card name in
# 'you control "Queen's Knight"'.
TRIG_COND = (r'When this card is Normal Summoned while (you control "([^"]+)"|you control no other monsters|'
             r"your opponent controls a monster|a Synchro Monster is on the field): ")


def trig_cond(m: re.Match) -> str:
    """The `TrigCond` of a text starting with TRIG_COND."""
    if m[2]:
        return f"(.control {name_filter(m[2])})"
    return {"you control no other monsters": ".alone", "your opponent controls a monster": ".oppHas",
            "a Synchro Monster is on the field": ".synchro"}[m[1]]


CONTROL_WHO = rf"((?:{ATTR_RE} )?(?:{RACES_RE})?) ?"
# The `TrigEffect.destroyFoe` and the `TrigCond.foe` of "if this card attacks a ... Defense Position monster: Destroy
# that monster.": the face-down one (Sasuke Samurai) is destroyed if it is still there, the others if it is still in
# Defense Position.
FOE_DEFENSE = {
    "face-down ": (".destroyFoe [.attack, .defense, .faceDown] { faceDown := true }",
                   "(.foe [.faceDown] { faceDown := true })"),
    "face-up ": (".destroyFoe [.defense, .faceDown] { faceDown := true }", "(.foe [.defense] {})"),
    "": (".destroyFoe [.defense, .faceDown] { faceDown := true }", "(.foe [.defense, .faceDown] { faceDown := true })"),
}
# `TrigEffect.destroyFoe` for "Destroy that monster" where the script only checks that it is still there
# (`IsRelateToBattle`), and the `TrigCond.foe` of "if this card battled a monster".
FOE_ANY = "[.attack, .defense, .faceDown] { faceDown := true }"
DESTROY_FOE = f".destroyFoe {FOE_ANY}"
FOE_THERE = f"(.foe {FOE_ANY})"


def foe_is(who: str, non: str | None = None) -> str:
    """The `TrigCond.foe` of a face-up monster of the Attribute or the Types `who`, or not of that Attribute."""
    f = lean_filter(None, notAttrs=f"[.{ATTR_LEAN[who]}]") if non else lean_filter(who)
    return f"(.foe [.attack, .defense] {f})"


def foe_trig(time: str, attacks: str | None, cond: str, effect: str, optional: bool = False) -> dict:
    """The trigger of a battling monster at the `BattleTime` `time`: only when it attacks (`attacks` is "true"), only
    when it is attacked ("false"), or both (None)."""
    return trig(f"(.clash {time} {f'(some {attacks})' if attacks else 'none'})", effect, optional=optional, cond=cond)


MONSTER_TRIGGER_TEMPLATES = [
    # "FLIP: Target 1 Fiend monster your opponent controls; take control of that target until the End Phase." and the
    # older "FLIP: Take control of 1 face-up Dragon-Type monster on your opponent's side of the field until the end of
    # the End Phase." (`TrigEffect.control`): the scripts target a face-up monster (of that Type) your opponent
    # controls and take control of it if it is still face-up (Shadow Tamer, Dragon Manipulator, Rafflesia Seduction).
    # The first form needs a Type or an Attribute (the face-up condition comes from it); "until the End Phase" and
    # "until the end of this turn" are beyond the modeled turn.
    (rf"FLIP: Target 1 {CONTROL_WHO}monster your opponent controls; take control of that target until the End Phase\.",
     lambda m: trig(".flip", ".control " + lean_filter(m[1].strip())) if m[1].strip() else None),
    (rf"FLIP: Take control of 1 face-up {CONTROL_WHO}monster on your opponent's side of the field until the end of "
     rf"(?:this turn|the End Phase)\.",
     lambda m: trig(".flip", ".control " + lean_filter(m[1].strip() or None))),
    # "FLIP: Target 1 EARTH monster your opponent controls; take control of that monster while this card is face-up on
    # the field." (`TakeHow.hold`): the script gives the monster EFFECT_SET_CONTROL with the condition that this card
    # still has it as its card target (`SetCardTarget`: lost when this card leaves the field or is turned face-down),
    # no check of the zones when it is targeted, and only `IsRelateToEffect` on resolution (`State.regrip`). The 6
    # Charmers.
    (rf"FLIP: (?:Target|Take control of) 1 ({ATTR_RE}) monster your opponent controls(?:; take control of that "
     r"monster|,) while this card (?:is|remains) face-up on the field\.",
     lambda m: trig(".flip", f".control {lean_filter(m[1])} {{ how := .hold }}")),
    # Jowls of Dark Demise (`TakeHow.direct`): a face-down monster too, EFFECT_DIRECT_ATTACK until the End Phase
    # (`Monster.direct`) if the control changed.
    (r"FLIP: Target 1 monster your opponent controls; gain control of it \(until the End Phase\), and if you do, it "
     r"can attack your opponent directly this turn\.",
     lambda m: trig(".flip", ".control { faceDown := true } { how := .direct }")),
    # Invader of the Throne (`TrigEffect.swapSelf`, `TrigCond.noBattle`: `ph<PHASE_BATTLE_START or ph>PHASE_BATTLE`)
    (r"FLIP: Target 1 monster your opponent controls; switch control of it with this card\. This effect cannot be "
     r"activated during the Battle Phase\.", lambda m: trig(".flip", ".swapSelf", cond=".noBattle")),
    # Dummy Golem (`TrigEffect.cede`): mandatory and not targeting, the opponent selects on resolution; nothing happens
    # if this card is gone, was destroyed by battle, or no monster of the opponent can be switched
    (r"FLIP: Your opponent selects 1 monster they control\. Switch control of the selected monster and this card\.",
     lambda m: trig(".flip", ".cede")),
    (r"FLIP: Target 1 monster on the field; destroy (?:it|that target)\.",
     lambda m: trig(".flip", ".destroyMonster { faceDown := true }")),
    (r"FLIP: Target 1 monster your opponent controls; destroy (?:it|that target)\.",
     lambda m: trig(".flip", ".destroyMonster { side := some .opp, faceDown := true }")),
    (r"FLIP: Target 1 Spell/Trap(?: Card)? on the field; destroy (?:it|that target)\.",
     lambda m: trig(".flip", ".destroySpellTrap")),
    # Evilswarm Azzathoth: `IsSummonType(SUMMON_TYPE_SPECIAL)`, a face-down one too (`FieldFilter.came`)
    (r"FLIP: Target 1 Special Summoned monster on the field; shuffle that target into the Deck\.",
     lambda m: trig(".flip", ".bounceCards [{ spellTraps := false, came := .special }] false true")),
    (r"FLIP: Inflict (\d+) (?:points of )?damage to your opponent(?:'s Life Points)?\.",
     lambda m: trig(".flip", f".damage {m[1]} 0")),
    # "FLIP: Inflict 400 damage to your opponent for each card in their hand." (`TrigEffect.tally`, see TALLY_WHAT): the
    # scripts have no check, so it is activated with nothing to count too (`Tally.need`). Des Koala, Princess of Tsurugi.
    (r"FLIP: Inflict (\d+) (?:points of )?damage to your opponent(?:'s Life Points)? for each (.+)\.",
     lambda m: trig(".flip", tally(m[1], m[2], need=False))),
    # Drawing (`TrigEffect.draw`, `TrigEffect.handReset`): Skelengel and Blizzed draw (mandatory; the scripts have no
    # check, the model needs the cards in the Deck); Morphing Jar discards both hands, then each player draws 5.
    (r"FLIP: Draw (\d+) cards?\.", lambda m: trig(".flip", f".draw {m[1]}")),
    (r"FLIP: Both players discard as many cards as possible from their hands, then each player draws (\d+) cards\.",
     lambda m: trig(".flip", f".handReset (some {m[1]})")),
    (BATTLE_DESTROYED + r"[Dd]raw (\d+) cards?\.", lambda m: trig(".battleDestroyed", f".draw {m[1]}")),
    # "At the start of the Damage Step, if this card attacks a (face-up / face-down) Defense Position monster: Destroy
    # that monster." (`TrigWhen.clash .start`, EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_F on EVENT_BATTLE_START with
    # `Duel.GetAttacker()==e:GetHandler()`; the condition on the attack target is a `TrigCond.foe`, the check on
    # resolution the `TrigEffect.destroyFoe`). Sasuke Samurai: `d:IsFacedown() and d:IsDefensePos()`, destroyed if
    # `d:IsRelateToBattle()`; Ninja Grandmaster Sasuke and Zubaba Knight: a face-up Defense Position target, Battlin'
    # Boxer Rabbit Puncher: a Defense Position one, all three destroyed if `d:IsRelateToBattle() and d:IsDefensePos()`.
    # Downerd Magician: mandatory, with no material left it still activates and does nothing (`State.stripAim`)
    (r"If this card battles, after damage calculation: Detach 1 material from this card\.",
     lambda m: trig("(.clash .after none)", ".more (.strip { on := .me })")),
    # Nanobreaker: a face-up Level 3 or lower target (`d:IsFaceup() and d:IsLevelBelow(3)` on activation and on
    # resolution; Xyz and Link Monsters have no Level). All mandatory.
    (r"At the start of the Damage Step, if this card attack(?:s|ed) a (face-up |face-down )?Defense Position monster: "
     r"Destroy that (?:face-down )?monster\.",
     lambda m: trig("(.clash .start (some true))", FOE_DEFENSE[m[1] or ""][0], cond=FOE_DEFENSE[m[1] or ""][1])),
    (r"If this card attacks a face-up Level (\d+) or lower monster, destroy the monster immediately with this "
     r"card's effect without applying damage calculation\.",
     lambda m: trig("(.clash .start (some true))",
                    f".destroyFoe [.attack, .defense] {{ minLevel := 1, maxLevel := {m[1]} }}",
                    cond=f"(.foe [.attack, .defense] {{ minLevel := 1, maxLevel := {m[1]} }})")),
    # The other battle triggers (`TrigWhen.clash`) on the monster this card battles (`State.foe`), whether this card
    # attacks or is attacked unless the text says "attacks". The scripts look at it when the effect is activated
    # (`TrigCond.foe`: face-up, of that Attribute or Type) and only check `IsRelateToBattle` at resolution (FOE_ANY),
    # without targeting it. EVENT_BATTLE_START, mandatory: Ally of Justice Core Destroyer (LIGHT), Vampire Hunter
    # (DARK), Ally of Justice Catastor (a face-up non-DARK monster).
    (rf"At the start of the Damage Step, if this card battles a (?:face-up )?(non-)?({ATTR_RE}) monster: Destroy that "
     r"monster\.", lambda m: foe_trig(".start", None, foe_is(m[2], m[1]), DESTROY_FOE)),
    # El Shaddoll Construct: `bc:IsSummonType(SUMMON_TYPE_SPECIAL)`, a face-down one too
    (r"At the start of the Damage Step, if this card battles a Special Summoned monster: Destroy that monster\.",
     lambda m: foe_trig(".start", None, f"(.foe [.attack, .defense, .faceDown] {born_filter()})", DESTROY_FOE)),
    # Blackwing - Jin the Rain Shadow: `d:IsFaceup() and d:IsDefenseBelow(c:GetAttack())` (`TrigCond.overpowers`)
    (r"If this card battles a face-up monster with DEF equal to or less than this card's ATK, destroy that monster at "
     r"the start of the Damage Step \(without damage calculation\)\.",
     lambda m: foe_trig(".start", None, ".overpowers", DESTROY_FOE)),
    # Razor Lizard: `d:IsPosition(POS_FACEDOWN_DEFENSE)` and another face-up Reptile (`TrigCond.ally`)
    (rf"While you control another ({RACE_RE})(?:-Type)? monster, if this card attacks a face-down Defense Position "
     r"monster, destroy the monster immediately with this card's effect without flipping it face-up or applying damage "
     r"calculation\.",
     lambda m: foe_trig(".start", "true", f"(.and {FOE_DEFENSE['face-down '][1]} (.ally {card_filter(m[1])}))",
                        FOE_DEFENSE["face-down "][0])),
    # The same without the condition, optional: Wattmole
    (r"If this card attacks a face-down Defense Position monster, (you can )?destroy that monster immediately with "
     r"this card's effect without flipping it face-up or applying damage calculation\.",
     lambda m: foe_trig(".start", "true", FOE_DEFENSE["face-down "][1], FOE_DEFENSE["face-down "][0],
                        optional=bool(m[1]))),
    # EVENT_BATTLED: after damage calculation; what is destroyed by battle is still on the field
    # (`STATUS_BATTLE_DESTROYED`, `Monster.doomed`). D.D. Warrior (mandatory), D.D. Warrior Lady, HTS Psyhemuth
    # (optional): both monsters are banished, those that are still there.
    (r"After damage calculation, if this card battled a monster: Banish that monster, also banish this card\.",
     lambda m: foe_trig(".after", None, FOE_THERE, ".banishFoe true")),
    (r"After damage calculation, when this card battles an opponent's monster: You can banish that monster, also "
     r"banish this card\.", lambda m: foe_trig(".after", None, FOE_THERE, ".banishFoe true", optional=True)),
    # `bc:IsStatus(STATUS_BATTLE_DESTROYED)`, `c:IsStatus(STATUS_BATTLE_DESTROYED)` (`TrigCond.felled`):
    # Divine Knight Ishzark, D.D. Assailant
    (r"After damage calculation, when this card destroys a monster by battle: Banish that monster\.",
     lambda m: foe_trig(".after", None, "(.felled true)", ".banishFoe false")),
    (r"After damage calculation, when this card is destroyed by battle with an opponent's monster: Banish that "
     r"monster, also banish this card\.", lambda m: foe_trig(".after", None, "(.felled false)", ".banishFoe true")),
    (r"After damage calculation: Destroy any opponent's monster that battles this card\.",
     lambda m: foe_trig(".after", None, FOE_THERE, DESTROY_FOE)),
    # Gemini Soldier: its script has no other condition (a direct attack too)
    (rf"If this card battles, after damage calculation, you can Special Summon 1 Level (\d+) or lower {MON_WHO}monster "
     rf"from your Deck{EXCEPT}\.",
     lambda m: foe_trig(".after", None, ".free",
                        f".summonCard .deck {card_filter(m[2], maxLevel=m[1], **excepts(m))} none", optional=True)),
    (rf"When this card battles an? ({ATTR_RE}|{RACES_OR_RE}) monster, remove that monster from play after damage "
     r"calculation\.", lambda m: foe_trig(".after", None, foe_is(m[1]), ".banishFoe false")),
    (rf"If this card attacks an? ({ATTR_RE}|{RACES_OR_RE}) monster, destroy the attack target after damage "
     r"calculation\.", lambda m: foe_trig(".after", "true", foe_is(m[1]), DESTROY_FOE)),
    # "Negate the effects of that monster (including in the GY)" (`FoeDo.mute`, `State.foeDoes`): EFFECT_DISABLE and
    # EFFECT_DISABLE_EFFECT until it returns to the hand, the Deck or the field (Ally of Justice Nullfier). Without a
    # condition in the text the scripts still ask for an Effect Monster (`TrigCond.foeFx`): Evilswarm Obliviwisp and
    # Wattsquirrel.
    (rf"If this card battles an? ({ATTR_RE}|{RACES_OR_RE}) monster, after damage calculation: Negate the effects of "
     r"that monster \(including in the (?:GY|Graveyard)\)\.",
     lambda m: foe_trig(".after", None, foe_is(m[1]), ".foeDo .mute")),
    (r"If this card battles a monster, after damage calculation: Negate the effects of that monster \(including in the "
     r"(?:GY|Graveyard)\)\.|If this card battles, negate the effects of the monster it battled, after damage "
     r"calculation \(including in the Graveyard\)\.",
     lambda m: foe_trig(".after", None, ".foeFx", ".foeDo .mute")),
    # EVENT_DAMAGE_STEP_END. "A monster that battles with this card is changed to Defense Position after damage
    # calculation." (Kangaroo Champ) is one too, like Prickle Fairy (`FoeDo.tire`: `ChangePosition` if it is in
    # Attack Position).
    # "At the end of the Damage Step": `aux.dsercon`, this card is still there or was destroyed by this battle.
    (r"A monster that battles with this card is changed to Defense Position after damage calculation\."
     r"|If this card battled a monster, at the end of the Damage Step: Change that monster to Defense Position\.",
     lambda m: foe_trig(".stop", None, FOE_THERE, ".foeDo .tire")),
    (rf"At the end of the Damage Step, if this card battled an? ({ATTR_RE}|{RACES_OR_RE}) monster: Destroy that "
     r"monster\.", lambda m: foe_trig(".stop", None, foe_is(m[1]), DESTROY_FOE)),
    (rf"If this card battles an? ({ATTR_RE}|{RACES_OR_RE}) monster, destroy that monster at the end of the Damage "
     r"Step\.", lambda m: foe_trig(".stop", None, foe_is(m[1]), DESTROY_FOE)),
    # The Needle Hedgehogs (`TrigCond.outlasts`: `GetAttackTarget()==e:GetHandler()`, `IsDefensePos()` and
    # `GetAttacker():GetAttack()<GetDefense()`)
    (r"At the end of the Damage Step, if this Defense Position card was attacked by a monster whose ATK is lower than "
     r"this card's DEF: Destroy the attacking monster\.",
     lambda m: foe_trig(".stop", "false", ".outlasts", DESTROY_FOE)),
    (r"When this Defense Position card is attacked and (?:the ATK of the attacking monster is lower than the DEF of "
     r"this card|if the DEF of this card is higher than the ATK of the attacking monster), destroy the attacking "
     r"monster at the end of the Damage Step\.", lambda m: foe_trig(".stop", "false", ".outlasts", DESTROY_FOE)),
    # Destroying all monsters that match (`TrigEffect.destroyMonsters`, see DESTROY_ALL): the Raging Earth family destroys
    # the face-down monsters and the face-up ones of the other Attributes on both sides (`c:IsFacedown() or
    # c:GetAttribute()~=ATTRIBUTE_EARTH`, `MonsterFilter.notAttrs`); Magnetic Mosquito the face-up Machine monsters on the
    # field (`c:IsFaceup() and c:IsRace(RACE_MACHINE)`), 4-Starred Ladybug of Doom the face-up Level 4 monsters the
    # opponent controls (`c:IsFaceup() and c:IsLevel(4)`). All mandatory; the scripts activate them with nothing to
    # destroy too (`if chk==0 then return true end`), the model does not (`State.refFor`).
    (BATTLE_DESTROYED + rf"destroy all face-down and non-({ATTR_RE}) monsters\.",
     lambda m: trig(".battleDestroyed",
                    f".destroyMonsters true true {{ faceDown := true, notAttrs := [.{ATTR_LEAN[m[1]]}] }}")),
    (rf"FLIP: Destroy all ({RACES_RE}) monsters on the field\.",
     lambda m: trig(".flip", ".destroyMonsters true true " + lean_filter(m[1]))),
    (r"FLIP: Destroy all Level (\d+) monsters your opponent controls\.",
     lambda m: trig(".flip", ".destroyMonsters false true " + lean_filter(**level_is(m[1])))),
    # Changing battle positions (`TrigEffect.positions`, `TrigEffect.repos`; see SPELL_TEMPLATES): Gravitic Orb swaps
    # the opponent's face-up monsters (`ChangePosition(sg, POS_FACEUP_DEFENSE, 0, POS_FACEUP_ATTACK, 0)`); Worm Barses
    # (mandatory) changes a Defense Position monster, face-up or face-down, to face-up Attack Position.
    (r"FLIP: Change the battle positions of all face-up monsters your opponent controls\.",
     lambda m: trig(".flip", ".positions false true { atk := true, dfn := true }")),
    (r"When this card is Normal Summoned: Target 1 Defense Position monster; change that target to face-up Attack "
     r"Position\.",
     lambda m: trig("(.summoned false)", ".repos true true { dfn := true, down := some true }")),
    # FLIP effects are not "When ..." effects: they do not miss the timing.
    (rf"FLIP: Special Summon 1 (?:Level (\d+) (or lower )?)?{MON_WHO}monster(?: with (\d+) or less (ATK|DEF))? "
     rf"from your Deck{EXCEPT}\.",
     lambda m: trig(".flip", ".summonCard .deck " + card_filter(
         m[3], **(stat_limit(m[4], m[5]) if m[4] else {}),
         **(({"maxLevel": m[1]} if m[2] else level_is(m[1])) if m[1] else {}), **excepts(m)) + " none")),
    (rf"FLIP: (You can add|Add) 1 (?:Level (\d+) or lower )?{SEARCH_WHO} from your Deck to your hand{EXCEPT}\.",
     lambda m: trig(".flip", ".search " + search_filter(m[3], m[4], **({'maxLevel': m[2]} if m[2] else {}),
                                                        **excepts(m)) + " false",
                    optional=m[1] == "You can add")),
    # "FLIP: Send 1 EARTH monster from your Deck to the Graveyard." (`TrigEffect.dump`, chosen at resolution): Dust
    # Knight (mandatory). Its script has no check (`if chk==0 then return true end`): with no EARTH monster in the Deck
    # ygopro still activates it and sends nothing; the model does not activate it then (scripts/difftest/README.md).
    (rf"FLIP: (You can send|Send) 1 (?:Level (\d+) or lower )?{SEARCH_WHO} from your Deck to the (?:GY|Graveyard)"
     rf"{EXCEPT}\.",
     lambda m: trig(".flip", ".dump " + search_filter(m[3], m[4], **({'maxLevel': m[2]} if m[2] else {}),
                                                      **excepts(m)),
                    optional=m[1] == "You can send")),
    (BATTLE_DESTROYED + rf"[Yy]ou can Special Summon 1 {MON_WHO}monster with (\d+) or less (ATK|DEF) "
     r"from your Deck(?:,? in (?:face-up )?(Attack|Defense) Position)?\.",
     lambda m: trig(".battleDestroyed",
                    f".summonCard .deck {card_filter(m[1], **stat_limit(m[2], m[3]))} {summon_pos(m[4])}",
                    optional=True, can_miss=when_can_miss(m))),
    (BATTLE_DESTROYED + rf"[Yy]ou can Special Summon 1 Level (\d+) or lower {MON_WHO}monster from your Deck\.",
     lambda m: trig(".battleDestroyed", f".summonCard .deck {card_filter(m[2], maxLevel=m[1])} none",
                    optional=True, can_miss=when_can_miss(m))),
    # Mandatory: Troop Dragon (another "Troop Dragon"), Stygian Security (a Level 1 Fiend; its target is `chk==0 return
    # true`, so ygopro also activates it with no such monster in the Deck, see the simplifications in YuGiOh/Basic.lean).
    (BATTLE_DESTROYED + r'Special Summon 1 "([^"]+)" from your Deck\.',
     lambda m: trig(".battleDestroyed", f".summonCard .deck {name_filter(m[1])} none")),
    (BATTLE_DESTROYED + rf"Special Summon 1 Level (\d+) {MON_WHO}monster from your Deck\.",
     lambda m: trig(".battleDestroyed", f".summonCard .deck {card_filter(m[2], **level_is(m[1]))} none")),
    (BATTLE_DESTROYED + rf"[Yy]ou can add 1 {MON_WHO}monster with (\d+) or less (ATK|DEF) from your Deck "
     r"to your hand\.",
     lambda m: trig(".battleDestroyed", f".search {card_filter(m[1], **stat_limit(m[2], m[3]))} false",
                    optional=True, can_miss=when_can_miss(m))),
    (BATTLE_DESTROYED + r"[Ii]nflict (\d+) (?:points of )?damage to your opponent(?:'s Life Points)?\.",
     lambda m: trig(".battleDestroyed", f".damage {m[1]} 0")),
    # "When this card destroys an opponent's monster by battle (and sends it to the GY): ..." (`TrigWhen.destroysByBattle`,
    # EVENT_BATTLE_DESTROYING): the scripts' conditions `aux.bdocon` / `aux.bdogcon` need this card still on the field
    # (`c:IsRelateToBattle()`), and with "and sends it to the GY" the destroyed monster in the GY (not a Token or a
    # Pendulum Monster). Desmanian Devil searches; Fossil Tusker inflicts damage. Masked Chopper ("If this card destroys
    # an opponent's monster by battle, inflict 2000 damage ...") is left out: its script has no condition, so ygopro
    # activates it even when both monsters were destroyed.
    (DESTROYS_BY_BATTLE + rf"You can add 1 Level (\d+) or lower {MON_WHO}monster from your Deck to your hand\.",
     lambda m: trig(f"(.destroysByBattle {'true' if m[1] else 'false'})",
                    f".search {card_filter(m[3], maxLevel=m[2])} false", optional=True, can_miss=when_can_miss(m))),
    (DESTROYS_BY_BATTLE + r"Inflict (\d+) (?:points of )?damage to your opponent\.",
     lambda m: trig(f"(.destroysByBattle {'true' if m[1] else 'false'})", f".damage {m[2]} 0")),
    # "it can attack once again in a row" (`TrigEffect.encore`, `State.encores`): optional EVENT_BATTLE_DESTROYING
    # triggers without EFFECT_FLAG_DELAY, with `aux.bdocon` and `IsChainAttackable()` in the condition (the attacker, 1
    # attack so far, no EFFECT_EXTRA_ATTACK, something to attack), then `Duel.ChainAttack()`. Koa'ki Meiru Bergzak,
    # Ruin, Queen of Oblivion, Element Dragon, Black Luster Soldier - Envoy of the Beginning. Dragocytos Corrupted
    # Nethersoul Dragon needs the destroyed monster in the GY and a monster to attack (`IsChainAttackable(2,true)`), and
    # gets EFFECT_CANNOT_DIRECT_ATTACK for the rest of the Battle Phase.
    (r"If this card destroys an opponent's monster by battle, it can attack once again in a row\.|"
     r"If this card destroyed your opponent's monster by battle, it can attack once again in a row\.|"
     r"(?:When|If) this attacking card destroys an opponent's monster by battle: (?:You can activate this effect; this "
     r"card|It) can make a second attack in a row\.",
     lambda m: trig("(.destroysByBattle false)", ".encore", optional=True, can_miss=True)),
    (rf"While there is an? ({ATTR_RE}) monster on the field, if this card destroyed your opponent's monster by battle, "
     r"it can attack once again in a row\.",
     lambda m: trig("(.destroysByBattle false)", ".encore", optional=True, can_miss=True,
                    cond=f"(.field {{ attrs := [.{ATTR_LEAN[m[1]]}] }})")),
    (r"When this card destroys an opponent's monster by battle and sends it to the (?:GY|Graveyard): You can activate "
     r"this effect; this card can make a second attack on an opponent's monster in a row\.",
     lambda m: trig("(.destroysByBattle true)", ".encore true", optional=True, can_miss=True)),
    # Damage or LP equal to a stat of the destroyed monster (`TrigEffect.foe`, worked out when the effect is
    # triggered: `Pend.withFoe`): all mandatory, EVENT_BATTLE_DESTROYING with `c:IsRelateToBattle()` and (with "sends
    # it to the GY") `bc:IsLocation(LOCATION_GRAVE)`; the amount is set with `SetTargetParam` (Guardian Angel Joan and
    # Elemental HERO Steam Healer `GetBaseAttack`, Royal Knight `GetDefense`, Mighty Warrior `GetAttack()/2`, KA-2 Des
    # Scissors and Needle Burrower `GetLevel()*500`). Flamvell Grunika is a field trigger on EVENT_BATTLE_DESTROYED
    # whose `GetReasonCard` is this card, in the Monster Zone. Elemental HERO Flame Wingman, Shining Flare Wingman and
    # Odd-Eyes Dragon target the destroyed monster and work the amount out again on resolution (nothing if it has left
    # the GY by then; a known simplification).
    (DESTROYS_BY_BATTLE + r"Inflict damage to your opponent equal to " + FOE_STAT + r"\.",
     lambda m: trig(f"(.destroysByBattle {'true' if m[1] else 'false'})", f".foe {foe_stat(m)} false")),
    (DESTROYS_BY_BATTLE + r"Gain LP equal to " + FOE_STAT + r"\.",
     lambda m: trig(f"(.destroysByBattle {'true' if m[1] else 'false'})", f".foe {foe_stat(m)} true")),
    (r"When this card destroys a monster by battle and sends it to the Graveyard, gain Life Points equal to "
     + FOE_STAT + r"\.",
     lambda m: trig("(.destroysByBattle true)", f".foe {foe_stat(m)} true")),
    (r"When this card destroys a monster and sends it to the Graveyard as a result of battle, inflict damage to your "
     r"opponent's Life Points equal to " + FOE_STAT + r"\.",
     lambda m: trig("(.destroysByBattle true)", f".foe {foe_stat(m)} false")),
    # Elemental HERO Nova Master draws (the condition `aux.bdocon`).
    (DESTROYS_BY_BATTLE + r"Draw (\d+) cards?\.",
     lambda m: trig(f"(.destroysByBattle {'true' if m[1] else 'false'})", f".draw {m[2]}")),
    # Blackwing - Shura the Blue Flame: from the Deck with the effects negated (`SummonFrom.negate`).
    (DESTROYS_BY_BATTLE + rf"You can Special Summon 1 {MON_WHO}monster with (\d+) or less (ATK|DEF) from your Deck"
     rf"{NEGATED}\.",
     lambda m: trig(f"(.destroysByBattle {'true' if m[1] else 'false'})",
                    f".summonCard {NEGATED_SRC['.deck']} {card_filter(m[2], **stat_limit(m[3], m[4]))} none",
                    optional=True, can_miss=when_can_miss(m))),
    # Flamvell Firedog (a FIRE monster with 200 or less DEF, except "Flamvell Firedog"), Gusto Codor (a WIND Psychic
    # monster with 1500 or less DEF), Hydrogeddon (another "Hydrogeddon").
    (DESTROYS_BY_BATTLE + rf"You can Special Summon 1 {MON_WHO}monster with (\d+) or less (ATK|DEF) from your Deck"
     rf"{EXCEPT}\.",
     lambda m: trig(f"(.destroysByBattle {'true' if m[1] else 'false'})",
                    f".summonCard .deck {card_filter(m[2], **stat_limit(m[3], m[4]), **excepts(m))} none",
                    optional=True, can_miss=when_can_miss(m))),
    (DESTROYS_BY_BATTLE + r'You can Special Summon 1 "([^"]+)" from your Deck\.',
     lambda m: trig(f"(.destroysByBattle {'true' if m[1] else 'false'})",
                    f".summonCard .deck {name_filter(m[2])} none", optional=True, can_miss=when_can_miss(m))),
    # "When this card inflicts battle damage to your opponent (by a direct attack): ..." (`TrigWhen.battleDamage`,
    # EVENT_BATTLE_DAMAGE with the condition `ep~=tp`; "by a direct attack" also `Duel.GetAttackTarget()==nil`). The
    # monster that inflicts the damage is ygopro's `reason_card`: the one with the higher ATK (or DEF), so also an
    # attacked monster whose DEF beats the attacker's ATK. Masked Sorcerer and Airknight Parshath draw, The Bistro
    # Butcher makes the opponent draw 2, Wattcobra searches a "Watt" monster, Hyper-Ancient Shark Megalodon destroys a
    # monster your opponent controls, Flamvell Fiend inflicts 200 for each Pyro monster in your GY (counted on
    # resolution, 0 for none: its target is `chk==0 return true`).
    (BATTLE_DAMAGE + r"[Dd]raw 1 card(?: from your Deck)?\.", lambda m: trig(battle_damage(m), ".draw 1")),
    (BATTLE_DAMAGE + r"your opponent draws (\d+) cards from their Deck\.",
     lambda m: trig(battle_damage(m), f".draws 0 {m[2]}")),
    # The opponent chooses on resolution: a Spell of their Deck to send to the GY (`TrigEffect.foeDump`, Dark Scorpion
    # Burglars), a card of their hand to discard (`TrigEffect.foeDiscard`, Wattbetta, by a direct attack). Both are
    # mandatory and activate even if there is nothing to choose.
    (BATTLE_DAMAGE + r"[Yy]our opponent sends 1 Spell Card from their Deck to the (?:GY|Graveyard)\.",
     lambda m: trig(battle_damage(m), ".foeDump { sort := .spell none }")),
    (r"When this card inflicts Battle Damage to your opponent( by a direct attack), your opponent discards 1 card of "
     r"their choice\.", lambda m: trig(battle_damage(m), ".foeDiscard")),
    (BATTLE_DAMAGE + rf"Add 1 {MON_WHO}monster from your Deck to your hand\.",
     lambda m: trig(battle_damage(m), f".search {card_filter(m[2])} false")),
    (BATTLE_DAMAGE + r"You can target 1 monster your opponent controls; destroy that target\.",
     lambda m: trig(battle_damage(m), ".destroyMonster { side := some .opp, faceDown := true }", optional=True,
                    can_miss=when_can_miss(m))),
    (BATTLE_DAMAGE + r"[Ii]nflict (\d+) damage to your opponent for each (.+)\.",
     lambda m: trig(battle_damage(m), tally(m[2], m[3], need=False))),
    (r"If this card is sent from the field to the (?:GY|Graveyard): Add 1 monster with (\d+) or less "
     r"(ATK|DEF) from your Deck to your hand, but you cannot activate cards, or the effects of cards, "
     r"with that name for the rest of this turn\.",
     lambda m: trig(".toGrave", f".search {card_filter(**stat_limit(m[1], m[2]))} true")),
    (rf"If this card is sent from the field to the (?:GY|Graveyard): Add 1 Level (\d+) {MON_WHO}monster "
     r"from your Deck to your hand\.",
     lambda m: trig(".toGrave", f".search {card_filter(m[2], minLevel=m[1], maxLevel=m[1])} false")),
    (r"If this card is sent from the field to the (?:GY|Graveyard): Inflict (\d+) damage to your opponent\.",
     lambda m: trig(".toGrave", f".damage {m[1]} 0")),
    (rf"When this card is sent from the field to the (?:GY|Graveyard)(?::|,) [Yy]ou can add 1 {MON_WHO}monster "
     r"with (\d+) or less (ATK|DEF) from your Deck to your hand\.",
     lambda m: trig(".toGrave", f".search {card_filter(m[1], **stat_limit(m[2], m[3]))} false", optional=True,
                    can_miss=True)),
    (r"When this card is Normal Summoned: You can Special Summon 1 Level (\d+) monster from your hand\.",
     lambda m: trig("(.summoned false)",
                    f".summonCard .hand {card_filter(minLevel=m[1], maxLevel=m[1])} none", optional=True,
                    can_miss=True)),
    (rf"When this card is Normal Summoned: You can Special Summon 1 (?:Level (\d+) )?{MON_WHO}monster from your "
     r"hand(?: in face-up (Defense) Position)?\.",
     lambda m: trig("(.summoned false)",
                    f".summonCard .hand {card_filter(m[2], **level_is(m[1]))} {summon_pos(m[3])}",
                    optional=True, can_miss=True)),
    # Terratiger, the Empowered Warrior: a Level 4 or lower Normal Monster in Defense Position.
    (r"When this card is Normal Summoned: You can Special Summon 1 Level (\d+) or lower Normal Monster from your "
     r"hand in (Defense) Position\.",
     lambda m: trig("(.summoned false)",
                    f".summonCard .hand {card_filter(maxLevel=m[1], normal='true')} {summon_pos(m[2])}",
                    optional=True, can_miss=True)),
    # "When this card is Normal Summoned while ...: You can Special Summon ..." (`TrigAbility.cond`, the scripts'
    # `SetCondition`, checked when the effect is activated): King's Knight (you control a face-up "Queen's Knight"),
    # Machina Soldier (no other monster in your Monster Zone: `GetFieldGroupCount(tp,LOCATION_MZONE,0)==1`), Naturia
    # Pumpkin (your opponent controls a monster, face-down too), Chain Resonator (a face-up Synchro Monster on either
    # field). Galaxy Worm is left out: it needs an "Effect Monster", and Galaxy Serpent is a Normal "Galaxy" monster.
    (TRIG_COND + r'You can Special Summon 1 "([^"]+)" from your (hand|Deck)\.',
     lambda m: trig("(.summoned false)", f".summonCard .{m[4].lower()} {name_filter(m[3])} none", optional=True,
                    can_miss=True, cond=trig_cond(m))),
    (TRIG_COND + rf"You can Special Summon 1 {MON_WHO}monster from your (hand|Deck){EXCEPT}\.",
     lambda m: trig("(.summoned false)", f".summonCard .{m[4].lower()} {card_filter(m[3], **excepts(m))} none",
                    optional=True, can_miss=True, cond=trig_cond(m))),
    (rf"When this card is Normal Summoned(?::|,) [Yy]ou can add 1 (?:Level (\d+) )?{SEARCH_WHO} from your "
     rf"Deck to your hand{EXCEPT}\.",
     lambda m: trig("(.summoned false)", f".search {search_filter(m[2], m[3], **level_is(m[1]), **excepts(m))} false",
                    optional=True, can_miss=True)),
    # "When this card is Normal Summoned: You can send 1 "Gimmick Puppet" monster from your Deck to the Graveyard."
    # (`TrigEffect.dump`; EVENT_SUMMON_SUCCESS, a matching card in the Deck needed to activate, chosen at resolution).
    (rf"When this card is Normal Summoned(?::|,) [Yy]ou can send 1 (?:Level (\d+) (or lower )?)?{SEARCH_WHO} from "
     rf"your Deck to the (?:GY|Graveyard){EXCEPT}\.",
     lambda m: trig("(.summoned false)",
                    ".dump " + search_filter(m[3], m[4], **level_upto(m[1], m[2]), **excepts(m)),
                    optional=True, can_miss=True)),
    (rf"When this card is Normal Summoned: You can Special Summon 1 Level (\d+) or lower {MON_WHO}monster "
     rf"from your Deck{EXCEPT}\.",
     lambda m: trig("(.summoned false)",
                    f".summonCard .deck {card_filter(m[2], maxLevel=m[1], **excepts(m))} none", optional=True,
                    can_miss=True)),
    (r"When this card is (Normal|Normal or Flip) Summoned: Inflict (\d+) damage to your opponent\.",
     lambda m: trig(f"(.summoned {'false' if m[1] == 'Normal' else 'true'})", f".damage {m[2]} 0")),
    # "from your hand or Deck" (`SummonFrom.handOrDeck`): Photon Caesar, Draconnet, Tricular, Bicular.
    (r'When this card is (Normal|Normal or Flip) Summoned: You can Special Summon 1 "([^"]+)" from your hand '
     r"or Deck\.",
     lambda m: trig(f"(.summoned {'false' if m[1] == 'Normal' else 'true'})",
                    f".summonCard .handOrDeck {name_filter(m[2])} none", optional=True, can_miss=True)),
    (rf"When this card is Normal Summoned: You can Special Summon 1 Level (\d+) or lower {SPELL_WHO} from your "
     r"hand or Deck(?: in (Defense) Position)?\.",
     lambda m: trig("(.summoned false)",
                    f".summonCard .handOrDeck {search_filter(m[2], m[3], maxLevel=m[1])} {summon_pos(m[4])}",
                    optional=True, can_miss=True)),
    (BATTLE_DESTROYED + r'[Yy]ou can Special Summon 1 "([^"]+)" from your hand or Deck\.',
     lambda m: trig(".battleDestroyed", f".summonCard .handOrDeck {name_filter(m[1])} none", optional=True,
                    can_miss=when_can_miss(m))),
    # "from your Deck or GY" / "from your hand or GY" when this card is Normal Summoned (other times: BIG_DOES).
    # Nimble Beaver, Ganbara Lancer, Performapal Friendonkey.
    (rf"When this card is Normal Summoned: You can Special Summon 1 (?:Level (\d+) or lower )?{MON_WHO}monster "
     r"from your (hand|Deck) or (?:GY|Graveyard)(?: in face-up (Defense) Position)?\.",
     lambda m: trig("(.summoned false)",
                    f".summonCard {GRAVE_SRC[m[3]]} {card_filter(m[2], **({'maxLevel': m[1]} if m[1] else {}))} "
                    f"{summon_pos(m[4])}", optional=True, can_miss=True)),
    (r'When this card is Normal Summoned: You can Special Summon 1 "([^"]+)" from your (hand|Deck) or '
     r"(?:GY|Graveyard)(?: in face-up (Defense) Position)?\.",
     lambda m: trig("(.summoned false)", f".summonCard {GRAVE_SRC[m[2]]} {name_filter(m[1])} {summon_pos(m[3])}",
                    optional=True, can_miss=True)),
    # Targeting a monster in your own GY (`TrigEffect.recover`, `TrigEffect.reborn`; EFFECT_FLAG_CARD_TARGET, the target
    # is chosen on activation): add it to the hand (Svartalf of the Nordic Alfar) or Special Summon it, "in (face-up)
    # Defense Position" (`dfn`: Gishki Beast, Blackwing - Blizzard the Far North) or in either position (POS_FACEUP:
    # Malicevorous Knife, Guiding Light, Speedroid Double Yoyo), also with the effects negated (`neg`, `Monster.negate`:
    # Junk Synchron, Black Salvo, Motivating Captain, Crane Crane, Synchron Explorer, and Lock Cat's older wording "you
    # can select ... and Special Summon it in face-up Defense Position. Its effects are negated."). Only "When this card
    # is Normal Summoned" (other times: BIG_DOES). Revivals that fix the Attack Position or destroy the monster later
    # are left out (the sentence goes on).
    (rf"When this card is Normal Summoned: You can target 1 (?:Level (\d+)( or lower)? )?{MON_WHO}monster in your "
     rf"(?:GY|Graveyard){EXCEPT}; add (?:it|that target) to your hand\.",
     lambda m: trig("(.summoned false)", f".recover {card_filter(m[3], **level_upto(m[1], m[2]), **excepts(m))}",
                    optional=True, can_miss=True)),
    (rf"When this card is Normal Summoned: You can target 1 (?:Level (\d+)( or lower)? )?{MON_WHO}monster in your "
     rf"(?:GY|Graveyard){EXCEPT}; Special Summon (?:it|that target|that monster)"
     rf"(?P<dfn> in (?:face-up )?Defense Position)?(?:{NEGATED}|, but {END_LEAVE})?\.",
     lambda m: trig("(.summoned false)",
                    f".reborn {card_filter(m[3], **level_upto(m[1], m[2]), **excepts(m))} "
                    f"{'true' if m['dfn'] else 'false'}{' true' if m['neg'] else ''}", optional=True, can_miss=True)),
    (rf"When this card is Normal Summoned, you can select 1 (?:Level (\d+)( or lower)? )?{MON_WHO}monster in your "
     r"(?:GY|Graveyard) and Special Summon it(?P<dfn> in (?:face-up )?Defense Position)?\. Its effects are negated\.",
     lambda m: trig("(.summoned false)",
                    f".reborn {card_filter(m[3], **level_upto(m[1], m[2]))} {'true' if m['dfn'] else 'false'} true",
                    optional=True, can_miss=True)),
    # Karakuri Ninja mdl 919 "Kuick": mandatory (EFFECT_TYPE_TRIGGER_F)
    (r"When this card destroys an opponent's monster by battle and sends it to the Graveyard, select 1 Level (\d+) or "
     r'lower ("[^"]+") monster in your Graveyard, and Special Summon it in face-up Defense Position\.',
     lambda m: trig("(.destroysByBattle true)", f".reborn {card_filter(m[2], maxLevel=m[1])} true")),
    # Destroying a target: FLIP (Hydrotortoise), "If this card is flipped face-up" (Snowman Eater; the model does not
    # tell it from a FLIP effect), destroyed by battle (Newdoria, Grave Squirmer), and "If this card is Tribute
    # Summoned" (Zaborg the Thunder Monarch, Granmarg the Rock Monarch): a Normal Summon of a Level 5 or higher
    # monster is a Tribute Summon in the model, so `classify_monster` keeps these only for such monsters ("tribute").
    (r"(?:FLIP|If this card is flipped face-up): Target 1 " + DESTROY_WHAT,
     lambda m: trig(".flip", destroy_target(m[1], m[2], m[3], trigger=True, verb=m[4]))),
    (r"(?:FLIP|If this card is flipped face-up): Target 1 " + POS_DESTROY,
     lambda m: trig(".flip", destroy_pos(m[1], m[2]))),
    (BATTLE_DESTROYED + r"Target 1 " + DESTROY_WHAT,
     lambda m: trig(".battleDestroyed", destroy_target(m[1], m[2], m[3], trigger=True, verb=m[4]))),
    # "If this card is destroyed and sent to the GY: You can target 1 card on the field; destroy it." (Panzer Dragon:
    # TRIGGER_O with DELAY and CARD_TARGET, `IsReason(REASON_DESTROY)` on EVENT_TO_GRAVE, any card on either field;
    # `TrigWhen.destroyed`, see TRIG_WHEN)
    (r"If this card (on the field )?is destroyed( by card effect)? and sent to the (?:GY|Graveyard): You can target 1 "
     + DESTROY_WHAT,
     lambda m: trig(f"(.destroyed {'true' if m[2] else 'false'} {'true' if m[1] else 'false'})",
                    destroy_target(m[3], m[4], m[5], trigger=True, verb=m[6]), optional=True)),
    (r"If this card is Tribute Summoned: Target 1 " + DESTROY_WHAT,
     lambda m: dict(trig("(.summoned false)", destroy_target(m[1], m[2], m[3], trigger=True, verb=m[4])),
                    tribute=True)),
    # Caius the Shadow Monarch (`burn` of `TrigEffect.destroyCard`): the damage only if the card was banished and is a
    # DARK monster (`tc:IsLocation(LOCATION_REMOVED) and tc:IsType(TYPE_MONSTER) and tc:IsAttribute(ATTRIBUTE_DARK)`:
    # also a face-down one, not a Token)
    (rf"If this card is Tribute Summoned: Target 1 {FIELD_WHAT}; banish that target, and if you do, inflict (\d+) "
     rf"damage to your opponent if it is an? ({ATTR_RE}) monster\.",
     lambda m: dict(trig("(.summoned false)", f".destroyCard {field_filter(m[1], m[2], m[3])} true "
                                              f"(some ({card_filter(m[5])}, {m[4]}))"), tribute=True)),
    # Teva (`TrigEffect.later`), mandatory: only the opponent's next turn is changed
    (r"When this card is Tribute Summoned successfully, your opponent cannot declare an attack during his/her next "
     r"turn\.", lambda m: dict(trig("(.summoned false)", ".later"), tribute=True)),
    # "If this card is discarded to the GY (by card effect): Target 1 ...; destroy it." (`TrigWhen.discarded`): the
    # scripts are mandatory triggers on EVENT_TO_GRAVE whose condition is `bit.band(r,0x4040)==0x4040` (discarded by
    # an effect: REASON_EFFECT+REASON_DISCARD; Kahkki, Guerilla of Dark World; Gren, Tactician of Dark World) or
    # `bit.band(r,REASON_DISCARD)~=0` (any discard, also as a cost or for The Tricky's procedure; The Fabled Catsith).
    (r"If this card is discarded to the (?:GY|Graveyard)( by card effect)?: Target 1 " + DESTROY_WHAT,
     lambda m: trig(f"(.discarded {'true' if m[1] else 'false'} false)",
                    destroy_target(m[2], m[3], m[4], trigger=True, verb=m[5]))),
    # "When this card is discarded (directly) from your hand to the Graveyard by an effect of a card controlled by your
    # opponent, draw 2 cards from your Deck / inflict 1000 points of damage to your opponent's Life Points." (Electric
    # Snake, Minar): mandatory, with `bit.band(r,0x4040)==0x4040 and rp==1-tp` (`TrigWhen.discarded true true`).
    (r"When this card is discarded (?:directly )?from your hand to the (?:GY|Graveyard) by an effect of a card "
     r"controlled by your opponent, draw (\d+) cards from your Deck\.",
     lambda m: trig("(.discarded true true)", f".draw {m[1]}")),
    (r"When this card is discarded (?:directly )?from your hand to the (?:GY|Graveyard) by an effect of a card "
     r"controlled by your opponent, inflict (\d+) points of damage to your opponent's Life Points\.",
     lambda m: trig("(.discarded true true)", f".damage {m[1]} 0")),
]
# "If this card is Special Summoned" / "Normal or Special Summoned" / "Summoned" (`TrigWhen.spSummoned`: the scripts
# register the effect for EVENT_SPSUMMON_SUCCESS, also EVENT_SUMMON_SUCCESS, also EVENT_FLIP_SUMMON_SUCCESS). Effects
# that grow the position (`TrigEffect.safe`) are in BIG_DOES. Optional "When ...: You can" ones have no
# EFFECT_FLAG_DELAY and can miss the timing; "If ...: You can" ones have it. Sacred Crane and Ipiria draw (mandatory),
# Gravekeeper's Curse inflicts 500 (mandatory), Satellarknight Alsahm can inflict 1000; the Gadgets, Sniffer Dragon,
# Genex Blastfan, Constellar Zubeneschamali, Gishki Abyss, Lady Debug and Satellarknight Deneb search; Daybreaker, Gimmick
# Puppet Humpty Dumpty, Satellarknight Vega and Widget Kid Special Summon from the hand; Psychic Emperor gains 500 for each
# Psychic monster in your GY (mandatory, no check: `need := false`); Ryu-Kishin Clown changes the battle position of a
# face-up monster (mandatory; it can target itself, so it always has a target).
SUMMONED = r"(When|If) this card is (Normal or Special |Special |)Summoned(?::|,) "


def summoned(m: re.Match) -> str:
    """The `TrigWhen.spSummoned` of a text starting with SUMMONED."""
    return {"Normal or Special ": "(.spSummoned true false)", "Special ": "(.spSummoned false false)",
            "": "(.spSummoned true true)"}[m[2]]


MONSTER_TRIGGER_TEMPLATES += [
    (SUMMONED + r"Draw (\d+) cards?\.", lambda m: trig(summoned(m), f".draw {m[3]}")),
    (SUMMONED + r"Inflict (\d+) damage to your opponent\.", lambda m: trig(summoned(m), f".damage {m[3]} 0")),
    (SUMMONED + r"[Yy]ou can inflict (\d+) damage to your opponent\.",
     lambda m: trig(summoned(m), f".damage {m[3]} 0", optional=True, can_miss=when_can_miss(m))),
    (SUMMONED + r'[Yy]ou can add 1 "([^"]+)" from your Deck to your hand\.',
     lambda m: trig(summoned(m), f".search {name_filter(m[3])} false", optional=True, can_miss=when_can_miss(m))),
    (SUMMONED + rf"[Yy]ou can add 1 (?:Level (\d+) (or lower )?)?{SEARCH_WHO}(?: with (\d+) or less (ATK|DEF))? "
     rf"from your Deck to your hand{EXCEPT}\.",
     lambda m: trig(summoned(m), ".search " + search_filter(
         m[5], m[6], **(stat_limit(m[7], m[8]) if m[7] else {}),
         **(({"maxLevel": m[3]} if m[4] else level_is(m[3])) if m[3] else {}), **excepts(m)) + " false",
         optional=True, can_miss=when_can_miss(m))),
    # Sending a card from the Deck to the GY (`TrigEffect.dump`): Armageddon Knight ("Summoned": Normal, Flip or Special
    # Summoned, a DARK monster), Dragunity Tribus (a Level 3 or lower Dragon monster), Darklord Ukoback, Satellarknight
    # Unukalhai; the scripts need a matching card in the Deck to activate and choose it at resolution.
    (SUMMONED + rf"[Yy]ou can send 1 (?:Level (\d+) (or lower )?)?{SEARCH_WHO} from your Deck to the "
     rf"(?:GY|Graveyard){EXCEPT}\.",
     lambda m: trig(summoned(m), ".dump " + search_filter(m[5], m[6], **level_upto(m[3], m[4]), **excepts(m)),
                    optional=True, can_miss=when_can_miss(m))),
    (SUMMONED + r'[Yy]ou can Special Summon 1 "([^"]+)" from your hand\.',
     lambda m: trig(summoned(m), f".summonCard .hand {name_filter(m[3])} none", optional=True,
                    can_miss=when_can_miss(m))),
    (SUMMONED + rf"[Yy]ou can Special Summon 1 (?:Level (\d+) (or lower )?)?{MON_WHO}monster from your hand"
     rf"(?: in (?:face-up )?(Defense) Position)?{EXCEPT}\.",
     lambda m: trig(summoned(m), ".summonCard .hand " + card_filter(
         m[5], **(({"maxLevel": m[3]} if m[4] else level_is(m[3])) if m[3] else {}), **excepts(m))
         + f" {summon_pos(m[6])}", optional=True, can_miss=when_can_miss(m))),
    (SUMMONED + r"[Gg]ain (\d+) (?:LP|Life Points) for each (.+)\.",
     lambda m: trig(summoned(m), tally(m[3], m[4], gain=True, need=False))),
    # Karakuri Strategist mdl 248 "Nishipachi": a face-down monster too (`Duel.ChangePosition` with
    # POS_FACEUP_ATTACK for it)
    (SUMMONED + r"select 1 monster on the field, and change its battle position\.",
     lambda m: trig(summoned(m), ".repos true true { atk := true, dfn := true, down := some true }")),
    (SUMMONED + r"Target 1 face-up monster on the field; change its battle position\.",
     lambda m: trig(summoned(m), ".repos true true { atk := true, dfn := true }")),
]
# "If this card is Flip Summoned: ..." (`TrigWhen.flipSummoned`): EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_F on
# EVENT_FLIP_SUMMON_SUCCESS, mandatory and only on a Flip Summon (not when the card is flipped by an attack or an
# effect). Des Lacooda (draw), Stealth Bird (1000 damage), Swarm of Scarabs and Medusa Worm (a monster your opponent
# controls), Swarm of Locusts (a Spell/Trap your opponent controls); all of them with the self-set ignition effect
# (SELF_SET). The scripts activate the destroying ones with no target too (`chk==0` returns true); the model needs one.
FLIP_SUMMONED = r"(?:When|If) this card is Flip Summoned(?::|,) "
MONSTER_TRIGGER_TEMPLATES += [
    (FLIP_SUMMONED + r"Draw (\d+) cards?\.", lambda m: trig(".flipSummoned", f".draw {m[1]}")),
    (FLIP_SUMMONED + r"Inflict (\d+) damage to your opponent\.", lambda m: trig(".flipSummoned", f".damage {m[1]} 0")),
    (FLIP_SUMMONED + r"Target 1 monster your opponent controls; destroy (?:it|that target)\.",
     lambda m: trig(".flipSummoned", ".destroyMonster { side := some .opp, faceDown := true }")),
    (FLIP_SUMMONED + r"Target 1 (Spell/Trap)(?: Card)? (your opponent controls); destroy (?:it|that target)\.",
     lambda m: trig(".flipSummoned", destroy_target(None, m[1], m[2], trigger=True))),
    # Guardian Sphinx
    (FLIP_SUMMONED + r"Return all monsters your opponent controls to the hand\.",
     lambda m: trig(".flipSummoned", sweep_back("mine := false", MONSTERS_ONLY))),
]
# Several targets in the GY banished together (GRAVES, `GraveTo.banish`): "target up to 2 cards in your opponent's GY;
# banish them", "Target up to 5 cards in any GY(s); banish them." The scripts select 1 to N of them
# (`SelectTarget(...,1,N,nil)`), so one target is enough. Soul Release, Gravedigger Ghoul, Magical Musket - Dancing
# Needle (Spells and Traps: SPELL_TEMPLATES), Night's End Sorcerer (a trigger, BIG_DOES) and Ally of Justice Cycle
# Reader (from the hand).
TRAP_TEMPLATES += [
    # "Remove from play 1 card from your opponent's Graveyard." (Disappear, the old wording: its script targets it)
    (r"Remove from play 1 " + GRAVE_WHAT + r" from your opponent's Graveyard\.",
     lambda m: (".free", f".banishGrave {grave_filter(m[1])}")),
]
HAND_TRAP_TEMPLATES += [
    (r"\(Quick Effect\): You can discard this card to the (?:GY|Graveyard), then " + GRAVES_PICK,
     lambda m: (".free", graves_effect(m))),
]
# Any timing of TRIG_WHEN with any effect of TRIG_DOES, for the combinations no template above has (these come last,
# so the templates above win): a search, a Special Summon from the hand and/or the Deck, a send from the Deck to the
# GY, a draw, damage or an LP gain, all `TrigEffect.safe`. "You can ..." is optional, and a "When ...: You can" one
# can miss the timing (`when_can_miss`); FLIP effects cannot. The old wording ends the timing with a comma ("When
# this card is destroyed by battle and sent to the Graveyard, you can add ..."). Berfomet, Sonic Bird ("Ritual
# Spell", `c:GetType()==0x82`) and Poki Draco search on a Normal (or Flip) Summon; Birdface, Key Mouse and Rai-Mei
# (optional), Scarr, Scout of Dark World and Violet Witch (mandatory, no check: `chk==0` returns true, the model needs
# a card to add) when destroyed by battle; Gem-Turtle (optional) and Machina Defender (mandatory, no check) are FLIP;
# Blue Dragon Summoner searches when sent from the field to the GY (EFFECT_FLAG_DELAY). Moonlit Papillon and Naturia
# Cliff (in Attack Position, POS_FACEUP_ATTACK) Special Summon from the Deck when sent from the field to the GY,
# Vampiric Orchis from the hand on a Normal Summon, Chaos-End Master from the Deck when it destroys a monster by
# battle (EFFECT_TYPE_FIELD on EVENT_BATTLE_DESTROYED with `tc:GetReasonCard()==e:GetHandler()`, range
# LOCATION_MZONE: it must still be on the field, as `State.destroying` has it). The comma after "destroys an
# opponent's monster by battle" only before "you can": Masked Chopper ("..., inflict 2000 damage") has no
# `aux.bdocon` and also inflicts it when it is destroyed in the same battle, which the model does not have.
MATERIAL_WHO = rf"(?P<mw>{ATTR_RE}|{RACES_RE}|\"[^\"]+\")"
TRIG_WHEN = [
    (r"FLIP: ", lambda m: ".flip"),
    # Fortune Lady Water: `TrigCond.control`, face-up "Fortune Lady" monsters with another name (`not c:IsCode(...)`)
    (r'(?P<wi>If) this card is Special Summoned while you control a (?P<cs>"[^"]+") monster except (?P<ce>"[^"]+"): ',
     lambda m: ("(.spSummoned false false)",
                f"(.control {card_filter(m['cs'], **{'except': '[' + name_zh(m['ce']) + ']'})})")),
    (r"(?P<wi>When|If) this card is Normal Summoned(?::|,) ", lambda m: "(.summoned false)"),
    # only for a monster that needs a Tribute (`classify_monster`); Cyber Prima's script is EVENT_SUMMON_SUCCESS with
    # `IsSummonType(SUMMON_TYPE_ADVANCE)`
    (r"(?P<wi>When|If) this card is (?P<ts>Tribute) Summoned(?::|,) ", lambda m: "(.summoned false)"),
    # "When this card is Tribute Summoned by Tributing a Dragon monster:" (`TrigWhen.raised`): EFFECT_MATERIAL_CHECK
    # looks for a match among the Tributes (`c:GetMaterial():IsExists(...)`, one is enough). Tiger Dragon, Genex Army,
    # Armoroid.
    (rf"(?P<wi>When|If) this card is Tribute Summoned by Tributing (?:a|at least 1) {MATERIAL_WHO} monster(?::|,) ",
     lambda m: f"(.raised {strict_filter(m['mw'])})"),
    # Swift Birdman Joe
    (rf"(?P<wi>If) you Tribute Summon this card by Tributing an? {MATERIAL_WHO} monster, ",
     lambda m: f"(.raised {strict_filter(m['mw'])})"),
    (r"(?P<wi>When|If) this card is Normal (?:Summoned )?or Flip Summoned(?::|,) ", lambda m: "(.summoned true)"),
    # "When this card is Normal Summoned or flipped face-up:" (`TrigWhen.summonedOrFlip`): EVENT_SUMMON_SUCCESS and
    # EVENT_FLIP (a Flip Summon, an attack or an effect flips it). Most Spirit monsters, Spellbook Magician of Prophecy.
    (r"(?P<wi>When|If) this card is Normal Summoned or flipped face-up(?::|,) ", lambda m: ".summonedOrFlip"),
    (r"(?P<wi>When|If) this card is (?P<sk>Normal or Special |Special |)Summoned(?::|,) ",
     lambda m: {"Normal or Special ": "(.spSummoned true false)", "Special ": "(.spSummoned false false)",
                "": "(.spSummoned true true)"}[m["sk"]]),
    # Fallen of Albaz (`TrigCond.noDamage`: `GetCurrentPhase()&(PHASE_DAMAGE+PHASE_DAMAGE_CAL)==0`)
    (r"(?P<wi>When|If) this card is Normal or Special Summoned \(except during the Damage Step\)(?::|,) ",
     lambda m: ("(.spSummoned true false)", ".noDamage")),
    # "When this card is Synchro Summoned:" (`TrigWhen.summonedBy`): EVENT_SPSUMMON_SUCCESS with
    # `IsSummonType(SUMMON_TYPE_SYNCHRO)`. Not a revival, not a Special Summon that is not treated as a Fusion Summon.
    (r"(?P<wi>When|If) this card is (?P<by>Fusion|Ritual|Synchro|Xyz|Link) Summoned(?::|,) ",
     lambda m: f"(.summonedBy .{m['by'].lower()})"),
    # By its own summon procedure: `GetSummonType()==SUMMON_TYPE_SPECIAL+SUMMON_VALUE_SELF`. Scrap Breaker
    (r"(?P<wi>When|If) this card is Special Summoned this way(?::|,) ", lambda m: "(.summonedBy .proc)"),
    (r"(?P<wi>When|If) this card is Flip Summoned(?::|,) ", lambda m: ".flipSummoned"),
    (r"(?P<wi>When|If) this card is destroyed by battle and sent to the (?:GY|Graveyard)(?::|,) ",
     lambda m: ".battleDestroyed"),
    # "When this card you control is destroyed by battle with an opponent's attacking monster and sent to your
    # Graveyard:" (Arnis, the Empowered Warrior, Red Sparrow Summoner): EVENT_BATTLE_DESTROYED in the GY with
    # `Duel.GetAttacker():IsControler(1-tp)`, a timing with an activation condition (`TrigCond.attacked`; see the
    # simplification about it in YuGiOh/Basic.lean).
    (r"(?P<wi>When|If) this card you control is destroyed by battle with an opponent's attacking monster and sent "
     r"to your (?:GY|Graveyard)(?::|,) ", lambda m: (".battleDestroyed", ".attacked")),
    (r"(?P<wi>When|If) this card is sent from the field to the (?:GY|Graveyard)(?::|,) ", lambda m: ".toGrave"),
    # "If this card is sent to the GY as Synchro Material:" and the like (`TrigWhen.material`): EVENT_BE_MATERIAL,
    # raised when the Summon succeeds, with `IsLocation(LOCATION_GRAVE)` and `r==REASON_SYNCHRO` (REASON_LINK), and
    # `GetReasonCard()` for "of a LIGHT Synchro Monster", "of a Dragon-Type monster", "of a "Nitro" Synchro Monster"
    # (Nitro Synchron: the script checks `IsCode(18013090)`, the only one). "If ...: You can" cannot miss the timing:
    # two scripts have no EFFECT_FLAG_DELAY (Vylon Cube, Fleur Synchron), which makes no difference when the Summon
    # succeeds last.
    (r"(?P<wi>If) this card is (?:sent to the (?:GY|Graveyard) (?:as (?:a )?Synchro Material(?: Monster)?(?: for a "
     r"Synchro Summon)?|for a Synchro Summon)|used for a Synchro Summon and sent to the (?:GY|Graveyard))(?::|,) ",
     lambda m: "(.material .synchro {})"),
    # Shiranui Smith: `IsPreviousLocation(LOCATION_ONFIELD)`
    (r"(?P<wi>If) this card is sent from the field to the (?:GY|Graveyard) as (?:a )?Synchro Material: ",
     lambda m: "(.material .synchro {})"),
    (rf"(?P<wi>If) this card is sent to the (?:GY|Graveyard) for the Synchro Summon of a {MATERIAL_WHO} "
     r"(?:Synchro Monster|monster)(?::|,) ", lambda m: f"(.material .synchro {strict_filter(m['mw'])})"),
    (r"(?P<wi>If) this card is sent to the (?:GY|Graveyard) as Link Material: ", lambda m: "(.material .link {})"),
    # The same event for a Tribute Summon (`r==REASON_SUMMON`, the Summoned monster face-up): Skull Knight #2
    # (mandatory), Steelswarm Caller (optional, no EFFECT_FLAG_DELAY).
    (rf"(?P<wi>If) you Tribute Summon a {MATERIAL_WHO} monster by Tributing this monster, ",
     lambda m: f"(.material .tribute {strict_filter(m['mw'])})"),
    (rf"(?P<wi>When) a {MATERIAL_WHO} monster is Tribute Summoned face-up by Tributing this card: ",
     lambda m: f"(.material .tribute {strict_filter(m['mw'])})"),
    # "If this card on the field is Tributed:" (`TrigWhen.tributed`): EVENT_RELEASE with `IsPreviousLocation` of the
    # field, for a Tribute Summon or Set, a Ritual Summon or a cost. Not "If this card is Tributed:" (Charging Gaia the
    # Fierce Knight): that one also activates when it is Tributed from the hand for a Ritual Summon.
    (r"(?P<wi>If) this card (?:on the field|in the Monster Zone) is Tributed: ", lambda m: ".tributed"),
    # "If this card on the field is destroyed (by card effect) and sent to the GY:" (`TrigWhen.destroyed _ true`): the
    # scripts check `IsReason(REASON_DESTROY)` (with REASON_EFFECT, `bit.band(r,0x41)==0x41`) and
    # `IsPreviousLocation(LOCATION_ONFIELD)` on EVENT_TO_GRAVE (Mystic Potato, Mermail Abysslinde, XX-Saber Garsem,
    # Darksea Float). Without "on the field" (`TrigWhen.destroyed _ false`) they only check the reason (Babycerasaurus,
    # Necro Fleur, Gusto Squirro, Panzer Dragon), so they also activate when their Summon is negated and they are
    # destroyed (a negated Summon is not on the field: `previous.location = 0`; `TrigEvent.negated`). Not without
    # "and sent to the GY": T.G. Power Gladiator's is EVENT_LEAVE_FIELD and "If this card is destroyed:" is
    # EVENT_DESTROYED, which also activate when it is destroyed and banished (Bottomless Trap Hole), a banish to the
    # model. Not "by battle or card effect" (Apprentice Piper, Jigabyte: `IsReason(REASON_BATTLE+REASON_EFFECT)`, not
    # by the rules).
    (r"(?P<wi>When|If) this card (?P<on>on the field )?is destroyed(?P<by> by (?:a )?card effect|)"
     r" and sent to the (?:GY|Graveyard)(?::|,) ",
     lambda m: f"(.destroyed {'true' if m['by'] else 'false'} {'true' if m['on'] else 'false'})"),
    # Millennium Scorpion: EFFECT_TYPE_FIELD on EVENT_BATTLE_DESTROYED with `c:GetReasonCard()==e:GetHandler()`
    (r"(?P<wi>Each time) this card destroys 1 monster on your opponent's side of the field by battle and sends it to "
     r"the (?:GY|Graveyard), ", lambda m: "(.destroysByBattle true)"),
    (r"(?P<wi>When|If) this card destroys (?:a|an opponent's) monster by battle(?P<tg> and sends it to the "
     r"(?:GY|Graveyard))?(?:: |, (?=you can|your opponent cannot|Special Summon 1 \"|draw \d))",
     lambda m: f"(.destroysByBattle {'true' if m['tg'] else 'false'})"),
    (r"(?P<wi>When|If|Each time) this card inflicts [Bb]attle [Dd]amage to your opponent(?:'s Life Points)?"
     r"(?P<dir> by a direct attack)?(?::|,) ",
     lambda m: f"(.battleDamage {'true' if m['dir'] else 'false'})"),
    # The battle triggers (`TrigWhen.clash`) with an effect of TRIG_DOES, all mandatory. Amazoness Sage: attacked and
    # `IsRelateToBattle` (`TrigCond.standing`); Chainsaw Insect: `aux.dsercon`, a direct attack too;
    # Marshmallon: attacked and `GetBattlePosition` face-down (`TrigCond.hidden`).
    (r"At the end of the Damage Step, if this card attacked and is still on the field: ",
     lambda m: ("(.clash .stop (some true))", ".standing")),
    (r"If this card battled, at the end of the Damage Step: ", lambda m: "(.clash .stop none)"),
    # Sky Striker Ace - Azalea: EVENT_BATTLE_START, `Duel` asks only for a monster of the opponent (FOE_THERE)
    (r"(?P<co>Once per turn), at the start of the Damage Step, if this card battles an opponent's monster: ",
     lambda m: ("(.clash .start none)", FOE_THERE)),
    # Red Dragon Archfiend/Assault Mode: EVENT_BATTLED, a direct attack too
    (r"After damage calculation, if this card attacked: ", lambda m: "(.clash .after (some true))"),
    # Sky Striker Ace - Hayate: EVENT_BATTLED, a direct attack too
    (r"After damage calculation, if this card battled: ", lambda m: "(.clash .after none)"),
    # Red Dragon Archfiend: `Duel.GetAttackTarget() and not Duel.GetAttackTarget():IsAttackPos()`
    (r"After damage calculation, if this card attacked an opponent's Defense Position monster: ",
     lambda m: ("(.clash .after (some true))", "(.foe [.defense, .faceDown] {})")),
    (r"After damage calculation, if this card was attacked, and was face-down at the start of the Damage Step: ",
     lambda m: ("(.clash .after (some false))", ".hidden")),
    # Inferno Hammer's old text (`aux.bdogcon`, as "destroys an opponent's monster by battle and sends it to the GY")
    (r"(?P<wi>When) this card destroys your opponent's monster and sends it to the Graveyard as a result of battle, "
     r"(?=you can)", lambda m: "(.destroysByBattle true)"),
    # Gonogo: `aux.dsercon` and the opponent's monster (`GetBattleTarget`) still in the battle (`HideWho.foe`)
    (r"At the end of the Damage Step, if this card battled an opponent's monster: ", lambda m: "(.clash .stop none)"),
    # "by battle with a monster" (`TrigWhen.clashDamage`): not a direct attack (`Duel.GetAttackTarget()~=nil`)
    (r"(?P<wi>When|If) this card inflicts battle damage to your opponent by battle with a monster(?::|,) ",
     lambda m: ".clashDamage"),
    # "If this card is Special Summoned from the GY:" (`TrigWhen.born`, `Monster.sp`): EVENT_SPSUMMON_SUCCESS with
    # `IsPreviousLocation(LOCATION_GRAVE)`. Soul Scissors, Lyrilusc - Turquoise Warbler, Guard Ghost
    (r"(?P<wi>When|If) this card is Special Summoned from (?:your |the )(?P<bo>GY|Graveyard|hand|Extra Deck): ",
     lambda m: f"(.born .{ {'hand': 'hand', 'Extra Deck': 'extra'}.get(m['bo'], 'grave')})"),
    # Fossil Dyna Pachycephalo, Evoltile Lagosucho: EVENT_FLIP, no Flip monster (`notFlip`)
    (r"(?P<wi>When|If) this card is flipped face-up(?::|,) ", lambda m: ".flip"),
    # Moon Gardna: a monster of the opponent (a face-down one too) in the target function
    (r"(?P<wi>When|If) this card is Normal or Special Summoned and your opponent controls a monster: ",
     lambda m: ("(.spSummoned true false)", ".oppHas")),
    # Stardust Assault Warrior: `not Duel.IsExistingMatchingCard(nil,tp,LOCATION_MZONE,0,1,e:GetHandler())`
    (r"(?P<wi>When|If) this card is Synchro Summoned while you control no other monsters: ",
     lambda m: ("(.summonedBy .synchro)", ".alone")),
    # Blackwing - Tornado the Reverse Wind: `IsSummonType(SUMMON_TYPE_SPECIAL)`, also face-down
    (r"(?P<wi>When|If) this card is Normal Summoned while your opponent controls a Special Summoned monster: ",
     lambda m: ("(.summoned false)", f"(.field {born_filter(side='some .opp')})")),
    # Lunalight Leo Dancer: EVENT_DAMAGE_STEP_END with `aux.dsercon` (also when this card has left the field),
    # `Duel.GetAttacker()==e:GetHandler()` and an attack target (`TrigCond.hunted`)
    (r"(?P<co>Once per turn), at the end of the Damage Step, if this card attacked a monster: ",
     lambda m: ("(.clash .stop (some true))", ".hunted")),
]


def born_filter(**extra: str) -> str:
    """The `MonsterFilter` of "Special Summoned monster" where the scripts only look at how it was Summoned
    (`IsSummonType(SUMMON_TYPE_SPECIAL)`, `MonsterFilter.came`): a face-down one too."""
    return lean_filter(None, **extra, came=".special", faceDown="true")


TRIG_WHO = rf"(?P<who>(?:{ATTR_RE} )?(?:{RACES_RE})?{SERIES_RE}) ?"
TRIG_LEVEL = r"(?:Level (?P<lv>\d+) (?P<lo>or lower |or higher )?)?"
# "with 2500 ATK" (Archfiend's Origin: `IsAttack(2500)`)
# "with 1500 ATK/200 DEF", "with 2500 ATK and DEF", "with 200 DEF" (Flamvell Baboon: `IsDefense(200)`,
# `CardFilter.minDef`)
TRIG_STAT = (r"(?: with (?:(?P<sv>\d+) or less (?P<st>ATK|DEF)|(?P<se>\d+) ATK(?P<sb>(?: and |/)(?:(?P<sd>\d+) )?DEF)?|"
             r"(?P<sf>\d+) DEF))?")
TRIG_POS = rf"(?:,? in (?P<pos>{SUM_POS}) Position)?"


def trig_extra(m: re.Match) -> dict:
    """The Level, ATK/DEF and "except" fields of a TRIG_DOES match."""
    lv, lo = m["lv"], m["lo"]
    extra = ({"maxLevel": lv} if lo == "or lower " else {"minLevel": lv} if lo else level_is(lv)) if lv else {}
    if m.groupdict().get("sv"):
        extra |= stat_limit(m["sv"], m["st"])
    if m.groupdict().get("se"):
        extra |= {"maxAtk": f"some {m['se']}"} | ({"minAtk": f"some {m['se']}"} if m["se"] != "0" else {})
    if d := m.groupdict().get("sf") or m.groupdict().get("sb") and (m["sd"] or m["se"]):
        extra |= {"maxDef": f"some {d}"} | ({"minDef": d} if d != "0" else {})
    return extra | excepts(m)


# What only affects a later turn (`TrigEffect.later`): the effect activates and resolves, and nothing changes in the
# turn the model covers. Yata-Garasu, Great Long Nose, Hino-Kagu-Tsuchi (battle damage), Maharaghi (Normal Summoned or
# flipped face-up); all mandatory, and their scripts activate them with no check.
LATER = "|".join((
    r"Skip the Draw Phase of their next turn", r"your opponent skips their next Battle Phase",
    r"They discard their entire hand during the Draw Phase of the next turn, before the turn player draws",
    r"look at 1 card on the top of your Deck during your next Draw Phase \(before you draw\), and return the card to "
    r"the top or the bottom of your Deck",
    # Sage of Silence, Sage of Stillness (battle destruction)
    r"your opponent cannot activate (?:Spell|Trap) Cards during the next turn"))


# "It gains 200 ATK." and the like (`TrigEffect.grow`, `Grow`): EFFECT_UPDATE_ATTACK on the card itself while it is
# face-up on the field (`IsRelateToEffect` and `IsFaceup` at resolution), with RESETS_STANDARD+RESET_DISABLE: it is lost
# when the card's effects are negated (`Monster.own`). Slate Warrior's has EFFECT_FLAG_CANNOT_DISABLE instead (and a
# second effect the model does not have). Magna Drago, Worm Dimikles (FLIP, ATK and DEF), Ultimate Baseball Homerun King
# (optional), Zombyra the Dark (loses 200), Ape Fighter (what its End Phase clause changes is after this turn).
GROW = (r"(?P<opt>[Ii]t|[Tt]his card|[Yy]ou can make this card|[Yy]ou can have this card) (?P<gd>gain|lose)s? "
        rf"(?P<gn>\d+) ATK(?P<gf>(?: and |/)DEF)?{IN_TURN}\."
        r"(?: If this card does not attack during your turn, the ATK gained from this effect returns to 0 during the "
        r"End Phase of that turn\.)?")


def grow_effect(m: re.Match) -> str:
    """The `TrigEffect.grow` of a GROW match."""
    return ".grow { " + ("up := false, " if m["gd"] == "lose" else "") + f"n := {m['gn']}" + \
        (", dfn := true" if m["gf"] else "") + " }"


# "Target 1 face-up monster on the field; it loses 800 ATK." (`TrigEffect.pump`): the target must be face-up when chosen
# (`Card.IsFaceup`, also where the text does not say so) and at resolution. Dark Jeroid (when Summoned in any way,
# mandatory), Celestial Wolf Lord, Blue Sirius (destroyed on the field, mandatory; both scripts need a target),
# Satellarknight Rigel (optional, a "tellarknight" monster; it is sent to the GY during the End Phase, after the turn
# the model covers).
PUMP_TRIG = (rf'(?P<opt>[Yy]ou can target|[Tt]arget) 1 (?:face-up )?(?P<pw>{ATTR_RE}|{RACES_OR_RE}|"[^"]+"|) ?monster '
             r"(?P<pa>on the field|you control|your opponent controls); (?:it|that target|that monster) "
             r"(?P<pd>gain|lose)s "
             rf"(?P<pn>\d+) ATK(?P<pf>/DEF)?{IN_TURN}(?:, but send it to the (?:GY|Graveyard) during the End Phase)?\.")


def pump_trig(m: re.Match) -> str:
    """The `TrigEffect.pump` of a PUMP_TRIG match."""
    side = {"you control": {"side": "some .mine"}, "your opponent controls": {"side": "some .opp"}}.get(m["pa"], {})
    s = re.fullmatch(r'"([^"]+)"', m["pw"])
    if s:
        side["series"] = series_monsters(s[1]).removeprefix("{ series := ").removesuffix(" }")
    f = lean_filter(None if s else m["pw"] or None, **side)
    return ".pump { " + (f"f := {f}, " if f != "{}" else "") + ("up := false, " if m["pd"] == "lose" else "") + \
        f"n := {m['pn']}" + (", dfn := true" if m["pf"] else "") + " }"


TRIG_DOES = [
    # Darkblaze Dragon (see Batteryman 9-Volt in FOLLOWS)
    (r"(?P<opt>[Ii]ts) ATK/DEF become double its original ATK and DEF\.",
     lambda m: ".setStat { who := .me, val := .orig 2, dfn := true, own := true }"),
    # Taking control of a target (`TrigEffect.control`), checked again on resolution: a face-down one
    # (`TakeIf.faceDown`, Ally of Justice Enemy Catcher), one with 0 ATK (`TakeIf.noAtk`, Reptilianne Viper).
    (r"(?P<opt>[Yy]ou can) target 1 face-down Defense Position monster your opponent controls; take control of that "
     r"target until the End Phase\.", lambda m: ".control { faceDown := true } { only := .faceDown }"),
    (r"(?P<opt>[Yy]ou can) select and take control of 1 face-up monster with 0 ATK your opponent controls\.",
     lambda m: ".control {} { only := .noAtk }"),
    # D.D. Guide (`TrigEffect.giveSelf`): mandatory, if this card is still face-up on resolution
    (r"(?P<opt>give) control of it to your opponent\.", lambda m: ".giveSelf"),
    (rf"(?P<opt>{LATER})\.", lambda m: ".later"),
    # "Your opponent cannot activate ... for the rest of this turn." (`TrigEffect.gag`), all mandatory with no check:
    # Wattgiraffe (battle damage), Whirlwind Weasel and Sonic Jammer (FLIP; until the end of the next turn)
    (rf"(?P<opt>Your) opponent cannot activate {GAG_RE} (?:for the rest of this turn|until the end of (?:this turn|the "
     r"End Phase of the next turn))\.", lambda m: f".gag false true {gag_rec(m['gag'])}"),
    # "For the rest of this turn, you take no battle damage." (`TrigEffect.relief`, EFFECT_AVOID_BATTLE_DAMAGE on the
    # player): Winged Kuriboh. Powered Inzektron (`Relief.me`, only if it is still face-up on the field)
    (r"(?P<opt>For) the rest of this turn, you take no battle damage\.", lambda m: ".relief { avoid := true }"),
    (r"(?P<opt>This) turn, this card cannot be destroyed by battle or by card effects, also you take no damage\.",
     lambda m: ".relief { hurt := some {}, me := some { battle := true, destroy := true } }"),
    # "draw cards until you have 5 cards in your hand." (`TrigEffect.drawTo`): Yamata Dragon, mandatory, the number of
    # cards is counted at resolution.
    (r"(?P<opt>draw) cards until you have (?P<n>\d+) cards in your hand\.", lambda m: f".drawTo {m['n']} false"),
    # "You can draw until you have 2 cards in your hand." (Fabled Ragin): `Duel.IsPlayerCanDraw(tp,2-h)` with `h<2`
    (r"(?P<opt>[Yy]ou can) draw until you have (?P<n>\d+) cards in your hand\.", lambda m: f".drawTo {m['n']} true"),
    (GROW, grow_effect),
    # "It gains ATK equal to the total ATK of all Level 2 or lower monsters you currently control." (`Grow.sum`):
    # `IsFaceup() and IsLevelBelow(2)` (not an Xyz or Link Monster, which has no Level), the sum of `GetAttack()` at
    # resolution. Junk Warrior.
    (r"(?P<opt>It) gains ATK equal to the total ATK of all Level (?P<lv>\d+) or lower monsters you currently control\.",
     lambda m: f".grow {{ sum := some {raise_filter(f'Level {m["lv"]} or lower')} }}"),
    (RAISE, raise_effect),
    (PUMP_TRIG, pump_trig),
    # The old wording of the same (Attack Gainer)
    (r"(?P<opt>select) 1 face-up monster your opponent controls\. The selected opponent's monster loses (?P<n>\d+) ATK "
     r"until the End Phase\.", lambda m: f".pump {{ f := {{ side := some .opp }}, up := false, n := {m['n']} }}"),
    # "That monster gains 800 ATK, ..." after "sent to the GY for the Synchro Summon of ..." (`Grow.mat`: the change is
    # on the Summoned monster, `Pend.sum`): Hyper Synchron. The banishing in the End Phase is after the turn the model
    # covers.
    (r"(?P<opt>That monster) gains (?P<n>\d+) ATK, also banish that face-up monster during the End Phase\.",
     lambda m: f".grow {{ n := {m['n']}, mat := true }}"),
    # "You can make all monsters your opponent currently controls lose 1000 ATK until the end of this turn." (Cyberse
    # White Hat): the script needs a face-up monster of the opponent when it is activated.
    (r"(?P<opt>[Yy]ou can) make all monsters your opponent currently controls lose (?P<n>\d+) ATK until the end of "
     r"this turn\.", lambda m: f".raise {{ mine := false, opp := true, up := false, n := {m['n']}, need := true }}"),
    # ATK changes to a value (`TrigEffect.setStat`, see SET_CH): Meklord Army of Granel (optional, "halve that target's
    # ATK"), Elemental HERO Gaia (mandatory; "this card gains that lost ATK", `SetStat.gain`: EFFECT_UPDATE_ATTACK of
    # the same half), Elemental HERO Great Tornado (mandatory, every face-up monster of the opponent at resolution),
    # Copycat (mandatory; the original values of the target become this card's ATK/DEF, `SetStat.copy`, lost when its
    # effects are negated).
    (rf"(?P<opt>[Yy]ou can target|[Tt]arget) 1 {SET_WHO}; {SET_CH}{SET_TIME}\.", set_one),
    (rf"(?P<opt>Target) 1 {SET_WHO}; until the end of this turn, {SET_CH}, and if it is, this card gains that lost "
     r"ATK\.", lambda m: set_one(m, gain=True)),
    (r"(?P<opt>Halve) the ATK and DEF of all face-up monsters your opponent currently controls\.",
     lambda m: set_stat("(.all false true {} false)", ".half", "ATK/DEF")),
    (rf"(?P<opt>Target) 1 {SET_WHO}; this card's ATK/DEF become equal to that monster's original ATK/DEF\.",
     lambda m: set_stat(set_target(m), "(.orig 1)", "ATK/DEF", own=True, copy=True)),
    # "You can target up to 3 Spells/Traps on the field; destroy them." (`TrigEffect.destroyCards`): XX-Saber Hyunlei,
    # Mobius the Frost Monarch
    (r"(?P<opt>[Yy]ou can) target up to (?P<n>\d) Spells/Traps on the field; destroy (?:them|those targets)\.",
     lambda m: f".destroyCards [{', '.join([field_filter(None, 'Spell/Trap', 'on the field')] * int(m['n']))}] true"),
    # Curse of Dragonfire: a Set Field Spell too (`Duel.IsExistingTarget(nil,tp,LOCATION_FZONE,LOCATION_FZONE,1,nil)`)
    (r"(?P<opt>[Yy]ou can) target 1 Field Spell on the field; destroy it\.",
     lambda m: ".destroyCards [{ monsters := false, card := some { sort := .spell (some .field) } }] false"),
    # Cyber Dragon, the Luminous Mech Dragon (`aux.NegateMonsterFilter`, `Pump.negate`)
    (r"(?P<opt>[Yy]ou can) target 1 face-up monster your opponent controls; negate its effects until the end of this "
     r"turn\.", lambda m: ".pump { f := { side := some .opp, fx := true }, n := 0, negate := true }"),
    # Tiger Dragon: not a Set Field Spell (`c:IsFacedown() and c:GetSequence()~=5`, `FieldFilter.noField`)
    (r"(?P<opt>[Yy]ou can) target up to (?P<n>\d) Set cards in your opponent's Spell & Trap Zone; destroy those "
     r"targets\.",
     lambda m: ".destroyCards [" + ", ".join(["{ monsters := false, side := some .opp, faceUp := false, "
                                              "noField := true }"] * int(m["n"])) + "] true"),
    # "you can destroy 1 card your opponent controls" (Genex Army), "you can select 1 card your opponent controls, and
    # destroy it" (Genex Ally Crusher): the scripts target it (EFFECT_FLAG_CARD_TARGET)
    (r"(?P<opt>you can) (?:destroy 1 card your opponent controls|select 1 card your opponent controls, and destroy "
     r"it)\.",
     lambda m: f".destroyCard {field_filter(None, 'card', 'your opponent controls')}"),
    # Armoroid (`Sweep.ban`), mandatory
    (r"(?P<opt>Banish) all Spells and Traps on the field\.", lambda m: ".sweep { ban := true }"),
    # "Target 1 Synchro Monster your opponent controls; banish that target." (Orient Dragon): mandatory, activated with
    # no target too (the model needs one); the target must still be face-up at resolution (`MonsterFilter.stillOk`).
    (r"(?P<opt>Target) 1 (?P<ty>Fusion|Synchro|Xyz) Monster your opponent controls; banish that target\.",
     lambda m: f".destroyMonster {lean_filter(None, side='some .opp', type='some .' + m['ty'].lower())} true"),
    # LP equal to the battle damage (`TrigEffect.hurtGain`, the scripts' `ev`): only with a battle damage timing.
    # Fushi No Tori, Vampiric Koala.
    (r"(?P<opt>increase your Life Points by an amount equal to the Battle Damage|Gain LP equal to the battle damage "
     r"inflicted)\.", lambda m: ".hurtGain"),
    # "Destroy all other face-up monsters on the field." (`MonsterFilter.others`): Dark Dust Spirit, mandatory; the
    # script activates it with nothing to destroy too, the model does not (`State.selfOk`).
    # Scrap Breaker: mandatory, and it can target itself
    (r'(?P<opt>select) 1 face-up "(?P<scr>[^"]+)" monster you control,? and destroy it\.',
     lambda m: f".destroyMonster {{ series := some {json.dumps(m['scr'])}, side := some .mine }}"),
    # Goka, the Pyre of Malice: "Target 1 FIRE monster you control; destroy that target." Mandatory; it can target
    # itself.
    (rf"(?P<opt>Target) 1 (?P<at>{ATTR_RE}) monster you control; destroy that target\.",
     lambda m: f".destroyMonster {lean_filter(m['at'], side='some .mine')}"),
    # Phosphorage the Elemental Lord
    (r"(?P<opt>[Yy]ou can destroy|Destroy) all monsters your opponent controls\.",
     lambda m: ".destroyMonsters false true {}"),
    (r"(?P<opt>Destroy) all other face-up monsters on the field\.",
     lambda m: ".destroyMonsters true true { others := true }"),
    # Red Dragon Archfiend/Assault Mode (`aux.ExceptThisCard`)
    (r"(?P<opt>Destroy) all other monsters on the field\.",
     lambda m: ".destroyMonsters true true { faceDown := true, others := true }"),
    (r"(?P<opt>Destroy) all Defense Position monsters your opponent controls\.",
     lambda m: ".destroyMonsters false true { faceDown := true, defense := some true }"),
    # Masked HERO Acid
    (r"(?P<opt>Destroy) as many Spells and Traps your opponent controls as possible\.",
     lambda m: ".sweep { mine := false }"),
    # Mandatory sweeps with no check (`chk==0` returns true): Photon Wyvern (`TrigEffect.sweep`), Cyber Prima
    # (`IsType(TYPE_SPELL)` and face-up), Gem-Knight Amethyst (`TrigEffect.bounceSets`: face-down cards in the
    # Spell & Trap Zones).
    (r"(?P<opt>Destroy) all Set cards your opponent controls\.",
     lambda m: ".sweep { mine := false, monsters := true, faceUp := false }"),
    (r"(?P<opt>Destroy) all face-up Spells on the field\.",
     lambda m: ".sweep { faceDown := false, f := { sort := .spell none } }"),
    # "Destroy all Set Spell/Trap Cards your opponent controls." (Fenghuang: `c:IsFacedown()` in LOCATION_SZONE, which
    # has the Field Zone too; Evil HERO Wild Cyclone)
    (r"(?P<opt>Destroy) all Set (?:Spell/Trap Cards|Spells/Traps) your opponent controls\.",
     lambda m: ".sweep { mine := false, faceUp := false }"),
    # "You can target 1 face-up monster your opponent controls; change that target's battle position." (Otohime)
    (r"(?P<opt>[Yy]ou can) target 1 face-up monster your opponent controls; change that target's battle position\.",
     lambda m: ".repos false true { atk := true, dfn := true }"),
    # "select 1 monster your opponent controls and change its battle position." (Changer Synchron, mandatory), "You can
    # target 1 monster on the field; ..." (Blackwing - Oroshi the Squall): `IsCanChangePosition`, and
    # `Duel.ChangePosition` turns a face-down monster to face-up Attack Position.
    (r"(?P<opt>select) 1 monster your opponent controls and change its battle position\.",
     lambda m: ".repos false true { atk := true, dfn := true, down := some true }"),
    (r"(?P<opt>[Yy]ou can) target 1 monster on the field; change (?:that target's|its) battle position\.",
     lambda m: ".repos true true { atk := true, dfn := true, down := some true }"),
    # "you can destroy 1 face-up Spell or Trap Card." (Sinister Sprocket: `Duel.SelectTarget` on either field), "You can
    # target 1 card on the field; destroy it." (Psychic Ace)
    (r"(?P<opt>[Yy]ou can) destroy 1 face-up Spell or Trap Card\.",
     lambda m: ".destroyCard { monsters := false, faceDown := false }"),
    # Donpa and Recon ("Fur Hire"): a face-up card (`Card.IsFaceup`), a Set card (`Card.IsFacedown`)
    # Shiranui Spiritmaster ("your opponent controls")
    (r"(?P<opt>[Yy]ou can) target 1 (?P<fc>face-up |Set |face-down |)card (?P<wh>on the field|your opponent controls); "
     r"destroy (?:it|that target)\.",
     lambda m: f".destroyCard {field_filter(m['fc'], 'card', m['wh'])}"),
    # "you can destroy 1 Spell or Trap Card your opponent controls" (Yamato-no-Kami: `Duel.SelectTarget`)
    (r"(?P<opt>[Yy]ou can) destroy 1 Spell or Trap Card your opponent controls\.",
     lambda m: ".destroyCard { monsters := false, side := some .opp }"),
    # "Target 1 Spell/Trap your opponent controls; destroy that target." (Amazoness Sage, mandatory; Unifrog, "you can")
    (r"(?P<opt>Target|[Yy]ou can target) 1 Spell/Trap your opponent controls; destroy (?:that target|it)\.",
     lambda m: ".destroyCard { monsters := false, side := some .opp }"),
    # Dark Magician Knight: mandatory, and it can always target itself
    (r"(?P<opt>Target) 1 card on the field; destroy that target\.", lambda m: ".destroyCard {}"),
    (r"(?P<opt>Your opponent draws) (?P<n>\d+) cards?\.", lambda m: f".draws 0 {m['n']}"),
    # "The attacking player takes 1000 damage." (Marshmallon): only when this card was attacked
    (r"(?P<opt>The attacking player takes) (?P<n>\d+) damage\.", lambda m: f".damage {m['n']} 0"),
    # "You can add 1 Spirit monster from your Deck to your hand, except "Aratama"." (`SpecCond.spirit`)
    (rf"(?P<opt>[Yy]ou can add) 1 Spirit monster from your Deck to your hand{EXCEPT}\.",
     lambda m: f".search {card_filter(only='some .spirit', **excepts(m))} false"),
    (r"(?P<opt>Return) all Set Spells/Traps on the field to the hand\.", lambda m: ".bounceSets true true"),
    # Byser Shock (Set monsters too), Mist Valley Executor, Stinging Swordsman (`c:GetSequence()<5`: not a Field
    # Spell), Swift Birdman Joe
    (r"(?P<opt>Return) all Set cards on the field to the hand\.",
     lambda m: sweep_back("monsters := true", "faceUp := false")),
    (r"(?P<opt>Return) all face-up Spells and Traps from the field to the hand\.",
     lambda m: sweep_back("faceDown := false")),
    (r"(?P<opt>Return) all face-up cards in your opponent's Spell & Trap Card Zones to the hand\.",
     lambda m: sweep_back("mine := false", "faceDown := false", "noField := true")),
    (r"(?P<opt>[Rr]eturn) all Spell and Trap Cards on the field to the owners' hands\.", lambda m: sweep_back()),
    # Jurrac Meteor
    (r"(?P<opt>Destroy) all cards on the field\.", lambda m: ".sweep { monsters := true }"),
    # "Destroy all Spells and Traps on the field." (Gigantes), "... your opponent controls."
    (r"(?P<opt>Destroy) all (?:Spells and Traps|Spell and Trap Cards) (?P<side>on the field|your opponent controls)\.",
     lambda m: ".sweep {}" if m["side"] == "on the field" else ".sweep { mine := false }"),
    (rf"(?P<opt>[Yy]ou can add|Add|add) 1 {TRIG_LEVEL}{TRIG_WHO}(?P<noun>{NOUN_RE}){TRIG_STAT} from your Deck to "
     rf"your hand{EXCEPT}\.",
     lambda m: f".search {search_filter(m['who'], m['noun'], **trig_extra(m))} false"),
    (r'(?P<opt>[Yy]ou can add|Add|add) 1 "(?P<nm>[^"]+)" from your Deck to your hand\.',
     lambda m: f".search {name_filter(m['nm'])} false"),
    # Oracle of the Sun (`IsCode` with two codes, `CardFilter.orName`)
    (r'(?P<opt>[Yy]ou can add) 1 (?P<nm>"[^"]+") or (?P<nn>"[^"]+") from your Deck to your hand\.',
     lambda m: f".search {{ name := some {name_zh(m['nm'])}, orName := some {name_zh(m['nn'])}, sort := .any }} false"),
    # Synchro Fusionist: `IsSetCard(0x46)`, which is "Polymerization" or "Fusion" in the card data; Diffusion
    # Wave-Motion is in neither
    (r'(?P<opt>you can add) 1 Spell Card from your Deck to your hand with "Polymerization" or "Fusion" in the card '
     r'name, except "Diffusion Wave-Motion"\.',
     lambda m: ".search { series := some \"Polymerization\", orSeries := some \"Fusion\", sort := .spell none } false"),
    (rf"(?P<opt>[Yy]ou can Special Summon|Special Summon) 1 {TRIG_LEVEL}{TRIG_WHO}monster{TRIG_STAT} from your "
     rf"(?P<src>hand or Deck|hand|Deck){TRIG_POS}{EXCEPT}{SUMMON_TAIL}\.",
     lambda m: f".summonCard {summon_from(m, m['src'])} {card_filter(m['who'], **trig_extra(m))} "
               f"{summon_pos(m['pos'])}"),
    # A Tuner (`CardFilter.only`): Cheepcheepcheep (FLIP, `IsType(TYPE_TUNER)`)
    (rf"(?P<opt>[Yy]ou can Special Summon|Special Summon) 1 {TRIG_LEVEL}{TRIG_WHO}Tuner(?: monster)?{TRIG_STAT} from "
     rf"your (?P<src>hand or Deck|hand|Deck){TRIG_POS}{EXCEPT}{SUMMON_TAIL}\.",
     lambda m: f".summonCard {summon_from(m, m['src'])} {card_filter(m['who'], only='some .tuner', **trig_extra(m))} "
               f"{summon_pos(m['pos'])}"),
    # "Then shuffle your Deck." (Skull Knight #2): the order of the Deck does not matter in the model
    (rf'(?P<opt>[Yy]ou can Special Summon|Special Summon) 1 "(?P<nm>[^"]+)" from your '
     rf"(?P<src>hand or Deck|hand|Deck){TRIG_POS}{SUMMON_TAIL}\.(?: Then shuffle your Deck\.)?",
     lambda m: f".summonCard {summon_from(m, m['src'])} {name_filter(m['nm'])} {summon_pos(m['pos'])}"),
    (rf"(?P<opt>[Yy]ou can send|Send|send) 1 {TRIG_LEVEL}{TRIG_WHO}(?P<noun>{NOUN_RE}) from your Deck to the "
     rf"(?:GY|Graveyard){EXCEPT}\.",
     lambda m: f".dump {search_filter(m['who'], m['noun'], **trig_extra(m))}"),
    (r"(?P<opt>[Yy]ou can draw|Draw|draw) (?P<n>\d+) cards?\.", lambda m: f".draw {m['n']}"),
    # "the owner of this card draws 1 card." (Darksea Float, EFFECT_FLAG_PLAYER_TARGET with `tp`): a trigger in the GY
    # is activated by the owner (`Monster.fires`), so this is `.draw`; only after leaving the field.
    (r"(?P<opt>the owner of this card draws) (?P<n>\d+) cards?\.", lambda m: f".draw {m['n']}"),
    # "Send the top 5 cards of your opponent's Deck to the GY." (`TrigEffect.mill`, `Duel.DiscardDeck` with no check:
    # the scripts' `chk==0` returns true): Needle Worm (FLIP), Blood Sucker and Goblin Zombie ("their Deck")
    (r"(?P<opt>[Yy]ou can send|Send|send) the top (?P<n>\d+ cards|card) (?:of|from) "
     r"(?P<deck>your opponent's|their|your) Deck to the (?:GY|Graveyard)\.",
     lambda m: (lambda n: f".mill {n} 0" if m["deck"] == "your" else f".mill 0 {n}")(
         1 if m["n"] == "card" else m["n"].split()[0])),
    (r"(?P<opt>[Yy]ou can inflict|Inflict|inflict) (?P<n>\d+) (?:points of )?damage to your opponent"
     r"(?:'s Life Points)?\.", lambda m: f".damage {m['n']} 0"),
    (r"(?P<opt>[Yy]ou can gain|Gain|gain) (?P<n>\d+) (?:LP|Life Points)\.", lambda m: f".gainLP {m['n']}"),
    # "You can Special Summon any number of "Hyenas" from your Deck." (`TrigEffect.swarm`): the scripts select 1 to `ft`
    # (the free Main Monster Zones) copies and check a free zone and a copy before activating. Hyena and Assault Dog
    # (destroyed by battle), Hero Kid (Special Summoned), Don Turtle (from the hand on a Normal or Flip Summon), D-Boyz
    # (FLIP, POS_FACEUP_ATTACK, then 1000 damage to yourself for each one Special Summoned).
    (r'(?P<opt>[Yy]ou can Special Summon) any number of "(?P<nm>[^"]+)"(?:\(s\))? from your (?P<src>Deck|hand)'
     r"(?: in (?P<pos>Attack) Position)?(?:, then you take (?P<hurt>\d+) damage for each monster Special Summoned by "
     r"this effect)?\.",
     lambda m: swarm(m["nm"], m["src"], m["pos"], hurt=m["hurt"])),
    # "Special Summon 2 ... monsters with different names from your Deck" (`Swarm.least`, `Swarm.apart`): the scripts
    # need that many free zones and names (`g:GetClassCount(Card.GetCode)>=2`, `aux.dncheck`). Krawler Axon,
    # Colonel on C-String (from the hand), Time Thief Regulator.
    (rf"(?P<opt>[Yy]ou can Special Summon|Special Summon) (?P<upto>up to )?(?P<n>[2-5]) {TRIG_LEVEL}{TRIG_WHO}monsters "
     rf"with different names from your (?P<src>Deck|hand){TRIG_POS}{EXCEPT}\.",
     lambda m: swarm_apart(m)),
    # Mandatory, no check (`chk==0` returns true): inflict damage (Giant Germ) or gain LP (Nimble Momonga), then if
    # there is a free zone and a copy in the Deck, `Duel.SelectYesNo` and select 1 to `ft` (`Swarm.opt`).
    (r'(?P<opt>Inflict (?P<burn>\d+) damage to your opponent|Gain (?P<heal>\d+) LP), then you can Special Summon any '
     r'number of "(?P<nm>[^"]+)" from your (?P<src>Deck) in (?P<pos>face-up Attack|face-down Defense) Position\.',
     lambda m: swarm(m["nm"], m["src"], m["pos"], opt=True, burn=m["burn"], heal=m["heal"])),
    # "this card's ATK becomes 3000 until the End Phase of this turn." (Sea Dragon Lord Gishilnodon:
    # EFFECT_SET_ATTACK_FINAL, `SetStat.own`)
    (r"(?P<opt>this card's ATK becomes) (?P<n>\d+) until (?:the End Phase|the end) of this turn\.",
     lambda m: set_stat(".me", f"(.const {m['n']})", own=True)),
    # Endless Decay: `math.ceil(Duel.GetLP(1-tp)/2)`, lost when its effects are negated (RESET_DISABLE)
    (r"(?P<opt>This card's ATK becomes) half the opponent's LP\.", lambda m: set_stat(".me", ".foeLP", own=True)),
    # Fusion Summons (`fuse`): Fallen of Albaz, Kaiki the Unity Star, Destiny HERO - Dystopia
    (r"(?P<opt>[Yy]ou can) Fusion Summon 1 (?P<fu>[^●]+)", lambda m: fuse(m["fu"], trig=True)),
]

# Effects of monsters that make the position bigger (`TrigEffect.units`: their activation spends `Player.effectsLeft`,
# see YuGiOh/TurnBound.lean): returning targets to the hand, adding or Special Summoning a card in the GY, Tokens, a
# monster turned face-down. BIG_DOES has the text after "You can" (or the whole mandatory effect) and the `TrigEffect`;
# it is used for triggers (TRIG_DOES), ignition effects with any cost (IGN_COSTS) and one quick effect.
BIG_FIELD = (r"(?P<bf>face-up |Set |face-down )?(?P<bn>card|monster|Spell/Trap(?: Card)?|Spell or Trap Card) "
             r"(?P<bw>on the field|your opponent controls|you control|on your opponent's side of the field)")
BIG_HAND = r"to (?:the|its|their) (?:owner's |owners' )?hands?"
BIG_WHO = rf"(?:Level (?P<lv>\d+) (?P<lo>or lower |or higher )?)?(?P<who>(?:{ATTR_RE} )?(?:{RACES_RE})?{SERIES_RE}) ?"
BIG_GY = r"(?:GY|Graveyard)"
BIG_NOUN = rf"(?P<noun>{NOUN_RE}|Spell or Trap Card|Tuner(?: monster)?|Ritual Monster){TRIG_STAT}"
BIG_MON = rf"(?P<noun>monster|Normal Monster|Tuner(?: monster)?){TRIG_STAT}"
# "in Attack Position or face-down Defense Position" and "in face-up or face-down Defense Position" keep the first one
# (the model always revives a monster in one Position)
BIG_DFN = (r"(?:(?P<dfn> in (?:face-up (?:Defense Position )?or face-down |face-up |(?P<dwn>face-down ))?Defense "
           r"Position)| in (?:face-up )?Attack Position or face-down Defense Position)?")
# "Special Summon that target, and if you do, it becomes an Effect Monster, and gains its effect.": a Gemini monster
# (`TrigEffect.reborn` with `wake`): Blazewing Butterfly, Black Brutdrago
BIG_WAKE = r"(?P<wake>,? and if you do, it becomes an Effect Monster,? and gains its effects?)?"
BIG_TAIL = (r"(?:, but (?:(?:it|that (?:monster|target)) cannot (?:declare an )?attack(?P<direct> directly)?"
            r"(?P<limit>)(?: this turn)?|"
            r"(?P<neg>its effects are negated|negate its effects|it has its effects negated)|"
            rf"(?P<nsa>{NO_SYNCHRO})|{END_LEAVE}|(?P<out>banish it when it leaves the field))"
            rf"(?:, also (?:{END_LEAVE}|(?P<nsb>{NO_SYNCHRO})))?)?")


def big_field(m: re.Match) -> str:
    """The `FieldFilter` of BIG_FIELD."""
    face = {"face-down ": "Set "}.get(m["bf"], m["bf"])
    noun = "Spell/Trap" if m["bn"].startswith("Spell") else m["bn"]
    where = {"on your opponent's side of the field": "your opponent controls"}.get(m["bw"], m["bw"])
    return field_filter(face, noun, where)


def big_filter(m: re.Match) -> str:
    """The `CardFilter` of BIG_WHO and BIG_NOUN ("Spell or Trap Card", "Tuner" and "Ritual Monster": `CardFilter.only`)
    or BIG_MON."""
    if m["noun"] == "Ritual Monster":
        return card_filter(m["who"], only="some .ritual", **trig_extra(m))
    if m["noun"].startswith("Tuner"):
        return card_filter(m["who"], only="some .tuner", **trig_extra(m))
    # "1 monster in your GY, except a Link Monster" (Cynet Recovery): `not c:IsType(TYPE_LINK)`
    if m.groupdict().get("nl"):
        return card_filter(m["who"], only="some .noLink", **trig_extra(m))
    return search_filter(m["who"], m["noun"].replace("Spell or Trap", "Spell/Trap"), **trig_extra(m))


def big_src(src: str) -> str:
    """"hand or Graveyard" as SUMMON_SRC has it."""
    return src.replace("Graveyard", "GY")


def big_reborn(m: re.Match, f: str, pile: str | None = None, own: bool = True) -> str:
    """The `TrigEffect.reborn` of a text with BIG_DFN and BIG_TAIL."""
    g = m.groupdict()
    if g.get("out"):
        raise Unsupported(m[0])
    lim = summon_limit(m) if "limit" in g else None
    return (f".reborn {f} {'true' if g.get('dfn') else 'false'}" + (" (neg := true)" if g.get("neg") else "")
            + (f" (lim := {lim})" if lim else "") + ("" if own else " (own := false)")
            + (f" (pile := .{pile})" if pile else "") + (" (wake := true)" if g.get("wake") else "")
            + (" (down := true)" if g.get("dwn") else ""))


# Tokens in Defense Position (TOKEN_SPELL has the other order of the words too): Cactus Fighter, Chewbone
BIG_TOKEN = (rf'Special Summon (?P<kn>[1-5]) "(?P<kt>[^"]+? Token)s?" \((?P<kr>{RACE_RE})(?:-Type)?/(?P<ka>{ATTR_RE})/'
             r"Level (?P<kl>\d+)/ATK (?P<kk>\d+)/DEF (?P<kd>\d+)\)(?P<ko> to your opponent's (?:side of the )?field)?"
             r"(?: in Defense Position(?P<kp> to your opponent's (?:side of the )?field)?)?\."
             r"(?P<kx> (?:They|These Tokens|This Token) cannot be Tributed for a Tribute Summon\.)?")


def big_tokens(m: re.Match) -> str:
    """The `TrigEffect.tokens` of BIG_TOKEN."""
    t = token_spec_of(*(m[k] for k in ("kt", "kr", "ka", "kl", "kk", "kd")), bool(m["kx"]))
    return f".tokens {t} {m['kn']}" + (" true" if m["ko"] or m["kp"] else "")


# "target 1 face-up monster on the field; change it to face-down Defense Position." (`TrigEffect.toFaceDown`, `Hide`):
# the scripts' `IsFaceup() and IsCanTurnSet()` (not a Link Monster or a Token), and again `IsFaceup` on resolution.
# "during the End Phase of this turn, change it to face-up Attack Position" (Wind-Up Zenmaister, whose ATK by its
# materials is not in the model yet) is after the part of the turn the model covers. Tsukuyomi, Inferno Hammer, Penguin
# Ninja.
HIDE_AT = r"(?P<ho>on the field|you control|your opponent controls|on your opponent's side of the field)"
HIDE_WHO = rf"(?:face-up )?(?P<hw>{RACES_OR_RE}|) ?(?P<hs>\"[^\"]+\"|) ?monster {HIDE_AT}"
HIDE_TO = r"(?:to|into) face-down Defense Position"
HIDE_TIME = r"(?:, and if you do, during the End Phase of this turn, change it to face-up Attack Position)?"


def hide(who: str = "", f: str = "{}", stuck: bool = False) -> str:
    """The `TrigEffect.toFaceDown` (or `Effect.toFaceDown`) with the `Hide` of these fields."""
    fields = [f"who := {who}"] * bool(who) + [f"f := {f}"] * (f != "{}") + ["stuck := true"] * stuck
    return ".toFaceDown" + (" { " + ", ".join(fields) + " }" if fields else "")


def hide_filter(m: re.Match, **extra: str) -> str:
    """The `MonsterFilter` of HIDE_WHO."""
    if m["hs"]:
        extra["series"] = series_monsters(m["hs"].strip('"')).removeprefix("{ series := ").removesuffix(" }")
    side = {"you control": "some .mine", "on the field": ""}.get(m["ho"], "some .opp")
    return lean_filter(m["hw"] or None, **extra, **({"side": side} if side else {}))


# Ready for Intercepting
TRAP_TEMPLATES += [(rf"Target 1 {HIDE_WHO}; change (?:it|that target) {HIDE_TO}\.",
                    lambda m: (".free", hide(f=hide_filter(m))))]
BIG_DOES = [
    (rf"[Tt]arget 1 {HIDE_WHO}; (?:change|flip) (?:it|that (?:target|(?:face-up )?monster)) {HIDE_TO}{HIDE_TIME}\.",
     lambda m: hide(f=hide_filter(m))),
    (rf"[Ss]elect 1 {HIDE_WHO} and (?:change|flip) it {HIDE_TO}\.", lambda m: hide(f=hide_filter(m))),
    # Red Resonator (`TrigEffect.halfHurt` with `whole := false` and `heal`): `c:GetAttack()>0`, the current ATK, again
    # on resolution
    (r"[Tt]arget 1 face-up monster on the field; gain LP equal to its ATK\.", lambda m: ".halfHurt {} false true"),
    # Tokens (`TrigEffect.tokens`)
    (BIG_TOKEN, big_tokens),
    # "target 1 monster your opponent controls; return that target to the hand." (`TrigEffect.bounce`): Hane-Hane, Gale
    # Lizard, Yaksha, Abyss Soldier. Guardian Statue ("return 1 monster on your opponent's side of the field") is left
    # out: its script checks at resolution that the opponent still controls the target.
    (rf"[Tt]arget 1 {BIG_FIELD}; return (?:it|that target) {BIG_HAND}\.", lambda m: f".bounce {big_field(m)}"),
    (rf"[Ss]elect 1 {BIG_FIELD} and return it {BIG_HAND}\.", lambda m: f".bounce {big_field(m)}"),
    # `Duel.SendtoDeck(tc,nil,SEQ_DECKSHUFFLE,REASON_EFFECT)`
    (rf"[Tt]arget 1 {BIG_FIELD}; shuffle (?:it|that target) into the Deck\.",
     lambda m: f".bounceCards [{big_field(m)}] false true"),
    # "target up to 2 monsters on the field; return those targets to the hand." (`TrigEffect.bounceCards`):
    # Penguin Soldier, Mist Wurm (up to 3 cards the opponent controls)
    (r"[Tt]arget up to (?P<bk>[23]) (?P<bm>cards|monsters|Spells/Traps) (?P<bw>on the field|your opponent controls); "
     rf"return (?:them|those targets) {BIG_HAND}\.",
     lambda m: ".bounceCards [" + ", ".join([field_filter(None, {"cards": "card", "monsters": "monster"}.get(
         m["bm"], "Spell/Trap"), m["bw"])] * int(m["bk"])) + "] true"),
    # A card in the own GY to the hand (`TrigEffect.recover`): Magician of Faith, Constellar Antares, Herald of
    # Creation; a banished one: Laval Lancelord
    (rf"[Tt]arget 1 {BIG_WHO}{BIG_NOUN} in your {BIG_GY}{EXCEPT}; add (?:it|that target) to your hand\.",
     lambda m: f".recover {big_filter(m)}"),
    (rf"[Ss]elect 1 {BIG_WHO}{BIG_NOUN} in your {BIG_GY}{EXCEPT},? and add it to your hand\.",
     lambda m: f".recover {big_filter(m)}"),
    (rf'[Tt]arget 1 "(?P<nm>[^"]+)" in your {BIG_GY}; add (?:it|that target) to your hand\.',
     lambda m: f".recover {name_filter(m['nm'])}"),
    (rf"[Tt]arget 1 of your banished {BIG_WHO}monsters{TRIG_STAT}; add (?:it|that target) to your hand\.",
     lambda m: f".recover {card_filter(m['who'], **trig_extra(m))} .banished"),
    # Several cards in the GY (`TrigEffect.graves`): Night's End Sorcerer
    (GRAVES_PICK, graves_effect),
    # A card from the Deck or the GY to the hand, chosen at resolution (`TrigEffect.search` with `g`): Volcanic Rocket,
    # Beast-Warrior Puma, Prediction Princess Arrowsylph
    (rf"add 1 {BIG_WHO}{BIG_NOUN} from your Deck or {BIG_GY} to your hand{EXCEPT}\.",
     lambda m: f".search {big_filter(m)} false true"),
    (rf'add 1 "(?P<nm>[^"]+)" from your Deck or {BIG_GY} to your hand\.',
     lambda m: f".search {name_filter(m['nm'])} false true"),
    # A monster in the own GY Special Summoned (`TrigEffect.reborn`): Evoltile Gephyro, Fire Ant Ascator, Dragunity
    # Darkspear; a banished one: Laval Cannon, Leviair the Sea Dragon (of either player); in either GY: Colossal Fighter
    (rf"[Tt]arget 1 {BIG_WHO}{BIG_MON} in your {BIG_GY}(?:(?P<nl>, except a Link Monster)|{EXCEPT}); "
     r"Special Summon (?:it|that "
     rf"target|that monster){BIG_DFN}{BIG_WAKE}{BIG_TAIL}\.",
     lambda m: big_reborn(m, big_filter(m))),
    (rf'[Tt]arget 1 "(?P<nm>[^"]+)" in your {BIG_GY}; Special Summon (?:it|that target){BIG_DFN}{BIG_TAIL}\.',
     lambda m: big_reborn(m, name_filter(m["nm"]))),
    (rf"[Ss]elect 1 {BIG_WHO}{BIG_MON} in your {BIG_GY}{EXCEPT},? and Special Summon it"
     rf"{BIG_DFN}{BIG_TAIL}\.",
     lambda m: big_reborn(m, big_filter(m))),
    (rf"select and Special Summon 1 {BIG_WHO}{BIG_MON} from your {BIG_GY}"
     rf"{BIG_DFN}{BIG_TAIL}\.",
     lambda m: big_reborn(m, big_filter(m))),
    (rf"[Tt]arget 1 of your banished {BIG_WHO}monsters{TRIG_STAT}; Special Summon (?:it|that target)"
     rf"{BIG_DFN}{BIG_TAIL}\.",
     lambda m: big_reborn(m, card_filter(m["who"], **trig_extra(m)), "banished")),
    (rf"[Tt]arget 1 banished {BIG_WHO}monster{TRIG_STAT}; Special Summon (?:it|that target){BIG_DFN} to your field"
     rf"{BIG_TAIL}\.",
     lambda m: big_reborn(m, card_filter(m["who"], **trig_extra(m)), "banished", own=False)),
    (rf"[Tt]arget 1 {BIG_WHO}(?P<noun>monster){TRIG_STAT} in either (?:player's )?{BIG_GY}; Special Summon "
     rf"(?:it|that target)(?: to your (?:side of the )?field)?{BIG_DFN}{BIG_TAIL}\.",
     lambda m: big_reborn(m, card_filter(m["who"], **trig_extra(m)), own=False)),
    # From the hand or the GY, chosen at resolution (`TrigEffect.summonCard`): Geargiano Mk-II, Constellar Rasalhague
    (rf"Special Summon 1 {BIG_WHO}{BIG_MON} from your (?P<src>(?:hand|Deck) or {BIG_GY})"
     rf"{TRIG_POS}{EXCEPT}{BIG_TAIL}\.",
     lambda m: f".summonCard {summon_from(m, big_src(m['src']))} {big_filter(m)} "
               f"{summon_pos(m['pos'])}"),
    # Hieratic Seal of the Dragon King: "from your hand, Deck or Graveyard, in face-up Defense Position"
    (rf"Special Summon 1 {BIG_WHO}{BIG_MON}{EXCEPT},? from your (?P<src>hand, Deck,? or {BIG_GY}){TRIG_POS}"
     rf"{BIG_TAIL}\.",
     lambda m: f".summonCard {summon_from(m, big_src(m['src']).replace(', or', ' or'))} {big_filter(m)} "
               f"{summon_pos(m['pos'])}"),
    (rf'Special Summon 1 "(?P<nm>[^"]+)" from your (?P<src>(?:hand|Deck) or {BIG_GY}){TRIG_POS}{BIG_TAIL}\.',
     lambda m: f".summonCard {summon_from(m, big_src(m['src']))} {name_filter(m['nm'])} {summon_pos(m['pos'])}"),
    # Old wordings (their scripts have EFFECT_FLAG_CARD_TARGET): Moja, Elephun, Spirit Caller
    (rf"add 1 {BIG_WHO}{BIG_NOUN} from your {BIG_GY} to your hand\.", lambda m: f".recover {big_filter(m)}"),
    (rf"[Ss]elect 1 of your {BIG_WHO}monsters that is removed from play,? and add it to your hand\.",
     lambda m: f".recover {card_filter(m['who'], **trig_extra(m))} .banished"),
    (rf"Special Summon 1 {BIG_WHO}{BIG_MON} from your {BIG_GY}(?: to your side of the field)?\.",
     lambda m: big_reborn(m, big_filter(m))),
    (rf"[Ss]elect 1 {BIG_WHO}{BIG_MON} in your {BIG_GY}{EXCEPT}\. Special Summon that monster from your {BIG_GY}\.",
     lambda m: big_reborn(m, big_filter(m))),
]


def name_zh(q: str) -> str:
    """The Chinese name (a Lean string) of a card name in quotes; a name that is no card raises `Unsupported`."""
    en = q.strip('"')
    if en not in ZH_BY_EN:
        raise Unsupported(q)
    return json.dumps(ZH_BY_EN[en], ensure_ascii=False)


def ward_who(m: re.Match) -> str:
    """The fields of the `MonsterFilter` of a protected monster (groups "wr", "ws"), with a comma behind each."""
    extra = {}
    if m["ws"]:
        extra["series"] = series_monsters(m["ws"].strip('"')).removeprefix("{ series := ").removesuffix(" }")
    f = lean_filter(m["wr"] or None, **extra)
    return "" if f == "{}" else f[2:-2] + ", "


def swarm_apart(m: re.Match) -> str:
    """`TrigEffect.swarm`: Special Summon `n` (or up to `n`) monsters with different names."""
    pos = {"Attack": ".attack", "face-up Attack": ".attack", "face-down Defense": ".faceDown",
           "Defense": ".defense", "face-up Defense": ".defense", None: None}
    if m["pos"] not in pos:
        raise Unsupported(m[0])
    fields = [f"f := {card_filter(m['who'], **trig_extra(m))}"] + ["fromHand := true"] * (m["src"] == "hand") + \
        [f"pos := some {pos[m['pos']]}"] * bool(m["pos"]) + [f"most := {m['n']}"] + \
        [f"least := {m['n']}"] * (not m["upto"]) + ["apart := true"]
    return f".swarm {{ {', '.join(fields)} }}"


def swarm(nm: str, src: str, pos: str | None, opt: bool = False, burn: str | None = None, heal: str | None = None,
          hurt: str | None = None) -> str:
    """`TrigEffect.swarm`: Special Summon any number of the card named `nm` ("Hyenas" and "Giant Germs" in the old
    wording are plurals) from the hand or the Deck, in the Position `pos`."""
    if nm not in ZH_BY_EN and nm.endswith("s") and nm[:-1] in ZH_BY_EN:
        nm = nm[:-1]
    fields = [f"f := {name_filter(nm)}"]
    if src == "hand":
        fields.append("fromHand := true")
    position = {"Attack": ".attack", "face-up Attack": ".attack", "face-down Defense": ".faceDown"}.get(pos or "")
    if position:
        fields.append(f"pos := some {position}")
    if opt:
        fields.append("opt := true")
    fields += [f"{k} := {v}" for k, v in (("burn", burn), ("heal", heal), ("hurt", hurt)) if v]
    return f".swarm {{ {', '.join(fields)} }}"


def trig_any(when, does):
    """The template of the timing `when` (TRIG_WHEN, a `TrigWhen` or a `TrigWhen` and a `TrigCond`) with the effect
    `does` (TRIG_DOES). `.hurtGain` needs the battle damage of the timing."""
    def make(m: re.Match) -> dict:
        optional = m["opt"].lower().startswith("you can")
        can_miss = optional and m.groupdict().get("wi") == "When"
        w = when[1](m)
        w, cond = w if isinstance(w, tuple) else (w, ".free")
        t = trig(w, does[1](m), optional=optional, can_miss=can_miss, cond=cond)
        if "co" in m.groupdict() and m["co"]:
            # "Once per turn" (`TrigAbility.each`: `SetCountLimit(1)`, counted for this monster and not for its name)
            t["each"] = True
        if t["effect"] == ".hurtGain" and w != ".clashDamage" and not w.startswith("(.battleDamage"):
            raise Unsupported(m[0])
        return dict(t, tribute=True) if m.groupdict().get("ts") else t
    return when[0] + does[0], make


# A change of Levels (`SetStat.lv`: EFFECT_UPDATE_LEVEL, EFFECT_CHANGE_LEVEL), of a target, of this card itself, of both
# or of all matching monsters. The scripts want a face-up monster that has a Level (`IsLevelAbove(1)`, `GetLevel()>0`,
# `IsLevelAbove(0)`: Xyz and Link Monsters have none, so `minLevel := 1`); "becomes Level 4" wants a target whose Level
# is something else (`not c:IsLevel(4)`, `SetStat.lvMoves`). The change ends in an End Phase, in a later turn or when
# the monster leaves the field, the same within the modeled turn. What this card's own effect gives itself is lost when
# its effects are negated (RESET_DISABLE, `SetStat.own`).
LV_WHO = (rf'(?P<lo>other )?(?:face-up )?(?:Level (?P<ll>\d+) )?(?P<lw>(?:{ATTR_RE} )?(?:{RACES_OR_RE})?|"[^"]+") ?'
          r"monster (?P<lf>on the field|you control|your opponent controls)(?P<lx>, except this card)?"
          r"(?P<lh> that has a Level)?")
LV_ALL = (rf'(?:Level (?P<ll>\d+)(?P<lm> or higher)? )?(?P<lw>(?:{RACES_OR_RE})?|"[^"]+") ?(?P<ln>monsters )?'
          r"you (?:currently )?control")
LV_ITS = r"(?:its|that target's)"
LV_THAT = r"(?:the (?:current )?Level of that monster|that monster's (?:current )?Level)"


def level_filter(m: re.Match, least: int = 1, **extra: str) -> str:
    """The `MonsterFilter` of LV_WHO or LV_ALL; the monster has at least the Level `least` (none: 0)."""
    g = m.groupdict()
    w = (g["lw"] or "").strip()
    fields = {"you control": {"side": "some .mine"}, "your opponent controls": {"side": "some .opp"}}.get(
        g.get("lf") or "", {})
    if g["ll"]:
        fields |= {"minLevel": g["ll"]} | ({} if g.get("lm") else {"maxLevel": g["ll"]})
    elif least:
        fields["minLevel"] = str(least)
    if g.get("lo") or g.get("lx"):
        fields["others"] = "true"
    s = re.fullmatch(r'"([^"]+)"', w)
    if s and "ln" in g and not g["ln"]:  # all "Starfish" you control: the cards with this name
        return lean_filter(None, names=f"[{name_zh(w)}]", **fields, **extra)
    if s:
        fields["series"] = series_monsters(s[1]).removeprefix("{ series := ").removesuffix(" }")
        return lean_filter(None, **fields, **extra)
    a = re.match(rf"({ATTR_RE}) (.+)", w)
    if a:
        races = lean_filter(a[2]).removeprefix("{ races := ").removesuffix(" }")
        return lean_filter(a[1], races=races, **fields, **extra)
    return lean_filter(w or None, **fields, **extra)


def set_level(who: str, lv: str, plus: str | None = None, **flags: bool) -> str:
    """The `Effect.setStat` (or `TrigEffect.setStat`) that only changes Levels (and raises the ATK by `plus`)."""
    fields = [f"who := {who}", "val := .same", "atk := false", f"lv := some {lv}"] + \
        ([f"plus := {plus}"] if plus else []) + [f"{k} := true" for k, v in flags.items() if v]
    return ".setStat { " + ", ".join(fields) + " }"


def level_op(m: re.Match) -> str:
    """The `LvVal.op` of "increase ... by 2" or "reduce ... by 1"."""
    return f"(.op (.{'up' if m['ld'].lower() == 'increase' else 'down'} {m['lk']}))"


LEVEL_DOES = [
    # "target 1 other face-up monster on the field; increase that target's Level by 2": Bright Star Dragon, Delta Flyer,
    # Flame Armor Ninja; "and its ATK by 600" (`SetStat.plus`): Wind-Up Warrior
    (rf"(?:[Tt]arget|[Ss]elect) 1 {LV_WHO}(?:; | and )(?P<ld>increase|reduce) {LV_ITS} Level by (?P<lk>\d+)"
     rf"(?: and its ATK by (?P<lp>\d+))?{IN_TURN}\.",
     lambda m: set_level(f"(.one {level_filter(m)})", level_op(m), m["lp"])),
    (rf"(?P<ld>[Ii]ncrease|[Rr]educe) the Level of 1 {LV_WHO} by (?P<lk>\d+){IN_TURN}\.",
     lambda m: set_level(f"(.one {level_filter(m)})", level_op(m))),
    # "it becomes Level 3", "its Level becomes 6"
    (rf"[Tt]arget 1 {LV_WHO}; (?:it becomes Level|its Level becomes) (?P<lk>\d+){IN_TURN}\.",
     lambda m: set_level(f"(.one {level_filter(m)})", f"(.op (.to {m['lk']}))", lvMoves=True)),
    # This card's Level becomes that of the target (`LvVal.same`) or is raised by it (`LvVal.add`). The scripts want a
    # target with another Level than this card's (`not c:IsLevel(lv)`), but for Copy Plant.
    (rf"[Tt]arget 1 {LV_WHO}; this card's Level becomes {LV_THAT}{IN_TURN}\.",
     lambda m: set_level(f"(.one {level_filter(m)})", ".same", own=True, copy=True, lvMoves=not m["lh"])),
    (rf"[Tt]arget 1 {LV_WHO}; increase this card's Level by that monster's\.",
     lambda m: set_level(f"(.one {level_filter(m)})", ".add", own=True, copy=True)),
    # Both become the sum (`LvVal.sum`), no RESET_DISABLE
    (rf"[Tt]arget 1 {LV_WHO}; the Levels of (?:both )?that monster and this card become (?:the|their) combined "
     rf"(?:current )?Levels(?: of those (?:2 )?monsters)?{IN_TURN}\.",
     lambda m: set_level(f"(.one {level_filter(m)})", ".sum")),
    # Every matching monster (`SetWho.all`), at least one when it is activated
    (rf"(?P<ld>increase|reduce) the Levels of all {LV_ALL} by (?P<lk>\d+){IN_TURN}\.",
     lambda m: set_level(f"(.all true false {level_filter(m)} true)", level_op(m))),
    (rf"make all {LV_ALL} become Level (?P<lk>\d+)\.",
     lambda m: set_level(f"(.all true false {level_filter(m)} true)", f"(.op (.to {m['lk']}))", lvMoves=not m["lm"])),
    # This card itself (`SetWho.me`)
    (rf"(?P<ld>increase) this card's Level by (?P<lk>\d+)(?: and ATK by (?P<lp>\d+))?{IN_TURN}\.",
     lambda m: set_level(".me", level_op(m), m["lp"], own=True)),
    (rf"make this card (?:become )?Level (?P<lk>\d+){IN_TURN}\.",
     lambda m: set_level(".me", f"(.op (.to {m['lk']}))", own=True, lvMoves=True)),
]
BIG_DOES += LEVEL_DOES
# Spells: "Target 1 face-up monster on the field; it becomes Level 4 until the End Phase."; the script of Time Passage
# has no Level condition.
SPELL_TEMPLATES += [
    LEVEL_DOES[0], LEVEL_DOES[2],
    (rf"Increase the Level of 1 {LV_WHO} by (?P<lk>\d+){IN_TURN}\.",
     lambda m: set_level(f"(.one {level_filter(m, 0)})", f"(.op (.up {m['lk']}))")),
]


TRIG_DOES += [(rf"(?P<opt>[Yy]ou can |)target {AIM_WHO}\.", aim)]
TRIG_DOES += [(r"(?P<opt>[Yy]ou can |)" + p, f) for p, f in BIG_DOES]


# The monster this card battles (`State.foe`, `IsRelateToBattle` on resolution)
TRIG_DOES += [(r"(?P<opt>[Yy]ou can )?destroy that opponent's monster\.", lambda m: DESTROY_FOE)]


# "Take 1 "Mayakashi" card from your Deck, ..., and either add it to your hand or send it to the GY." (`More.either`):
# on resolution the player picks a card and what to do with it (one `Way` for each verb). The scripts pick the card
# first and then ask `Duel.SelectOption(tp,1190,1191)` (add to the hand, send to the GY; 1152: Special Summon) if both
# are possible. "..., or if you control "Supreme King Z-ARC", you can Special Summon it instead": the second one has a
# condition (`Way.ifs`), looked at on resolution (and when the card is activated: one of the two must be possible).
WAY_P = r'1 (?:"[^"]+"|«[^»]+»|[^".;,«])+?'
WAY_WHAT = rf"1 {TRIG_LEVEL}{TRIG_WHO}(?P<noun>{NOUN_RE}){TRIG_STAT}"
WAY_SRC = r"(?P<src>Deck or GY|Deck|hand or GY|hand or Deck)"
WAY_IF = r"(?:,? or,? |\. )[Ii]f (?P<if>(?:«[^»]+»|[^.«])+?), you can "


def way_filter(x: str, m: re.Match | None = None) -> str:
    """The `CardFilter` of "1 "Rikka" monster", "1 "Kuriboh" or 1 "Winged Kuriboh"", "1 monster with 2500 ATK and DEF"
    (both exactly: `CardFilter.minDef`); the names of EXCEPT come from `m`."""
    exc = excepts(m) if m else {}
    if n := re.fullmatch(r'1 ("[^"]+")(?: or (?:1 )?("[^"]+"))?', x):
        if exc:
            raise Unsupported(x)
        return f"{{ name := some {name_zh(n[1])}, orName := some {name_zh(n[2])}, sort := .any }}" if n[2] \
            else name_filter(n[1].strip('"'))
    w = re.fullmatch(WAY_WHAT, x)
    if not w:
        raise Unsupported(x)
    return search_filter(w["who"], w["noun"], **trig_extra(w), **exc)


def way(to: str, f: str, cond: str = "") -> str:
    """The `Way` that adds ("add"), sends ("send") or Special Summons ("call") a card `f`, `to` with its arguments."""
    ifs = ""
    if cond:
        # "you control a "Ki-sikil" monster and control a "Lil-la" monster"; Evil Eye of Selene is an Equip Spell
        x = cond.replace(" and control ", " and ")
        if m := re.fullmatch(r'("[^"]+") is in your Spell & Trap Zone', x):
            x = f"you control {m[1]}"
        kind, lean, _ = field_cond(x)
        if kind != "ctl" or not (m := re.fullmatch(r", ifControl := (\[.*\])", lean)):
            raise Unsupported(cond)
        ifs = f", ifs := {m[1]}"
    return f"{{ to := .{to}, f := {f}{ifs} }}"


def add_way(src: str, f: str, cond: str = "") -> str:
    """The `Way` "add it to your hand" of a card `f` in the Deck, or in the Deck or the GY."""
    if src not in ("Deck", "Deck or GY"):
        raise Unsupported(src)
    return way("add" if src == "Deck" else "add true", f, cond)


def call_way(src: str, f: str, cond: str = "", pos: str | None = None) -> str:
    """The `Way` "Special Summon it" of a card `f` from `src` in the Position `pos` (SUM_POS)."""
    return way(f"call {SUMMON_SRC[src][0]} {summon_pos(pos)}" if src != "Deck" or pos else "call", f, cond)


def one_way(*ways: str) -> str:
    """The effect that chooses one of `ways`."""
    return f".more (.either [{', '.join(ways)}])"


def take_ways(m: re.Match) -> str:
    """"take 1 ... and either add it to your hand or ..."."""
    f = way_filter(m["what"], m)
    if m["send"] and m["src"] != "Deck":
        raise Unsupported(m[0])
    ways = [add_way(m["src"], f), way("send", f) if m["send"] else call_way(m["src"], f, pos=m["pos"])]
    return one_way(*ways, *([add_way("Deck", way_filter(m["w2"]), m["if"])] if m.groupdict().get("w2") else []))


WAYS = [
    # Mayakashi Return, Bujintei Susanowo, Rikka Petal, Souleating Oviraptor (add it or send it); Kuriboh's Whistle
    # ("either add it to your hand or Special Summon it")
    (rf"[Tt]ake (?P<what>{WAY_P}) from your {WAY_SRC}{EXCEPT},? and either add it to your hand or (?:(?P<send>send it "
     rf"to the (?:GY|Graveyard))|Special Summon it(?:,? in (?P<pos>{SUM_POS}) Position)?)\.", take_ways),
    # Regenesis: "..., or if you control a "Regenesis" monster, you can add 1 monster with 2500 ATK and DEF from your
    # Deck to your hand instead"
    (rf"[Tt]ake (?P<what>{WAY_P}) from your {WAY_SRC}{EXCEPT},? and either add it to your hand or (?P<send>send it to "
     rf"the (?:GY|Graveyard)){WAY_IF}add (?P<w2>{WAY_P}) from your Deck to your hand instead\.", take_ways),
    # G Golem Pebble Dog, Theorealize Liberation, Thoroughbred Elf
    (rf"(?:either )?[Aa]dd to your hand,? or Special Summon,? (?P<what>{WAY_P}) from your {WAY_SRC}{EXCEPT}\.",
     lambda m: one_way(add_way(m["src"], f := way_filter(m["what"], m)), call_way(m["src"], f))),
    # Wings of Light
    (rf"[Aa]dd (?P<what>{WAY_P}) from your Deck to your hand{EXCEPT}{WAY_IF}Special Summon it instead\.",
     lambda m: one_way(add_way("Deck", f := way_filter(m["what"], m)), call_way("Deck", f, m["if"]))),
    # The Agent of Mystery - Earth, Secret Password
    (rf"[Aa]dd (?P<what>{WAY_P}) from your Deck to your hand{EXCEPT}{WAY_IF}add (?P<w2>{WAY_P}) from your Deck to your "
     r"hand instead\.",
     lambda m: one_way(add_way("Deck", way_filter(m["what"], m)), add_way("Deck", way_filter(m["w2"]), m["if"]))),
    # Nova Summoner; Evil Eye Awakening (from the hand or the GY, or from the Deck)
    (rf"[Ss]pecial Summon (?P<what>{WAY_P}) from your {WAY_SRC}{EXCEPT}{WAY_IF}Special Summon (?P<w2>{WAY_P})"
     r"(?: from your (?P<s2>Deck))? instead\.",
     lambda m: one_way(call_way(m["src"], way_filter(m["what"], m)),
                      call_way(m["s2"] or m["src"], way_filter(m["w2"]), m["if"]))),
    # Stardust Illumination
    (rf"[Ss]end (?P<what>{WAY_P}) from your Deck to the (?:GY|Graveyard){EXCEPT}{WAY_IF}Special Summon it instead\.",
     lambda m: one_way(way("send", f := way_filter(m["what"], m)), call_way("Deck", f, m["if"]))),
]
SPELL_TEMPLATES += WAYS


def spells_gy(n: str) -> str:
    """The `GraveCond` of "if you have `n` or more Spells in your GY"."""
    return f"{{ f := {{ sort := .spell none }}, least := {n} }}"


TRIG_DOES += [(r"(?P<opt>[Yy]ou can |)" + p, f) for p, f in WAYS]
# Filia Diabell: at least one such monster on activation, and the ATK stays up (no RESET_PHASE)
TRIG_DOES += [(r'(?P<opt>[Yy]ou can) make all (?P<who>"[^"]+") monsters you currently control gain (?P<n>\d+) ATK\.',
               lambda m: f".raise {{ f := {series_monsters(m['who'].strip(chr(34)))}, n := {m['n']}, need := true }}")]
# Desertapir (mandatory, a target: "You cannot select" is `not c:IsCode(...)`), and all monsters of a kind
# (`HideWho.all`, without a target; the scripts need none to activate the mandatory ones): Terrene Toothed Tsuchinoko
# (the other Special Summoned monsters), Worm Falco (the other "Worm" ones of the player), Subterror Behemoth Ultramafus
# (all others). The opponent's monster this card battled (`HideWho.foe`, `IsRelateToBattle`): Gonogo (at the end of
# the Damage Step, see TRIG_WHEN).
TRIG_DOES += [
    (rf'(?P<opt>Flip) 1 face-up monster on the field {HIDE_TO}\. You cannot select (?P<hx>"[^"]+")\.',
     lambda m: hide(f=f"{{ notNames := [{name_zh(m['hx'])}] }}")),
    (rf"(?P<opt>Change) all other (?P<sp>Special Summoned )?monsters on the field {HIDE_TO}\.",
     lambda m: hide("(.all true true)", "{ " + "came := .special, " * bool(m["sp"]) + "others := true }")),
    (rf"(?P<opt>[Yy]ou can) change all other face-up monsters on the field {HIDE_TO}\.",
     lambda m: hide("(.all true true)", "{ others := true }")),
    (rf'(?P<opt>Change) all face-up (?P<hr>{RACE_RE})(?:-Type)? (?P<hs>"[^"]+") monsters you control {HIDE_TO}, except '
     r"this card\.",
     lambda m: hide("(.all true false)", lean_filter(m["hr"], series=f"some {json.dumps(m['hs'].strip(chr(34)))}",
                                                     others="true"))),
    (rf"(?P<opt>Change) that monster {HIDE_TO}\.", lambda m: hide(".foe")),
]


def hide_series(name: str, down: bool = True) -> str:
    """The `MonsterFilter` of a `"X" monster` (with `down` one that may be face-down, when it is lost)."""
    return lean_filter(None, series=series_monsters(name).removeprefix("{ series := ").removesuffix(" }"),
                       **({"faceDown": "true"} if down else {}))


def set_cards(*fs: str, up: bool = False, back: bool = False) -> str:
    """`destroyCards` (with `back` `bounceCards`) of the targets `fs`."""
    return f".{'bounce' if back else 'destroy'}Cards [{', '.join(fs)}] {'true' if up else 'false'}"


# A Spell (a Trap) on the field, or a Set card in the Spell & Trap Zones (`FieldFilter.peek`): the scripts' filter is
# `c:IsFacedown() or c:IsType(TYPE_TRAP)` in LOCATION_SZONE, on resolution `Duel.ConfirmCards` and `IsType(TYPE_TRAP)`.
# Not a Set Field Spell (`c:GetSequence()~=5`) for Crimson Ninja. Armed Ninja, Trap Master, Reaper of the Cards
PEEK = (r"(?:Target 1 (?P<pk>Spell|Trap) Card on the field; destroy that target\. \(If the target is Set, reveal it, "
        r"and destroy it if it is a (?P=pk) Card\. Otherwise, return it to its original position\.\)|"
        r"Select 1 (?P<po>Spell|Trap) Card on the field and destroy it\. If the selected card is Set, pick up and see "
        r"the card\. If it is a (?P=po) Card, it is destroyed\. If it is a (?:Spell|Trap) Card, return it to its "
        r"original position\.)")


def peek_cards(m: re.Match) -> str:
    """The `destroyCards` of PEEK."""
    kind = (m["pk"] or m["po"]).lower()
    return set_cards("{ monsters := false" + ", noField := true" * (THIS_CARD[0] == "Crimson Ninja")
                     + f", card := some {{ sort := .{kind} none }}, peek := true }}")


MON_AT = "{ spellTraps := false"
TRIG_DOES += [
    (r"(?P<opt>)" + PEEK, peek_cards),
    # Several targets of mandatory effects (`chk==0` returns true: with fewer the model does not activate them).
    # Nobleman-Eater Bug and Tornado Bird only if both are still there on resolution (`FieldFilter.whole`), Greenkappa,
    # Dark Cat with White Tail and Hade-Hane those that are
    (r"(?P<opt>Destroy) 2 monsters on the field\.", lambda m: set_cards(*[MON_AT + ", whole := true }"] * 2)),
    (r"(?P<opt>Target) 2 Set Spell/Trap Cards on the field; destroy those targets\.",
     lambda m: set_cards(*["{ monsters := false, faceUp := false }"] * 2)),
    (r"(?P<opt>Return) 2 Spell or Trap Cards on the field to their owners' hands\.",
     lambda m: set_cards(*["{ monsters := false, whole := true }"] * 2, back=True)),
    (r"(?P<opt>Return) 2 Monster Cards on your opponent's side of the field and 1 Monster Card on your side of the "
     r"field to their owners' hands\.",
     lambda m: set_cards(*[MON_AT + f", side := some .{x} }}" for x in ("mine", "opp", "opp")], back=True)),
    (r"(?P<opt>[Yy]ou can) return up to 3 monsters on the field to the owner's hand\.",
     lambda m: set_cards(*[MON_AT + " }"] * 3, up=True, back=True)),
    # Guardian Statue: its script looks at the controller of the target again on resolution, the model does not
    (r"(?P<opt>return) 1 monster on your opponent's side of the field to its owner's hand\.",
     lambda m: ".bounce { spellTraps := false, side := some .opp }"),
    # Witch Doctor of Chaos (`TrigEffect.graves`)
    (r"(?P<opt>Select) 1 Monster Card from you or your opponent's Graveyard\. Remove it from play\.",
     lambda m: ".graves { fs := [({}, 1)], side := none, to := .banish }"),
    # Tour Bus To Forbidden Realms: `IsNonAttribute(ATTRIBUTE_DARK+ATTRIBUTE_LIGHT)`
    (rf"(?P<opt>Add) 1 (?P<ar>{RACE_RE}) monster from your Deck to your hand, except a (?P<a1>{ATTR_RE}) or "
     rf"(?P<a2>{ATTR_RE}) monster\.",
     lambda m: f".search {card_filter(m['ar'], notAttrs=f'[.{ATTR_LEAN[m["a1"]]}, .{ATTR_LEAN[m["a2"]]}]')} false"),
    (r"(?P<opt>Each) player takes (?P<n>\d+) damage\.", lambda m: f".damage {m['n']} {m['n']}"),
    (r"(?P<opt>[Yy]ou can) target 1 monster your opponent controls; banish it\.",
     lambda m: ".destroyMonster { side := some .opp, faceDown := true } true"),
    # Lamia: `Ward.destroy` ("until the end of the next turn")
    (rf"(?P<opt>[Yy]ou can) target 1 (?!monster)(?P<wr>{RACE_RE}|)(?P<ws>\"[^\"]+\"|) ?monster you control; it cannot "
     r"be destroyed by (?P<wb>battle or |)card effects (?:this turn|until the end of the next turn)\.",
     lambda m: f".ward (.one {{ {ward_who(m)}side := some .mine }} false) "
               f"[{{ {'battle := true, ' if m['wb'] else ''}destroy := true }}]"),
    # Shiranui Smith: `aux.TargetBoolFunction(Card.IsRace,RACE_ZOMBIE)` in LOCATION_MZONE
    (rf"(?:(?P<opt>[Yy]ou can) activate this effect; this turn|This turn), (?P<wr>{RACE_RE})(?:-Type)?(?P<ws>) "
     r"monsters you control cannot be destroyed by battle\.",
     lambda m: f".ward (.field {{ {ward_who(m)}side := some .mine }}) [{{ battle := true }}]"),
    # Ghostrick Yeti: both effects of the script on the target alone (`WardFor.one`)
    (r'(?P<opt>[Yy]ou can) target 1 "(?P<ws>[^"]+)" monster on the field; this turn, it cannot be destroyed by battle '
     r"or card effects\.", lambda m: f".ward (.one {hide_series(m['ws'], down=False)} false) {WARD_TURN}"),
    # Royal Keeper
    (r"(?P<opt>it) gains (?P<n>\d+) ATK and DEF until the end of the turn\. \(If attacked, this effect resolves after "
     r"damage calculation\.\)", lambda m: f".grow {{ n := {m['n']}, dfn := true }}"),
    # Great Spirit (a target, `IsDefenseAbove(0)`)
    (rf"(?P<opt>[Yy]ou can) switch the original ATK and DEF of 1 face-up (?P<sa>{ATTR_RE}) monster on the field until "
     r"the end of this turn\.",
     lambda m: set_stat(f"(.one {lean_filter(m['sa'])})", ".swapOrig", "ATK/DEF")),
    # the generic ones last
    (r"(?P<opt>[Yy]ou can) target 1 monster on the field; destroy (?:it|that (?:target|monster))\.",
     lambda m: ".destroyMonster { faceDown := true }"),
    (r"(?P<opt>[Yy]ou can) target 1 Spell/Trap(?: Card)? on the field; destroy (?:it|that target)\.",
     lambda m: ".destroySpellTrap"),
]
# `Duel.NegateAttack()` without a target (`TrigEffect.negateAttack`): Wind-Up Knight
TRIG_DOES += [(r"(?P<opt>[Yy]ou can) negate the attack\.", lambda m: ".negateAttack")]
# `Duel.ChangeAttackTarget(c)` (`TrigEffect.redirect`), and an old text without "target": Ghost Gardna
TRIG_DOES += [
    (r"(?P<opt>[Yy]ou can) change the target to this card\.", lambda m: ".redirect .me"),
    (r"(?P<opt>)1 face-up monster your opponent controls loses (?P<amt>\d+) ATK,? until the end of this turn\.",
     lambda m: f".pump {{ f := {{ side := some .opp }}, up := false, n := {m['amt']} }}"),
]
# "Destroy all Special Summoned monsters on the field." (`MonsterFilter.came`), "destroy 1 Special Summoned monster on
# the field" (a target): face-down ones too (`IsSummonType(SUMMON_TYPE_SPECIAL)`). Fossil Dyna Pachycephalo, Lunalight
# Leo Dancer; ignition effects (IGN_MORE): Koa'ki Meiru Ice, Koa'ki Meiru Tornado
BORN_WHERE = r"(?P<bw>on the field|your opponent controls)"


def born_sweep(m: re.Match) -> str:
    """`destroyMonsters` of the Special Summoned monsters BORN_WHERE."""
    return f".destroyMonsters {'true' if m['bw'] == 'on the field' else 'false'} true {born_filter()}"


# A card in the opponent's Spell & Trap Zone: `c:GetSequence()<5`, not the Field Zone (`FieldFilter.noField`)
ZONE_CARD = "{ monsters := false, side := some .opp, noField := true }"
TRIG_DOES += [
    (rf"(?P<opt>[Yy]ou can destroy|[Dd]estroy) all Special Summoned monsters {BORN_WHERE}\.", born_sweep),
    # Soul Scissors, Pyrorex the Elemental Lord: `aux.TRUE`, a face-down monster too
    (r"(?P<opt>[Yy]ou can) target 1 monster your opponent controls; destroy it\.",
     lambda m: ".destroyMonster { side := some .opp, faceDown := true }"),
    # Glife the Phantom Bird; Simorgh, Bird of Protection (back to the hand)
    (r"(?P<opt>[Yy]ou can) target 1 card in your opponent's Spell & Trap Zone; (?P<zd>destroy it|return it to the "
     r"hand)\.", lambda m: f".{'destroy' if m['zd'] == 'destroy it' else 'bounce'}Cards [{ZONE_CARD}] false"),
    # Nomadic Force (`IsPosition(POS_FACEDOWN_DEFENSE)`, checked again at resolution)
    (r"(?P<opt>[Yy]ou can) target 1 face-down Defense Position monster your opponent controls; destroy that target\.",
     lambda m: ".destroyCard { spellTraps := false, side := some .opp, faceUp := false }"),
    # Superheavy Samurai Blue Brawler (no check), Dai-sojo of the Ice Barrier (in Attack Position, mandatory), Gogogo
    # Goram (mandatory, no check), Infernity Necromancer (`IsAttackPos`)
    (r"(?P<opt>[Yy]ou can) change its battle position\.", lambda m: ".selfPos { atk := true, dfn := true }"),
    (r"(?P<opt>Change) the battle position of this card\.", lambda m: ".selfPos { atk := true, dfn := true }"),
    (r"(?P<opt>[Cc]hange) (?:it|this card) to Defense Position\.", lambda m: ".selfPos { atk := true }"),
    # Black Brachios: `not c:IsPosition(POS_FACEUP_DEFENSE)`, a face-down monster is turned face-up
    (r"(?P<opt>[Yy]ou can) target 1 monster on the field; change that target to face-up Defense Position\.",
     lambda m: ".repos true true { atk := true, down := some false }"),
    # Blackwing - Fane the Steel Chain
    (r"(?P<opt>Target) 1 Attack Position monster your opponent controls; change that target to Defense Position\.",
     lambda m: ".repos false true { atk := true }"),
    # CXyz Mechquipped Djinn Angeneral (`Card.IsDefensePos`: a face-down one too)
    (r"(?P<opt>[Yy]ou can) target 1 Defense Position monster on the field; change that target to face-up Attack "
     r"Position\.", lambda m: ".repos true true { dfn := true, down := some true }"),
    # Blackwing - Elphin the Raven: a face-down monster is turned to face-up Attack Position
    (r"(?P<opt>[Yy]ou can) target 1 monster your opponent controls; change that target's battle position\.",
     lambda m: ".repos false true { atk := true, dfn := true, down := some true }"),
    # Batteryman Charger ("except" before "from"), White Tiger Summoner
    (rf"(?P<opt>[Yy]ou can Special Summon) 1 {TRIG_LEVEL}{TRIG_WHO}monster{EXCEPT}, from your "
     rf"(?P<src>hand or Deck|hand|Deck){TRIG_POS}{SUMMON_TAIL}\.",
     lambda m: f".summonCard {summon_from(m, m['src'])} "
               f"{card_filter(m['who'], **trig_extra(m))} {summon_pos(m['pos'])}"),
    (rf"(?P<opt>[Yy]ou can Special Summon) 1 {TRIG_LEVEL}{TRIG_WHO}Normal Monster from your "
     rf"(?P<src>hand or Deck|hand|Deck){TRIG_POS}{EXCEPT}{SUMMON_TAIL}\.",
     lambda m: f".summonCard {summon_from(m, m['src'])} {card_filter(m['who'], **trig_extra(m), normal='true')} "
               f"{summon_pos(m['pos'])}"),
    # "1 "Dinowrestler" monster or 1 "World Dino Wrestling"" (`CardFilter.also`): Dinowrestler Systegosaur, Radiant
    # Typhoon Eldam, Radiant Typhoon Swen
    (rf"(?P<opt>[Yy]ou can add) 1 (?P<who>\"[^\"]+\") (?P<noun>{NOUN_RE})(?: \(except (?P<exc>\"[^\"]+\")\))? or 1 "
     r'"(?P<nm>[^"]+)" from your Deck to your hand\.',
     lambda m: f".search {search_filter(m['who'], m['noun'], **excepts(m))[:-2]}, also := some "
               f"{name_zh(m['nm'])} }} false"),
    # Scrap Searcher (`MonsterFilter.notSeries`), mandatory and with no check
    (r'(?P<opt>destroy) all face-up monsters you control, except "(?P<ns>[^"]+)" monsters\.',
     lambda m: f".destroyMonsters true false {{ notSeries := {series_monsters(m['ns'])[12:-2]} }}"),
    # Bonfire Colossus: two targets, mandatory; the script activates it with fewer than two too, the model does not
    (rf"(?P<opt>Target) 2 (?P<at>{ATTR_RE}) monsters you control; destroy those targets\.",
     lambda m: ".destroyCards [" + ", ".join([f"{{ spellTraps := false, side := some .mine, faceDown := false, "
                                              f"card := some {card_filter(m['at'])} }}"] * 2) + "] false"),
    # Guard Ghost (`TrigEffect.ward`): face-down monsters too (EFFECT_FLAG_SET_AVAILABLE)
    (r"(?P<opt>[Yy]ou can) target 1 monster you control; it cannot be destroyed by battle or card effects this turn\.",
     lambda m: f".ward (.one {{ side := some .mine, faceDown := true }} false) {WARD_TURN}"),
    # Lunalight Blue Cat: EFFECT_SET_ATTACK_FINAL with `GetBaseAttack()*2`
    (r'(?P<opt>[Yy]ou can) target 1 (?P<sw>"[^"]+") monster you control, except (?P<nx>"[^"]+"); its ATK becomes '
     r"double its original ATK until the end of this turn\.",
     lambda m: set_stat("(.one " + flux_who(m["sw"], side="some .mine", notNames=f"[{name_zh(m['nx'])}]") + ")",
                        "(.orig 2)")),
]
MONSTER_TRIGGER_TEMPLATES += [
    # Heavy Knight of the Flame: `Duel.GetAttackTarget()` with `IsSummonType(SUMMON_TYPE_SPECIAL)`, also face-down
    (r"At the start of the Damage Step, if this card attacked a Special Summoned monster: You can banish that "
     r"monster\.", lambda m: foe_trig(".start", "true", f"(.foe [.attack, .defense, .faceDown] {born_filter()})",
                                      ".banishFoe false", optional=True)),
]
MONSTER_TRIGGER_TEMPLATES += [trig_any(w, d) for w in TRIG_WHEN for d in TRIG_DOES]
# "Once per turn: You can change this card to face-down Defense Position." (`TrigEffect.turnSet`): the scripts'
# EFFECT_TYPE_IGNITION whose target registers a flag that turning face-down does not clear
# (`RESETS_STANDARD-RESET_TURN_SET`, `MonsterSpec.keepsOnce`), resolved if the card is still face-up. Alone (Moai
# Interceptor Cannons) or before one trigger that does not fire on a flip (`MonsterSpec.canTurnSet`); any other text
# with it is read by `classify_monster` as if this sentence were not there.
SELF_SET = (r"Once per turn(?::|,) (?:during your Main Phase(?::|,) )?[Yy]ou can (?:change|flip) this card (?:to|into) "
            r"face-down Defense Position\.")
ON_FLIP = (".flip", ".summonedOrFlip", "(.summoned true)", "(.spSummoned true true)")
# Effect Monsters whose whole text is one ignition effect (`IgnAbility`). An ignition effect with no
# cost must be "Once per turn" (soft: per monster) or "You can only use this effect of ... once per turn"
# (hard, per card name: `nameOnce`, see `hard_once`). At most 2 monsters can be Tributed.


def ign(effect: str, cost: str = ".none", once: bool = False, no_attack: bool = False) -> dict:
    return {"effect": effect, "cost": cost, "once": once, "nameOnce": False, "noAttack": no_attack, "oath": ()}


def tribute_cost(n: str, who: str) -> str:
    """`IgnCost.tribute`: "Tribute 1 monster" can Tribute a face-down one, "1 face-up DARK monster" cannot."""
    extra = {} if who.startswith("face-up") else {"faceDown": "true"}
    return f".tribute {n} {lean_filter(who.removeprefix('face-up').strip() or None, **extra)}"


def by_name(en: str) -> str:
    return card_filter(name=f"some {json.dumps(ZH_BY_EN.get(en, en), ensure_ascii=False)}")


ONCE = r"(Once per turn: )?"
TRIB_WHO = rf"((?:face-up )?(?:{ATTR_RE} )?(?:{RACES_RE})?) ?"
TRIBUTE = rf"You can Tribute (1|2) {TRIB_WHO}monsters?(?: you control)?(?:; | to )"
SELF = (r"You can (?:Tribute this card|send this face-up card(?: you control)? to the (?:GY|Graveyard)|"
        r"send this card from the field to the (?:GY|Graveyard))")
DESTROY_TARGET = r"; destroy (?:it|that target)\."


def self_cost(text: str) -> str:
    """The `IgnCost.self` of a text that starts with SELF: "send this face-up card you control to the GY" is not a
    Tribute (`IgnCost.self true`: Black Dragon's Chick, Phoenixian Seed, Three-Eyed Ghost)."""
    return ".self true" if re.match(r"(?:Once per turn: )?You can send this ", text) else ".self"


# "This card cannot attack the turn you activate this effect." after an ignition effect (`IgnAbility.noAttack`).
NO_ATTACK = (r"( This card cannot (?:declare an )?attack the turn "
             r"(?:you activate this effect|this effect is activated)\.)?")
# The cost of detaching n materials from this Xyz Monster (`IgnCost.detach`, `QuickAbility.detach`).
DETACH = r"You can detach (1|2) (?:Xyz )?[Mm]aterials? from this card"
DETACH_TARGET = DETACH + r"(?:, then | to )target 1 "
# The cost of discarding hand cards (`IgnCost.discard`, the kind of card as in `hand_cost`): "You can discard 1 Spell,
# then target" (Chiron the Mage), "You can discard 1 Fiend monster; draw 1 card" (Fabled Valkyrus). It need not be once
# per turn (Elemental HERO Wild Wingman). Sending a card from the hand to the GY is the same cost.
DISCARD = (r"You can (?:discard (1|2) (.+?)(?: to the (?:GY|Graveyard))?|"
           r"send (1|2) (.+?) from your hand to the (?:GY|Graveyard))")


def discard_cost(m: re.Match, k: int = 2) -> str:
    """The `IgnCost.discard` of DISCARD whose first group is `m[k]` (the filter is always written out)."""
    n, what = (m[k], m[k + 1]) if m[k] else (m[k + 2], m[k + 3])
    c = hand_cost(n, what)
    return c if c != f".discard {n}" else f".discard {n} {{ sort := .any }}"


IGNITION_TEMPLATES = [
    # Honest (`FieldFilter.me`): not "once per turn"
    (r"During your Main Phase: You can return this face-up card from the field to the hand\.",
     lambda m: ign(".trig (.bounce { me := true, spellTraps := false, faceDown := false })")),
    # Sergeant Electro (`TrigEffect.jam`, `Monster.jams`): EFFECT_CANNOT_TRIGGER on the card while this monster is
    # face-up on the field; not a card in the Field Zone
    (ONCE + r"You can target 1 Set card in your opponent's Spell & Trap Zone; while this card is face-up on the field, "
     r"its target\(s\) cannot be activated\.",
     lambda m: ign(f".trig (.jam [{JAM_FOE.removesuffix(' }')}, noField := true }}] true)", once=bool(m[1]))),
    # "Once per turn: You can gain 500 LP for each card in your opponent's hand." (`TrigEffect.tally`): the script needs a
    # card in the opponent's hand (`GetFieldGroupCount(tp,0,LOCATION_HAND)>0`). Neo-Spacian Air Hummingbird.
    (ONCE + r"You can gain (\d+) LP for each (.+)\.",
     lambda m: ign(f".trig ({tally(m[2], m[3], gain=True)})", once=bool(m[1]))),
    (ONCE + TRIBUTE + r"inflict (\d+) damage to your opponent\."
     r"( This card cannot declare an attack the turn this effect is activated\.)?",
     lambda m: ign(f".trig (.damage {m[4]} 0)", tribute_cost(m[2], m[3]), once=bool(m[1]),
                   no_attack=bool(m[5]))),
    (ONCE + TRIBUTE + r"inflict damage to your opponent equal to half the Tributed monster's ATK on the field\.",
     lambda m: ign(".halfTributeAtk", tribute_cost(m[2], m[3]), once=bool(m[1]))),
    (ONCE + TRIBUTE + rf"Special Summon 1 {MON_WHO}monster from your Deck\.",
     lambda m: ign(f".trig (.summonCard .deck {card_filter(m[4])} none)", tribute_cost(m[2], m[3]),
                   once=bool(m[1]))),
    (SELF + r", then target 1 monster on the field" + DESTROY_TARGET,
     lambda m: ign(".trig (.destroyMonster { faceDown := true })", ".self")),
    (SELF + r", then target 1 monster your opponent controls" + DESTROY_TARGET,
     lambda m: ign(".trig (.destroyMonster { side := some .opp, faceDown := true })", ".self")),
    (SELF + r", then target 1 face-up monster your opponent controls" + DESTROY_TARGET,
     lambda m: ign(".trig (.destroyMonster { side := some .opp })", ".self")),
    (SELF + r", then target 1 Spell/Trap(?: Card)? on the field" + DESTROY_TARGET,
     lambda m: ign(".trig .destroySpellTrap", ".self")),
    (SELF + r'(?:; | to )Special Summon 1 "([^"]+)" from your hand\.',
     lambda m: ign(f".trig (.summonCard .hand {by_name(m[1])} none)", self_cost(m[0]))),
    (SELF + rf"(?:; | to )add 1 (?:Level (\d+) (or lower )?)?{SEARCH_WHO} from your Deck to your hand{EXCEPT}\.",
     lambda m: ign(f".trig (.search {search_filter(m[3], m[4], **level_upto(m[1], m[2]), **excepts(m))} false)",
                   self_cost(m[0]))),
    # King Pyron
    (r"Once per turn(?::|,) [Yy]ou can inflict (\d+) damage to your opponent\.",
     lambda m: ign(f".trig (.damage {m[1]} 0)", once=True)),
    # Without a cost these must be "Once per turn" or once per turn by name (checked in `classify_monster`).
    (ONCE + rf"You can add 1 {SEARCH_WHO} from your Deck to your hand{EXCEPT}\.",
     lambda m: ign(f".trig (.search {search_filter(m[2], m[3], **excepts(m))} false)", once=bool(m[1]))),
    # Mozarta the Melodious Maestra, Aquaactress Guppy.
    # The "Fur Hire" monsters: "During your Main Phase: ... , except "<this card>"." (once per turn by name)
    (ONCE + rf"(?:During your Main Phase: )?You can Special Summon 1 {MON_WHO}monster from your hand{EXCEPT}\.",
     lambda m: ign(f".trig (.summonCard .hand {card_filter(m[2], **excepts(m))} none)", once=bool(m[1]))),
    (ONCE + r"You can target 1 Spell/Trap(?: Card)? on the field" + DESTROY_TARGET,
     lambda m: ign(".trig .destroySpellTrap", once=bool(m[1]))),
    (ONCE + r"You can target 1 monster on the field" + DESTROY_TARGET,
     lambda m: ign(".trig (.destroyMonster { faceDown := true })", once=bool(m[1]))),
    # Black Luster Soldier - Envoy of the Beginning (`Card.IsAbleToRemove`, face-down monsters and itself too)
    (ONCE + r"You can target 1 monster on the field; banish it\." + NO_ATTACK,
     lambda m: ign(".trig (.destroyMonster { faceDown := true } true)", once=bool(m[1]), no_attack=bool(m[2]))),
    (ONCE + r"You can target 1 (face-up )?monster your opponent controls" + DESTROY_TARGET,
     lambda m: ign(".trig (.destroyMonster { side := some .opp" + ("" if m[2] else ", faceDown := true")
                   + " })", once=bool(m[1]))),
    # Xyz Monsters: the cost is detaching materials (need not be once per turn).
    (ONCE + DETACH + r"; inflict (\d+) damage to your opponent\.",
     lambda m: ign(f".trig (.damage {m[3]} 0)", f".detach {m[2]}", once=bool(m[1]))),
    (ONCE + DETACH + r"; draw (1|2) cards?\.",
     lambda m: ign(f".trig (.draw {m[3]})", f".detach {m[2]}", once=bool(m[1]))),
    (ONCE + DETACH + rf"; add 1 {SEARCH_WHO} from your Deck to your hand{EXCEPT}\.",
     lambda m: ign(f".trig (.search {search_filter(m[3], m[4], **excepts(m))} false)", f".detach {m[2]}",
                   once=bool(m[1]))),
    (ONCE + DETACH + rf"; Special Summon 1 {MON_WHO}monster from your Deck\.",
     lambda m: ign(f".trig (.summonCard .deck {card_filter(m[3])} none)", f".detach {m[2]}", once=bool(m[1]))),
    # In Defense Position, destroyed during the End Phase (`summon_from`): M-X-Saber Invoker.
    (ONCE + DETACH + rf"; Special Summon 1 {TRIG_LEVEL}{TRIG_WHO}monster from your (?P<src>hand or Deck|hand|Deck)"
     rf"{TRIG_POS}{SUMMON_TAIL}\.",
     lambda m: ign(f".trig (.summonCard {summon_from(m, m['src'])} "
                   f"{card_filter(m['who'], **level_upto(m['lv'], m['lo']))} {summon_pos(m['pos'])})",
                   f".detach {m[2]}", once=bool(m[1]))),
    # "destroy all Spells and Traps your opponent controls." (`TrigEffect.sweep`): Superdimensional Robot Galaxy
    # Destroyer (at least one in LOCATION_SZONE)
    (ONCE + DETACH + r"; destroy all Spells and Traps your opponent controls\.",
     lambda m: ign(".trig (.sweep { mine := false })", f".detach {m[2]}", once=bool(m[1]))),
    # "destroy all other monsters on the field." (`MonsterFilter.others`, face-down ones too): Thunder End Dragon
    (ONCE + DETACH + r"; destroy all other monsters on the field\.",
     lambda m: ign(".trig (.destroyMonsters true true { faceDown := true, others := true })", f".detach {m[2]}",
                   once=bool(m[1]))),
    (ONCE + DETACH_TARGET + r"Spell/Trap(?: Card)? on the field" + DESTROY_TARGET,
     lambda m: ign(".trig .destroySpellTrap", f".detach {m[2]}", once=bool(m[1]))),
    (ONCE + DETACH_TARGET + r"monster on the field" + DESTROY_TARGET,
     lambda m: ign(".trig (.destroyMonster { faceDown := true })", f".detach {m[2]}", once=bool(m[1]))),
    (ONCE + DETACH_TARGET + r"(face-up )?monster your opponent controls" + DESTROY_TARGET,
     lambda m: ign(".trig (.destroyMonster { side := some .opp" + ("" if m[3] else ", faceDown := true")
                   + " })", f".detach {m[2]}", once=bool(m[1]))),
    # Any other target to destroy (`destroy_target`): Evilswarm Ketos, Adreus, Keeper of Armageddon.
    (SELF + r", then target 1 " + DESTROY_WHAT,
     lambda m: ign(f".trig ({destroy_target(m[1], m[2], m[3], trigger=True, verb=m[4])})", ".self")),
    (ONCE + DETACH_TARGET + DESTROY_WHAT,
     lambda m: ign(f".trig ({destroy_target(m[3], m[4], m[5], trigger=True, verb=m[6])})", f".detach {m[2]}",
                   once=bool(m[1]))),
    # Without a cost (once per turn, checked in `classify_monster`), and "This card cannot attack the turn you activate
    # this effect." (`IgnAbility.noAttack`: the scripts' cost needs `GetAttackAnnouncedCount()==0` and registers
    # EFFECT_CANNOT_ATTACK or EFFECT_CANNOT_ATTACK_ANNOUNCE until the End Phase): Chaos Sorcerer ("1 face-up monster on
    # the field; banish that target"), Enishi, Shien's Chancellor ("1 face-up monster; destroy that target": a monster
    # on either field, `LOCATION_MZONE,LOCATION_MZONE`).
    (ONCE + r"You can target 1 (?:" + FIELD_WHAT + r"|(face-up )?(monster)); (destroy|banish) (?:it|that target)\."
     + NO_ATTACK,
     lambda m: ign(f".trig ({destroy_target(m[2] or m[5], m[3] or m[6], m[4] or 'on the field', trigger=True,
                                            verb=m[7])})", once=bool(m[1]), no_attack=bool(m[8]))),
    # Changing battle positions (see SPELL_TEMPLATES): Constellar Hyades changes the opponent's Attack Position and
    # face-down monsters to face-up Defense Position (`ChangePosition(g, POS_FACEUP_DEFENSE, ...)` for every
    # position); Samurai Sword Baron targets a Defense Position monster ("select" in older texts) and changes it to
    # face-up Attack Position.
    (ONCE + DETACH + r"; change all monsters your opponent controls to face-up Defense Position\.",
     lambda m: ign(".trig (.positions false true { atk := true, down := some false })", f".detach {m[2]}",
                   once=bool(m[1]))),
    (r"Once per turn, you can select 1 Defense Position monster your opponent controls\. Change it to face-up Attack "
     r"Position\.",
     lambda m: ign(".trig (.repos false true { dfn := true, down := some true })", once=True)),
    # Discarding hand cards (`IgnCost.discard`): Chiron the Mage, Speedroid Pachingo-Kart, Elemental HERO Wild Wingman
    # (destroy a target), Fabled Valkyrus (draw), Giant Pairfish (Special Summon from the Deck).
    (ONCE + DISCARD + r"(?:, then | to )target 1 " + DESTROY_WHAT,
     lambda m: ign(f".trig ({destroy_target(m[6], m[7], m[8], trigger=True, verb=m[9])})", discard_cost(m),
                   once=bool(m[1]))),
    (ONCE + DISCARD + r"(?:, then | to )target 1 " + POS_DESTROY,
     lambda m: ign(f".trig ({destroy_pos(m[6], m[7])})", discard_cost(m), once=bool(m[1]))),
    (ONCE + DISCARD + r"; draw (1|2) cards?\.",
     lambda m: ign(f".trig (.draw {m[6]})", discard_cost(m), once=bool(m[1]))),
    (ONCE + DISCARD + r"; inflict (\d+) damage to your opponent\.",
     lambda m: ign(f".trig (.damage {m[6]} 0)", discard_cost(m), once=bool(m[1]))),
    (ONCE + DISCARD + rf"; Special Summon 1 {MON_WHO}monster from your Deck\.",
     lambda m: ign(f".trig (.summonCard .deck {card_filter(m[6])} none)", discard_cost(m), once=bool(m[1]))),
    # With the effects negated (`SummonFrom.negate`): Dragonic Warrior ("from your hand or Deck").
    (ONCE + DISCARD + rf"; Special Summon 1 (?:Level (\d+) or lower )?{MON_WHO}monster from your (hand or Deck|Deck)"
     rf"{EXCEPT}{NEGATED}\.",
     lambda m: ign(f".trig (.summonCard {NEGATED_SRC['.handOrDeck' if m[8] == 'hand or Deck' else '.deck']} "
                   f"{card_filter(m[7], **({'maxLevel': m[6]} if m[6] else {}), **excepts(m))} none)",
                   discard_cost(m), once=bool(m[1]))),
    # Gray Wing (`TrigEffect.twice`, `Monster.twice`): `Duel.IsAbleToEnterBP()` (`State.canEnterBP`), a discard cost
    # (REASON_COST+REASON_DISCARD), the target function needs `GetEffectCount(EFFECT_EXTRA_ATTACK)==0`
    # (`State.maxAttacks` below 2, `State.selfOk`), and the operation needs the card face-up. Its EFFECT_EXTRA_ATTACK
    # is EFFECT_FLAG_CANNOT_DISABLE (not lost when the monster's effects are negated) with RESETS_STANDARD (lost when
    # it turns face-down). No "Once per turn": the target check stops a second activation.
    (r"Discard 1 card from your hand during your Main Phase 1\. This monster can attack twice during the Battle "
     r"Phase of this turn\.", lambda m: ign(".trig .twice", ".discard 1 { sort := .any }")),
    # Taking control of a target (`TrigEffect.control`). Number 11: Big Eye (a face-down one too) and Number 34:
    # Terror-Byte only check on resolution that the target is still there (`Take.loose`); Naturia Fruitfly checks the 0
    # DEF again (`TakeIf.noDfn`).
    (ONCE + DETACH_TARGET + r"monster your opponent controls; take control of that monster\." + NO_ATTACK,
     lambda m: ign(".trig (.control { faceDown := true } { loose := true })", f".detach {m[2]}", once=bool(m[1]),
                   no_attack=bool(m[3]))),
    (ONCE + DETACH_TARGET + r"Level (\d+) or lower Attack Position monster your opponent controls; gain control of it "
     r"until the End Phase\.",
     lambda m: ign(f".trig (.control {lean_filter(maxLevel=m[3], minLevel='1', defense='some false')} "
                   "{ loose := true })", f".detach {m[2]}", once=bool(m[1]))),
    (ONCE + r"You can target 1 monster your opponent controls with 0 DEF; take control of that target until the End "
     r"Phase\.", lambda m: ign(".trig (.control {} { only := .noDfn })", once=bool(m[1]))),
    # All of them (`TrigEffect.controlAll`): Possessed Dark Soul needs at least one, and a free zone for each (this card
    # leaves one).
    (r"You can Tribute this face-up card; take control of all face-up Level (\d+) or lower monsters your opponent "
     r"currently controls\.",
     lambda m: ign(f".trig (.controlAll {lean_filter(maxLevel=m[1], minLevel='1')})", ".self")),
    # Bird of Paradise Lost: the cost sends a Tuner from the hand to the GY (`IgnAbility.send`); a face-down target
    # too, only checked on resolution to be still there (`Take.loose`)
    (ONCE + DISCARD + r", then target 1 monster your opponent controls; take control of it until the End Phase\.",
     lambda m: ign(".trig (.control { faceDown := true } { loose := true })", discard_cost(m), once=bool(m[1]))),
    # Two targets whose control is switched (`TrigEffect.swap`, see SWAP), after paying LP (`IgnCost.payLP`: Psychic
    # Jumper) or putting a card from the hand on the bottom of the Deck (`IgnCost.bottom`: Reeze).
    (r"Once per turn: You can pay (\d+) LP, then " + SWAP,
     lambda m: ign(f".trig ({swap_effect(m, 2)})", f".payLP {m[1]}", once=True)),
    (r"Once per turn: You can return 1 card from your hand to the bottom of the Deck to " + SWAP,
     lambda m: ign(f".trig ({swap_effect(m)})", ".bottom 1 { sort := .any }", once=True)),
    # Power Injector: every face-up Psychic monster on both fields, at least one (`Raise.need`)
    (r"Once per turn you can pay (\d+) Life Points to have all face-up Psychic-Type monsters gain (\d+) ATK during "
     r"this turn\.",
     lambda m: ign(f".trig (.raise {{ opp := true, f := {{ races := [.psychic] }}, n := {m[2]}, need := true }})",
                   f".payLP {m[1]}", once=True)),
    # Gear Golem the Moving Fortress (`TrigEffect.direct`, `Monster.direct`): only in Main Phase 1 (`State.selfOk`).
    # The script has no count limit but needs `GetEffectCount(EFFECT_DIRECT_ATTACK)==0`; the text says once per turn.
    (r"Once per turn, during your Main Phase 1: You can pay (\d+) LP; this card can attack your opponent directly this "
     r"turn\.", lambda m: ign(".trig .direct", f".payLP {m[1]}", once=True)),
    # Banishing a card from the opponent's GY (`TrigEffect.banishGrave`): Card Ejector.
    (ONCE + r"You can target 1 " + GRAVE_WHAT + r" in your opponent's (?:GY|Graveyard)" + BANISH_TARGET,
     lambda m: ign(f".trig (.banishGrave {grave_filter(m[2])})", once=bool(m[1]))),
]

# The costs of an ignition effect in front of an effect of BIG_DOES or IGN_MORE: none (once per turn), LP (without
# "Once per turn" the activation spends `Player.effectsLeft`, `IgnAbility.bounded`), detaching, discarding or sending
# hand cards to the GY, Tributing the monster itself.
IGN_THEN = r"(?:; |, then | to )"
IGN_ONCE = r"(?P<co>Once per turn(?:, during your Main Phase)?(?::|,) |Once while face-up on the field: )?"
IGN_BANISH = r"[Yy]ou can banish (?P<c5>\d+) (?P<c6>[^;]+?) from your (?:GY|Graveyard)" + IGN_THEN
IGN_COSTS = [
    (IGN_ONCE + r"[Yy]ou can ", lambda m: ".none"),
    (IGN_ONCE + r"[Yy]ou can pay (?P<cl>\d+) (?:LP|Life Points)" + IGN_THEN, lambda m: f".payLP {m['cl']}"),
    (IGN_ONCE + r"[Yy]ou can detach (?P<cd>[12]) (?:Xyz )?[Mm]aterials? from this card" + IGN_THEN,
     lambda m: f".detach {m['cd']}"),
    (IGN_ONCE + r"[Yy]ou can (?:discard (?P<c1>[12]) (?P<c2>[^;]+?)(?: to the (?:GY|Graveyard))?|"
     r"send (?P<c3>[12]) (?P<c4>[^;]+?) from your hand to the (?:GY|Graveyard))" + IGN_THEN,
     lambda m: ign_discard(m["c1"] or m["c3"], m["c2"] or m["c4"])),
    (SELF + IGN_THEN, lambda m: self_cost(m[0])),
    # Banishing cards from the own GY (`IgnCost.banish`): Gem-Knight Iolite
    (IGN_ONCE + IGN_BANISH, lambda m: ign_banish(m)),
    # A hand card to the top of the Deck (`IgnCost.bottom` with `top`): Koa'ki Meiru Tornado
    (IGN_ONCE + r'[Yy]ou can return 1 "(?P<tc>[^"]+)" from your hand to the top of (?:the|your) Deck' + IGN_THEN,
     lambda m: f".bottom 1 {name_filter(m['tc'])} true"),
]
# Effects that do not make the position bigger, with one of those costs (no template of its own in front of these)
IGN_MORE = [
    # "destroy all other cards on the field." (`Sweep.others`): `aux.ExceptThisCard(e)`, needs another card on the field
    # (`State.selfOk`). Judgment Dragon, Demise, King of Armageddon
    (r"destroy all other cards on the field\.", lambda m: ".sweep { monsters := true, others := true }"),
    (rf'Special Summon 1 "(?P<nm>[^"]+)" from your (?P<src>hand or Deck|hand|Deck){TRIG_POS}{SUMMON_TAIL}\.',
     lambda m: f".summonCard {summon_from(m, m['src'])} {name_filter(m['nm'])} {summon_pos(m['pos'])}"),
    # Gateway Dragon, Cipher Twin Raptor
    (rf"Special Summon 1 {TRIG_LEVEL}{TRIG_WHO}monster from your (?P<src>hand or Deck|hand){TRIG_POS}{EXCEPT}"
     rf"{SUMMON_TAIL}\.",
     lambda m: f".summonCard {summon_from(m, m['src'])} {card_filter(m['who'], **trig_extra(m))} "
               f"{summon_pos(m['pos'])}"),
    # Koa'ki Meiru Ice (a target) and Koa'ki Meiru Tornado (see `born_filter`)
    (r"destroy 1 Special Summoned monster on the field\.", lambda m: f".destroyMonster {born_filter()}"),
    (rf"destroy all Special Summoned monsters {BORN_WHERE}\.", born_sweep),
    # Volcanic Hammerer (`Tally.myGrave`): `Duel.IsExistingMatchingCard` on activation
    (r'inflict damage to your opponent equal to the number of (?P<gv>"[^"]+") monsters in your (?:GY|Graveyard) x '
     r"(?P<gn>\d+)\.", lambda m: f".tally {m['gn']} {{ myGrave := some {card_filter(m['gv'])} }}"),
    # Raidraptor - Fiend Eagle (`TrigEffect.halfHurt` with `whole`): `GetBaseAttack()>0`, checked again on resolution
    (r"target 1 face-up Special Summoned monster your opponent controls; inflict damage to your opponent equal to its "
     r"original ATK on the field\.", lambda m: ".halfHurt { side := some .opp, came := .special } true"),
    # Raidraptor - Rise Falcon: EFFECT_UPDATE_ATTACK with `tc:GetAttack()`, RESET_DISABLE; a target with ATK > 0
    (r"target 1 face-up Special Summoned monster your opponent controls; this card gains ATK equal to that monster's "
     r"current ATK\.",
     lambda m: ".setStat { who := .one { side := some .opp, came := .special }, val := .same, atk := false, "
               "gain := true, own := true, nonzero := true }"),
    # "send 1 DARK monster from your Deck to the GY." (`TrigEffect.dump`, chosen on resolution): Dark Grepher
    (rf"send 1 {TRIG_LEVEL}{TRIG_WHO}(?P<noun>{NOUN_RE}) from your Deck to the (?:GY|Graveyard){EXCEPT}\.",
     lambda m: f".dump {search_filter(m['who'], m['noun'], **trig_extra(m))}"),
]


def ign_discard(n: str, what: str) -> str:
    """The `IgnCost.discard` of `n` hand cards `what` (the filter is always written out)."""
    c = hand_cost(n, what)
    return c if c != f".discard {n}" else f".discard {n} {{ sort := .any }}"


def ign_banish(m: re.Match) -> str:
    """The `IgnCost.banish` of an IGN_BANISH match."""
    return f".banish {m['c5']} {cost_filter(m['c6'])}"


def banish_ign(m: re.Match) -> dict:
    """The ignition effect of a text matched with IGN_BANISH: the effect after the cost is that of an ignition effect
    without a cost."""
    rest = m["then"]
    g = match_template([x for x in IGNITION_TEMPLATES if x[0] != BANISH_THEN], "Once per turn: You can " + rest)
    if g is None or g["cost"] != ".none":
        raise Unsupported(m[0])
    return dict(g, cost=ign_banish(m), once=bool(m["co"]))


def ign_any(cost, does):
    """The template of the cost `cost` (IGN_COSTS) with the effect `does` (BIG_DOES, IGN_MORE)."""
    return cost[0] + does[0], lambda m: ign(f".trig {paren(does[1](m))}", cost[1](m),
                                            once=bool(m.groupdict().get("co")))


IGNITION_TEMPLATES += [ign_any(c, d) for c in IGN_COSTS for d in BIG_DOES + IGN_MORE]
IGNITION_TEMPLATES += [
    # Lady Ninja Yae
    (rf"By discarding (\d) ({ATTR_RE} monster) from your hand to the Graveyard, return all Spell and Trap Cards on "
     r"your opponent's side of the field to the owner's hand\.",
     lambda m: ign(f".trig ({sweep_back('mine := false')})", ign_discard(m[1], m[2])))]
# A second attack for a target (`Pump.twice`, see TWICE_SOLO): the scripts' condition `Duel.IsAbleToEnterBP()`, a
# face-up target you control without EFFECT_EXTRA_ATTACK. Daigusto Phoenix, Blade Armor Ninja, Melomelody the Brass
# Djinn, Shark Fortress.
SECOND_ATTACK = (rf"(?:face-up )?(?P<w>(?:{ATTR_RE})?(?:\"[^\"]+\")?) ?(?P<x>Xyz Monster|monster) you control; "
                 r"(?:this turn, it can attack twice during each Battle Phase|it can make a second attack during each "
                 r"Battle Phase this turn)\.")
IGNITION_TEMPLATES += [
    (ONCE + DETACH_TARGET + SECOND_ATTACK,
     lambda m: ign(f".trig (.pump {{ f := {flux_who(m['w'], side='some .mine', **second_type(m))}, n := 0, "
                   "twice := true })", f".detach {m[2]}", once=bool(m[1])))]


def second_type(m: re.Match) -> dict[str, str]:
    """The `MonsterFilter.type` of a SECOND_ATTACK match."""
    return {"type": "some .xyz"} if m["x"].startswith("Xyz") else {}


# "This effect can only be used once while this card is face-up on the field." (EFFECT_FLAG_NO_TURN_RESET with
# `SetCountLimit(1)`: Wind-Up Soldier, Wind-Up Dog, Wind-Up Warrior), within one turn the same as once per turn
ONCE_UP = r" This effect can (?:only be used|be used only) once while this card is face-up on the field\."
IGNITION_TEMPLATES += [
    (r"(?:During your Main Phase: )?You can " + p + ONCE_UP,
     lambda m, f=f: ign(f".trig {paren(f(m))}", once=True)) for p, f in LEVEL_DOES]

# Cards sent from the field to the GY (see SEND_FIELD): as the cost ("send 1 "Iron Chain" monster you control",
# `IgnCost.tribute` with `send`; the card itself can be sent unless the text says "other": Ultimate Baseball Kid), or a
# target (`TrigEffect.sendMonster`). Dark End Dragon: both its ATK and DEF have to be 500 or more when the effect is
# activated and when it resolves, and the target still has to be the opponent's (`Send.toll`, `Send.still`). Number 50:
# Blackship of Corn: the ATK is compared when the effect is activated only (`IgnEffect.sendBelow`).
SEND_IGN = (r"(?:(Once per turn), y|Y)ou can send (\d) (other )?(.+?) you control to the (?:GY|Graveyard)"
            r"(?: to |; )(inflict (\d+) damage to your opponent|draw (\d+) cards?)\.")
IGNITION_TEMPLATES += [
    (SEND_IGN, lambda m: ign(f".trig (.damage {m[6]} 0)" if m[6] else f".trig (.draw {m[7]})",
                             f".tribute {m[2]} {send_filter(m[4], others=bool(m[3]))} true", once=bool(m[1]))),
    (ONCE + r"You can target 1 monster your opponent controls; this card loses exactly (\d+) ATK(/DEF)?, and if it "
     r"does, send that target to the (?:GY|Graveyard)\.",
     lambda m: ign(".trig (.sendMonster { f := { side := some .opp, faceDown := true }" +
                   (", still := true" if m[3] else "") + f", toll := some {{ up := false, n := {m[2]}" +
                   (", dfn := true" if m[3] else "") + " } })", once=bool(m[1]))),
    (ONCE + DETACH_TARGET + r"face-up monster your opponent controls with ATK less than or equal to this card's; send "
     r"it to the (?:GY|Graveyard), and if you do, inflict (\d+) damage to your opponent\." + NO_ATTACK,
     lambda m: ign(f".sendBelow {m[3]}", f".detach {m[2]}", once=bool(m[1]), no_attack=bool(m[4]))),
]

# An ATK gain of the card itself (`TrigEffect.grow`), an ATK change of every monster (`TrigEffect.raise`) or of a target
# (`TrigEffect.pump`) as an ignition effect; see GROW, RAISE and PUMP_TRIG.
OTHER_TRIBUTE = (rf"You can Tribute 1 (other )?({ATTR_RE}|{RACES_OR_RE}) monster"
                 r"(?:; this card gains| to have this card gain) ")
IGNITION_TEMPLATES += [
    # "Tribute 1 Insect-Type monster to have this card gain 500 ATK": the scripts leave out the card itself, also
    # where the text has no "other" (`Duel.CheckReleaseGroup(tp,f,1,e:GetHandler())`, `MonsterFilter.others`), and can
    # Tribute a face-down monster. Dreadscythe Harvester, Jurrac Tyrannus, Piercing Moray, Hazy Flame Hyppogrif.
    (ONCE + OTHER_TRIBUTE + rf"(\d+) ATK{IN_TURN}\.",
     lambda m: ign(f".trig (.grow {{ n := {m[4]} }})",
                   ".tribute 1 " + lean_filter(m[3], faceDown="true", others="true"), once=bool(m[1]))),
    # Aye-Iron
    (ONCE + rf"You can have this card gain (\d+) ATK{IN_TURN}\." + NO_ATTACK,
     lambda m: ign(f".trig (.grow {{ n := {m[2]} }})", once=bool(m[1]), no_attack=bool(m[3]))),
    # Number 17: Leviathan Dragon
    (ONCE + DETACH + rf"; (?:it|this card) gains (\d+) ATK{IN_TURN}\.",
     lambda m: ign(f".trig (.grow {{ n := {m[3]} }})", f".detach {m[2]}", once=bool(m[1]))),
    # Number 20: Giga-Brilliant ("all monsters you currently control", itself included), Fairy King Albverdich ("all
    # non-EARTH monsters currently on the field"): the scripts need a face-up monster to change (`Raise.need`).
    (ONCE + DETACH + "; " + RAISE,
     lambda m: ign(f".trig ({raise_effect(m, need=True)})", f".detach {m[2]}", once=bool(m[1]))),
    # Flamvell Archer: "all "Flamvell" monsters on the field", but the script only takes your own
    # (`GetMatchingGroup(c54326448.filter,tp,LOCATION_MZONE,0,nil)`), and another one must stay on your field after the
    # Tribute (`cfilter`): `Raise.need`, checked after the cost is paid.
    (r'Once per turn, you can Tribute 1 face-up Pyro-Type monster you control to have all "Flamvell" monsters on the '
     r"field gain 800 ATK until the End Phase\.",
     lambda m: ign(f".trig (.raise {{ f := {series_monsters('Flamvell')}, n := 800, need := true }})",
                   ".tribute 1 { races := [.pyro] }", once=True)),
    # Winged Minion: the target is chosen after the Tribute.
    (rf"Tribute this card, then target 1 ({RACE_RE}) monster on the field; it gains (\d+) ATK(/DEF)? while face-up in "
     r"the Monster Zone\.",
     lambda m: ign(f".trig (.pump {{ f := {lean_filter(m[1])}, n := {m[2]}{', dfn := true' if m[3] else ''} }})",
                   ".self")),
    # "You can target 1 monster on the field; change its battle position." (Karakuri Shogun mdl 00 "Burei"):
    # `ChangePosition(tc,POS_FACEUP_DEFENSE,POS_FACEUP_ATTACK,POS_FACEUP_ATTACK,POS_FACEUP_ATTACK)`
    (ONCE + r"You can target 1 monster on the field; change its battle position\.",
     lambda m: ign(".trig (.repos true true { atk := true, dfn := true, down := some true })", once=bool(m[1]))),
]

# ATK changes to a value as an ignition effect (`TrigEffect.setStat`, see SET_CH), of a target or of the card itself
# (`SetWho.me`, lost when its effects are negated: RESET_DISABLE, `SetStat.own`).
SET_TARGET = rf"target 1 {SET_WHO}; {SET_CH}"
SET_ME = rf"(?:this card's ATK becomes double its original ATK){SET_TIME}\."
SET_ME_YOU = (rf"You can (?:make this card's ATK become double its original ATK{SET_TIME}\.|double the original ATK of "
              r"this card once per turn\.)")
IGNITION_TEMPLATES += [
    # Odin, Father of the Aesir
    (ONCE + rf"You can make this card be unaffected by ({IMMUNE_RE}) until the end of this turn\.",
     lambda m: ign(f".trig (.grow {{ immune := some {immune_rec(m[2])} }})", once=bool(m[1]))),
]
# "Destroy this card" during the End Phase is after the turn the model covers.
SET_ME_END = (r"(?: Once per turn, during the End Phase, if this effect was activated: Destroy this card\."
              r"| If you used this effect, destroy this card during the End Phase\.)?")
IGNITION_TEMPLATES += [
    (ONCE + rf"You can {SET_TARGET}{SET_TIME}\.", lambda m: ign(f".trig ({set_one(m)})", once=bool(m[1]))),
    # Mist Bird Clausolas: its effects are negated too (`SetStat.negate`), if its ATK became 0
    (ONCE + rf"You can {SET_TARGET}, and if it does, its effects are negated\. These changes last until the end of "
     r"this turn\.", lambda m: ign(f".trig ({set_one(m, negate=True)})", once=bool(m[1]))),
    (ONCE + rf"{DETACH}, then {SET_TARGET}{SET_TIME}\.",
     lambda m: ign(f".trig ({set_one(m)})", f".detach {m[2]}", once=bool(m[1]))),
    # Dark Rebellion Xyz Dragon: this card gains the same half (`SetStat.gain`)
    (ONCE + rf"{DETACH}, then {SET_TARGET}, and if it does, this card gains that lost ATK\.",
     lambda m: ign(f".trig ({set_one(m, gain=True)})", f".detach {m[2]}", once=bool(m[1]))),
    (SELF + rf", then {SET_TARGET}{SET_TIME}\.", lambda m: ign(f".trig ({set_one(m)})", ".self")),
    # "Tribute 1 other "Chronomaly" monster": the scripts can Tribute a face-down one, never the card itself
    # (`Duel.CheckReleaseGroup(tp,Card.IsSetCard,1,e:GetHandler(),0x70)`)
    (ONCE + rf'You can Tribute 1 other ("[^"]+") monster, then {SET_TARGET}{SET_TIME}\.',
     lambda m: ign(f".trig ({set_one(m)})",
                   ".tribute 1 " + series_monsters(m[2].strip('"')).removesuffix(" }")
                   + ", faceDown := true, others := true }", once=bool(m[1]))),
    # Cybernetic Magician: the cost is paid before the target is chosen
    (rf"You can discard (\d+) cards? to {SET_TARGET}{SET_TIME}\.",
     lambda m: ign(f".trig ({set_one(m)})", f".discard {m[1]} {{ sort := .any }}")),
    # Reptilianne Medusa: a hand card sent to the GY (REASON_COST, not a discard: `send_cost`), and the target cannot
    # change its battle position (EFFECT_CANNOT_CHANGE_POSITION, `SetStat.noTurn`)
    (r"Send 1 card from your hand to the Graveyard and select 1 face-up monster your opponent controls\. The ATK of "
     r"the selected monster becomes 0, and it cannot change its battle position\.",
     lambda m: ign(f".trig ({set_stat('(.one { side := some .opp })', '(.const 0)', noTurn=True)})",
                   ".discard 1 { sort := .any }")),
    # Blackwing - Hurricane the Tornado: the current ATK of a Synchro Monster on either field (`SetStat.copy`)
    (ONCE + rf"You can target 1 (Fusion|Synchro|Xyz) Monster on the field; this card's ATK becomes that monster's "
     rf"current ATK{SET_TIME}\.",
     lambda m: ign(".trig (" + set_stat(f"(.one {lean_filter(None, type='some .' + m[2].lower())})", ".same", copy=True)
                   + ")", once=bool(m[1]))),
    # Pilgrim Reaper: the script needs 5 cards in both Decks (`IsPlayerCanDiscardDeck(tp,5)` and `(1-tp,5)`)
    (rf"{DETACH}; each player sends the top (\d+) cards from their Deck to the GY \(or their entire Deck, if less than "
     r"\2\)\.", lambda m: ign(f".trig (.mill {m[2]} {m[2]} true)", f".detach {m[1]}")),
    (ONCE + rf"{DETACH}; {SET_ME}",
     lambda m: ign(f".trig ({set_stat('.me', '(.orig 2)', own=True)})", f".detach {m[2]}", once=bool(m[1]))),
    (ONCE + SET_ME_YOU + SET_ME_END + NO_ATTACK,
     lambda m: ign(f".trig ({set_stat('.me', '(.orig 2)', own=True)})", once=bool(m[1]) or "once per turn" in m[0],
                   no_attack=bool(m[2]))),
]

# The cost of Tributing 1 monster described by an archetype, a name, "other", "except" (TRIB_X, the last templates):
# `Duel.CheckReleaseGroup(tp,f,1,nil)`, with `e:GetHandler()` for "other" (`MonsterFilter.others`); a face-down one can
# be Tributed unless the text says "face-up" (the scripts have `IsFaceup()` for exactly those). Gravekeeper's
# Cannonholder, Man-Thro' Tro' ("Normal Monster (except a Token)": `MonsterFilter.noToken`), Anti-Aircraft Flower
# (damage); Golden Flying Fish, Gravekeeper's Descendant, Genex Doctor, Worm King, Mecha Sea Dragon Plesion, Launcher
# Commander, Arcane Archer of the Forest (destroy a target: the older texts say "select" or only "destroy 1 card", their
# scripts have EFFECT_FLAG_CARD_TARGET); Golden Dragon Summoner, Dragunity Darkspear, RAM Clouder (BIG_DOES). Tradetoad
# does not match (its exception "Frog the Jam" is not the name of a card in the data).
TRIB_X = (r"(?:(?P<tn>Once per turn)(?::|,) )?(?:[Yy]ou can Tribute|By [Tt]ributing) 1 "
          r"(?P<tx>(?:other )?(?:face-up )?(?:[^,;.\"]*(?:\"[^\"]+\" )?(?:monster|Monster \(except a Token\))"
          r"(?:, except \"[^\"]+\")?|\"[^\"]+\"))(?: on your side of the field)?(?:; |, then | to |, )")


def tribute_x(what: str) -> str:
    """The `IgnCost.tribute` of TRIB_X's `tx`."""
    if named := re.fullmatch(r'(face-up )?"([^"]+)"', what):
        if named[2] not in ZH_BY_EN:
            raise Unsupported(what)
        extra = {"names": "[" + json.dumps(ZH_BY_EN[named[2]], ensure_ascii=False) + "]"}
        return ".tribute 1 " + lean_filter(None, **extra, **({} if named[1] else {"faceDown": "true"}))
    m = re.fullmatch(rf'(?P<o>other )?(?P<up>face-up )?(?P<who>{ATTR_RE} |{RACE_RE}(?:-Type)? )?(?:"(?P<ser>[^"]+)" )?'
                     r'(?P<nt>Normal Monster \(except a Token\)|monster)(?:, except "(?P<ex>[^"]+)")?', what)
    if not m or (m["ser"] and m["ser"] not in SERIES) or (m["ex"] and m["ex"] not in ZH_BY_EN):
        raise Unsupported(what)
    extra = {}
    if m["ser"]:
        extra["series"] = "some " + json.dumps(m["ser"], ensure_ascii=False)
    if m["nt"] != "monster":
        extra |= {"type": "some .normal", "noToken": "true"}
    if not m["up"]:
        extra["faceDown"] = "true"
    if m["o"]:
        extra["others"] = "true"
    if m["ex"]:
        extra["notNames"] = "[" + json.dumps(ZH_BY_EN[m["ex"]], ensure_ascii=False) + "]"
    return ".tribute 1 " + lean_filter(m["who"], **extra)


TRIB_X_THEN = [
    (r"inflict (\d+) (?:damage to your opponent|points of damage to your opponent's Life Points)\.",
     lambda m: f".damage {m[1]} 0"),
    (r"target 1 " + DESTROY_WHAT, lambda m: destroy_target(m[1], m[2], m[3], trigger=True, verb=m[4])),
    # Snyffus has "1 face-up card" (`Card.IsFaceup`, at resolution too)
    (r"select (?:and destroy 1 (face-up )?card (on the field|your opponent controls)|1 card (on the field|your "
     r"opponent controls), and destroy it)\.",
     lambda m: destroy_target(m[1], "card", m[2] or m[3], trigger=True)),
    (r"destroy 1 (monster|Spell or Trap Card) on the field\.",
     lambda m: destroy_target(None, m[1].replace(" or ", "/"), "on the field", trigger=True)),
    # Lemon Magician Girl
    (r"draw (\d+) cards?\.", lambda m: f".draw {m[1]}"),
    (rf"add 1 {SEARCH_WHO} from your Deck to your hand\.", lambda m: f".search {search_filter(m[1], m[2])} false"),
] + BIG_DOES


def tribute_ign(m: re.Match) -> dict:
    """The ignition effect of a text matched with TRIB_X: the cost, then one of TRIB_X_THEN."""
    e = match_template(TRIB_X_THEN, m["then"])
    if e is None:
        raise Unsupported(m[0])
    return ign(f".trig ({e})" if " " in e else f".trig {e}", tribute_x(m["tx"]), once=bool(m["tn"]))


IGNITION_TEMPLATES += [
    # Blackwing - Ghibli the Searing Wind: EFFECT_SET_BASE_ATTACK_FINAL and _DEFENSE_FINAL on the card itself
    (ONCE + rf"You can switch the original ATK and DEF of this card{IN_TURN}\.",
     lambda m: ign(f".trig ({set_stat('.me', '.swapOrig', 'ATK/DEF', own=True)})", once=bool(m[1]))),
    (TRIB_X + r"(?P<then>.+)", tribute_ign),
    # A hand card sent to the GY or discarded (`discard_cost`): Armed Dragon LV10 (the face-up ones), Darklord Zerato
    # (all of them); Cranium Fish ("1 face-down card": a target, still face-down at resolution)
    (ONCE + DISCARD + r"; destroy all (face-up )?monsters your opponent controls\.",
     lambda m: ign(".trig (.destroyMonsters false true " + ("{}" if m[6] else "{ faceDown := true }") + ")",
                   discard_cost(m), once=bool(m[1]))),
    (ONCE + DISCARD + r" to destroy 1 face-down card\.",
     lambda m: ign(".trig (.destroyCard { faceUp := false })", discard_cost(m), once=bool(m[1]))),
]

# "You can banish 1 monster from your GY to target 1 face-up monster on the field; destroy that target."
# (`IgnCost.banish`: `SelectMatchingCard` from LOCATION_GRAVE, then `Remove(g,POS_FACEUP,REASON_COST)`) in front of any
# effect of the templates above: Future Samurai
BANISH_THEN = IGN_ONCE + IGN_BANISH + r"(?P<then>.+)"
IGNITION_TEMPLATES += [(BANISH_THEN, banish_ign)]


# An ignition effect that no template above knows, read in parts (`ign_parts`): when it can be activated (`ign_head`:
# "Once per turn", `IgnAbility.once`; "If you control ...", `IgnAbility.ifs`; "if this card was Normal or Special
# Summoned this turn", `IgnAbility.risen`), the cost (IGN_PAYS), and the effect (`ign_rest`): that of an ignition effect
# without a cost, of a trigger effect (TRIG_DOES, only the kinds in TRIG_AS_IGN) or one of IGN_DOES.
# The conditions are those of the scripts' SetCondition: looked at when the effect is activated only.
CARD_BY_EN: dict[str, dict] = {}  # filled in by `generate`: each card by its English name


def fits_self(who: str) -> bool:
    """Whether the card being classified is itself what `who` (an Attribute, Types, an archetype) says: "another X
    monster" is then 2 of them with itself."""
    c, rest = CARD_BY_EN[THIS_CARD[0]], re.sub(r'"[^"]+"', "", who)
    attrs, races = re.findall(ATTR_RE, rest), re.findall(RACE_RE, rest)
    series = re.findall(r'"([^"]+)"', who)
    return ((not attrs or c.get("attribute") in attrs) and (not races or c["typeLine"][0] in races)
            and (not series or any(x in (c.get("archetypes") or []) for x in series)))


def ign_ifs(x: str) -> dict:
    """The conditions of "If `x`: You can ..." for an ignition effect: `ifs` (a list of `Control`, itself counted),
    `noHand`, and `ifZh`, the same in Chinese; anything else raises `Unsupported`."""
    if m := re.fullmatch(r"(.+) and have no cards in your hand", x):
        r = ign_ifs(m[1])
        return dict(r, noHand=True, ifZh=r["ifZh"] + "，自己没有手卡")
    if x == "you have no cards in your hand":
        return {"noHand": True, "ifZh": "自己没有手卡"}
    # `Duel.GetFieldGroupCount(tp,LOCATION_MZONE,0)<=1`: a face-down one counts. Missing Force
    if x == "you control no other monsters":
        return {"ifs": "[{ count := 2, faceDown := true, no := true }]", "ifZh": "自己场上没有别的怪兽"}
    if m := re.fullmatch(r"your opponent controls an?(?: face-up)? monster with (\d+) or more ATK", x):
        return {"ifs": f"[{{ foe := true, minAtk := {m[1]} }}]", "ifZh": f"对方场上有攻击力 {m[1]} 以上的怪兽"}
    if x == "your opponent controls a monster":
        return {"ifs": "[{ foe := true, faceDown := true }]", "ifZh": "对方场上有怪兽"}
    # "another "Six Samurai" monster", "at least 2 other Cyberse monsters":
    # `IsExistingMatchingCard(...,1,e:GetHandler())`
    if m := re.fullmatch(r"you control (?:another|at least (\d+) other) (?:face-up )?(.+?) monsters?", x):
        if not fits_self(m[2]):
            raise Unsupported(x)
        n = int(m[1] or 1)
        return {"ifs": f"[{{ filter := {strict_filter(m[2])}, count := {n + 1} }}]",
                "ifZh": f"自己场上有这张卡以外的{who_zh(m[2])}怪兽" + (f" {n} 只以上" if n > 1 else "")}
    if m := re.fullmatch(r'you control an? (.+?) monster (?:other than|, except) ("[^"]+")', x):
        return {"ifs": f"[{{ filter := {strict_filter(m[1], **{'except': f'[{name_zh(m[2])}]'})} }}]",
                "ifZh": f"自己场上有{m[2] and '「' + json.loads(name_zh(m[2])) + '」'}以外的{who_zh(m[1])}怪兽"}
    kind, lean, zh = field_cond(x)
    m = re.fullmatch(r", ifControl := (\[.*\])", lean)
    if kind != "ctl" or not m:
        raise Unsupported(x)
    return {"ifs": m[1], "ifZh": zh}


def ign_head(text: str) -> tuple[str, dict] | None:
    """The text of an ignition effect from "You can" on, and the fields of its conditions; None if it does not begin
    like one."""
    out: dict = {}
    if m := re.match(r"Once per turn(?:: |, )", text):
        out["once"], text = True, text[m.end():]
    if m := re.match(r"[Dd]uring your Main Phase(?:: |, )", text):
        text = text[m.end():]
    # Raidraptor - Vanishing Lanius: a flag set by EVENT_SUMMON_SUCCESS and EVENT_SPSUMMON_SUCCESS
    if m := re.match(r"[Ii]f this card was Normal or Special Summoned this turn: ", text):
        out |= {"risen": True, "ifZh": "这张卡召唤·特殊召唤的回合"}
        text = text[m.end():]
    elif m := re.match(r"[Ii]f ([^:;]+): (?=[Yy]ou can )", text):
        out |= ign_ifs(m[1])
        text = text[m.end():]
    # Worm Erokin's old text without "you can": an ignition effect too, which can be left alone
    if out and re.match(r"select 1 face-up [^.]* and change it to face-down Defense Position\.", text):
        return text, out
    text = text[:1].upper() + text[1:]
    return (text.removeprefix("You can "), out) if text.startswith("You can ") else None


def field_card(what: str) -> str:
    """The `CardFilter` of a face-up card you control that is sent to the GY as a cost: "\"Umi\"", "Continuous Spell
    Card", "Spell/Trap"."""
    if named := re.fullmatch(r'"([^"]+)"', what):
        return name_filter(named[1])
    return cost_filter(what)


def pair_cost(m: re.Match) -> str:
    """`IgnCost.pair`: this card and another monster (`Duel.CheckReleaseGroup(tp,f,1,c)`, or banished with this card,
    `IsAbleToRemoveAsCost`), a face-down one too if the text does not say "face-up"."""
    w = re.fullmatch(r'(?P<o>other )?(?P<up>face-up )?(?P<who>.*?) ?(?P<nt>[Mm]onster|Normal Monster)'
                     r'(?:, except (?P<ex>"[^"]+"))?', m["px"])
    if not w:
        raise Unsupported(m["px"])
    extra = {}
    if w["who"].startswith('"'):
        extra["series"] = series_monsters(w["who"].strip('"')).removeprefix("{ series := ").removesuffix(" }")
    elif w["who"] and not re.fullmatch(rf"{ATTR_RE}|{RACES_OR_RE}", w["who"]):
        raise Unsupported(m["px"])
    if w["nt"] == "Normal Monster":
        extra["type"] = "some .normal"
    if not w["up"]:
        extra["faceDown"] = "true"
    if w["ex"]:
        extra["notNames"] = f"[{name_zh(w['ex'])}]"
    f = lean_filter(None if w["who"].startswith('"') else w["who"] or None, **extra)
    return f".pair {f}" + (" true" if m["pb"] == "banish" else "")


# The cost of an ignition effect, the whole text between "You can" and "; ", ", then " or " to " (the second part of a
# pair: fields besides `cost`)
IGN_PAYS = [
    (r"pay (\d+) (?:LP|Life Points)", lambda m: f".payLP {m[1]}"),
    (r"detach ([12]) (?:Xyz )?[Mm]aterials? from this card", lambda m: f".detach {m[1]}"),
    (r"discard ([12]) (.+?)(?: to the (?:GY|Graveyard))?", lambda m: ign_discard(m[1], m[2])),
    (r"send ([12]) (.+?) from your hand to the (?:GY|Graveyard)", lambda m: ign_discard(m[1], m[2])),
    (r"Tribute this card", lambda m: ".self"),
    (r"send this (?:face-up )?card(?: you control| from the field)? to the (?:GY|Graveyard)", lambda m: ".self true"),
    (r"(?:banish|remove from play) (\d+) (.+?) (?:from|in) your (?:GY|Graveyard)",
     lambda m: f".banish {m[1]} {cost_filter(m[2])}"),
    # Gozuki
    (rf"banish 1 ({RACE_RE}) monster from your GY, except (\"[^\"]+\")",
     lambda m: f".banish 1 {card_filter(m[1], **{'except': '[' + name_zh(m[2]) + ']'})}"),
    # Beautunaful Princess (`IsAbleToRemoveAsCost`, `Duel.Remove`)
    (r"banish this card", lambda m: ".self false true"),
    # "another face-up "Six Samurai" monster": Legendary Six Samurai - Mizuho (the opponent's cannot be Tributed here)
    (r"Tribute (another|1) (.+?)(?: you control)?",
     lambda m: tribute_x(("other " if m[1] == "another" else "") + m[2])),
    # A face-up card of the field sent to the GY (`Cost.pick`): `IsAbleToGraveAsCost`, `LOCATION_ONFIELD` (Beetron:
    # any Spell/Trap) or `LOCATION_SZONE` with `GetType()==TYPE_SPELL+TYPE_CONTINUOUS`. Beetron, Gravi-Crush Dragon,
    # Magna-Slash Dragon, Levia-Dragon - Daedalus
    (r"send 1 face-up (.+?) you control to the (?:GY|Graveyard)",
     lambda m: f".pick {{ f := {field_card(m[1])}, field := true }}"),
    # `not c:IsPublic()`, then `Duel.ConfirmCards`: the card stays in the hand. Amores of Prophecy, Koa'ki
    # Meiru Urnight
    (r"reveal 1 (.+?) in your hand",
     lambda m: f".pick {{ f := {field_card(m[1])}, hand := true, how := .reveal }}"),
    (PICK_COST, pick_cost),
    (r"(?P<pb>Tribute) this card and 1 (?P<px>.+?)", pair_cost),
    (r"(?P<pb>banish) this (?:face-up )?card(?: you control)? and 1 (?P<px>.+?) you control", pair_cost),
]
# The kinds of `TrigEffect` that mean the same as an ignition effect: none that is about the event of a trigger
TRIG_AS_IGN = ("draw", "gainLP", "damage", "destroyMonster", "destroySpellTrap", "destroyCard", "destroyCards", "raise",
               "setStat", "pump", "summonCard", "search", "graves", "sweep", "bounce", "bounceSets",
               "bounceCards", "control", "positions", "repos", "tally", "recover", "reborn", "toFaceDown", "tokens",
               "fromExtra", "destroyMonsters", "dump", "mill", "swarm", "sendMonster", "grow", "ward", "halfHurt",
               "drawTo", "fusion")
# `More`: of these only the choice at resolution (`More.either`)
MORE_AS_IGN = (".more (.either ",)
# "monster on the field", "Level 5 or higher non-DARK monster your opponent controls" (a target that is destroyed)
WHICH = (rf'(?P<wf>face-up )?(?:Level (?P<wl>\d+) or (?P<wh>higher|lower) )?(?:non-(?P<wn>{ATTR_RE}) )?'
         rf'(?P<ww>{ATTR_RE}|{RACES_OR_RE}|)(?P<ws>"[^"]+"|) ?monster (?P<wo>on the field|you control|your opponent '
         r"controls)")
DESTROY_IT = r"; destroy (?:it|that (?:target|monster|card))\."


def which_filter(m: re.Match) -> str:
    """The `MonsterFilter` of WHICH: a face-up monster, unless the text says nothing about it (`faceDown`)."""
    extra = {"you control": {"side": "some .mine"}, "your opponent controls": {"side": "some .opp"}}.get(m["wo"], {})
    if m["wl"]:
        extra["minLevel" if m["wh"] == "higher" else "maxLevel"] = m["wl"]
        if m["wh"] == "lower":
            extra["minLevel"] = "1"
    if m["wn"]:
        extra["notAttrs"] = f"[.{ATTR_LEAN[m['wn']]}]"
    if m["ws"]:
        extra["series"] = series_monsters(m["ws"].strip('"')).removeprefix("{ series := ").removesuffix(" }")
    if not (m["wf"] or m["wl"] or m["wn"] or m["ww"] or m["ws"]):
        extra["faceDown"] = "true"
    return lean_filter(m["ww"] or None, **extra)


THAN_STAT = {"original ATK": ".base", "ATK": ".atk", "DEF": ".dfn"}


def than_effect(m: re.Match, stat: str, more: bool, eq: bool) -> str:
    """`IgnEffect.vs`: destroy a target whose ATK (DEF, original ATK) compares with the ATK of this card
    (`Send.than`, `Send.kill`), looked at again on resolution with both face-up."""
    fields = [f"stat := {THAN_STAT[stat]}"] * (stat != "ATK") + ["more := true"] * more + ["eq := true"] * eq
    side = "f := { side := some .opp }" if m["wo"] == "your opponent controls" else "f := {}"
    return f".vs {{ {side}, than := some {{ {', '.join(fields)} }}, kill := true }}"


OWN_ATK = r"(?:this card's(?: current)?(?: ATK)?|the ATK of this card|that of this card)"
VS_WHERE = r"(?P<wo>on the field|your opponent controls)"
IGN_DOES = [
    (rf"target 1 {WHICH}{DESTROY_IT}", lambda m: f".trig (.destroyMonster {which_filter(m)})"),
    # Fabled Gallabas, Elemental HERO Thunder Giant, Freed the Brave Wanderer
    (rf"target 1 (?:face-up )?monster {VS_WHERE} with (?P<st>original ATK|ATK|DEF) (?:less than or equal|equal or less "
     rf"than|(?P<lt>less than|lower than)) (?:to )?{OWN_ATK}{DESTROY_IT}",
     lambda m: than_effect(m, m["st"], False, not m["lt"])),
    (rf"target 1 (?:face-up )?monster {VS_WHERE} with (?P<mo>higher|lower|less) ATK than this (?:face-up )?card"
     rf"{DESTROY_IT}", lambda m: than_effect(m, "ATK", m["mo"] == "higher", False)),
    # "inflict 100 damage to your opponent for each FIRE monsters in your Graveyard" (Flame Spirit Ignis):
    # `IsExistingMatchingCard(Card.IsAttribute,tp,LOCATION_GRAVE,0,1,nil,...)` before the cost
    (rf"inflict (?P<n>\d+) damage to your opponent for each (?P<w>(?:{ATTR_RE}|{RACE_RE}(?:-Type)?) )monsters? in your "
     r"(?:GY|Graveyard)\.", lambda m: f".trig (.tally {m['n']} {{ myGrave := some {card_filter(m['w'])} }})"),
    # Missing Force: a face-down one too, only checked on resolution to be still there (`Take.loose`)
    (r"target 1 monster your opponent controls; take control of (?:it|that target) until the End Phase\.",
     lambda m: ".trig (.control { faceDown := true } { loose := true })"),
    # "Gem-Knight" Fusion Monster in your GY (Gem-Knight Emerald): a properly Summoned one (`Card.canRevive`)
    (rf'target 1 (?P<w>"[^"]+") (?P<k>Fusion|Synchro|Xyz|Ritual) Monster in your (?:GY|Graveyard); Special Summon '
     r"(?:it|that target)(?: from the (?:GY|Graveyard))?\.",
     lambda m: f".trig (.reborn {card_filter(m['w'], how='some .' + m['k'].lower())} false)"),
    # Worm Tentacles: this card (`Monster.twice`), `Duel.IsAbleToEnterBP()`
    (r"allow this card to attack twice during the same Battle Phase\.", lambda m: ".trig .twice"),
    # Raider's Knight
    (RANK_UP_ME, lambda m: f".trig ({rank_up_me(m)})"),
    # Zoodiac Broadbull (`IsSummonableCard`: `SpecCond.summonable`)
    (rf"add 1 ({RACES_RE}(?:-Type)?) monster, that can be Normal Summoned/Set, from your Deck to your hand\.",
     lambda m: f".trig (.search {card_filter(m[1].replace('-Type', ''), only='some .summonable')} false)"),
    # Cyber Dragon Infinity: a face-up Attack Position monster of either player, not this card (`Stack.on`)
    (r"target 1 face-up Attack Position monster on the field; attach it to this card as material\.",
     lambda m: ".trig (.more (.stack { what := .field { defense := some false, others := true }, on := .me }))"),
    # Kurivolt, Overlay Owl
    (r"target 1 Xyz Monster that has material; detach 1 material from it\.",
     lambda m: ".trig (.more (.strip { f := { type := some .xyz, mats := true }, on := .aim }))"),
    (r"detach 1 Xyz Material from a monster on the field\.", lambda m: f".trig ({STRIP_ANY})"),
    # Cyber Kirin: EFFECT_CHANGE_DAMAGE of the damage by effects only
    (r"make any effect damage you take this turn 0\.",
     lambda m: ".trig (.relief { hurt := some { battle := false } })"),
]


def ign_rest(rest: str) -> str | None:
    """The `IgnEffect` of the text `rest` after "You can" and the cost, or None."""
    for text in ("You can " + rest, "Once per turn: You can " + rest):
        g = match_template(IGNITION_TEMPLATES, text)
        if g and g["cost"] == ".none" and not any(g.get(k) for k in ("noAttack", "oath", "send", "limit", "follow")):
            return g["effect"]
    # "Special Summon that Insect monster": the target
    rest = re.sub(rf"\bthat {RACE_RE} monster\b", "that monster", rest)
    e = match_template(TRIG_DOES, "you can " + rest) or match_template(TRIG_DOES, rest)
    if e and (re.match(r"\.(\w+)", e)[1] in TRIG_AS_IGN or e.startswith(MORE_AS_IGN)) and "mat := true" not in e:
        # an optional effect needs enough cards in the Deck (`IsPlayerCanDiscardDeck`): Valkyrie Sechste
        return f".trig ({e} true)" if e.startswith(".mill ") else f".trig {paren(e)}"
    return match_template(IGN_DOES, rest)


def ign_parts(text: str) -> dict | None:
    """The ignition effect of `text` read in parts, or None."""
    try:
        head = ign_head(text)
    except Unsupported:
        return None
    if head is None:
        return None
    body, more = head
    if e := ign_rest(body):
        return ign(e) | more
    for sep in re.finditer(IGN_THEN, body):
        # "send 1 X from your Deck to the GY, then add ..." is one effect without a cost (Chemicritter Carbo Crab)
        if sep[0] == ", then " and not body[sep.end():].startswith("target "):
            continue
        if (cost := match_template(IGN_PAYS, body[:sep.start()])) and (e := ign_rest(body[sep.end():])):
            return ign(e, cost) | more
    return None


def ignition_of(text: str) -> dict | None:
    """The ignition effect (`ign`) whose whole text is `text`, or None."""
    return match_template(IGNITION_TEMPLATES, text) or (
        ("ou can " in text or text.startswith("Once per turn")) and ign_parts(text)) or None

# Effect Monsters with one quick effect activated from the field (`QuickAbility`), alone or next to other effects
# (`or_quick`). Its cost is an `IgnCost`; without one that is used up (`QuickAbility.bounded`) and without "once" the
# activation spends `Player.effectsLeft`.


def quick(trigger: str, effect: str, tribute: bool = False, once: bool = False, opp_turn: bool = False,
          attacked: bool = False, no_special: bool = False, detach: int = 0, forced: bool = False,
          main_only: bool = False, cost: str = ".none", **flags: bool) -> dict:
    """A quick effect; `flags` are other fields of `QuickAbility` (QUICK_FLAGS)."""
    return {"trigger": trigger, "effect": effect, "once": once, "nameOnce": False, "oppTurn": opp_turn,
            "attacked": attacked, "noSpecial": no_special, "forced": forced, "mainOnly": main_only,
            "cost": ".self" if tribute else f".detach {detach}" if detach else cost} | flags


# The `Bool` fields of `QuickAbility` with their Chinese in COVERAGE.md
QUICK_FLAGS = {"once": "", "nameOnce": "", "oppTurn": "对方回合", "myTurn": "自己回合", "attacked": "这张卡被攻击时",
               "special": "这张卡是特殊召唤的",
               "aimed": "以这张卡为对象", "others": "这张卡以外的怪兽的效果", "noHand": "自己没有手卡",
               "mainOnly": "主要阶段", "forced": "必发", "send": "", "perBattle": "1 次战斗只能 1 次"}


QUICK_TEMPLATES = [
    (r"You can Tribute this card to activate its effect\. If you do, monsters you control cannot be destroyed "
     r"by battle, and you take no Battle Damage, during this turn\. This effect can be activated during "
     r"either player's turn\.",
     lambda m: quick(".free", ".waboku", tribute=True)),
    (r"This effect can be used during either player's turn\. When your opponent activates a Trap Card, "
     r"Tribute this face-up card to negate the activation of the Trap Card and destroy it\.",
     lambda m: quick(".oppTrap", ".negateActivation {}", tribute=True)),
    (r"During your opponent's turn, when your opponent activates a Spell Card \(Quick Effect\): You can "
     r"Tribute this card; negate the activation, and if you do, destroy it\.",
     lambda m: quick(".oppSpell", ".negateActivation {}", tribute=True, opp_turn=True)),
    (r"Once while face-up on the field, during damage calculation in your opponent's turn, if this card is "
     r"being attacked \(Quick Effect\): You can target the attacking monster; make that target's ATK 0 "
     r"during damage calculation only\.",
     lambda m: quick(".damageCalc", ".zeroAttacker", once=True, opp_turn=True, attacked=True)),
    # No "You can": the effect is mandatory (the Japanese text says 「発動する」; ygopro's EFFECT_TYPE_QUICK_F).
    (r"Cannot be Special Summoned\. When a monster effect is activated \(Quick Effect\): Tribute this face-up "
     r"card; negate the activation, and if you do, destroy that monster\.",
     lambda m: quick("(.monsterEffect false)", ".negateActivation {}", tribute=True, no_special=True,
                     forced=True)),
    # Koa'ki Meiru Guardian (the End Phase upkeep is left out, PHASE_SENTENCE)
    (r"When a monster effect is activated \(Quick Effect\): You can Tribute this card; negate the activation, and if "
     r"you do, destroy that monster\.",
     lambda m: quick("(.monsterEffect false)", ".negateActivation {}", tribute=True)),
    # Xyz Monsters (the cost is detaching materials).
    (r"(Once per turn )?\(Quick Effect\): " + DETACH_TARGET + r"Spell/Trap(?: Card)? on the field"
     + DESTROY_TARGET,
     lambda m: quick(".free", ".removeSpellTrap false", once=bool(m[1]), detach=int(m[2]))),
    (r"(Once per turn, w|W)hen your opponent activates a Spell/Trap Card \(Quick Effect\): " + DETACH
     + r"; negate the activation, and if you do, destroy it\.",
     lambda m: quick(".oppSpellTrap", ".negateActivation {}", once=m[1] != "W", detach=int(m[2]))),
    # ATK changes to a value (`Effect.setStat`, see SET_CH): Number 94: Crystalzero. The script has
    # EFFECT_FLAG_DAMAGE_STEP; the model has no window there (see PUMP).
    (r"During either player's turn: " + DETACH + rf", then {SET_TARGET}{SET_TIME}\.",
     lambda m: quick(".free", set_one(m), detach=int(m[1]))),
    # Performapal Whip Snake: `ph==PHASE_MAIN1 or ph==PHASE_MAIN2` (`QuickAbility.mainOnly`), a monster with a DEF
    # (`IsDefenseAbove(0)`, `SetStat.needsDef`) on either field
    (rf"Once per turn, during either player's Main Phase: You can target 1 face-up monster on the field; switch its "
     rf"current ATK and DEF{SET_TIME}\.",
     lambda m: quick(".free", set_stat("(.one {})", ".swap", "ATK/DEF"), once=True, main_only=True)),
    # Cat Shark: only face-up at resolution (`tc:IsFaceup()`); the monster targeted can be itself
    (r"Once per turn \(Quick Effect\): " + DETACH + r", then target 1 Rank (\d+) or lower Xyz Monster you control; its "
     rf"ATK/DEF become double its original ATK/DEF{SET_TIME}\.",
     lambda m: quick(".free", set_stat(
         "(.one " + lean_filter(None, side="some .mine", type="some .xyz", maxRank=f"some {m[2]}") + ")", "(.orig 2)",
         "ATK/DEF"), once=True, detach=int(m[1]))),
    # Protection this turn (`Effect.ward`). Number 12: Crimson Shadow Armor Ninja: an effect of the player
    # (`WardFor.field`), face-up monsters only.
    (r"Once per turn, during either player's turn: " + DETACH + r'; this turn, face-up "([^"]+)" monsters you control '
     r"cannot be destroyed by battle or by card effects\.",
     lambda m: quick(".free", f".ward (.field {series_monsters(m[2])}) {WARD_TURN}", once=True, detach=int(m[1]))),
    # Amazoness Scouts: effects on the monsters face-up at resolution (`WardFor.now`; one of them besides this card when
    # it is activated); EFFECT_CANNOT_BE_EFFECT_TARGET for the effects of monsters, EFFECT_INDESTRUCTABLE_EFFECT for all
    (r'\(Quick Effect\): You can Tribute this card; this turn, neither player can target "([^"]+)" monsters you '
     r"currently control with monster effects, also they cannot be destroyed by card effects\.",
     lambda m: quick(".free", f".ward (.now {series_monsters(m[1])}) [{{ target := true, kinds := [.monster] }}, "
                     "{ destroy := true }]", tribute=True)),
    # Mechquipped Angineer: `c:IsPosition(POS_FACEUP_ATTACK) and c:IsCanChangePosition()`; at resolution the monster
    # gets the protection wherever it stands (`tc:IsRelateToEffect(e)`)
    (r"Once per turn, during either player's turn: " + DETACH + r", then target 1 face-up Attack Position monster you "
     r"control; change it to face-up Defense Position, and if you do, it cannot be destroyed by battle or by card "
     r"effects this turn\.",
     lambda m: quick(".free", f".ward (.one {{ side := some .mine }} true) {WARD_TURN}", once=True, detach=int(m[1]))),
    # Shadow of the Six Samurai - Shien: `c:GetAttack()<2000` when targeting and at resolution (`SetStat.below`)
    (r"Once per turn \(Quick Effect\): " + DETACH + r', then target 1 ("[^"]+") monster you control with less than '
     rf"(\d+) ATK; its original ATK becomes (\d+){SET_TIME}\.",
     lambda m: quick(".free", set_stat(
         "(.one " + series_monsters(m[2].strip('"')).removesuffix(" }") + ", side := some .mine })",
         f"(.origTo {m[4]})")
         .removesuffix(" }") + f", below := some {m[3]} }}", once=True, detach=int(m[1]))),
]
QUICK_ONCE = r"Once per turn(?: \(Quick Effect\)|, during either player's turn): "
QUICK_TEMPLATES += [
    # Junk Defender, also in the damage step in ygopro (see PUMP)
    (QUICK_ONCE + rf"You can have this card gain (\d+) DEF{IN_TURN}\.",
     lambda m: quick(".free", f".relief {{ dfn := {m[1]} }}", once=True)),
    # Level changes of a target (`SetStat.lv`, LEVEL_DOES): Risebell the Star Psycher
    *[(QUICK_ONCE + "You can " + p, lambda m, f=f: quick(".free", f(m), once=True)) for p, f in LEVEL_DOES[:3]],
    # `Effect.relief` on this card itself and its controller: Giant Soldier of Steel (only if it is still face-up; also
    # in the damage step in ygopro, see PUMP), Kikinagashi Fucho (EFFECT_AVOID_BATTLE_DAMAGE on it: `Ward.calm`)
    (QUICK_ONCE + DETACH + r"; it gains (\d+) DEF until the end of this turn, and if it does, you take no effect "
     r"damage from your opponent's card effects this turn\.",
     lambda m: quick(".free", f".relief {{ hurt := some {{ battle := false, foe := true }}, dfn := {m[2]} }}",
                     once=True, detach=int(m[1]))),
    (QUICK_ONCE + DETACH + r"; for the rest of this turn, this card cannot be destroyed by battle, also you take no "
     r"battle damage from attacks involving this card\.",
     lambda m: quick(".free", ".relief { me := some { battle := true, calm := true } }", once=True, detach=int(m[1]))),
    # Evilswarm Thanatos: this card itself, still face-up at resolution
    (QUICK_ONCE + DETACH + rf"; this face-up card is unaffected by ({IMMUNE_RE}) this turn\.",
     lambda m: quick(".free", f".grow {{ immune := some {immune_rec(m[2])} }}", once=True, detach=int(m[1]))),
    # Number 81: Superdreadnought Rail Cannon Super Dora: any face-up monster on either field
    (QUICK_ONCE + DETACH + rf", then target 1 face-up monster on the field; that target is unaffected by "
     rf"({IMMUNE_RE}), except its own, until the end of this turn\.",
     lambda m: quick(".free", immune_pump(m[2]), once=True, detach=int(m[1]))),
    # Divine Dragon Knight Felgrand
    (QUICK_ONCE + DETACH + r", then target 1 face-up monster on the field; this turn, its effects are negated, but it "
     rf"is unaffected by ({IMMUNE_RE})\.",
     lambda m: quick(".free", immune_pump(m[2], "{}", "negate := true"), once=True, detach=int(m[1]))),
    # Constellar Omega: no monster is needed when it is activated (no target function)
    (QUICK_ONCE + DETACH + rf'; "([^"]+)" monsters you currently control are unaffected by ({IMMUNE_RE}) this turn\.',
     lambda m: quick(".free", f".raise {{ f := {series_monsters(m[2])}, n := 0, immune := some {immune_rec(m[3])} }}",
                     once=True, detach=int(m[1]))),
]


def quick_effect(t: str) -> str:
    """The `Effect` of a `TrigEffect` of BIG_DOES that is written the same way (a quick effect has an `Effect`)."""
    if t.split(" ")[0] not in (".bounce", ".toFaceDown"):
        raise Unsupported(t)
    return t


# A quick effect of BIG_DOES: Constellar Pleiades (detach 1, return a card to the hand), Aleister's Raidjin (no cost,
# once per turn).
QUICK_TEMPLATES += [
    (QUICK_ONCE + r"You can (?:detach (?P<cd>[12]) (?:Xyz )?[Mm]aterials? from this card(?:; |, then | to ))?" + p,
     lambda m, f=f: quick(".free", quick_effect(f(m)), once=True, detach=int(m["cd"] or 0))) for p, f in BIG_DOES]

# Any other quick effect: when (QUICK_WHEN: the `Trigger` and the flags), the cost (QUICK_COSTS) and the effect
# (QUICK_DOES), each a pattern; what a pattern cannot express raises `Unsupported`. The negating ones have
# EFFECT_FLAG_DAMAGE_STEP+EFFECT_FLAG_DAMAGE_CAL in the scripts and are not `STATUS_BATTLE_DESTROYED`
# (`Monster.doomed`).
AIM_ANY = "card := some { sort := .any }, monster := true, other := true"
QUICK_WHEN = [
    # Naturia Vein, Koa'ki Meiru Sandman, Koa'ki Meiru Wall; Naturia Sunflower, Number 65: Djinn Buster
    (r"When your opponent activates a Spell/Trap Card \(Quick Effect\): ", ".oppSpellTrap", {}),
    (r"When your opponent activates a Trap Card \(Quick Effect\): ", ".oppTrap", {}),
    (r"When your opponent activates a Spell Card \(Quick Effect\): ", ".oppSpell", {}),
    (r"When your opponent activates a monster effect \(Quick Effect\): |When your opponent's monster effect is "
     r"activated \(Quick Effect\): ", "(.monsterEffect true)", {}),
    # Evolzar Dolkka: `re:GetHandler()~=e:GetHandler()`, either player's
    (r"When another monster's effect is activated \(Quick Effect\): ", "(.monsterEffect false)", {"others": True}),
    # Heroic Champion - Kusanagi (the once per turn stands in front)
    (r"Once per turn, during either player's turn, when a Trap Card is activated: ", ".trapActivated", {"once": True}),
    # Chevalier de Fleur, Void Ogre Dragon
    (r"Once per turn, during your turn, when your opponent activates a Spell/Trap Card \(Quick Effect\): ",
     ".oppSpellTrap", {"once": True, "myTurn": True}),
    (r"Once per turn, when your opponent activates a Spell/Trap Card while you have no cards in your hand "
     r"\(Quick Effect\): ", ".oppSpellTrap", {"once": True, "noHand": True}),
    # Baronne de Fleur (EFFECT_FLAG_NO_TURN_RESET: within one turn the same as once per turn)
    (r"Once while face-up on the field, when a card or effect is activated \(Quick Effect\): ",
     f"(.chaining {{ {AIM_ANY} }})", {"once": True}),
    # `Chaining.aims`: Thought Ruler Archfiend, Tytannial, Princess of Camellias, Naturia Gaiastrio, Hieratic Sky Dragon
    # Overlord of Heliopolis; Slacker Magician (`QuickAbility.aimed`)
    (r"When a Spell/Trap Card is activated that targets 1 Psychic monster \(and no other cards\) \(Quick Effect\): ",
     "(.chaining { card := some { sort := .any }, aims := some (.mon { races := [.psychic] } true) })", {}),
    (r"When a card or effect is activated that targets a card\(s\) on the field \(Quick Effect\): ",
     f"(.chaining {{ {AIM_ANY}, aims := some (.field false) }})", {}),
    (r"During either player's turn, when a card or effect is activated that targets exactly 1 card on the field \(and "
     r"no other cards\): ", f"(.chaining {{ {AIM_ANY}, aims := some (.field true) }})", {}),
    (r"Once per turn, when your opponent activates a card or effect that targets a card\(s\) on your field, your GY, "
     r"and/or your banished card\(s\) \(Quick Effect\): ",
     f"(.chaining {{ opp := true, {AIM_ANY}, aims := some .own }})", {"once": True}),
    (r"During either player's turn, when a card or effect is activated that targets this face-up card: ",
     f"(.chaining {{ {AIM_ANY} }})", {"aimed": True}),
    # EVENT_SUMMON, EVENT_FLIP_SUMMON, EVENT_SPSUMMON with no chain (`State.negatable`): Koa'ki Meiru Overload, Evolzar
    # Laggia, Steelswarm Roach (it negates and destroys only the monsters with Level 5 or higher)
    (r"When your opponent would Summon a monster\(s\) \(Quick Effect\): ",
     f"(.summoning {sum_when(SUM_KINDS['Summoned'], opp='true')})", {}),
    (r"When a monster\(s\) would be Normal or Special Summoned, OR a Spell/Trap Card is activated \(Quick Effect\): ",
     f"(.summoning {sum_when(SUM_KINDS['Normal or Special Summoned'], alt='.spellTrap')})", {}),
    (r"When a Level 5 or higher monster\(s\) would be Special Summoned \(Quick Effect\): ",
     f"(.summoning {sum_when(SUM_KINDS['Special Summoned'])})", {}),
    # Naturia Stinkbug: EVENT_BE_BATTLE_TARGET
    (r"When an? (?P<aim>\"[^\"]+\") monster you control is targeted for an attack \(Quick Effect\): ",
     lambda m: f"(.targeted {series_monsters(m['aim'].strip(chr(34)))})", {}),
    # EVENT_FREE_CHAIN
    (r"Once per turn(?: \(Quick Effect\)|, during either player's turn): ", ".free", {"once": True}),
    (r"\(Quick Effect\): |During either player's turn: ", ".free", {}),
    (r"During your opponent's turn \(Quick Effect\): ", ".free", {"opp_turn": True}),
    (r"During your opponent's Main Phase \(Quick Effect\): ", ".free", {"opp_turn": True, "main_only": True}),
    (r"During the Main Phase \(Quick Effect\): ", ".free", {"main_only": True}),
]
QUICK_COSTS = [
    (r"[Yy]ou can pay (?P<n>\d+) LP(?:; |, then )", lambda m: f".payLP {m['n']}"),
    (r"[Yy]ou can detach (?P<n>\d) (?:Xyz )?[Mm]aterials? from this card(?:; |, then )", lambda m: f".detach {m['n']}"),
    (r"[Yy]ou can Tribute this card(?:; |, then )", lambda m: ".self"),
    (r"[Yy]ou can send this card from the field to the GY(?:; |, then )", lambda m: ".self true"),
    # Kozmo Strawman, Kozmo Tincan, Kozmo Soartroopers (`aux.bfgcost`)
    (r"[Yy]ou can banish this card(?:; |, then )", lambda m: ".self false true"),
    # Naturia Vein, Naturia Sunflower: `CheckReleaseGroup(tp,Card.IsSetCard,1,c,0x2a)`, a face-down one too
    (r"[Yy]ou can Tribute 1 \"(?P<w>[^\"]+)\" monster and this card(?:; |, then )",
     lambda m: f".pair {series_monsters(m['w']).removesuffix(' }')}, faceDown := true }}"),
    # Tytannial (face-up), Dinowrestler Pankratops, Battlewasp - Sting the Poison ("other": not itself)
    (r"[Yy]ou can Tribute 1 (?P<up>face-up )?(?P<o>other )?(?P<w>\"[^\"]+\"|(?:" + RACE_RE + r")) "
     r"monster(?:; |, then )",
     lambda m: ".tribute 1 " + quick_tribute(m)),
    # Naturia Gaiastrio (sent, not discarded); Witchcrafter Edel, Witchcrafter Haine
    (r"[Yy]ou can send (?P<n>\d) (?P<w>[^;,]+?) from your hand to the (?:GY|Graveyard)(?:; |, then )",
     lambda m: ign_discard(m["n"], m["w"])),
    (r"[Yy]ou can discard (?P<n>\d) (?P<w>[^;,]+?)(?:; |, then )", lambda m: ign_discard(m["n"], m["w"])),
    # Prominence, Molten Swordsman
    (r"[Yy]ou can banish (?P<n>\d) (?P<w>[^;,]+?) from your (?:GY|Graveyard)(?:; |, then )",
     lambda m: f".banish {m['n']} {cost_filter(m['w'])}"),
    (r"[Yy]ou can ", lambda m: ".none"),
]
# "1 Effect Monster your opponent controls; negate its effects" (`aux.NegateEffectMonsterFilter`: face-up, TYPE_EFFECT,
# not already negated: `MonsterFilter.fx`), until the end of the turn (`Pump.negate`)
MUTE = (r"target 1 (?:Level (?P<l>\d+) or higher )?Effect Monster your opponent controls; negate (?:its effects|the "
        r"effects of (?:that face-up monster your opponent controls|that opponent's face-up monster)),? until the end "
        r"of (?:this|the) turn\.")


def mute_target(m: re.Match) -> str:
    """The `Effect.pump` of a MUTE match."""
    level = f"minLevel := {m['l']}, " if m["l"] else ""
    return f".pump {{ f := {{ {level}side := some .opp, fx := true }}, n := 0, negate := true }}"


def quick_tribute(m: re.Match) -> str:
    """The `MonsterFilter` of a Tribute in QUICK_COSTS."""
    f = series_monsters(m["w"].strip('"')) if m["w"].startswith('"') else lean_filter(m["w"])
    return f.removesuffix(" }") + (", others := true" if m["o"] else "") \
        + ("" if m["up"] else ", faceDown := true") + " }"


NEGATE_CARD = r"negate the activation, and if you do, destroy (?:it|that card|that monster)\."
QUICK_DOES = [
    (NEGATE_CARD, lambda m: ".negateActivation {}"),
    # Number 65: Djinn Buster: the monster is not destroyed (`Negation.spare`)
    (r"negate the activation\.", lambda m: ".negateActivation { spare := true }"),
    (r"negate the Summon(?: or activation)?, and if you do, destroy (?:that monster\(s\)|it)\.",
     lambda m: ".negateSummon {} .destroy"),
    (r"negate the Special Summon, and if you do, destroy it\.",
     lambda m: ".negateSummon { minLevel := 5 } .destroy" if "Level 5 or higher" in m.string else ".negateSummon {} "
     ".destroy"),
    (r"negate that attack, then end the Battle Phase\.", lambda m: ".negateAttack true .none false"),
    # Prominence, Molten Swordsman: this card itself
    (r"this card gains (?P<n>\d+) ATK until the End Phase\.", lambda m: f".grow {{ n := {m['n']} }}"),
    # Zoodiac Drident ("on the field")
    (r"target 1 (?P<up>face-up )?card (?P<sd>your opponent controls|on the field); destroy it\.",
     lambda m: ".destroyCard { " + ", ".join(["side := some .opp"] * m["sd"].startswith("your")
                                             + ["faceDown := false"] * bool(m["up"])) + " }"),
    # Masked HERO Blast
    (r"target 1 Spell/Trap your opponent controls; return it to the hand\.",
     lambda m: ".bounce { monsters := false, side := some .opp }"),
    (MUTE, mute_target),
    # Time Thief Perpetua
    (STACK, stack),
    # Vallon, the Super Psy Skyblaster
    (rf"target 1 {HIDE_WHO}; change (?:it|that target) {HIDE_TO}\.", lambda m: hide(f=hide_filter(m))),
    (rf"Special Summon 1 {TRIG_LEVEL}{TRIG_WHO}monster{TRIG_STAT} from your (?P<src>hand or Deck|hand|Deck){TRIG_POS}"
     rf"{EXCEPT}{SUMMON_TAIL}\.",
     lambda m: f".summonCard {summon_from(m, m['src'])} {card_filter(m['who'], **trig_extra(m))} "
     f"{summon_pos(m['pos'])}"),
    # Incredible Ecclesia, the Virtuous (`CardFilter.orName`)
    (r'Special Summon 1 "(?P<w>[^"]+)" monster or 1 "(?P<nm>[^"]+)" from your hand or Deck\.',
     lambda m: ".summonCard .handOrDeck " + series_monsters(m["w"]).removesuffix(" }")
     + f", orName := some {json.dumps(ZH_BY_EN[m['nm']], ensure_ascii=False)} }} none"),
    # Gold Pride - Roller Baller, Blazing Cartesia, the Virtuous
    (r"Fusion Summon 1 (?P<fu>[^●]+)", lambda m: fuse(m["fu"], trig=True)),
]


def quick_any(x: str) -> dict | None:
    """The quick effect of the text `x` made of a QUICK_WHEN, a QUICK_COSTS and a QUICK_DOES, or None."""
    for when, trigger, flags in QUICK_WHEN:
        if not (m := template_re(when).match(x)):
            continue
        for cost, lean in QUICK_COSTS:
            if not (k := template_re(cost).match(x, m.end())):
                continue
            for does, effect in QUICK_DOES:
                if e := template_re(does).fullmatch(x, k.end()):
                    try:
                        return quick(trigger(m) if callable(trigger) else trigger, effect(e), cost=lean(k), **flags,
                                     **({"send": True} if "from your hand to the" in k[0] else {}))
                    except Unsupported:
                        return None
    return None


# "When <what is activated> <that ...>, <while ...>: <cost>; negate ..., then ..." read in parts (`chain_fx`), for the
# texts that none of the whole-sentence templates know (Counter Traps, Normal Traps, Quick-Play Spells, quick effects on
# the field, in the hand and in the GY, effects of Continuous Traps). What is activated, by whom and where (CHAIN_WHAT):
# the `Chaining` fields and the Chinese; "your opponent" is `ep==1-tp`, "in the hand or GY" the CHAININFO_TRIGGERING_
# LOCATION (`Chaining.spot`), "a Special Summoned monster" a condition on the monster on the field (`Chaining.doer`).
ANY_CARD = {"card": "some { sort := .any }"}
ANY_FX = ANY_CARD | {"monster": "true", "other": "true"}
OPP = {"opp": "true"}
ON_FIELD = {"monster": "true", "spot": "[.field]"}
CHAIN_ST_FX = r"Spell/Trap Card,? or monster effect,?"
CHAIN_WHAT = [
    (rf"a {CHAIN_ST_FX} is activated", lambda m: (ANY_CARD | {"monster": "true"}, "魔法、陷阱卡、怪兽的效果")),
    (rf"your opponent activates a {CHAIN_ST_FX}",
     lambda m: (OPP | ANY_CARD | {"monster": "true"}, "对方的魔法、陷阱卡、怪兽的效果")),
    (r"a Spell/Trap Card is activated", lambda m: (ANY_CARD, "魔法、陷阱卡")),
    (r"your opponent activates a Spell Card",
     lambda m: (OPP | {"card": "some { sort := .spell none }"}, "对方的魔法卡")),
    (r"a Spell Card is activated", lambda m: ({"card": "some { sort := .spell none }"}, "魔法卡")),
    (r"a Trap(?: Card)? is activated", lambda m: ({"card": "some { sort := .trap none }"}, "陷阱卡")),
    # Horn of the Phantasmal... Horn breakers: a Trap Card or a monster effect
    (r"a monster effect or Trap Card is activated",
     lambda m: ({"card": "some { sort := .trap none }", "monster": "true"}, "怪兽的效果、陷阱卡")),
    (r"your opponent activates a card or effect", lambda m: (OPP | ANY_FX, "对方的卡、卡的效果")),
    (r"a card or effect is activated", lambda m: (ANY_FX, "卡、卡的效果")),
    # Skull Meister: Spells and Traps with an effect in the GY too
    (r"a card effect is activated in your opponent's GY",
     lambda m: (OPP | ANY_FX | {"spot": "[.grave]"}, "对方在墓地发动的卡的效果")),
    (r"your opponent activates a monster effect in their hand or GY, or when your opponent's banished monster effect "
     r"is activated",
     lambda m: (OPP | {"monster": "true", "spot": "[.hand, .grave, .away]"},
                "对方在手卡、墓地、除外状态发动的怪兽的效果")),
    (r"your opponent activates a monster effect", lambda m: (OPP | {"monster": "true"}, "对方的怪兽的效果")),
    (r"a monster effect is activated in the hand or GY",
     lambda m: ({"monster": "true", "spot": "[.hand, .grave]"}, "在手卡、墓地发动的怪兽的效果")),
    (r"a monster effect is activated on your opponent's side of the field",
     lambda m: (OPP | ON_FIELD, "对方在场上发动的怪兽的效果")),
    (r"a monster effect is activated", lambda m: ({"monster": "true"}, "怪兽的效果")),
    (r"a Level (\d+) or higher monster's effect is activated",
     lambda m: ({"monster": "true", "src": f"some {{ minLevel := {m[1]} }}"}, f"{m[1]} 星以上的怪兽的效果")),
    # Memory Loss: `IsPosition(POS_FACEUP_ATTACK) and IsCanChangePosition()`
    (r"an effect of an Attack Position monster your opponent controls is activated",
     lambda m: (OPP | ON_FIELD | {"doer": "some { side := some .opp, defense := some false, notType := some .link }"},
                "对方场上的攻击表示怪兽（连接怪兽除外）的效果")),
    # Traptrix Trap Hole Nightmare: STATUS_SPSUMMON_TURN
    (r"a monster that was Special Summoned this turn activates its effect on your opponent's field",
     lambda m: (OPP | ON_FIELD | {"doer": "some { side := some .opp, fresh := true, came := .special }"},
                "对方场上的这回合特殊召唤的怪兽的效果")),
    (r"a Special Summoned monster your opponent controls activates its effect",
     lambda m: (OPP | ON_FIELD | {"doer": "some { came := .special }"}, "对方场上的特殊召唤的怪兽的效果")),
    (r"a Special Summoned monster activates its effect",
     lambda m: (ON_FIELD | {"doer": "some { came := .special }"}, "场上的特殊召唤的怪兽的效果")),
    # Avoiding the Raigeki, Griffin's wing, Call of the grave: one card (`IsCode`)
    (r'your opponent activates "([^"]+)"',
     lambda m: (OPP | {"card": f"some {name_filter(m[1])}"}, f"对方的「{ZH_BY_EN[m[1]]}」")),
    (r'"([^"]+)" is activated', lambda m: ({"card": f"some {name_filter(m[1])}"}, f"「{ZH_BY_EN[m[1]]}」")),
]
# Scripts that let a card pass that itself negates and destroys (`Harm.noNeg`): "destroy a card on the field" is not
# said of the card whose activation is negated (`re:IsHasCategory(CATEGORY_NEGATE)` and the link below is the activation
# of a card, "false"; any CATEGORY_NEGATE, "true")
NO_NEG = {"Stardust Dragon": "false", "Dark Sacrifice": "false", "Carrierroid": "false",
          "Prime Material Falcon": "true"}


def harm(**fields: str) -> dict[str, str]:
    """`Chaining.does`: the effect destroys cards (`Deed.wrecks`)."""
    if THIS_CARD[0] in NO_NEG:
        fields["noNeg"] = f"some {NO_NEG[THIS_CARD[0]]}"
    inner = ", ".join(f"{k} := {fields[k]}" for k in ("own", "prey", "least", "noNeg", "raw", "sole") if k in fields)
    return {"does": f"some (.wrecks {{ {inner} }})" if inner else "some (.wrecks {})"}


PREY = {"card": {}, "monster": {"prey": "some true"}, "Spell/Trap": {"prey": "some false"}}
PREY_ZH = {"card": "卡", "monster": "怪兽", "Spell/Trap": "魔法、陷阱卡"}
# What the activated card or effect does or targets (`Chaining.does`, `Chaining.aims`, `Chaining.twin`)
CHAIN_TAILS = [
    (r"", lambda m: ({}, "")),
    (r" that would destroy (\d+) or more cards (on the field|you control)",
     lambda m: (harm(least=m[1], **({"own": "true"} if m[2] == "you control" else {})),
                f"要破坏{'自己' if m[2] == 'you control' else ''}场上 {m[1]} 张以上的卡的")),
    (r" that would destroy an? (card|monster|Spell/Trap)(?:\(s\))? on the field",
     lambda m: (harm(**PREY[m[1]]), f"要破坏场上的{PREY_ZH[m[1]]}的")),
    (r" that targets and would destroy a Spell/Trap\(s\) you control",
     lambda m: ({"aims": "some (.mine true)"} | harm(prey="some false"), "以自己场上的魔法、陷阱卡为对象、要破坏场上的魔法、陷阱卡的")),
    (r" that targets and would destroy exactly 1 Spell/Trap on the field \(and no other cards\)",
     lambda m: ({"aims": "some (.field true)"} | harm(prey="some false", sole="true"),
                "只以场上 1 张卡为对象、只破坏场上 1 张魔法、陷阱卡的")),
    (r",? that destroys a card\(s\)", lambda m: (harm(raw="true"), "要破坏卡的")),
    (r" that would inflict damage to you", lambda m: ({"does": "some (.hurts true)"}, "要给与自己伤害的")),
    (r" that inflicts damage", lambda m: ({"does": "some (.hurts false)"}, "要给与伤害的")),
    (r' that targets a "([^"]+)" monster(?:\(s\))? you control',
     lambda m: ({"aims": f"some (.mon {series_mine(m[1])})"}, f"以自己场上表侧表示的「{m[1]}」怪兽为对象的")),
    (r" that targets a card\(s\) in the GY", lambda m: ({"aims": "some .grave"}, "以墓地的卡为对象的")),
    (r" that targets exactly 1 card on the field \(and no other cards\)",
     lambda m: ({"aims": "some (.field true)"}, "只以场上 1 张卡为对象的")),
    (r" that targets this (?:face-up )?card(?: on the field)?", lambda m: ({"aimed": True}, "以这张卡为对象的")),
    (r",? with the same name as a card in their GY", lambda m: ({"twin": "true"}, "和对方墓地的卡同名的")),
    (r" that negates the Normal or Special Summon of a monster\(s\)",
     lambda m: ({"does": "some .foils"}, "要把怪兽的召唤无效的")),
    # Ash Blossom & Joyous Spring, Ghost Belle & Haunted Mansion (OLD_WORDS)
    (r" that would add, Special Summon or send a card from the Deck",
     lambda m: ({"does": "some .digs"}, "从卡组加入手卡、特殊召唤、送去墓地的")),
    (r" that would add, Special Summon or banish a card from the GY",
     lambda m: ({"does": "some .robs"}, "让墓地的卡加入手卡、回到卡组、特殊召唤、除外的")),
]
# ", while <...>" and ", and <...>" behind it: `Card.ifControl`, `QuickAbility.ifs` and the like
CHAIN_WHILE = r"(?P<w>.+?),? (?:while|and) (?P<c>you (?:control|have) .+)"
CHAIN_FIELDS = ("opp", "card", "monster", "other", "battle", "notCalc", "noStep", "aims", "spot", "doer", "src", "does",
                "twin", "kin")


def chain_when(when: str) -> dict:
    """What a "when" clause (without its "when") says: "fields" (`Chaining`), "zh", and "aimed", "special", "hand" (the
    card in the hand that the second half needs), "cond" (as `field_cond` gives it) if it has them."""
    out: dict = {}
    if (w := when.replace(" (except during the Damage Step)", "")) != when:
        out["noStep"], when = True, w
    if (w := when.removesuffix(", if you have no monsters in your Graveyard")) != when:
        # Madolche Tea Break
        out["cond"], when = ("grave", "{ f := {}, most := some 0 }", "自己墓地没有怪兽"), w
    elif m := re.fullmatch(CHAIN_WHILE, when):
        when = m["w"]
        if m["c"] == "you control this Special Summoned monster":
            out["special"] = True
        elif x := re.fullmatch(r'you have an? ("[^"]+") card in your hand', m["c"]):
            out["hand"] = strict_filter(x[1], sort=".any")
        elif x := re.fullmatch(r'you control at least 1 "([^"]+)" card, and all face-up monsters you control are "\1" '
                               r"monsters", m["c"]):
            # Yosenju's Secret Move: no face-up monster that is something else (`Control.rest`)
            f = f"series := some {json.dumps(x[1], ensure_ascii=False)}"
            out["cond"] = ("ctl", f", ifControl := [{{ filter := {{ {f}, sort := .any }} }}, "
                           f"{{ filter := {{ {f} }}, rest := true, no := true }}]",
                           f"自己场上有「{x[1]}」卡，没有「{x[1]}」以外的表侧表示怪兽")
        else:
            out["cond"] = field_cond(m["c"])
    for what, make in CHAIN_WHAT:
        if not (m := template_re(what).match(when)):
            continue
        for tail, more in CHAIN_TAILS:
            if x := template_re(tail).fullmatch(when, m.end()):
                (f, zh), (g, that) = make(m), more(x)
                if g.pop("aimed", False):
                    out["aimed"] = True
                who = "对方的" if zh.startswith("对方的") and that else ""
                return out | {"fields": f | g, "zh": who + that + zh.removeprefix(who)}
    raise Unsupported(when)


def chaining(ch: dict) -> str:
    """The `Trigger` of what `chain_when` gives (its Chinese goes to CHAINING_ZH)."""
    f = dict(ch["fields"], **({"noStep": "true"} if ch.get("noStep") else {}))
    text = "(.chaining { " + ", ".join(f"{k} := {f[k]}" for k in CHAIN_FIELDS if k in f) + " })"
    CHAINING_ZH.setdefault(text, ch["zh"] + "发动时" + ("（伤害步骤除外）" if ch.get("noStep") else "")
                           + ("，代价和它是同一种类的卡" if "kin" in f else ""))
    return text


# How it is negated (`Negation`): the activation (`Duel.NegateActivation`) or only the effect (`Duel.NegateEffect`,
# "soft"), and what happens to the card
IT = r"(?:it|that card|that monster)"
ITS_FX = r"(?:the|that|its) effect(?: of (?:the|that) \"[^\"]+\")?"
NEGATIONS = [
    (rf"negate the activation(?:, and if you do,| and) destroy {IT}", {}),
    (rf"negate the activation, and if you do, banish {IT}", {"to": "some .banish"}),
    (rf"negate the activation, and if you do, return {IT} to the hand", {"to": "some .hand"}),
    (rf"negate the activation, and if you do, shuffle {IT} into the Deck", {"to": "some .deck"}),
    (rf"negate {ITS_FX}, and if you do, destroy {IT}", {"soft": "true"}),
    (r"negate (?:the|that) activation", {"spare": "true"}),
    (rf"negate {ITS_FX}", {"soft": "true", "spare": "true"}),
]


def wreck(f: str, burn: bool = False) -> str:
    """The `Next` of "destroy 1 ... " chosen at resolution, without a target (`More.wreck`)."""
    return f"(.more (.wreck {f}{' true' * burn}))"


# What comes after the negation: the other `Negation` fields, the `Next`, and `Follow` fields. "crushed": only if the
# card was destroyed (or went where it should; `Duel.Destroy(eg,REASON_EFFECT)>0`), "wait": `Duel.BreakEffect`
NEG_SEQUELS = [
    # Cursed Seal of the Forbidden Spell, Cynet Conflict (the rest of the turn is all the model covers)
    (r", and if you do that, your opponent cannot activate Spell Cards with that name for the rest of this Duel|, and "
     r"if you do, your opponent cannot activate cards, or effects of cards, with the same original name as that card "
     r"that was banished, until the end of the next turn", lambda m: ({"ban": "true"}, None, {})),
    (r", then the player whose effect activation was negated draws 1 card", lambda m: ({"bribe": "true"}, None, {})),
    (r", then draw 1 card", lambda m: ({}, ".fx (.draw 1)", {"did": "crushed", "wait": True, "deck": 1})),
    (r" and draw 1 card from your Deck", lambda m: ({}, ".fx (.draw 1)", {"deck": 1})),
    # Vampire Domination
    (r", then, if it was a Monster Card, gain LP equal to its original ATK",
     lambda m: ({}, ".healAtk", {"did": "crushed", "wait": True})),
    # Madolche Tea Break: whether or not the card went to the hand
    (r', then, if you control a face-up "([^"]+)", you can destroy 1 card your opponent controls',
     lambda m: ({}, *pick(wreck("{ side := some .opp }"), may=True, wait=True,
                          ifs=f"[{{ filter := {name_filter(m[1])} }}]"))),
    # Nine Pillars of Yang Zing
    (r', then destroy 1 other "([^"]+)" card you control',
     lambda m: ({}, *pick(wreck(f"{{ side := some .mine, faceDown := false, card := some "
                                f"{series_monsters(m[1]).removesuffix(' }')}, sort := .any }} }}"),
                          did="crushed", wait=True))),
    # Starlight Road
    (r', then you can Special Summon 1 "([^"]+)" from your Extra Deck',
     lambda m: ({}, *pick(f"(.fromExtra {name_filter(m[1])} {{}})", may=True, did="crushed", wait=True))),
    # Judgment of Anubis: whether or not the Spell was destroyed
    (r", then you can destroy 1 face-up monster your opponent controls, and if you do that, inflict damage to your "
     r"opponent equal to the destroyed monster's ATK on the field",
     lambda m: ({}, *pick(wreck("{ spellTraps := false, side := some .opp, faceDown := false }", True), may=True,
                          wait=True))),
    # Number 74: Master of Blades
    (r", then you can destroy 1 card on the field",
     lambda m: ({}, *pick(wreck("{}"), may=True, did="crushed", wait=True))),
    # El Shaddoll Shekhinaga: the card must be in the hand when it is activated, too (`Follow.hand`)
    (r', then send 1 ("[^"]+") card from your hand to the GY',
     lambda m: ({}, *pick(f"(.more (.toss {strict_filter(m[1], sort='.any')} .send))", did="crushed", wait=True,
                          hand=strict_filter(m[1], sort=".any")))),
    # Dark Sacrifice
    (r", then send 1 (?P<f>[^,;]+? monster) from your Deck to your GY",
     lambda m: ({}, *pick(f"(.dump {cost_filter(m['f'])})", wait=True, seek=cost_filter(m["f"])))),
    (r", and if you do, inflict (\d+) damage to your opponent", lambda m: ({}, f".fx (.damage {m[1]} 0)", {})),
    (r", and if you do, each player gains (\d+) LP", lambda m: ({}, f".fx (.lp (.gain {m[1]}))", {})),
    (r", and if you do, destroy all (Spells and Traps|monsters) your opponent controls",
     lambda m: ({}, f".fx (.destroy{'Monsters' if m[1] == 'monsters' else 'SpellTraps'} false true)", {})),
    # Memory Loss: the monster whose effect was negated (`FollowOn.prior`)
    (r", and if you do, change that monster to face-up Defense Position",
     lambda m: ({}, ".fx (.selfPos { atk := true }) .prior", {})),
    (r"", lambda m: ({}, None, {})),
]


def negation(text: str) -> tuple[str, str | None]:
    """The `Effect.negateActivation` and the `Follow` of "negate ..., then ..." (NEGATIONS, NEG_SEQUELS)."""
    text = text[0].lower() + text[1:].removesuffix(".")
    for pat, fields in NEGATIONS:
        if not (m := template_re(pat).match(text)):
            continue
        for after, make in NEG_SEQUELS:
            if x := template_re(after).fullmatch(text, m.end()):
                more, nxt, fol = make(x)
                f = fields | more
                inner = ", ".join(f"{k} := {f[k]}" for k in ("bribe", "spare", "soft", "to", "ban") if k in f)
                follow = None
                if nxt:
                    follow = ("{ " + (f"did := .{fol['did']}, " if "did" in fol else "")
                              + "wait := true, " * ("wait" in fol) + f"next := {nxt}"
                              + "".join(f", {k} := {'some ' * (k in ('hand', 'seek'))}{fol[k]}"
                                        for k in ("deck", "ifs", "hand", "seek") if k in fol) + " }")
                return f".negateActivation {{ {inner} }}" if inner else ".negateActivation {}", follow
    raise Unsupported(text)


CHAIN_FX_RE = (r"(?P<once>Once per turn, )?(?P<both>[Dd]uring either player's turn, )?(?P<bp>[Dd]uring the Battle "
               r"Phase, )?[Ww]hen (?P<when>[^:]+): (?P<do>.+)")
SAME_SORT = r"the same type of card \(Monster, Spell, or Trap\)"


def chain_fx(x: str) -> dict:
    """`chain_when` of a text "When ...: ..." with "once" and "do" (the text after the colon)."""
    if not (m := re.fullmatch(CHAIN_FX_RE, x)):
        raise Unsupported(x)
    ch = chain_when(m["when"].replace(" (Quick Effect)", "").replace("(Quick Effect)", ""))
    if m["bp"]:
        ch["fields"] = ch["fields"] | {"battle": "true"}
        ch["zh"] = "战斗阶段" + ch["zh"]
    return ch | {"once": bool(m["once"]), "do": m["do"]}


def chain_cost(text: str, ch: dict) -> str:
    """The `Cost` of a Spell or Trap in front of "negate" ("Discard 1 card")."""
    if re.fullmatch(f"Discard {SAME_SORT}", text):
        ch["fields"] = ch["fields"] | {"kin": "true"}
        return ".discard 1"
    if m := re.fullmatch(r"Discard (\d+) (.+)", text):
        return hand_cost(m[1], m[2])
    if m := re.fullmatch(r"Pay (\d+) LP", text):
        return f".payLP {m[1]}"
    # Xyz Block
    if m := re.fullmatch(r"Detach (\d) Xyz Material from a monster you control", text):
        return f".detach {m[1]}"
    # Reflecting Hieratic Seal, Golden Land Forever! ("Tribute 1 monster" can Tribute a face-down one)
    if m := re.fullmatch(r"(Tribute 1 .+)", text):
        return sum_cost(re.fullmatch(SUM_COST, m[1]), 1)
    # Stellarnova Alpha: `Card.IsFaceup`, sent to the GY without Tributing it
    if m := re.fullmatch(r'Send 1 face-up "([^"]+)" monster you control to the GY', text):
        return f".tribute 1 {series_monsters(m[1])} false true"
    raise Unsupported(text)


def chain_card(text: str, counter: bool, once: bool, oath: tuple) -> dict | None:
    """The classification of a Counter Trap (`counter`), a Normal Trap ("trigger") or a Quick-Play Spell ("timing",
    `Card.timing`) whose whole text is "When ...: ...; negate ...". A card that only negates the effect and is no
    Counter Trap cannot be activated in the Damage Step (no EFFECT_FLAG_DAMAGE_STEP in the scripts)."""
    try:
        ch = chain_fx(text)
        m = re.fullmatch(r"(?:(?P<cost>[^;]+); )?(?P<neg>[Nn]egate .+)", ch["do"])
        if not m or ch["once"] or any(ch.get(k) for k in ("aimed", "special", "hand")):
            return None
        cost = chain_cost(m["cost"], ch) if m["cost"] else None
        effect, follow = negation(m["neg"])
        ch["noStep"] = ch.get("noStep") or (not counter and "soft" in effect)
        trigger = chaining(ch)
        r = {"trigger": trigger, "effect": effect, "cost": cost, "once": once, "oath": oath, "cond": ch.get("cond", ""),
             "send": False, "follow": follow}
        # Lightning Rod: `Duel.IsExistingMatchingCard(aux.TRUE,tp,0,LOCATION_MZONE,1,nil)` when it is activated
        if follow and ".destroyMonsters false true" in follow and not r["cond"]:
            r["cond"] = ("ctl", ", ifControl := [{ filter := {}, foe := true, faceDown := true }]", "对方场上有怪兽")
        return r
    except Unsupported:
        return None


def chain_quick(x: str) -> tuple:
    """`quick_part` for a sentence "When ... (Quick Effect): You can ...; negate ...": ("quick", ...), ("hand", ...), or
    ("both", `QuickAbility`, the hand effect, its keywords) for "from your hand or field"."""
    ch = chain_fx(x)
    do, flags = ch["do"], {}
    ctl = ch.get("cond", "")
    if ctl and ctl[0] != "ctl":
        raise Unsupported(x)
    # "discard this card" / "send this card from your hand to the GY": REASON_DISCARD or not (`Card.sendCost`)
    hand = re.match(r"[Yy]ou can (?:(?P<disc>discard this card)(?: to the GY)?|"
                    r"send this card from your hand (?P<both>or field )?to the GY); ", do)
    if hand:
        cost, end = ".self true", hand.end()
    elif m := re.match(rf"[Yy]ou can (?:(?P<send>send) {SAME_SORT} from your hand to the GY|"
                       rf"discard {SAME_SORT}); ", do):
        ch["fields"] = ch["fields"] | {"kin": "true"}
        cost, end, flags = ign_discard("1", "card"), m.end(), {"send": True} if m["send"] else {}
    else:
        for pat, lean in QUICK_COSTS:
            if m := template_re(pat).match(do):
                cost, end = lean(m), m.end()
                flags = {"send": True} if "from your hand to the" in m[0] else {}
                break
        else:
            raise Unsupported(do)
    effect, follow = negation(do[end:])
    ch["noStep"] = ch.get("noStep") or "soft" in effect
    if follow and ch.get("hand") and f"hand := some {ch['hand']}" not in follow or (ch.get("hand") and not follow):
        raise Unsupported(x)
    trigger = chaining(ch)
    if hand:
        if follow or ch["once"] or ch.get("aimed") or ch.get("special"):
            raise Unsupported(x)
        cond = ("ctl", (ctl[1] if ctl else "") + ", sendCost := true" * (not hand["disc"]), ctl[2] if ctl else "")
        q = "hand", (trigger, effect, False) + ((cond,) if cond[1] else ()), []
        if not hand["both"]:
            return q
    for k in ("aimed", "special"):
        if ch.get(k):
            flags[k] = True
    if ch["once"]:
        flags["once"] = True
    r = quick(trigger, effect, cost=cost, **flags)
    if follow:
        r["follow"] = follow
    if ctl:
        r["ifs"] = ctl
    return ("both", r, *q[1:]) if hand else ("quick", r)


def chain_field(x: str) -> dict:
    """The `FieldFx` (as a dict, `field_fx_of`) of a sentence "When ...: You can ...negate ..." of a Continuous Trap:
    Xyz Dimension Splash's kin Xyz Universe..., Imperial Custom."""
    # The timing "that activates when a monster is Normal Summoned" is `Trigger.summonEffect`; the script asks for a
    # card in the Deck of the player who draws (`Negation.bribe`)
    if m := re.fullmatch(r"When a monster effect is activated that activates when a monster is Normal Summoned: "
                         r"You can (.+)", x):
        effect, follow = negation(m[1])
        if follow:
            raise Unsupported(x)
        return {"trigger": ".summonEffect", "effect": effect, "cost": None, "send": False, "flags": set()}
    ch = chain_fx(x)
    m = re.fullmatch(r"You can (?:(?P<cost>[^;]+); )?(?P<neg>negate .+)", ch["do"])
    if not m or any(ch.get(k) for k in ("aimed", "special", "hand")):
        raise Unsupported(x)
    cost = chain_cost(m["cost"][0].upper() + m["cost"][1:], ch) if m["cost"] else None
    effect, follow = negation(m["neg"])
    if follow:
        raise Unsupported(x)
    ch["noStep"] = ch.get("noStep") or "soft" in effect
    return {"trigger": chaining(ch), "effect": effect, "cost": cost, "send": False,
            "flags": {"once"} if ch["once"] else set()} | ({"ifControl": ch["cond"]} if ch.get("cond") else {})


def chain_grave(x: str, do: str) -> dict:
    """The `GraveFx` (as a dict, `grave_more`) of "<x>: You can banish this card from your GY; negate ..."."""
    ch = chain_fx(f"{x}: {do}")
    m = re.match(r"banish this card from your (?:GY|Graveyard); ", do)
    if not m or ch["once"] or any(ch.get(k) for k in ("aimed", "special", "hand", "cond")):
        raise Unsupported(x)
    effect, follow = negation(do[m.end():])
    ch["noStep"] = ch.get("noStep") or "soft" in effect
    return {"trigger": chaining(ch), "effect": effect, "cost": None, "notFresh": False, "once": False,
            "myTurn": False} | ({"follow": follow} if follow else {})


# Quick effects in the Damage Step that change the battling monsters (`Trigger.brawl`, `SetWho.fight`; `brawl_part`):
# when (BRAWL_WHEN), what is paid (BRAWL_PAY), what happens (BRAWL_DOES). "During the Damage Step" is
# EFFECT_FLAG_DAMAGE_STEP with EVENT_FREE_CHAIN and `not Duel.IsDamageCalculated()` (`Brawl.late` is false), "during
# damage calculation" EVENT_PRE_DAMAGE_CALCULATE. The scripts look at `Duel.GetAttacker()` and `Duel.GetAttackTarget()`;
# "battles" without "an opponent's monster" is a direct attack too (Blackwing - Kalut the Moon Shadow, Gem-Merchant,
# `Brawl.foe`), unless what happens needs that monster (Honest).
BRAWL_GY = r"(?:GY|Graveyard)"
BRAWL_ZH: dict[str, str] = {}
# `QuickAbility.fight`
FIGHT_ZH = {"true": "战斗的是这张卡", "false": "战斗的是别的怪兽"}


def brawl(late: bool, f: str | None = None, foe: bool = True, atk: bool | None = None, weaker: bool = False,
          hurt: bool = False) -> str:
    """A `Trigger.brawl`, with its Chinese in BRAWL_ZH."""
    fields = ["late := false"] * (not late) + [f"f := some {f}"] * (f is not None) + ["foe := false"] * (not foe) + \
        [f"atk := some {str(atk).lower()}"] * (atk is not None) + ["weaker := true"] * weaker + ["hurt := true"] * hurt
    k = "(.brawl { " + ", ".join(fields) + " })" if fields else "(.brawl {})"
    who = "" if f is None else "自己的怪兽" if f == "{}" else f"自己的 `{f}` 怪兽"
    act = {None: "战斗" if not foe else "和对方的怪兽战斗", True: "向对方的怪兽攻击" if foe else "攻击", False: "被攻击"}[atk]
    zh = [who + act + ("，攻击力比对方的怪兽低" if weaker else "")] * (f is not None) + \
        ["对方的怪兽攻击"] * (f is None and atk is False) + ["自己要受到战斗伤害"] * hurt
    BRAWL_ZH[k] = ("伤害计算时" if late else "伤害步骤的伤害计算之前") + (f"（{'，'.join(zh)}）" if zh else "")
    return k


BRAWL_KIND = {"Normal": ".normal", "Fusion": ".fusion", "Synchro": ".synchro", "Xyz": ".xyz", "Link": ".link"}


def brawl_who(who: str) -> str:
    """The `MonsterFilter` of the battling monster of BRAWL_WHEN: "EARTH Normal", "\"Warrior\" Synchro", "face-up"."""
    who = who.replace("face-up", "").replace("-Type", "").strip()
    kind = next((k for k in BRAWL_KIND if re.search(rf"\b{k}\b", re.sub(r'"[^"]*"', "", who))), None)
    left = re.sub(rf"\b{kind}\b(?=[^\"]*$)", "", who).strip() if kind else who
    if not re.fullmatch(WHO_RE, left + " " if left else ""):
        raise Unsupported(who)
    return flux_who(left, type=f"some {BRAWL_KIND[kind]}" if kind else "")


BRAWL_WHO = (r"(?:(?:(?P<o1>another|your other)|your|an?) (?P<w>(?:[^:;,]+? )?)[Mm]onster(?: you control)?|"
             r"(?P<self>this card))")
BRAWL_WHEN = [
    # Blackwing - Kalut the Moon Shadow, Gem-Merchant, Master Craftsman Gamil, Honest, Trickstar Corobane,
    # Gouki Iron Claw
    (rf"During the Damage Step, when {BRAWL_WHO} battles(?P<foe> an opponent's monster)? \(Quick Effect\): ",
     {"late": False}),
    # Constellar Praesepe
    (rf"(?P<once>Once per turn, )during the Damage Step of either player's turn, when {BRAWL_WHO} is attacking or "
     r"being attacked: ", {"late": False}),
    # Lavalval Ignis
    (rf"If {BRAWL_WHO} attacks or is attacked, during the Damage Step \(in either player's turn\): ", {"late": False}),
    # Muzurhythm the String Djinn
    (rf"When {BRAWL_WHO} is attacking(?P<foe> an opponent's monster), during the Damage Step: ",
     {"late": False, "atk": True}),
    # Rush Warrior, Apprentice Illusion Magician, Bujingi Crane, Score the Melodious Diva, Shien's Squire, Hedge Guard
    (rf"During damage calculation(?: \(in either player's turn\)|, in either player's turn)?, (?:if|when) {BRAWL_WHO} "
     r"(?:battles(?P<foe> an opponent's monster)?|attacks or is attacked)(?: \(Quick Effect\))?: ", {"late": True}),
    # Rescue Interlacer
    (rf"During damage calculation, if {BRAWL_WHO} is (?P<foe>attacked) \(Quick Effect\): ",
     {"late": True, "atk": False}),
    # Destiny HERO - Dynatag
    (r"During damage calculation, (?P<hurt>when you would take battle damage) \(Quick Effect\): ", {"late": True}),
    # Injection Fairy Lily, Fabled Ashenveil
    (r"(?P<per>Once per battle), (?:during damage calculation, if this card battles|if this card battles, during "
     r"damage calculation) \(Quick Effect\): ", {"late": True, "me": True}),
]
# The card itself: from the hand, or from the hand or the field (`QuickAbility` and hand effect together)
BRAWL_PAY = [
    (rf"You can (?:send this card from your hand to the {BRAWL_GY}|discard this card); ", "hand"),
    (rf"You can send this card from your hand or (?:face-up )?field to the {BRAWL_GY}; ", "both"),
    (r"You can detach (?P<n>\d) Xyz Material from this card(?P<per> once per battle)?; ", "detach"),
    (r"You can pay (?P<n>\d+) LP; ", "payLP"),
    (rf"You can send (?P<n>\d) cards? from your hand to the {BRAWL_GY}; ", "send"),
]
BRAWL_MINE = r"(?:that monster(?: you control)?|your(?: battling)? monster|this card|your attacked monster)"
BRAWL_END = (r"(?:,? until the end of this turn|,? until the End Phase|"
             r"(?P<brief>,? during that damage calculation only))")


def fight(val: str = ".same", atk: bool = True, dfn: bool = False, foe: bool = False, gain: str | None = None,
          up: bool = True, down: bool = False, brief: bool = False, safe: bool = False, more: str = "") -> str:
    """The `Effect.setStat` on a battling monster (`Fight`): its ATK (`atk`) and DEF (`dfn`) become `val`, then `gain`
    is added to its ATK (`up`) and DEF (`down`)."""
    k = ["foe := true"] * foe + [f"gain := some {gain}"] * bool(gain) + ["up := false"] * (not up) + \
        ["dfn := true"] * down + ["brief := true"] * brief + ["safe := true"] * safe
    atk = atk and val != ".same"
    return ".setStat { who := .fight " + ("{ " + ", ".join(k) + " }" if k else "{}") + f", val := {val}" + \
        ", atk := false" * (not atk) + ", dfn := true" * dfn + more + " }"


BRAWL_DOES = [
    (rf"{BRAWL_MINE} gains (?P<n>\d+) ATK(?P<d>/DEF)?{BRAWL_END}\.",
     lambda m: fight(gain=f"(.flat {m['n']})", down=bool(m["d"]), brief=bool(m["brief"]))),
    (rf"{BRAWL_MINE} gains ATK equal to the ATK of the opponent's monster it is battling{BRAWL_END}\.",
     lambda m: fight(gain=".foe")),
    (rf"{BRAWL_MINE} gains ATK equal to its original ATK{BRAWL_END}\.", lambda m: fight(gain=".orig")),
    (rf"{BRAWL_MINE}'s ATK becomes double its current ATK{BRAWL_END}\.",
     lambda m: fight(".double", brief=bool(m["brief"]))),
    (rf"the ATK of your monster becomes double its original ATK{BRAWL_END}\.",
     lambda m: fight("(.orig 2)", brief=bool(m["brief"]))),
    (rf"the attacking monster's ATK is doubled{BRAWL_END}\.", lambda m: fight(".double")),
    # `GetAttack()>0 or GetDefense()>0` of the opponent's monster
    (rf"change that opponent's monster's ATK and DEF to 0{BRAWL_END}\.",
     lambda m: fight("(.const 0)", dfn=True, foe=True, more=", nonzero := true")),
    (r"halve the ATK of that monster you control until the end of this turn, but that monster cannot be destroyed by "
     r"this battle\.", lambda m: fight(".half", safe=True)),
    (r"that monster cannot be destroyed by battle this turn\.",
     lambda m: fight(more=", ward := some { battle := true }")),
    (r"until the end of this turn, your monster gains (?P<n>\d+) ATK, and if it does, it is unaffected by (?P<by>your "
     r"opponent's card effects)\.",
     lambda m: fight(gain=f"(.flat {m['n']})", more=f", immune := some {immune_rec(m['by'])}")),
    (r"you take no battle damage from that battle\.", lambda m: ".noBattleDamage"),
    # Destiny HERO - Dynatag: `Duel.Damage(1-tp,1000,REASON_EFFECT,true)` for both, then `Duel.RDComplete`
    (r"make yourself take no battle damage from that battle, and if you do, each player takes (?P<n>\d+) damage\.",
     lambda m: (".noBattleDamage", f"{{ next := .fx (.damage {m['n']} {m['n']}) }}")),
]
# Older wordings in one sentence: the trigger and the effect, from the hand
BRAWL_OLD = [
    # Stronghold Guardian: the attacked monster was in Defense Position (`IsDefensePos()`), a flipped one too
    (rf"If a Defense Position monster you control is attacked, you can send this card from your hand to the {BRAWL_GY} "
     r"during the Damage Step to have your attacked monster gain (\d+) DEF until the End Phase\.",
     lambda m: (brawl(False, "{ defense := some true }", atk=False),
                fight(gain=f"(.flat {m[1]})", up=False, down=True))),
    # Blackwing - Jetstream the Blue Sky (the script asks for an opponent's monster in the battle)
    (rf"During damage calculation, you can send this card from your hand to the {BRAWL_GY} to prevent a (\"[^\"]+\") "
     r"monster you control from being destroyed by this battle\.",
     lambda m: (brawl(True, flux_who(m[1])), fight(safe=True))),
]


SPELL_TEMPLATES += [
    # Tsukumo Slash (`Card.timing`): `a:GetAttack()<d:GetAttack() and Duel.GetLP(tp)~=Duel.GetLP(1-tp)`
    (r"If a monster you control attacks a monster whose ATK is higher than itself during damage calculation: Your "
     r"battling monster gains ATK equal to the difference between your LP and your opponent's, during that damage "
     r"calculation only\.",
     lambda m: {"timing": brawl(True, "{}", atk=True, weaker=True), "effect": fight(gain=".lpGap", brief=True),
                "cost": None, "send": False, "cond": ("lp", ".gap 1", "双方的基本分不同")}),
]


def brawl_part(x: str) -> tuple | None:
    """`quick_part` for the quick effects in the Damage Step: BRAWL_OLD, or a BRAWL_WHEN, a BRAWL_PAY and a
    BRAWL_DOES."""
    if hand := match_template(BRAWL_OLD, x):
        return "hand", (*hand, False), []
    for pat, more in BRAWL_WHEN:
        if m := template_re(pat).match(x):
            break
    else:
        return None
    g = m.groupdict()
    for pat, pay in BRAWL_PAY:
        if k := template_re(pat).match(x, m.end()):
            break
    else:
        return None
    if (effect := next((d(e) for y, d in BRAWL_DOES if (e := template_re(y).fullmatch(x, k.end()))), None)) is None:
        return None
    effect, follow = effect if isinstance(effect, tuple) else (effect, None)
    me = more.get("me") or bool(g.get("self"))
    foe = bool(g.get("foe")) or "gain := some .foe" in effect or "ward := " in effect
    hurt = effect == ".noBattleDamage"
    try:
        f = None if g.get("hurt") else "{}" if me else brawl_who(g["w"])
    except Unsupported:
        return None
    trigger = brawl(more["late"], f, foe=foe, atk=more.get("atk"), hurt=hurt)
    if pay == "hand":
        more = (("follow", f", follow := some {follow}", follow_zh(follow)),) if follow else ()
        return "hand", (trigger, effect, False) + more, []
    if (pay == "both") != bool(g.get("o1")) or follow:
        return None
    # Lavalval Ignis (RESET_DISABLE, `SetStat.own`); Constellar Praesepe and Muzurhythm have EFFECT_FLAG_CANNOT_DISABLE
    if me and "brief := true" not in effect:
        effect = effect.removesuffix(" }") + ", own := true }"
    cost = {"both": ".self true", "detach": ".detach ", "payLP": ".payLP ", "send": ".discard "}[pay]
    cost += k["n"] if pay in ("detach", "payLP") else k["n"] + " { sort := .any }" if pay == "send" else ""
    q = quick(trigger, effect, cost=cost, once=bool(g.get("once")),
              **({"send": True} if pay == "send" else {}),
              **({"perBattle": True} if g.get("per") or k.groupdict().get("per") else {}),
              **({"fight": "true"} if me else {"fight": "false"} if pay == "both" else {}))
    return ("both", q, (trigger, effect, False), []) if pay == "both" else ("quick", q)


# "You can only use ..." right after a quick effect: about that effect alone (Baronne de Fleur: "the previous effect")
QUICK_ONCE_NAME = r'You can only use (?:this|the previous) effect of "([^"]+)" once per turn\.'


def quick_part(c: dict, x: str) -> tuple | None:
    """The quick effect of the sentences `x`: a pair ("quick", `QuickAbility`) from the field, or ("hand", effect,
    keywords) from the hand (HAND_TRAP_TEMPLATES, HAND_TRAP_CONDS, HAND_TRAP_COSTS); in the Damage Step `brawl_part`."""
    if q := brawl_part(x):
        return q
    if hand := match_template(HAND_TRAP_TEMPLATES, x):
        return "hand", (*hand, False), []
    if hand := match_template(HAND_TRAP_CONDS, x):
        return "hand", (*hand[:2], False, hand[2]), []
    if hand := match_template(HAND_TRAP_COSTS, x):
        k = f"handCost := {hand[2]}"
        KEYWORD_ZH_DYN[k] = f"手卡发动的代价还有 `{hand[2]}`"
        return "hand", (*hand[:2], False, ("", ", sendCost := true", "")), [k]
    if q := match_template(QUICK_TEMPLATES, x) or quick_any(x):
        return "quick", q
    rest, half = follow_of(x)
    if half and (q := quick_any(rest)):
        try:
            return "quick", q | {"follow": lean_follow(half, q["effect"])}
        except Unsupported:
            return None
    try:
        return chain_quick(x)
    except Unsupported:
        return None


def quick_of(c: dict, text: str) -> tuple[str, tuple | None]:
    """The text `text` of `c` without its quick effect and that effect (`quick_part`), or `text` and None. "You can only
    use each effect of "X" once per turn." at the end stays with the rest as "this effect"; "You can only use each of
    the following effects of "X" once per turn." is only known in front of the quick effect."""
    en = c["name"]["en"]
    each = f' You can only use each effect of "{en}" once per turn.'
    body = text.replace("\n", " ")
    ends = body.endswith(each)
    one = f' You can only use 1 "{en}" effect per turn, and only once that turn.'
    shares = body.endswith(one)
    sents = sentences(body.removesuffix(each).removesuffix(one))
    follows = f'You can only use each of the following effects of "{en}" once per turn.'
    for i, x in enumerate(sents):
        if not any(k in x for k in ("Quick Effect", "either player's turn", "the Damage Step", "damage calculation")):
            continue
        q = quick_part(c, x)
        if q is None:
            continue
        before, after = sents[:i], sents[i + 1:]
        by_name = ends
        if after and (o := re.fullmatch(QUICK_ONCE_NAME, after[0])) and o[1] == en:
            by_name, after = True, after[1:]
        elif before and before[-1] == follows:
            by_name, before = True, before[:-1]
        rest = in_turn(" ".join(before + after))
        if follows in rest or (ends and not rest):
            return text, None
        if q[0] == "quick":
            q = "quick", dict(q[1], nameOnce=by_name)
        elif by_name and q[0] == "hand" and q[1][0].startswith(("(.chaining", "(.brawl")):
            # `Card.once`: the hand effect counts by the name apart from the others (`Card.lockKey`). Ash Blossom &
            # Joyous Spring, Ghost Belle & Haunted Mansion, Rush Warrior
            q = "hand", (*q[1][:2], True, *q[1][3:]), q[2]
        elif shares:
            # Trickstar Corobane: the hand effect and the one that Special Summons the card itself (`Card.share`)
            if q[0] != "hand" or len(q[1]) > 3 or "Special Summon this card from your hand" not in rest:
                return text, None
            share = ("ctl", ", share := true", "和从手卡特殊召唤自己的效果合起来，按卡名 1 回合 1 次")
            rest += f' You can only use this effect of "{en}" once per turn.'
            return rest, ("hand", (*q[1][:2], True, share), q[2])
        elif by_name and not ends or by_name and q[0] == "both":
            return text, None
        return rest + f' You can only use this effect of "{en}" once per turn.' * ends, q
    return text, None


def with_quick(c: dict, r: tuple | None, q: tuple) -> tuple | None:
    """The classification `r` of the rest of a card's text with the quick effect `q` (`quick_of`), or None if they do
    not go together."""
    if r is None or r[1] or r[4] or any(k.split(" := ")[0] in ("nomi", "noSpecial") for k in r[0]):
        return None
    if "each effect" in c["text"]["en"] and not one_effect(r):
        return None
    if q[0] == "hand":
        return r[0] + q[2], q[1], r[2], r[3], None
    if q[0] == "both":      # Scrubbed Raven's kin: from the hand or the field
        return r[0] + q[3], q[2], r[2], r[3], q[1]
    return r[0], None, r[2], r[3], q[1]


def or_quick(classify):
    """`classify`, and if it does not know the text of a monster, once more without its quick effect (`quick_of`), which
    is added to the result (`with_quick`)."""
    @functools.wraps(classify)
    def f(c: dict):
        r = classify(c)
        if r is None and c["cardType"] == "Monster" and not c.get("quicked") and not c.get("buried") \
                and "Pendulum" not in c.get("typeLine", []) and "Gemini" not in c.get("typeLine", []) \
                and not set(c.get("typeLine", [])) & set(EXTRA):
            THIS_CARD[0] = c["name"]["en"]
            text = c.get("text", {}).get("en", "")
            rest, q = quick_of(c, text)
            if q is None:
                rest, q = quick_of(c, reword(text))
            if q:
                r = classify_monster(dict(c, quicked=True, text=dict(c["text"], en=rest))) if rest \
                    else ([], None, None, None, None)
                return with_quick(c, r, q)
        return r
    return f


TRIG_WHEN_ZH = {
    ".flip": "反转", "(.summoned false)": "通常召唤成功时", "(.summoned true)": "通常召唤、反转召唤成功时",
    ".battleDestroyed": "被战斗破坏送去墓地时", ".toGrave": "从场上送去墓地时",
    "(.destroyed true true)": "场上被卡的效果破坏送去墓地时", "(.destroyed false true)": "场上被破坏送去墓地时",
    "(.destroyed true false)": "被卡的效果破坏送去墓地时", "(.destroyed false false)": "被破坏送去墓地时",
    "(.destroysByBattle false)": "战斗破坏对方怪兽时", "(.destroysByBattle true)": "战斗破坏对方怪兽送去墓地时",
    "(.battleDamage false)": "给与对方战斗伤害时", "(.battleDamage true)": "直接攻击给与对方战斗伤害时",
    "(.spSummoned false false)": "特殊召唤成功时", "(.spSummoned true false)": "通常召唤、特殊召唤成功时",
    "(.spSummoned true true)": "召唤·反转召唤·特殊召唤成功时",
    "(.discarded false false)": "被丢弃去墓地时", "(.discarded true false)": "被效果丢弃去墓地时",
    "(.discarded true true)": "被对方的效果从手卡丢弃去墓地时",
    **{f"(.clash .{k} {r})": x + z for k, z in (
        ("start", "伤害步骤开始时"), ("after", "伤害计算后"), ("stop", "伤害步骤结束时"))
       for r, x in (("(some true)", "攻击的"), ("(some false)", "被攻击的"), ("none", "战斗的"))},
    ".flipSummoned": "反转召唤成功时",
    **{f"(.summonedBy .{k})": f"{z}召唤成功时" for k, z in (
        ("fusion", "融合"), ("ritual", "仪式"), ("synchro", "同调"), ("xyz", "超量"), ("link", "连接"))},
    "(.summonedBy .proc)": "用自己的召唤规则特殊召唤成功时",
    ".tributed": "场上的这张卡被解放时",
    "(.born .hand)": "从手卡特殊召唤成功时", "(.born .grave)": "从墓地特殊召唤成功时",
    "(.born .extra)": "从额外卡组特殊召唤成功时",
    ".summonedOrFlip": "召唤·反转时", ".clashDamage": "和怪兽战斗给与对方战斗伤害时",
}
# The `TrigCond` of a battle trigger (`TrigWhen.clash`), in Chinese
FOE_ZH = {"(.foe [.faceDown] { faceDown := true })": "攻击对象是里侧守备表示的怪兽",
          "(.foe [.defense] {})": "攻击对象是表侧守备表示的怪兽",
          "(.foe [.defense, .faceDown] { faceDown := true })": "攻击对象是守备表示的怪兽",
          "(.foe [.attack, .defense, .faceDown] { faceDown := true })": "和怪兽战斗",
          "(.foe [.attack, .defense, .faceDown] { came := .special, faceDown := true })": "和特殊召唤的怪兽战斗",
          "(.felled true)": "和这张卡战斗的怪兽要被战斗破坏", "(.felled false)": "这张卡要被和怪兽的战斗破坏",
          ".hidden": "攻击宣言时是里侧守备表示", ".standing": "这张卡还在场上",
          ".outlasts": "这张卡是守备表示、守备力比攻击怪兽的攻击力高",
          ".overpowers": "和这张卡战斗的怪兽是表侧表示、守备力在这张卡的攻击力以下"}


def material_zh(when: str) -> str | None:
    """`TrigWhen.material` in Chinese; None for another timing."""
    m = re.fullmatch(r"\(\.material \.(synchro|link|tribute) (\{.*\})\)", when)
    if not m:
        return None
    who = "" if m[2] == "{}" else f" `{m[2]}` 怪兽的"
    if m[1] == "tribute":
        return f"为{who}上级召唤而解放时"
    return f"作为{who}{'同调' if m[1] == 'synchro' else '连接'}素材送去墓地时"


def trig_when_zh(t: dict) -> str:
    """When the trigger fires, and its activation condition (`TrigCond`), in Chinese."""
    cond = t.get("cond", ".free")
    mat = material_zh(t["when"])
    if mat:
        return mat
    if raised := re.fullmatch(r"\(\.raised (\{.*\})\)", t["when"]):
        return f"把 `{raised[1]}` 怪兽解放作上级召唤成功时"
    if t["when"] == ".battleDestroyed" and cond == ".attacked":
        return "被对方攻击的怪兽战斗破坏送去墓地时"
    name = re.search(r'name := some "([^"]+)"', cond)
    level = re.fullmatch(r"\(\.foe \[\.attack, \.defense\] \{ minLevel := 1, maxLevel := (\d+) \}\)", cond)
    foe = re.fullmatch(r"\(\.foe \[\.attack, \.defense\] (\{.*\})\)", cond)
    both = re.fullmatch(r"\(\.and (\(\.foe .*\)) \(\.ally (\{.*\})\)\)", cond)
    other = re.fullmatch(r'\(\.control \{ series := some "([^"]+)", except := \["([^"]+)"\] \}\)', cond)
    extra = {".free": "", ".alone": "自己场上没有别的怪兽", ".oppHas": "对方场上有怪兽",
             ".synchro": "场上有表侧表示的同调怪兽", ".noBattle": "不在战斗阶段", ".noDamage": "不在伤害步骤", ".hunted": "攻击对象是怪兽",
             "(.field { side := some .opp, came := .special, faceDown := true })": "对方场上有特殊召唤的怪兽", **FOE_ZH}.get(
        cond, f"自己场上有表侧表示的「{name[1]}」" if name else f"攻击对象是表侧表示的 {level[1]} 星以下的怪兽" if level
        else f"和表侧表示的 `{foe[1]}` 怪兽战斗" if foe
        else f"{FOE_ZH[both[1]]}，自己场上有别的表侧表示的 `{both[2]}` 怪兽" if both
        else f"自己场上有「{other[2]}」以外的「{other[1]}」怪兽" if other else cond)
    return TRIG_WHEN_ZH[t["when"]] + ("，" + extra if extra else "")


def stats(au=0, ad=0, du=0, dd=0, f: str = "{}", pierce: bool = False) -> str:
    return f".stats {f} {au} {ad} {du} {dd}" + (" true" if pierce else "")


def equip(who: str | None, au=0, ad=0, du=0, dd=0, pierce: bool = False) -> dict:
    return {"effect": f".attach {lean_filter(who)}", "auras": [stats(au, ad, du, dd, pierce=pierce)]}


def equip_auras(f: str, *auras: str) -> dict:
    """An Equip Spell for a monster that matches the `MonsterFilter` `f`, with the `Aura`s `auras`."""
    return {"effect": f".attach {f}", "auras": list(auras)}


def names_filter(quoted: str) -> str:
    """A `MonsterFilter` for the monster names in quotes in `quoted` ("Harpie Lady" or "Harpie Lady Sisters"), by
    their names in the model (`ZH_BY_EN`); a name that is not a monster in the data raises `Unsupported`."""
    names = re.findall(r'"([^"]+)"', quoted)
    if any(SORT_BY_EN.get(n) != "Monster" for n in names):
        raise Unsupported(quoted)
    return "{ names := [" + ", ".join(json.dumps(ZH_BY_EN[n], ensure_ascii=False) for n in names) + "] }"


def series_filter(name: str) -> str:
    """A `MonsterFilter` for the monsters of the archetype `name`; an archetype not in the data raises `Unsupported`."""
    if name not in SERIES:
        raise Unsupported(name)
    return f"{{ series := some {json.dumps(name, ensure_ascii=False)} }}"


def field(*mods: tuple) -> dict:
    return {"effect": ".nothing", "auras": [stats(*m[1:], f=lean_filter(m[0])) for m in mods]}


def clash(f: str = "{}", attacker: bool = False, foe: str | None = None, weaker: bool = False, au: int = 0,
          ad: int = 0, dd: int = 0) -> dict:
    """A Field or Continuous Spell whose ATK/DEF change applies during damage calculation only (`Aura.clash`): to the
    battling monster that matches `f` (the attacker only when `attacker`), when the other one matches `foe` and, with
    `weaker`, has a higher ATK."""
    fields = [f"f := {f}"] if f != "{}" else []
    fields += ["role := some true"] if attacker else []
    fields += [f"foe := some {foe}"] if foe else []
    fields += ["weaker := true"] if weaker else []
    fields += [f"{k} := {v}" for k, v in (("atkUp", au), ("atkDown", ad), ("defDown", dd)) if v]
    return {"effect": ".nothing", "auras": [".clash { " + ", ".join(fields) + " }"]}


# Equip, Field and Continuous Spells and Continuous Traps (cards that stay on the field): the
# `Effect` on activation, the `Cost`, and the `Aura`s while the card is face-up on the field.
EQUIP_TEMPLATES = [
    (rf"Equip only to an? ({RACES_RE}|{ATTR_RE}) monster\. It gains (\d+) ATK(/DEF| and DEF)?\.",
     lambda m: equip(m[1], int(m[2]), 0, int(m[2]) if m[3] else 0, 0)),
    (rf"Equip only to an? ({RACES_RE}|{ATTR_RE}) monster\. It gains (\d+) ATK and loses (\d+) DEF\.",
     lambda m: equip(m[1], int(m[2]), 0, 0, int(m[3]))),
    (r"The equipped monster gains (\d+) ATK(/DEF| and DEF)?\.",
     lambda m: equip(None, int(m[1]), 0, int(m[1]) if m[2] else 0, 0)),
    (rf"An? ({RACE_RE})(?:-Type)? monster equipped with this card increases its ATK and DEF by (\d+) "
     r"points\.", lambda m: equip(m[1], int(m[2]), 0, int(m[2]), 0)),
    (rf"An? ({ATTR_RE}|{RACE_RE}(?:-Type)?) monster equipped with this card increases its ATK by (\d+) "
     r"points and decreases its DEF by (\d+) points\.", lambda m: equip(m[1], int(m[2]), 0, 0, int(m[3]))),
    (r"If the equipped monster attacks a Defense Position monster, inflict piercing battle damage to "
     r"your opponent\.", lambda m: equip(None, pierce=True)),
    # Gravity Axe - Grarl: EFFECT_CANNOT_CHANGE_POSITION on LOCATION_MZONE of the opponent, face-down ones too
    # (EFFECT_FLAG_SET_AVAILABLE): `Aura.fixed`
    (r"The equipped monster gains (\d+) ATK\. Monsters your opponent controls cannot change their battle positions\.",
     lambda m: equip_auras("{}", stats(int(m[1])), ".fixed { side := some .opp, faceDown := true }")),
    # Wicked-Breaking Flamberge - Baou: any face-up monster; the last sentence is `Aura.hush` (`State.hushes`), a
    # Continuous EVENT_BATTLED effect of the card: `bc:IsControler(1-tp)`
    (r"Send (\d+) cards? from your hand to the GY, then target 1 monster on the field; equip this card to that "
     r"target\. It gains (\d+) ATK\. Negate the effects of opponent's monsters destroyed by battle with the equipped "
     r"monster\.",
     lambda m: equip_auras("{}", stats(int(m[2])), ".hush") | {"cost": f".discard {m[1]}", "send": True}),
    # Premature Burial, Re-Fusion, Fulfillment of the Contract: the `EVENT_LEAVE_FIELD` operation checks
    # `c:IsReason(REASON_DESTROY)` (`Bond.destroyed`: banished or returned to the hand, the monster stays); the last
    # two banish it (`Bond.banish`). Their "Special Summon it" is POS_FACEUP (the model summons in Attack Position).
    (r"Activate this card by paying (\d+) LP, then target 1 monster in your GY; Special Summon it in "
     r"Attack Position and equip it with this card\. When this card is destroyed, destroy the equipped "
     r"monster\.", lambda m: {"effect": ".reborn true", "cost": f".payLP {m[1]}", "auras": [],
                              "bond": "{ destroyed := true }"}),
    (r"Activate this card by paying (\d+) LP, then target 1 (Fusion|Ritual) Monster in your GY; Special Summon it "
     r"and equip it with this card\. When this card is destroyed, banish the equipped monster\.",
     lambda m: {"effect": f".reborn true {{ how := some {KIND_LEAN[m[2]]} }}", "cost": f".payLP {m[1]}",
                "auras": [], "bond": "{ destroyed := true, banish := true }"}),
    # D.D.R. - Different Dimension Reincarnation: a banished monster (`Effect.reborn` with `Pile.banished`,
    # `Ref.banished`), POS_FACEUP_ATTACK; the `EVENT_LEAVE_FIELD` operation destroys it however this card leaves,
    # negated or not (`Bond.always`).
    (r"Discard (\d+) cards?, then target 1 of your banished monsters; Special Summon it in Attack Position, and "
     r"equip it with this card\. When this card leaves the field, destroy that monster\.",
     lambda m: {"effect": ".reborn true (pile := .banished)", "cost": f".discard {m[1]}", "auras": [],
                "bond": "{ always := true }"}),
    # Snatch Steal (`Effect.attach` with `grab`): EFFECT_SET_CONTROL of EFFECT_TYPE_EQUIP, so the control goes back when
    # this card leaves the field (`State.grab`, `State.regrip`); `IsFaceup() and IsControlerCanBeChanged()`. The LP gain
    # in the opponent's Standby Phase is left out (PHASE_SENTENCE).
    (r"Equip only to an opponent's monster\. Take control of the equipped monster\.",
     lambda m: {"effect": ".attach { side := some .opp } true", "auras": []}),
    # Cyber Shield: `EFFECT_EQUIP_LIMIT` is `c:IsCode(76812113,12206212)` (`MonsterFilter.names`).
    (r'Equip only to ("[^"]+"(?: or "[^"]+")?)\. It gains (\d+) ATK\.',
     lambda m: equip_auras(names_filter(m[1]), stats(int(m[2])))),
    # Fuhma Shuriken, Ancient Gear Tank, Vylon Material: `EFFECT_EQUIP_LIMIT` is `c:IsSetCard(...)`
    # (`MonsterFilter.series`); an archetype that is not in the data raises `Unsupported`.
    (r'Equip only to an? "([^"]+)" monster\. It gains (\d+) ATK\.',
     lambda m: equip_auras(series_filter(m[1]), stats(int(m[2])))),
    # Reaper Scythe - Dreadscythe: `Duel.GetMatchingGroupCount(Card.IsType,0,LOCATION_GRAVE,LOCATION_GRAVE,nil,
    # TYPE_MONSTER)` (`Aura.per`, `State.auraPer`).
    (r'Equip only to ("[^"]+")\. It gains (\d+) ATK for each monster in the GYs\.',
     lambda m: equip_auras(names_filter(m[1]),
                           f".per {{ f := {{}}, n := {m[2]}, myGrave := true, oppGrave := true }}")),
    # Paralyzing Potion, Mask of the Accursed: `EFFECT_CANNOT_ATTACK` of `EFFECT_TYPE_EQUIP`, only for the equipped
    # monster (`Aura.noAttack` of a card that is `attached`); the equip limit `not c:IsRace(RACE_MACHINE)` is
    # `MonsterFilter.notRaces`.
    (rf"A non ({RACE_RE})(?:-Type)? monster equipped with this card cannot attack\.",
     lambda m: equip_auras(f"{{ notRaces := [.{RACE_LEAN[m[1]]}] }}", ".noAttack {}")),
    (r"The equipped monster cannot attack\.", lambda m: equip_auras("{}", ".noAttack {}")),
    # Shooting Star Bow - Ceal, Opti-Camouflage Armor: `EFFECT_DIRECT_ATTACK` of `EFFECT_TYPE_EQUIP` while the
    # equipped monster's controller is this card's (`Aura.direct`, `State.auraDirect`).
    (r"The equipped monster loses (\d+) ATK, but it can attack your opponent directly\.",
     lambda m: equip_auras("{}", stats(ad=int(m[1])), ".direct")),
    (r"You can only equip this card to a Level (\d+) monster\. A monster equipped with this card can attack your "
     r"opponent's Life Points directly\.",
     lambda m: equip_auras(lean_filter(minLevel=m[1], maxLevel=m[1]), ".direct")),
    # Mist Body: `EFFECT_INDESTRUCTABLE_BATTLE` of `EFFECT_TYPE_EQUIP` (`Aura.battleProof`, `State.auraShield`).
    (r"The equipped monster cannot be destroyed by battle\.", lambda m: equip_auras("{}", ".battleProof")),
    # Noble Arms - Excaliburn: EFFECT_CANNOT_BE_EFFECT_TARGET of EFFECT_TYPE_EQUIP with `aux.tgoval` (`Aura.ward` with
    # `Ward.foe`: the opponent of this card's controller)
    (r'Equip only to an? ("[^"]+") monster\. It cannot be targeted by (?:an|your) opponent\'s card effects\.',
     lambda m: equip_auras(f"{{ series := some {m[1]} }}", ".ward {} { target := true, foe := true }")),
    # United We Stand (`Card.IsFaceup` in this card's controller's Monster Zone), Mage Power (`TYPE_SPELL+TYPE_TRAP` in
    # `LOCATION_ONFIELD`: Set cards too, and the Pendulum Zones, whose cards are Spells there): `Aura.per`.
    (r"The equipped monster gains (\d+) ATK/DEF for each face-up monster you control\.",
     lambda m: equip_auras("{}", f".per {{ f := {{}}, n := {m[1]}, myField := true, dfn := true }}")),
    # Twin Swords of Flashing Light - Tryce: an equip to a face-up monster on either field (`Card.IsFaceup` on both
    # Monster Zones), EFFECT_UPDATE_ATTACK -500 and EFFECT_EXTRA_ATTACK of EFFECT_TYPE_EQUIP (`Aura.twice`,
    # `State.auraTwice`); the cost sends a card from the hand with REASON_COST alone (`Card.sendCost`).
    (r"Send 1 card from your hand to the Graveyard; equip this card to a monster\. It loses (\d+) ATK, but it can "
     r"make a second attack during each Battle Phase\.",
     lambda m: dict(equip_auras("{}", stats(ad=int(m[1])), ".twice"), cost=".discard 1", send=True)),
    (r"The equipped monster gains (\d+) ATK/DEF for each Spell/Trap you control\.",
     lambda m: equip_auras("{}", f".per {{ f := {{ sort := .any }}, n := {m[1]}, mySpellTraps := true, dfn := true, "
                                 "faceDown := true }")),
]
FIELD_TEMPLATES = [
    # Hexatellarknight: both fields (`c:GetOverlayCount()*200`)
    (r'Each "([^"]+)" Xyz Monster gains (\d+) ATK and DEF for each Xyz Material attached to it\.',
     lambda m: {"effect": ".nothing", "auras": [
         f".flux {{ f := {series_monsters(m[1])[:-2]}, type := some .xyz }}, atkUp := {m[2]}, defUp := {m[2]}, "
         "per := some { f := {}, me := true, sum := some (.mats { sort := .any }) } }"]}),
    (rf"All ({RACES_RE}|{ATTR_RE}) monsters on the field gain (\d+) ATK/DEF(?:, also all ({RACES_RE}) "
     r"monsters on the field lose (\d+) ATK/DEF)?\.",
     lambda m: field((m[1], int(m[2]), 0, int(m[2]), 0),
                     *([(m[3], 0, int(m[4]), 0, int(m[4]))] if m[3] else []))),
    (rf"Increase the ATK of all ({ATTR_RE}) monsters by (\d+) points and decrease their DEF by (\d+) "
     r"points\.", lambda m: field((m[1], int(m[2]), 0, 0, int(m[3])))),
    (rf"All ({ATTR_RE}) monsters lose (\d+) ATK and gain (\d+) DEF\.",
     lambda m: field((m[1], 0, int(m[2]), int(m[3]), 0))),
    # Skyscraper, Dark City: EFFECT_UPDATE_ATTACK with the condition `Duel.GetCurrentPhase()==PHASE_DAMAGE_CAL and
    # Duel.GetAttackTarget()`, on the attacker of the archetype, 1000 if `c:GetAttack()<d:GetAttack()` (`Aura.clash`,
    # `State.clashMods`).
    (r'If an? ("[^"]+") monster attacks a monster (?:that has|with) a higher ATK, the attacking monster gains (\d+) '
     r'ATK during damage calculation only\.',
     lambda m: clash(boost_filter(m[1]), attacker=True, weaker=True, au=int(m[2]))),
    # Shien's Castle of Mist: the attacker loses 500 when the attack target `d:IsSetCard(0x103d)` (face-up by then in
    # ygopro, so the `foe` filter takes a face-down one too: the model flips it inside the damage calculation).
    (r'When an? ("[^"]+") monster is attacked, the attacking monster loses (\d+) ATK during damage calculation '
     r'only\.', lambda m: clash(attacker=True, foe=boost_filter(m[1], faceDown="true"), ad=int(m[2]))),
    # Otherworld - The "A" Zone: target range `(0,LOCATION_MZONE)` (the opponent's battling monster), when the other
    # battling monster is an "Alien" one this card's controller controls; EFFECT_UPDATE_ATTACK and
    # EFFECT_UPDATE_DEFENSE.
    (r'If your opponent\'s monster battles an? ("[^"]+") monster you control, the opponent\'s monster loses (\d+) ATK '
     r'and DEF during damage calculation only\.',
     lambda m: clash(lean_filter(side="some .opp"), foe=boost_filter(m[1], side="some .mine", faceDown="true"),
                     ad=int(m[2]), dd=int(m[2]))),
]
CONTINUOUS_SPELL_TEMPLATES = [
    # Advance Force (`Aura.oneTribute`): EFFECT_SUMMON_PROC and EFFECT_SET_PROC on the Level 7 or higher monsters in
    # your hand, with the filter `c:IsLevelAbove(5)` on the one Tribute
    (r"You can Tribute 1 Level (\d+) or higher monster to Tribute Summon a Level 7 or higher monster\.",
     lambda m: {"effect": ".nothing", "auras": [f".oneTribute {{ minLevel := {m[1]} }}"]}),
    (r"Increase the DEF of all monsters on your side of the field by (\d+) points\.",
     lambda m: {"effect": ".nothing", "auras": [stats(du=int(m[1]), f=lean_filter(side="some .mine"))]}),
    # Zerozerock: EFFECT_CANNOT_SELECT_BATTLE_TARGET with `c:IsPosition(POS_FACEUP_ATTACK) and c:IsAttack(0)`
    (r"Your opponent cannot target face-up Attack Position monsters with 0 ATK for attacks\.",
     lambda m: {"effect": ".nothing", "auras": [".screen { defense := some false } (zero := true)"]}),
    # Marshmallon Glasses: "cannot target monsters other than" also stops direct attacks (EFFECT_CANNOT_DIRECT_ATTACK)
    (r'While ("[^"]+") is in your Monster Zone, your opponent cannot target monsters other than \1 for attacks\.',
     lambda m: {"effect": ".nothing", "auras": [
         f".screen {{ faceDown := true, notNames := [{name_zh(m[1])}] }} "
         f"(some {{ filter := {name_filter(json.loads(m[1]))} }}) (sole := true)"]}),
    (rf"({RACES_RE}) monsters your opponent controls cannot declare an attack\.",
     lambda m: {"effect": ".nothing",
                "auras": [f".noAttack {lean_filter(m[1], side='some .opp')}"]}),
    # Messenger of Peace (the Standby Phase upkeep is left out, PHASE_SENTENCE)
    (r"Monsters with (\d+) or more ATK cannot declare an attack\.",
     lambda m: {"effect": ".nothing", "auras": [f".noAttack {lean_filter(minAtk=m[1])}"]}),
    # Vengeful Bog Spirit: `EFFECT_CANNOT_ATTACK` on both fields for monsters with `STATUS_SUMMON_TURN`,
    # `STATUS_FLIP_SUMMON_TURN` or `STATUS_SPSUMMON_TURN` (`MonsterFilter.fresh`, `Monster.fresh`).
    (r"Monsters cannot attack the turn they are Summoned\.",
     lambda m: {"effect": ".nothing", "auras": [f".noAttack {lean_filter(fresh='true')}"]}),
    # Amazoness Fighting Spirit: like Skyscraper, also `Duel.GetAttacker():IsControler(e:GetHandlerPlayer())`.
    (r'If your ("[^"]+") monster attacks a monster with higher ATK, the attacking monster gains (\d+) ATK during '
     r'damage calculation only\.',
     lambda m: clash(boost_filter(m[1], side="some .mine"), attacker=True, weaker=True, au=int(m[2]))),
]
# "All face-up monsters, except for Effect Monsters, are unaffected by other Spell effects." and the like
# (`Aura.exempt`).
# Non-Spellcasting Area: `not c:IsType(TYPE_EFFECT)`; Dust Barrier: TYPE_NORMAL (Tokens too).
CONTINUOUS_SPELL_TEMPLATES += [
    (rf"All face-up monsters, except for Effect Monsters, are unaffected by ({IMMUNE_RE})\.",
     lambda m: {"effect": ".nothing", "auras": [f".exempt {{ plain := true, immune := {immune_rec(m[1])} }}"]}),
    (rf"Face-up Normal Monsters on the field are unaffected by ({IMMUNE_RE})\.",
     lambda m: {"effect": ".nothing", "auras": [f".exempt {{ normal := true, immune := {immune_rec(m[1])} }}"]}),
]
CONTINUOUS_TRAP_TEMPLATES = [
    (r"Level (\d+) or higher monsters cannot attack\.",
     lambda m: {"trigger": ".free", "effect": ".nothing",
                "auras": [f".noAttack {lean_filter(minLevel=m[1])}"]}),
    (r"Activate this card by targeting 1 monster your opponent controls; it cannot attack or change its "
     r"battle position\. When that monster is destroyed, destroy this card\.",
     lambda m: {"trigger": ".free",
                "effect": f".attach {lean_filter(side='some .opp', faceDown='true')}", "auras": [".bind 0"],
                "staysOnLeave": True}),
    (r"Activate this card by targeting 1 face-up monster your opponent controls; it loses (\d+) ATK, also "
     r"it cannot attack or change its battle position\. When it leaves the field, destroy this card\.",
     lambda m: {"trigger": ".free", "effect": f".attach {lean_filter(side='some .opp')}",
                "auras": [f".bind {m[1]}"], "keepsTarget": True}),
    # Xyz Veil: EFFECT_CANNOT_BE_EFFECT_TARGET with the value 1 (everyone's effects) on the monsters of both sides with
    # `c:GetOverlayCount()~=0` (`Aura.ward`)
    (r"Face-up Xyz Monsters with Xyz Material cannot be targeted by card effects\.",
     lambda m: {"trigger": ".free", "effect": ".nothing", "auras": [".ward { mats := true } { target := true }"]}),
    # Royal Decree: `EFFECT_DISABLE` on the other face-up Traps in the Spell & Trap Zones, and `NegateEffect` at
    # `EVENT_CHAIN_SOLVING` of the other Trap Cards activated there (`Aura.negateTraps`, `State.trapsOff`).
    (r"Negate all other Trap effects on the field\.",
     lambda m: {"trigger": ".free", "effect": ".nothing", "auras": [".negateTraps"]}),
    # Tyrant's Temper: `c:GetOwner()==e:GetHandlerPlayer()` on both fields (`Exempt.owned`)
    (rf"Tribute 1 monster to activate this card\. All face-up monsters on the field that you own are unaffected by "
     rf"({IMMUNE_RE})\.",
     lambda m: {"trigger": ".free", "effect": ".nothing", "cost": ".tribute 1 { faceDown := true }",
                "auras": [f".exempt {{ owned := true, immune := {immune_rec(m[1])} }}"]}),
    (r"Activate this card by targeting 1 monster in your GY; Special Summon that target in Attack "
     r"Position\. When this card leaves the field, destroy that monster\. When that monster is "
     r"destroyed, destroy this card\.",
     lambda m: {"trigger": ".free", "effect": ".reborn true", "auras": []}),
    # Soul Resurrection (Normal Monster, Defense Position), Birthright, Graceful Revival ("Level 2 or lower"). Unlike
    # Call of the Haunted their scripts do not record at `EVENT_LEAVE_FIELD_P` whether the card was negated, so the
    # monster is destroyed also when a negated card leaves the field (`Bond.always`); "When that monster leaves the
    # field" has no `IsReason(REASON_DESTROY)` (`Bond.strict`).
    (r"Activate this card by targeting 1 (Normal Monster|Level (\d+) or lower monster) in your (?:GY|Graveyard); "
     r"Special Summon (?:it|that target) in (Attack|Defense) Position\. When this card leaves the field, destroy "
     r"that monster\. When that monster (is destroyed|leaves the field), destroy this card\.",
     lambda m: {"trigger": ".free",
                "effect": ".reborn true " + ("{ normal := true }" if m[2] is None else f"{{ maxLevel := {m[2]} }}")
                + (" true" if m[3] == "Defense" else ""), "auras": [],
                "bond": "{ always := true" + (", strict := true }" if m[4] == "leaves the field" else " }")}),
    # Miraculous Descent (Fairy), Release from Stone (Rock), Escape from the Dark Dimension (DARK): a face-up banished
    # monster of yours (`Effect.reborn` with `Pile.banished`, `Ref.banished`), POS_FACEUP. Like Soul Resurrection the
    # scripts do not look at `EVENT_LEAVE_FIELD_P` (`Bond.always`); Escape destroys it with `LOCATION_REMOVED`
    # (`Bond.banish`).
    (rf"Target 1 of your banished ({RACE_RE}|{ATTR_RE}) monsters; Special Summon (?:it|that target)\. When this card "
     r"leaves the field, destroy that (?:monster|target)(, and if you do, banish it)?\. When that (?:monster|target) "
     r"is destroyed, destroy this card\.",
     lambda m: {"trigger": ".free", "effect": f".reborn true {card_filter(m[1])} (pile := .banished)", "auras": [],
                "bond": "{ always := true" + (", banish := true }" if m[2] else " }")}),
]
# "... cannot be activated" (`Effect.jam` with `hold`, `State.jamHeld`): EFFECT_CANNOT_TRIGGER on the Set cards targeted
# (each of them still face-down when the card resolves) while this card is face-up on the field; never this card itself.
# Fire Formation - Gyokkou, Xing Zhen Hu; Xing Zhen Hu Replica keeps its target also when its activation resolves
# without effect (EFFECT_FLAG_CONTINUOUS_TARGET, `Card.keepsTarget`).
JAM_ANY = "{ monsters := false, faceUp := false }"
CONTINUOUS_SPELL_TEMPLATES += [
    (rf"Activate this card by targeting 1 Set Spell/Trap your opponent controls\. While this card is face-up on the "
     rf"field, that Set card cannot be activated\. All ({RACE_RE}) monsters you control gain (\d+) ATK\.",
     lambda m: {"effect": f".jam [{JAM_FOE}] true",
                "auras": [stats(au=int(m[2]), f=lean_filter(m[1], side="some .mine"))]}),
]
CONTINUOUS_TRAP_TEMPLATES += [
    (r"Activate by selecting 2 Set Spell or Trap Cards on the field\. The selected Spell or Trap Cards cannot be "
     r"activated\.", lambda m: {"trigger": ".free", "effect": f".jam [{JAM_ANY}, {JAM_ANY}] true", "auras": []}),
    (r"Select 1 Set Spell/Trap Card on the field\. It cannot be activated\.",
     lambda m: {"trigger": ".free", "effect": f".jam [{JAM_ANY}] true", "auras": [], "keepsTarget": True}),
    # Spirit Barrier (`Aura.calm`): `Duel.GetFieldGroupCount(tp,LOCATION_MZONE,0)>0`, face-down monsters too
    (r"While you control a monster, you take no battle damage\.",
     lambda m: {"trigger": ".free", "effect": ".nothing", "auras": [".calm"]}),
]
PERSISTENT_KINDS = ("Continuous Spell", "Equip Spell", "Field Spell", "Continuous Trap")
SPELL_KIND = {"Normal": "normal", "Quick-Play": "quick", "Continuous": "continuous", "Equip": "equip",
              "Field": "field", "Ritual": "ritual"}
TRAP_KIND = {"Normal": "normal", "Counter": "counter", "Continuous": "continuous"}
SPELL_ZH = {"Normal": "通常魔法", "Quick-Play": "速攻魔法", "Continuous": "永续魔法", "Equip": "装备魔法",
            "Field": "场地魔法", "Ritual": "仪式魔法"}
TRAP_ZH = {"Normal": "通常陷阱", "Counter": "反击陷阱", "Continuous": "永续陷阱"}

TRIGGER_ZH = {
    ".free": "没有条件", "(.attack false)": "对方怪兽宣言攻击时", "(.attack true)": "对方怪兽宣言直接攻击时",
    ".damageCalc": "伤害计算时", ".trapActivated": "陷阱卡发动时", ".oppSpellTrap": "对方发动魔法、陷阱卡时",
    ".oppTrap": "对方发动陷阱卡时", ".oppSpell": "对方发动魔法卡时",
    "(.monsterEffect false)": "怪兽的效果发动时", "(.monsterEffect true)": "对方发动怪兽的效果时",
    ".spellActivated": "魔法卡发动时", ".summonEffect": "通常召唤时发动的怪兽效果发动时",
    ".main": "自己的主要阶段（从手卡发动的起动效果）",
    "(.foeTurn false)": "对方的主要阶段", "(.foeTurn true)": "对方的战斗阶段",
    "(.attack false none)": "怪兽宣言攻击时（自己的怪兽也算）",
}


SUM_ALT_ZH = {"spellTrap": "，或者魔法、陷阱卡发动时", "monster": "，或者怪兽的效果发动时",
             "summons": "，或者包含特殊召唤怪兽效果的魔法、陷阱卡、怪兽的效果发动时"}


def summoning_zh(t: str) -> str | None:
    """The Chinese description of a `.summoning` trigger (`SumWhen`)."""
    m = re.fullmatch(r"\(\.summoning \{(.*)\}\)", t)
    if not m:
        return None
    w = dict(f.strip().split(" := ") for f in m[1].split(",") if f.strip())
    kinds = [zh for k, zh in (("normal", "通常召唤"), ("flip", "反转召唤"), ("special", "特殊召唤"))
             if w.get(k, "true") == "true"]
    who = "对方" if w.get("opp") == "true" else "自己或对方"
    many = "只把 1 只怪兽" if w.get("single") == "true" else "把怪兽"
    return f"{who}{many}{'、'.join(kinds)}之际{SUM_ALT_ZH.get(w.get('alt', '.none').lstrip('.'), '')}"


# The timings of QUICK_WHEN in Chinese
QUICK_WHEN_ZH = {
    f"(.chaining {{ {AIM_ANY} }})": "卡、卡的效果发动时",
    "(.chaining { card := some { sort := .any }, aims := some (.mon { races := [.psychic] } true) })":
    "只以场上 1 只表侧表示的念动力族怪兽为对象的魔法、陷阱卡发动时",
    f"(.chaining {{ {AIM_ANY}, aims := some (.field false) }})": "以场上的卡为对象的卡、卡的效果发动时",
    f"(.chaining {{ {AIM_ANY}, aims := some (.field true) }})": "只以场上 1 张卡为对象的卡、卡的效果发动时",
    f"(.chaining {{ opp := true, {AIM_ANY}, aims := some .own }})":
    "以自己的场上、墓地、除外状态的卡为对象的对方的卡、卡的效果发动时",
}


def trigger_zh(t: str) -> str:
    if t in BRAWL_ZH:
        return BRAWL_ZH[t]
    if t in QUICK_WHEN_ZH:
        return QUICK_WHEN_ZH[t]
    if t in CHAINING_ZH:
        return CHAINING_ZH[t]
    m = re.fullmatch(r"\(\.hurt (\d+)\)", t)
    if m:
        return f"自己要受到 {m[1]} 以上的战斗伤害的伤害计算时"
    m = re.fullmatch(r"\(\.battleDestroyed (\{.*\}) (true|false)\)", t)
    if m:
        who = "" if m[1] == "{}" else f" `{m[1]}` "
        return f"自己场上的{who}怪兽被战斗破坏{'送去墓地' if m[2] == 'true' else ''}时"
    m = re.fullmatch(r"\(\.targeted (\{.*\})\)", t)
    if m:
        who = "" if m[1] in ("{}", "{ faceDown := true }") else f" `{m[1]}` "
        return f"自己场上{'' if 'faceDown := true' in m[1] else '表侧表示'}的{who}怪兽被选择为攻击对象时"
    m = re.fullmatch(r"\(\.summon (\d+)(?: (true|false))?(?: (true))?\)", t)
    if not m:
        return summoning_zh(t) or TRIGGER_ZH[t]
    who = "自己或对方" if m[3] else "对方"
    kinds = "召唤、反转召唤、特殊召唤" if m[2] == "true" else "通常召唤、反转召唤"
    return f"{who}{kinds}{f'攻击力 {m[1]} 以上的' if m[1] != '0' else ''}怪兽时"

ATTRIBUTE_ZH = {"DARK": "暗", "EARTH": "地", "LIGHT": "光", "WATER": "水", "WIND": "风",
                "FIRE": "炎", "DIVINE": "神"}
RACE_ZH = {
    "Warrior": "战士族", "Machine": "机械族", "Fiend": "恶魔族", "Dragon": "龙族",
    "Spellcaster": "魔法师族", "Fairy": "天使族", "Beast": "兽族", "Winged Beast": "鸟兽族",
    "Cyberse": "电子界族", "Aqua": "水族", "Zombie": "不死族", "Insect": "昆虫族", "Rock": "岩石族",
    "Beast-Warrior": "兽战士族", "Plant": "植物族", "Psychic": "念动力族", "Reptile": "爬虫类族",
    "Pyro": "炎族", "Thunder": "雷族", "Dinosaur": "恐龙族", "Fish": "鱼族", "Sea Serpent": "海龙族",
    "Wyrm": "幻龙族", "Illusion": "幻想魔族", "Divine-Beast": "幻神兽族", "Creator God": "创造神族",
}

LEAN_KEYWORDS = {
    "at", "by", "calc", "catch", "class", "def", "deriving", "do", "else", "end", "example",
    "exists", "extends", "finally", "for", "forall", "from", "fun", "have", "if", "import",
    "in", "inductive", "instance", "let", "local", "match", "mut", "namespace", "open",
    "partial", "private", "protected", "recall", "return", "section", "show", "structure", "suffices",
    "then", "theorem", "this", "try", "unless", "universe", "variable", "where", "with",
}


def sentences(text: str) -> list[str]:
    """The sentences of `text` ("(min. 1)" does not end one, nor does "T.G." in the name of a card; the "(This is
    treated as an Xyz Summon. Transfer its materials to the Summoned monster.)" of a Rank-Up does)."""
    return [x.strip() for x in re.split(r"(?:(?<=\.)(?<!\(min\.)(?<!\"T\.G\.)|(?<=Summoned monster\.\)))\s+", text)
            if x.strip()]


# The templates are more patterns than `re` keeps compiled (`re._MAXCACHE`).
template_re = functools.cache(re.compile)


def match_template(templates: list, text: str):
    for pat, result in templates:
        m = template_re(pat).fullmatch(text)
        if m:
            try:
                return result(m)
            except Unsupported:
                return None
    return None


# "This card gains 100 ATK for each Machine-Type monster on the field." and the like (`MonsterSpec.atkPer`, `StatPer`,
# see `State.perCount` in YuGiOh/Rules.lean): Buster Blader ("Gains 500 ATK for each Dragon monster your opponent
# controls or is in their GY"), Machine King (both fields, itself included), Perfect Machine King ("other"), Machine King
# Prototype ("ATK and DEF", ", except this card"), Elemental HERO Heat ("you control"), Tenshin ("face-up Level 2"),
# Grass Phantom ("each \"Grass Phantom\" in your Graveyard", by name), Rage of the Deep Sea ("in your Graveyard"),
# Spearfish Soldier ("each of your banished ..."). The scripts count only face-up monsters on the field
# (`IsFaceup`), also where the text says no "face-up", except for "each monster your opponent controls" with no other
# condition (Jurrac Protops: `GetFieldGroupCount`, face-down ones too, `StatPer.faceDown`).
STAT_WHO = rf"((?:Level (\d+) )?(?:{ATTR_RE} )?(?:{RACES_OR_RE})?(?: ?\"[^\"]+\")?) ?"
ATK_PER_RE = [
    (rf"(?:This card gains|Gains) (\d+) ATK( and DEF)? for each (other )?(?:face-up )?{STAT_WHO}monster "
     r"(on the field|you control|your opponent controls)(, except this card)?\.", "field"),
    (rf"(?:This card gains|Gains) (\d+) ATK( and DEF)? for each ()(?:face-up )?{STAT_WHO}(?:monsters? )?in "
     r"(your|your opponent's|each|their) (?:GY|Graveyard)()\.", "grave"),
    # Pilgrim Reaper
    (rf"(?:This card gains|Gains) (\d+) ATK(/DEF| and DEF)? for each ()(?:face-up )?{STAT_WHO}(?:monsters? )?in "
     r"(the) GYs()\.", "grave"),
    (rf"(?:This card gains|Gains) (\d+) ATK( and DEF)? for each ()of your banished {STAT_WHO}monsters()()\.", "banished"),
    (rf"(?:This card gains|Gains) (\d+) ATK( and DEF)? for each ()(?:face-up )?{STAT_WHO}monster "
     r"(your opponent controls or is in their) (?:GY|Graveyard)()\.", "opp"),
    # Dark Paladin: `GetMatchingGroupCount(filter,0,0x14,0x14,nil)`, on the field only face-up ones
    (rf"(?:This card gains|Gains) (\d+) ATK( and DEF)? for each ()(?:face-up )?{STAT_WHO}monster "
     r"(on the field and in the) GYs()\.", "all"),
]
STAT_PLACES = {
    ("field", "on the field"): ("myField", "oppField"), ("field", "you control"): ("myField",),
    ("field", "your opponent controls"): ("oppField",), ("grave", "your"): ("myGrave",),
    ("grave", "your opponent's"): ("oppGrave",), ("grave", "their"): ("oppGrave",),
    ("grave", "each"): ("myGrave", "oppGrave"), ("grave", "the"): ("myGrave", "oppGrave"),
    ("banished", ""): ("myBanished",),
    ("opp", "your opponent controls or is in their"): ("oppField", "oppGrave"),
    ("all", "on the field and in the"): ("myField", "oppField", "myGrave", "oppGrave"),
}
STAT_PLACE_ZH = {"myField": "自己场上", "oppField": "对方场上", "myGrave": "自己墓地", "oppGrave": "对方墓地",
                 "myBanished": "自己除外状态"}
KEYWORD_ZH_DYN: dict[str, str] = {}


def stat_filter(who: str, level: str | None) -> str:
    """The `CardFilter` of the counted cards: a quoted name that is no archetype is a card name (Grass Phantom)."""
    who = who.strip()
    names = re.findall(r'"([^"]+)"', who)
    if names and names[0] not in SERIES:
        if re.sub(r'"[^"]+"', "", who).strip() or level:
            raise Unsupported(who)
        return name_filter(names[0])
    who = re.sub(r"^Level \d+ ?", "", who)
    extra = {"minLevel": level, "maxLevel": level} if level else {}
    return card_filter(who, **extra)


# More things to count (`StatPer`): a card name without "monster" (Swamp Battleguard, Harpie's Pet Dragon: ygopro
# counts the face-up cards with that code), the cards in your hand (Muka Muka; Flash Assailant loses ATK/DEF,
# `down`), your banished cards (Golden Homunculus), the cards in your opponent's Spell & Trap Zone (Neo-Spacian Flare
# Scarab: `Card.IsType(TYPE_SPELL+TYPE_TRAP)` on their field, face-down cards and the Pendulum Zones included) and the
# face-up Continuous Spells in yours (Dweller in the Depths: `GetType()==TYPE_SPELL+TYPE_CONTINUOUS`). Each pattern
# gives the places and fields, the `CardFilter` (None: the quoted name) and the Chinese description of what is counted.
GAINS = r"(?:This card gains|Gains) (\d+) ATK(/DEF| and DEF)? for each "
ATK_PER_MORE = [
    (GAINS + r'"([^"]+)" (on the field|you control|your opponent controls)\.', None, None, ""),
    # Elemental HERO Absolute Zero
    (GAINS + rf'({ATTR_RE}) monster on the field, except ("[^"]+")\.', None, "but", ""),
    (GAINS + r"card in your hand()\.", ("myHand",), "{ sort := .any }", "自己的手卡"),
    (r"Decrease the ATK( and DEF) of this card by (\d+) points for each card in your hand()\.", ("myHand", "down"),
     "{ sort := .any }", "自己的手卡"),
    (GAINS + r"of your banished cards()\.", ("myBanished",), "{ sort := .any }", "自己除外状态的卡"),
    (GAINS + r"card in your opponent's (?:GY|Graveyard)()\.", ("oppGrave",), "{ sort := .any }", "对方墓地的卡"),
    (GAINS + r"Tuner monster in your (?:GY|Graveyard)()\.", ("myGrave",), "{ only := some .tuner }", "自己墓地的调整"),
    # Invoked Purgatrio: `GetFieldGroupCount(c:GetControler(),0,LOCATION_ONFIELD)`
    (GAINS + r"card your opponent controls()\.", ("oppField", "oppSpellTraps", "faceDown"), "{ sort := .any }",
     "对方场上的卡（里侧表示的也算）"),
    (GAINS + r"Spell/Trap your opponent controls()\.", ("oppSpellTraps", "faceDown"), "{ sort := .any }",
     "对方的魔法与陷阱区的卡（里侧表示的也算）"),
    (GAINS + r"Continuous Spell in your Spell & Trap Zone()\.", ("mySpellTraps",),
     "{ sort := .spell (some .continuous) }", "自己的魔法与陷阱区的表侧表示的永续魔法"),
    # The cards of an archetype in your GY, Spells and Traps too (Elemental HERO Shining Phoenix Enforcer:
    # `Card.IsSetCard` in LOCATION_GRAVE).
    (GAINS + r'"([^"]+)" card in your (?:GY|Graveyard)\.', ("myGrave",), "series", ""),
    # Chaos Necromancer: EFFECT_SET_ATTACK on a monster whose original ATK is 0; what raises or lowers its ATK is added
    # to it, and "its original ATK" stays 0.
    (r"The ATK of this card is the number of Monster Cards in your Graveyard x (\d+)()\.", ("myGrave",), "{}",
     "自己墓地的怪兽"),
]
STAT_PLACE_NAME = {"on the field": ("myField", "oppField"), "you control": ("myField",),
                   "your opponent controls": ("oppField",)}


def atk_per_more(sent: str) -> str | None:
    """`atkPer := some { ... }` of a sentence matched with ATK_PER_MORE."""
    for pat, places, f, what in ATK_PER_MORE:
        m = re.fullmatch(pat, sent)
        if not m:
            continue
        if f == "series":
            n, dfn, name = m[1], m[2], m[3]
            if name not in SERIES:
                return None
            f = f"{{ series := some {json.dumps(name, ensure_ascii=False)}, sort := .any }}"
            what = f"自己墓地的 `{f}` 卡"
        elif f == "but":
            n, dfn, places = m[1], m[2], STAT_PLACE_NAME["on the field"]
            f = card_filter(m[3], **{"except": f"[{name_zh(m[4])}]"})
            what = f"场上的表侧表示的 `{f}` 怪兽"
        elif f is None:
            n, dfn, name, where = m[1], m[2], m[3], m[4]
            if name in SERIES:
                return None
            f, places = name_filter(name), STAT_PLACE_NAME[where]
            what = "·".join(STAT_PLACE_ZH[x] for x in places) if len(places) == 1 else "场上"
            what += f"的表侧表示的 `{f}` 怪兽"
        elif places[-1] == "down":
            dfn, n = m[1], m[2]
        else:
            n, dfn = m[1], m[2]
        flags = list(places) + (["dfn"] if dfn else [])
        k = f"atkPer := some {{ f := {f}, n := {n}" + "".join(f", {x} := true" for x in flags) + " }"
        unit = "只" if what.endswith("怪兽") else "张"
        KEYWORD_ZH_DYN[k] = (f"{what}每有 1 {unit}攻击力{'和守备力' if dfn else ''}"
                             f"{'下降' if 'down' in places else '上升'} {n}")
        return k
    return None


# A monster whose ATK (DEF) is "?" (0 in `MonsterSpec`) "becomes" a count times `n`: EFFECT_SET_ATTACK, which
# `card::get_attack` applies before every gain and loss, so it is the same as a gain on 0 (`StatPer`); "the original
# ATK" is EFFECT_SET_BASE_ATTACK (`StatPer.base`: Shrink halves it). Gren Maju Da Eiza (`GetFieldGroupCount`:
# face-down banished cards too, which the model does not have), Helios - The Primordial Sun (both banished zones,
# face-up monsters), Parasitic Ticky (tokens on the field), The Calculator (Levels, `StatPer.sum`; `GetLevel` is 0 for
# Xyz and Link Monsters), Tyranno Infinity, Lost Guardian (DEF only, `StatPer.noAtk`), The Accumulator (it "gains"; Link
# Ratings), The Calibrator (Ranks), the "Fortune Lady" monsters (their own Level, `StatPer.me`; nothing in the model
# changes a Level). Each pattern gives the fields (n, the `CardFilter`, the flags) and the Chinese description.
OWN_LEVEL = r"This card's (?:ATK/DEF become|ATK and DEF are equal to) its Level x (?P<n>\d+)\."
ATK_IS = [
    (r"This card's ATK/DEF become the number of your banished cards x (?P<n>\d+)\.",
     lambda m: ("{ sort := .any }", ["myBanished", "dfn"], "攻击力和守备力是自己除外状态的卡的数量 × {n}")),
    (r"This card's ATK/DEF become the number of banished monsters x (?P<n>\d+)\.",
     lambda m: ("{}", ["myBanished", "oppBanished", "dfn"], "攻击力和守备力是双方除外状态的怪兽的数量 × {n}")),
    (r"The ATK and DEF of this card are each equal to the number of tokens on the field x (?P<n>\d+)\.",
     lambda m: ("{}", ["myField", "oppField", "tokens", "dfn"], "攻击力和守备力是场上的衍生物的数量 × {n}")),
    (r"The ATK of this card is the combined Levels of all face-up monsters you control x (?P<n>\d+)\.",
     lambda m: ("{}", ["myField", "sum := some .level"], "攻击力是自己场上表侧表示的怪兽的等级合计 × {n}")),
    (r"Gains ATK equal to the combined Link Ratings of all Link Monsters on the field x (?P<n>\d+)\.",
     lambda m: ("{}", ["myField", "oppField", "sum := some .link"], "攻击力上升场上的连接怪兽的连接标记合计 × {n}")),
    (r"This card gains ATK equal to the combined Ranks of all face-up Xyz Monsters your opponent controls x "
     r"(?P<n>\d+)\.",
     lambda m: ("{}", ["oppField", "sum := some .rank"], "攻击力上升对方场上的超量怪兽的阶级合计 × {n}")),
    (rf"The original ATK of this card becomes the number of your banished (?P<w>{RACE_RE}) monsters x (?P<n>\d+)\.",
     lambda m: (strict_filter(m["w"]), ["myBanished", "base"], "原本的攻击力是自己除外状态的{w}怪兽的数量 × {n}")),
    (rf"The original DEF of this card equals the number of your banished (?P<w>{RACE_RE})-Type monsters x (?P<n>\d+)\.",
     lambda m: (strict_filter(m["w"]), ["myBanished", "base", "dfn", "noAtk"],
                "原本的守备力是自己除外状态的{w}怪兽的数量 × {n}")),
    (OWN_LEVEL, lambda m: ("{}", ["me", "sum := some .level", "dfn"], "攻击力和守备力是这张卡的等级 × {n}")),
]


def atk_is(sent: str) -> str | None:
    """`atkPer := some { ... }` of a sentence matched with ATK_IS."""
    for pat, result in ATK_IS:
        m = re.fullmatch(pat, sent)
        if m:
            f, flags, zh = result(m)
            k = f"atkPer := some {{ f := {f}, n := {m['n']}, " + \
                ", ".join(x if ":=" in x else f"{x} := true" for x in flags) + " }"
            KEYWORD_ZH_DYN[k] = zh.format(n=m["n"], w=RACE_ZH[m["w"]] if "w" in m.groupdict() else "")
            return k
    return None


# "This card gains 300 ATK for each Xyz Material attached to this card." (`StatPer.me` with `StatSum.mats`:
# `c:GetOverlayCount()*300`) and the "Zoodiac" Xyz Monsters: "Gains ATK/DEF equal to the ATK/DEF of all "Zoodiac"
# monsters attached to it as material." (`StatSum.matAtk`, `.matDfn`: the sum of `GetAttack`, `GetDefense` of those
# materials).
ATK_MATS = [
    (r"(?:This card gains|Gains) (?P<n>\d+) ATK(?P<dfn>/DEF| and DEF)? for each (?:Xyz Material|material) attached to "
     r"(?:it|this card)\.", lambda m: "{ sort := .any }", ".mats", "每有 1 个超量素材"),
    (r"(?:This card gains|Gains) (?:ATK and DEF equal to the ATK and DEF|ATK/DEF equal to the ATK/DEF) of all "
     r'(?P<who>"[^"]+") monsters attached to it as (?:Materials|material)\.', lambda m: strict_filter(m["who"]),
     ".matAtk", ""),
]


def atk_mats(sent: str) -> str | None:
    """`atkPer := some { ... }` of a sentence matched with ATK_MATS."""
    for pat, make, how, zh in ATK_MATS:
        if m := re.fullmatch(pat, sent):
            g, f = m.groupdict(), make(m)
            dfn = how == ".matAtk" or g["dfn"]
            k = "atkPer := some { f := {}, " + (f"n := {g['n']}, " if g.get("n") else "") + \
                f"me := true, sum := some ({how} {f})" + (", dfn := true" if dfn else "") + " }"
            KEYWORD_ZH_DYN[k] = f"{zh}攻击力{'和守备力' if dfn else ''}上升 {g['n']}" if g.get("n") else \
                f"攻击力·守备力上升作为超量素材的「{m['who'][1:-1]}」怪兽的攻击力·守备力的合计"
            return k
    return None


def atk_per_of(sent: str) -> str | None:
    """`atkPer := some { ... }` of a sentence matched with ATK_PER_RE (or ATK_PER_MORE)."""
    for pat, kind in ATK_PER_RE:
        m = re.fullmatch(pat, sent)
        if not m:
            continue
        n, dfn, other, who, level, where, except_ = m[1], m[2], m[3], m[4], m[5], m[6], m[7]
        places = STAT_PLACES[(kind, where)]
        f = stat_filter(who, level)
        face_down = kind == "field" and not who.strip()
        flags = list(places) + (["other"] if other or except_ else []) + (["dfn"] if dfn else []) + \
            (["faceDown"] if face_down else [])
        k = f"atkPer := some {{ f := {f}, n := {n}" + "".join(f", {x} := true" for x in flags) + " }"
        place = "·".join(STAT_PLACE_ZH[x] for x in places)
        if places == ("myField", "oppField"):
            place = "场上"
        elif places == ("oppField", "oppGrave"):
            place = "对方场上·墓地"
        elif len(places) == 4:
            place = "双方的场上·墓地"
        KEYWORD_ZH_DYN[k] = (f"{place}每有 1 只 `{f}` 怪兽" + ("（里侧表示的也算）" if face_down else "")
                             + ("（这张卡以外）" if other or except_ else "")
                             + f"攻击力{'和守备力' if dfn else ''}上升 {n}")
        return k
    return atk_per_more(sent) or atk_is(sent) or atk_mats(sent)


# "All face-up \"Genex\" monsters you control gain 400 ATK." and the like (`MonsterSpec.boosts`, `Boost`, see `State.boost`
# in YuGiOh/Rules.lean): a continuous effect of a face-up monster on the face-up monsters (itself included) that match:
# Commander Gottoms, Swordmaster ("Saber"), Genex Turbine, Spined Gillman ("Fish, Sea Serpent, and Aqua-Type"),
# Hoshiningen ("All LIGHT monsters on the field gain 500 ATK, also all DARK monsters on the field lose 400 ATK").
BOOST_CLAUSE = (rf"(?:[Aa]ll (?:face-up )?|(?={ATTR_RE} ))((?:{ATTR_RE} )?(?:{RACES_OR_RE})?(?: ?\"[^\"]+\")?) ?"
                r"monsters (on the field|you control|your opponent controls) (gain|lose) (\d+) ATK")


# The older wording of Hoshiningen's effect (Star Boy, Milus Radiant, Bladefly, Witch's Apprentice): the same
# ygopro script (EFFECT_TYPE_FIELD, EFFECT_UPDATE_ATTACK on both Monster Zones, +500 and -400 by Attribute).
OLD_BOOST = (rf"As long as this card remains face-up on the field, increase the ATK of all ({ATTR_RE}) monsters "
             rf"by (\d+) points and decrease the ATK of all ({ATTR_RE}) monsters by (\d+) points\.")


def boosts_of(sent: str) -> str | None:
    """`boosts := [...]` of a sentence made of BOOST_CLAUSE joined by ", also " (or OLD_BOOST)."""
    m = re.fullmatch(OLD_BOOST, sent)
    if m:
        sent = (f"All {m[1]} monsters on the field gain {m[2]} ATK, "
                f"also all {m[3]} monsters on the field lose {m[4]} ATK.")
    if not sent.endswith("."):
        return None
    clauses = sent[:-1].split(", also ")
    bs, zh = [], []
    for c in clauses:
        m = re.fullmatch(BOOST_CLAUSE, c)
        if not m:
            return None
        side = {"you control": {"side": "some .mine"}, "your opponent controls": {"side": "some .opp"}}.get(m[2], {})
        f = boost_filter(m[1], **side)
        bs.append(f"{{ f := {f}, {'atkUp' if m[3] == 'gain' else 'atkDown'} := {m[4]} }}")
        where = {"on the field": "场上", "you control": "自己场上", "your opponent controls": "对方场上"}[m[2]]
        zh.append(f"{where}表侧表示的 `{f}` 怪兽攻击力{'上升' if m[3] == 'gain' else '下降'} {m[4]}")
    k = "boosts := [" + ", ".join(bs) + "]"
    KEYWORD_ZH_DYN[k] = "，".join(zh)
    return k


def boost_filter(who: str, **extra: str) -> str:
    """The `MonsterFilter` of a BOOST_CLAUSE: an Attribute, Types or an archetype (one kind of condition)."""
    who = who.strip()
    series = re.findall(r'"([^"]+)"', who)
    if series:
        if len(series) > 1 or series[0] not in SERIES or re.sub(r'"[^"]+"', "", who).strip():
            raise Unsupported(who)
        fields = [f"series := some {json.dumps(series[0], ensure_ascii=False)}"]
        fields += [f"{k} := {v}" for k, v in extra.items()]
        return "{ " + ", ".join(fields) + " }"
    if re.findall(ATTR_RE, who) and re.findall(RACE_RE, who):
        raise Unsupported(who)
    return lean_filter(who or None, **extra)


# Continuous ATK/DEF changes with a condition or multiplied by a count (`MonsterSpec.fluxes`, `Aura.flux`: `Flux`, see
# `State.flux` in YuGiOh/Rules.lean), of monsters ("While you control a "Gadget" monster, this card gains 2000 ATK.",
# "All face-up monsters you control gain 300 ATK for each "T.G." monster you control.") and of Continuous, Field and
# Equip Spells and Continuous Traps. `flux_parts` splits a sentence into conditions (`flux_cond`), the monsters that
# change (`flux_who`), the amounts and what is counted (`flux_count`). The scripts are EFFECT_UPDATE_ATTACK and
# EFFECT_UPDATE_DEFENSE with `SetCondition` and a value function; the counts are taken for the controller of the card
# (`c:GetControler()` of an own monster or `e:GetHandlerPlayer()`) and only face-up cards on the field count, except
# where the text means any card ("no cards in ... your Spell & Trap Zones", "the only monster on the field").
FLUX_WHO = rf"((?:{ATTR_RE} )?(?:{RACES_OR_RE})?(?: ?\"[^\"]+\")?) ?"
FLUX_SIDE = {"on the field": "", "you control": "some .mine", "your opponent controls": "some .opp"}
FLUX_SIDE_ZH = {"on the field": "场上", "you control": "自己场上", "your opponent controls": "对方场上"}
FLUX_AMT = r"(?P<v>[Gg]ains?|[Ll]oses?) (?P<n>\d+) (?P<st>ATK and DEF|ATK/DEF|ATK|DEF)"
THIS_CARD: list[str] = [""]  # the English name of the card being classified, for "with a different name"


def flux_who(who: str, **extra: str) -> str:
    """The `MonsterFilter` of an Attribute, Types and / or an archetype."""
    who = who.strip()
    fields = []
    if series := re.findall(r'"([^"]+)"', who):
        if len(series) > 1 or series[0] not in SERIES:
            raise Unsupported(who)
        who = re.sub(r'"[^"]+"', "", who)
        fields.append(f"series := some {json.dumps(series[0], ensure_ascii=False)}")
    if races := re.findall(RACE_RE, who):
        fields.insert(0, "races := [" + ", ".join("." + RACE_LEAN[r] for r in races) + "]")
    if attrs := re.findall(ATTR_RE, who):
        fields.insert(0, "attrs := [" + ", ".join("." + ATTR_LEAN[a] for a in attrs) + "]")
    fields += [f"{k} := {v}" for k, v in extra.items() if v]
    return "{ " + ", ".join(fields) + " }" if fields else "{}"


def flux_card(who: str, **extra: str) -> str:
    """The `CardFilter` of counted monsters: a quoted name that is no archetype is a card name."""
    who = who.strip()
    names = re.findall(r'"([^"]+)"', who)
    if names and names[0] not in SERIES:
        if re.sub(r'"[^"]+"', "", who).strip() or extra:
            raise Unsupported(who)
        return name_filter(names[0])
    return card_filter(who, **extra)


def who_zh(who: str) -> str:
    """The Chinese text of the Attribute, Types and names in `who`: card names in Chinese, archetypes in English."""
    names = [f"「{x if x in SERIES else ZH_BY_EN.get(x, x)}」" for x in re.findall(r'"([^"]+)"', who)]
    who = re.sub(r'"[^"]+"', "", who)
    return "".join(ATTRIBUTE_ZH[a] + "属性的" for a in re.findall(ATTR_RE, who)) + \
        "·".join(RACE_ZH[r] for r in re.findall(RACE_RE, who)) + "、".join(names)


def per(f: str, *flags: str) -> str:
    """A `StatPer`: the filter and its fields (a plain name is a `Bool` field)."""
    return "{ " + ", ".join([f"f := {f}"] + [x if ":=" in x else f"{x} := true" for x in flags]) + " }"


ANY = "{ sort := .any }"
# Conditions (`FluxWhen`): each pattern gives the `StatPer`, the least and the most count, and the Chinese text; or a
# `FluxWhen` that is no count.
FLUX_COND = [
    (r"you have no cards in your hand", lambda m: (per(ANY, "myHand"), 0, 0, "自己没有手卡的场合")),
    (r"you have (\d+) or less cards in your hand",
     lambda m: (per(ANY, "myHand"), 0, int(m[1]), f"自己的手卡在 {m[1]} 张以下的场合")),
    (r"you have no cards in your hand nor in your Spell & Trap Zones",
     lambda m: (per(ANY, "myHand", "mySpellTraps", "faceDown"), 0, 0, "自己的手卡和魔法与陷阱区都没有卡的场合")),
    (r"your opponent has (\d+) or (less|more) cards in their (?:GY|Graveyard)",
     lambda m: (per(ANY, "oppGrave"), 0, int(m[1]), f"对方墓地的卡在 {m[1]} 张以下的场合") if m[2] == "less" else
     (per(ANY, "oppGrave"), int(m[1]), None, f"对方墓地的卡在 {m[1]} 张以上的场合")),
    # Papa-Corn: LOCATION_FZONE of both players
    (r"a Field Spell Card is face-up on the field",
     lambda m: (per("{ sort := .spell (some .field) }", "mySpellTraps", "oppSpellTraps"), 1, None,
                "场上有场地魔法卡的场合")),
    # Jester Lord: `not Duel.IsExistingMatchingCard(nil,0,LOCATION_MZONE,LOCATION_MZONE,1,e:GetHandler())`
    (r"this card is the only monster on the field",
     lambda m: (per("{}", "myField", "oppField", "other", "faceDown"), 0, 0, "场上没有别的怪兽的场合")),
    (rf"you control an? (?:face-up )?{FLUX_WHO}monster( other than this card| with a different name)?",
     lambda m: (per(flux_card(m[1], **({"except": f"[{json.dumps(ZH_BY_EN[THIS_CARD[0]], ensure_ascii=False)}]"}
                                       if m[2] == " with a different name" else {})),
                    "myField", *(["other"] if m[2] == " other than this card" else [])), 1, None,
                f"自己场上有{'这张卡以外的' if m[2] == ' other than this card' else ''}{who_zh(m[1])}"
                f"{'（卡名和这张卡不同）' if m[2] == ' with a different name' else ''}怪兽的场合")),
    # Element Dragon: a face-up monster on either field, this card included
    (rf"there is an? (?:face-up )?{FLUX_WHO}monster on the field",
     lambda m: (per(flux_card(m[1]), "myField", "oppField"), 1, None, f"场上有{who_zh(m[1])}怪兽的场合")),
    (r"you do not control another (\"[^\"]+\")",
     lambda m: (per(flux_card(m[1]), "myField", "other"), 0, 0, "自己场上没有别的同名怪兽的场合")),
    # Batteryman AA, Batteryman C: `Duel.IsExistingMatchingCard(c....filter,c:GetControler(),LOCATION_MZONE,0,1,nil)` of
    # a face-up copy in the other position makes the value 0
    (r"all (\"[^\"]+\")\(s\) you control are in (Attack|Defense) Position",
     lambda m: (per(flux_card(m[1]), "myField", f"stance := some {'true' if m[2] == 'Attack' else 'false'}"), 0, 0,
                f"自己场上的{who_zh(m[1])}都是{'攻击' if m[2] == 'Attack' else '守备'}表示的场合")),
    (r"this card is in Defense Position", lambda m: (".pos .defense", "这张卡守备表示的场合")),
    # Sonata the Melodious Diva, Elegy the Melodious Diva: `IsSummonType(SUMMON_TYPE_SPECIAL)`
    (r"this Special Summoned card is on the field|this card was Special Summoned",
     lambda m: (".special", "这张卡是特殊召唤的场合")),
    (r"during your turn only", lambda m: (".turn true", "自己的回合")),
    (r"during your opponent's turn only", lambda m: (".turn false", "对方的回合")),
    (r"during your Battle Phase only", lambda m: (".battle true", "自己的战斗阶段")),
    (r"during your opponent's Battle Phase only", lambda m: (".battle false", "对方的战斗阶段")),
]
# What is counted ("for each ..."): a list of `StatPer`s (two card names make two `Flux`es) or `equips`, and the Chinese
# text.
FLUX_COUNT = [
    (rf"{FLUX_WHO}monster in your (?:GY|Graveyard)",
     lambda m: ([per(flux_card(m[1]), "myGrave")], f"自己墓地的{who_zh(m[1])}怪兽的数量")),
    # The Lightsworn monsters: `GetClassCount(Card.GetCode)`
    (rf"{FLUX_WHO}monster with a different name in your (?:GY|Graveyard)",
     lambda m: ([per(flux_card(m[1]), "myGrave", "distinct")], f"自己墓地的卡名不同的{who_zh(m[1])}怪兽的数量")),
    (r"Spell(?: Card)? in your (?:GY|Graveyard)",
     lambda m: ([per("{ sort := .spell none }", "myGrave")], "自己墓地的魔法卡的数量")),
    (rf"{FLUX_WHO}monster you control", lambda m: ([per(flux_card(m[1]), "myField")],
                                                   f"自己场上的{who_zh(m[1])}怪兽的数量")),
    (r"of your opponent's banished monsters", lambda m: ([per("{}", "oppBanished")], "对方除外状态的怪兽的数量")),
    # Dark Magician Girl: `Card.IsCode` with two codes, both players' LOCATION_GRAVE
    (r"(\"[^\"]+\") or (\"[^\"]+\") in the (?:GYs|Graveyards)",
     lambda m: ([per(name_filter(x.strip('"')), "myGrave", "oppGrave") for x in (m[1], m[2])],
                f"双方墓地的{who_zh(m[0])}的数量")),
    (r"(\"[^\"]+\") on the field",
     lambda m: ([per(name_filter(m[1].strip('"')), "myField", "oppField")], f"场上的{who_zh(m[1])}的数量")),
    (r"face-up Tuner monster on the field",
     lambda m: ([per("{ only := some .tuner }", "myField", "oppField")], "场上的表侧表示的调整的数量")),
    (r"Equip Card equipped to this card", lambda m: (["equips"], "这张卡装备着的装备卡的数量")),
    # Jester Lord: `c:GetSequence()<5` in both LOCATION_SZONE
    (r"card in the Spell & Trap Card Zones",
     lambda m: ([per(ANY, "mySpellTraps", "oppSpellTraps", "faceDown", "noField")],
                "双方的魔法与陷阱区的卡（场地区域以外）的数量")),
    # Chthonian Alliance, Phalanx Pike: `Card.IsCode` with `c:GetCode()` of the equipped monster
    (r"other face-up monster on the field that has the same name it does",
     lambda m: ([per("{}", "myField", "oppField", "other", "sameName")], "场上的其他同名怪兽的数量")),
    (r"card in either (?:GY|Graveyard) that has the same name it does",
     lambda m: ([per(ANY, "myGrave", "oppGrave", "sameName")], "双方墓地的同名卡的数量")),
]
OWN_LEVEL_PER = per("{}", "me", "sum := some .level")


def first_match(table: list, text: str):
    """The result of the first pattern of `table` that matches the whole `text`; `Unsupported` if none does."""
    for pat, result in table:
        if m := re.fullmatch(pat, text):
            return result(m)
    raise Unsupported(text)


def flux_cond(text: str) -> tuple[str, str]:
    """The `FluxWhen` of a condition and its Chinese text."""
    r = first_match(FLUX_COND, text)
    if len(r) == 2:
        return r
    p, least, most, zh = r
    return f".count {p} {least}" + (f" (some {most})" if most is not None else ""), zh


def flux_amounts(verb: str, n: int, stat: str) -> dict[str, int]:
    """The `Flux` fields of "gains 300 ATK and DEF" and the like."""
    way = "Up" if verb.startswith("gain") else "Down"
    return {x + way: n for x in ("atk", "def") if x.upper() in stat}


def flux_effect(s: str, equipped: bool, monster: bool) -> list[tuple[dict, str]]:
    """The `Flux`es of the sentence without its conditions: a dict of the fields and the Chinese text of each."""
    def zh_amt(a: dict[str, int], times: str = "") -> str:
        k, v = next(iter(a.items()))
        stat = "攻击力·守备力" if len(a) == 2 else "攻击力" if k.startswith("atk") else "守备力"
        return f"{stat}{'上升' if k.endswith('Up') else '下降'} {v}" + (f" × {times}" if times else "")

    out = []
    # "Each face-up "X-Saber" monster on the field gains 100 ATK x its Level, and loses 100 DEF x its Level"
    if m := re.fullmatch(rf"Each face-up {FLUX_WHO}monster (on the field|you control|your opponent controls) "
                         r"(gains|loses) (\d+) (ATK|DEF) x its(?: own)? Level"
                         r"(?:, and (gains|loses) (\d+) (ATK|DEF) x its(?: own)? Level)?", s):
        f = flux_who(m[1], side=FLUX_SIDE[m[2]])
        for i in (3, 6):
            if m[i]:
                a = flux_amounts(m[i], int(m[i + 1]), m[i + 2])
                out.append((dict(f=f, **a, per=OWN_LEVEL_PER),
                            f"{FLUX_SIDE_ZH[m[2]]}表侧表示的 `{f}` 怪兽{zh_amt(a, '自己的等级')}"))
        return out
    # Al-Lumi'raj: the Rank of an Xyz Monster, the Level of any other (0 for a Link Monster), so one of the two is 0
    if m := re.fullmatch(r"All monsters on the field lose ATK and DEF equal to their own Level/Rank x (\d+)", s):
        a = flux_amounts("lose", int(m[1]), "ATK and DEF")
        return [(dict(**a, per=per("{}", "me", f"sum := some .{x}")), f"场上的怪兽{zh_amt(a, zh)}")
                for x, zh in (("level", "自己的等级"), ("rank", "自己的阶级"))]
    # Hand-Holding Genie: the sum of `GetBaseDefense` of the other monsters (`StatSum.dfn`)
    if re.fullmatch(r"Gains DEF equal to the combined original DEF of all other face-up Defense Position monsters you "
                    r"control", s):
        p = per("{}", "myField", "other", "stance := some true", "sum := some .dfn")
        return [(dict(me="true", defUp=1, per=p), "守备力上升自己场上的其他表侧守备表示的怪兽的原本守备力的合计")]
    # Wodan the Resident of the Forest
    if m := re.fullmatch(rf"Increase this card's ATK by (\d+) points for every {FLUX_WHO}monster that is face-up "
                         r"on the field", s):
        a = flux_amounts("gain", int(m[1]), "ATK")
        return [(dict(me="true", **a, per=per(flux_card(m[2]), "myField", "oppField")),
                 zh_amt(a, f"场上表侧表示的{who_zh(m[2])}怪兽的数量"))]
    if m := re.fullmatch(r"Increase the DEF of all Defense Position monsters by (\d+) points", s):
        a = flux_amounts("gain", int(m[1]), "DEF")
        return [(dict(f="{ defense := some true }", **a), f"场上的表侧守备表示的怪兽{zh_amt(a)}")]
    # "All Aqua-Type/WATER/Level 2 or lower monsters": all three (`IsLevelBelow(2) and IsAttribute and IsRace`); a
    # monster with no Level is not "Level 2 or lower"
    if m := re.fullmatch(rf"All ({RACE_RE})-Type/({ATTR_RE})/Level (\d+) or lower monsters gain (\d+) ATK", s):
        f = lean_filter(m[1], attrs=f"[.{ATTR_LEAN[m[2]]}]", minLevel="1", maxLevel=m[3])
        a = flux_amounts("gain", int(m[4]), "ATK")
        return [(dict(f=f, **a), f"场上的 `{f}` 怪兽{zh_amt(a)}")]
    m = re.fullmatch(rf"(?P<who>.*?) ?{FLUX_AMT}(?: for (?:each|every) (?P<per>.+?))?(?P<exc>, except this card)?", s)
    if not m:
        raise Unsupported(s)
    who, exc = m["who"], m["exc"]
    a = flux_amounts(m["v"].lower(), int(m["n"]), m["st"])
    base: dict = {}
    # "Monsters your opponent controls lose 100 ATK/DEF" (Sky Striker Ace - Shizuku)
    if who.startswith("Monsters "):
        who = "All m" + who[1:]
    if equipped:
        if who not in ("The equipped monster", "the equipped monster", "it", "It"):
            raise Unsupported(s)
        zh = "装备的怪兽"
    elif who in ("", "this card", "This card", "it"):
        if not monster or exc:
            raise Unsupported(s)
        base["me"], zh = "true", "这张卡"
    elif re.fullmatch(r"[Oo]ther face-up monsters you control with the same Attribute as this card", who) and monster:
        base |= dict(f=lean_filter(side="some .mine"), other="true", sameAttr="true")
        zh = "自己场上的和这张卡同属性的其他表侧表示的怪兽"
    elif re.fullmatch(r"[Aa]ll face-up Synchro Monsters you control", who):
        base["f"] = lean_filter(side="some .mine", type="some .synchro")
        zh = f"自己场上的 `{base['f']}` 怪兽"
    elif w := re.fullmatch(rf"([Aa]ll|[Oo]ther|[Aa]ll other|(?=\")) ?(?:face-up )?{FLUX_WHO}monsters "
                           r"(on the field|you control|your opponent controls)", who):
        other = exc or "ther" in w[1]
        if other and not monster:
            raise Unsupported(s)
        f = flux_who(w[2], side=FLUX_SIDE[w[3]])
        base |= dict(f=f) | (dict(other="true") if other else {})
        zh = f"{FLUX_SIDE_ZH[w[3]]}表侧表示的{'其他' if other else ''} `{f}` 怪兽"
    else:
        raise Unsupported(s)
    if m["per"]:
        ps, times = first_match(FLUX_COUNT, m["per"])
        return [(base | a | (dict(equips="true") if p == "equips" else dict(per=p)), f"{zh}{zh_amt(a, times)}")
                if i == 0 else (base | a | dict(per=p), "") for i, p in enumerate(ps)]
    return [(base | a, zh + zh_amt(a))]


def flux_parts(sent: str, equipped: bool = False, monster: bool = False) -> list[tuple[dict, str]]:
    """The `Flux`es of a sentence (`Unsupported` if it is none): its conditions are in `whens`."""
    s = sent.removesuffix(".")
    # Solidarity: the original Types in your GY (`FluxWhen.kin`), in `SetTarget` (`Flux.fixed`)
    if m := re.fullmatch(r"If you have only 1 original Type of monster in your (?:GY|Graveyard), all monsters you "
                         r"control with the same Type gain (\d+) ATK", s):
        return [(dict(f="{ side := some .mine }", atkUp=int(m[1]), whens="[.kin]", fixed="true"),
                 f"自己墓地的怪兽原本的种族只有 1 种的场合，自己场上的那个种族的怪兽攻击力上升 {m[1]}")]
    # Aqua Chorus: another face-up monster with the same name on either field, also in `SetTarget`
    if m := re.fullmatch(r"If there are monsters with the same name on the field, those monsters gain (\d+) "
                         r"ATK/DEF", s):
        p = per("{}", "myField", "oppField", "other", "sameName")
        return [(dict(atkUp=int(m[1]), defUp=int(m[1]), whens=f"[.count {p} 1]", fixed="true"),
                 f"场上有同名怪兽的场合，那些怪兽攻击力·守备力上升 {m[1]}")]
    # Tristan, Knight of the Underworld
    s = re.sub(rf"^(Gains \d+ ATK) if you control another ({RACE_RE}) monster\(s\)$",
               r"If you control a \2 monster other than this card, this card \1", s).replace("card Gains", "card gains")
    conds = []
    if m := re.fullmatch(r"(?:While|If|As long as) (.+?), (?!and )(.+)", s):
        conds, s = [m[1]], m[2]
    elif m := re.fullmatch(r"(.+?) while (.+)", s):
        s, conds = m[1], [m[2]]
    if m := re.fullmatch(r"(.+?) (during your (?:opponent's )?(?:turn|Battle Phase) only)", s):
        s, conds = m[1], conds + [m[2]]
    whens = [flux_cond(x) for x in conds]
    # "this card gains 1000 ATK for each" (Batteryman AA): each copy of the name in the condition
    if s.endswith(" for each") and (m := re.fullmatch(r"all (\"[^\"]+\")\(s\) you control are in .+", conds[0] if conds
                                                      else "")):
        s += f" {m[1]} monster you control"
    # Batteryman C: every copy gives 500 (the script's value), so "for each" is one gain per copy
    elif conds and (m := re.fullmatch(r"all (\"[^\"]+\")\(s\) you control are in .+", conds[0])) \
            and s.endswith(f" for each {m[1]} you control"):
        s = s.removesuffix(f" for each {m[1]} you control")
    out = flux_effect(s, equipped, monster)
    if whens:
        zh = "，".join(x[1] for x in whens)
        w = dict(whens="[" + ", ".join(x[0] for x in whens) + "]")
        w |= dict(fixed="true") if any(re.fullmatch(FLUX_FIXED, x) for x in conds) else {}
        out = [(d | w, f"{zh}，{z}" if z else "") for d, z in out]
    return out


FLUX_ORDER = ["f", "me", "other", "sameAttr", "atkUp", "atkDown", "defUp", "defDown", "per", "equips", "whens", "fixed"]
# Conditions that are in the value function of the scripts and not in `SetCondition` (Batteryman AA, Batteryman C, Neo
# Flamvell Sabre), or that do not change in a turn (Sorcerous Spell Wall): `Flux.fixed`.
FLUX_FIXED = r"all \".+|your opponent has .+|during your (?:opponent's )?turn only"


def flux_lean(d: dict) -> str:
    """The Lean text of a `Flux`."""
    return "{ " + ", ".join(f"{k} := " + (f"some {d[k]}" if k == "per" else str(d[k])) for k in FLUX_ORDER
                            if k in d and d[k] != "{}") + " }"


def fluxes_of(sent: str) -> str | None:
    """`fluxes := [...]` of a monster's sentence."""
    try:
        parts = flux_parts(sent, monster=True)
    except Unsupported:
        return None
    k = "fluxes := [" + ", ".join(flux_lean(d) for d, _ in parts) + "]"
    KEYWORD_ZH_DYN[k] = "，".join(z for _, z in parts if z)
    return k


# A Field Spell that stops activations (`Aura.gag`, `GagFor`): the monsters are counted when something would be
# activated (`State.gagFor`). Village of the Spellcasters (one lock, on the opponent or on yourself: the script counts
# face-up Spellcasters on both sides), Dinomic Powerload (`Duel.GetAttacker()` or `Duel.GetAttackTarget()`, like
# `Hold.battles`), Mystic Mine (also `Aura.moreNoAttack`; its End Phase sentence is left out).
GAG_FIELD = [
    (rf"If only you control an? (?P<w>{RACE_RE}) monster, your opponent cannot activate (?P<gag>Spell Cards)\. If you "
     r"control no (?P=w) monsters, you cannot activate (?P=gag)\.",
     lambda m: [f".gag (.only {lean_filter(m['w'])}) {gag_rec(m['gag'])}"]),
    (rf'If an? (?P<w>"[^"]+") monster you control battles, your opponent cannot activate {GAG_RE} until the end of the '
     r"Damage Step\.", lambda m: [f".gag (.battles {boost_filter(m['w'])}) {gag_rec(m['gag'])}"]),
    (r"If your opponent controls more monsters than you do, your opponent cannot activate (?P<gag>monster effects) or "
     r"declare an attack\. If you control more monsters than your opponent does, you cannot activate (?P=gag) or "
     r"declare an attack\.", lambda m: [f".gag .more {gag_rec(m['gag'])}", ".moreNoAttack"]),
]


def flux_auras(text: str, prop: str) -> dict | None:
    """A Continuous, Field or Equip Spell (or a Continuous Trap) whose text is only sentences for `flux_parts`: a plain
    gain or loss is `Aura.stats`, the others are `Aura.flux`."""
    auras, gags = [], []
    for pat, make in GAG_FIELD if prop == "Field" else ():
        if m := re.search(r"(?:^|(?<=\. ))" + pat + r"(?=\s|$)", text):
            gags += make(m)
            text = (text[:m.start()] + text[m.end():].lstrip()).strip()
    try:
        for x in sentences(text):
            for d, _ in flux_parts(x, equipped=prop == "Equip"):
                if set(d) <= {"f", "atkUp", "atkDown", "defUp", "defDown"}:
                    auras.append(stats(*(d.get(k, 0) for k in ("atkUp", "atkDown", "defUp", "defDown")),
                                       f=d.get("f", "{}")))
                else:
                    auras.append(f".flux {flux_lean(d)}")
    except Unsupported:
        return None
    auras += gags
    return {"effect": ".attach {}" if prop == "Equip" else ".nothing", "auras": auras} if auras else None


# "Cannot be destroyed by battle with a monster that has 1900 or more ATK." and the like: this card's own
# `MonsterSpec.battleProof` (`BattleProof`; see `State.battleGuard` in YuGiOh/Rules.lean). Each pattern gives the
# fields: `minAtk` (Obnoxious Celtic Guard, Sonic Chick: ygopro `EFFECT_INDESTRUCTABLE_BATTLE` whose value checks the
# ATK of the monster it battles), `times` ("The first time ... each turn", "Once/Twice per turn": ygopro
# `EFFECT_INDESTRUCTABLE_COUNT` with a count limit; Gyroid, Shield Wing), `pos` (Gogogo Golem's "this Defense Position
# card"), `noHand` (Reborn Zombie), `maxAtk` (Different Dimension Dragon: `c:IsAttackBelow(1900)`).
BATTLE_PROOF_RE = [
    (r"(?:This card c|C)annot be destroyed by battle\.", lambda m: {}),
    (r"(?:This card c|C)annot be destroyed by battle with a monster that has (\d+) or more ATK\.",
     lambda m: {"minAtk": f"some {m[1]}"}),
    (r"(?:This card c|C)annot be destroyed by battle with a monster that has (\d+) or less ATK\.",
     lambda m: {"maxAtk": f"some {m[1]}"}),
    (r"(?:Each turn, t|T)he first time this (?:(Attack|Defense) Position )?card would be destroyed by battle"
     r"(?: each turn)?, it is not destroyed\.",
     lambda m: {"times": "some 1", **({"pos": f"some .{m[1].lower()}"} if m[1] else {})}),
    (r"(Once|Twice) per turn, this (?:(Attack|Defense) Position )?card cannot be destroyed by battle\.",
     lambda m: {"times": f"some {1 if m[1] == 'Once' else 2}", **({"pos": f"some .{m[2].lower()}"} if m[2] else {})}),
    (r"Once per turn, if this card would be destroyed by battle, it is not destroyed\.",
     lambda m: {"times": "some 1"}),
    (r"This (Attack|Defense) Position card cannot be destroyed by battle\.",
     lambda m: {"pos": f"some .{m[1].lower()}"}),
    (r"While you have no cards in your hand and this card is in Attack Position, it cannot be destroyed by battle\.",
     lambda m: {"pos": "some .attack", "noHand": "true"}),
    # Cat Shark: `GetOverlayGroup():IsExists(Card.IsAttribute,1,nil,ATTRIBUTE_WATER)` (`BattleProof.matAttr`)
    (rf"While this card has a material attached that was originally ({ATTR_RE}), it cannot be destroyed by battle\.",
     lambda m: {"matAttr": f"some .{ATTR_LEAN[m[1]]}"}),
]

# '"Amazoness" monsters you control cannot be destroyed by battle.', "Other Beast, Beast-Warrior, and Winged
# Beast-Type monsters you control cannot be destroyed by battle." (`MonsterSpec.shields`, `Shield`: ygopro
# `EFFECT_INDESTRUCTABLE_BATTLE` of a field effect on the monsters you control; "Other" leaves out this card).
SHIELD_RE = (rf"(Other )?((?:{ATTR_RE} )?(?:{RACES_OR_RE})?(?: ?\"[^\"]+\")?) ?monsters you control "
             r"cannot be destroyed by battle\.")


def battle_of(sent: str) -> str | None:
    """`battleProof := some { ... }` of a sentence matched with BATTLE_PROOF_RE, or `shields := [...]` of SHIELD_RE."""
    for pat, fields in BATTLE_PROOF_RE:
        m = re.fullmatch(pat, sent)
        if not m:
            continue
        fs = fields(m)
        k = "battleProof := some {" + (" " + ", ".join(f"{x} := {v}" for x, v in fs.items()) + " }" if fs else "}")
        conds = ([f"和攻击力 {fs['minAtk'].removeprefix('some ')} 以上的怪兽战斗"] if "minAtk" in fs else []) + \
            ([f"和攻击力 {fs['maxAtk'].removeprefix('some ')} 以下的怪兽战斗"] if "maxAtk" in fs else []) + \
            (["自己没有手卡"] if "noHand" in fs else []) + \
            ([f"有{ATTRIBUTE_ZH[m[1]]}属性怪兽作为超量素材"] if "matAttr" in fs else []) + \
            ([f"这张卡{'攻击' if fs['pos'] == 'some .attack' else '守备'}表示"] if "pos" in fs else [])
        KEYWORD_ZH_DYN[k] = ("、".join(conds) + "时" if conds else "") + \
            (f"每回合 {fs['times'].removeprefix('some ')} 次" if "times" in fs else "") + "不会被战斗破坏"
        return k
    m = re.fullmatch(SHIELD_RE, sent)
    if m and m[2].strip():
        f = boost_filter(m[2], side="some .mine")
        k = f"shields := [{{ f := {f}" + (", other := true" if m[1] else "") + " }]"
        KEYWORD_ZH_DYN[k] = f"自己场上{'这张卡以外的' if m[1] else ''}表侧表示的 `{f}` 怪兽不会被战斗破坏"
        return k
    return None


# "Your opponent cannot target this card with card effects." and "... cannot be destroyed by card effects.": the
# protection (`Ward`) that the continuous effect of a monster (`MonsterSpec.shields`, `Shield`; see `State.warded` in
# YuGiOh/Rules.lean) gives to itself (`Shield.me`) or to a group of face-up monsters. The scripts register
# EFFECT_CANNOT_BE_EFFECT_TARGET and EFFECT_INDESTRUCTABLE_EFFECT: with the value 1 against every effect, with
# `aux.tgoval` / `aux.indoval` ("your opponent", "your opponent's card effects") against the opponent's effects only
# (`Ward.foe`), with `re:IsActiveType(...)` against the effects of some cards only (`Ward.kinds`: Gaia Drake, Secret
# Guards of the Ice Barrier, Belial, Jade Knight), with `not re:IsHasProperty(EFFECT_FLAG_CARD_TARGET)` against those
# that do not target (`Ward.loose`: Different Dimension Dragon). The scripts' other conditions: Infernity Guardian no
# cards in the hand (`Shield.noHand`), Leo not in its controller's Main Phase 2 (`Shield.notMain2`), Alpacaribou,
# Bujingi Warg and Jade Knight the Battle Position (`Shield.pos`). "except "Belial - Marquis of Darkness"" is
# `not c:IsCode(...)`, all monsters with this name (`Shield.others`, `Screen.unlike`). "monsters" with neither "you
# control" nor "on the field" are those on both sides (LOCATION_MZONE,LOCATION_MZONE).
WARD_WHO = (rf"(?P<oth>[Oo]ther )?(?:[Ff]ace-up )?(?P<who>(?:{ATTR_RE} )?(?:{RACES_OR_RE})?(?: ?\"[^\"]+\")?) ?"
            r"monsters(?P<side> you control| on the field|)(?: with (?P<atk>\d+) or less ATK)?")
WARD_TARGET_BY = {"card effects": "", "Spells, Traps, or card effects": "", "monster effects": "[.monster]",
                  "Spell/Trap effects": "[.spell, .trap]"}
WARD_DESTROY_BY = {"card effects": {}, "your opponent's card effects": {"foe": "true"},
                   "monster effects": {"kinds": "[.monster]"},
                   "the effects of Effect Monsters": {"kinds": "[.monster]"},
                   "Trap effects": {"kinds": "[.trap]"}, "the effects of Trap Cards": {"kinds": "[.trap]"},
                   "Spell/Trap effects": {"kinds": "[.spell, .trap]"},
                   "Spell/Trap effects that do not target it": {"kinds": "[.spell, .trap]", "loose": "true"}}
WARD_ZH = {"foe": "对方的", "[.monster]": "怪兽的", "[.trap]": "陷阱卡的", "[.spell, .trap]": "魔法·陷阱卡的"}
WARD_POS = r"While (?:this card is )?in (?:face-up )?(?P<pos>Attack|Defense) Position"
BY_RE = "|".join(re.escape(x) for x in sorted(WARD_DESTROY_BY, key=len, reverse=True))
WITH_RE = "|".join(re.escape(x) for x in sorted(WARD_TARGET_BY, key=len, reverse=True))
WARD_RE = [
    # this card
    rf"Your opponent cannot target this card with (?P<tby>{WITH_RE})(?P<m2>, except during your Main Phase 2)?\.",
    rf"(?:This card c|C)annot be destroyed by (?P<dby>{BY_RE})\.",
    rf"(?:This card c|C)annot be destroyed by battle or (?:by )?(?P<bdby>{BY_RE})\.",
    rf"While you have no cards in your hand, this face-up card cannot be destroyed by battle or by (?P<nhby>{BY_RE})\.",
    rf"(?:This card c|C)annot be targeted by, or destroyed by, (?P<tdby>{BY_RE})\.",
    r"(?:While this card is in your Monster Zone, your opponent cannot target it|Your opponent cannot target this card)"
    rf" with (?P<tby>card effects), also it cannot be destroyed by (?P<dby>{BY_RE})\.",
    # a group of monsters
    rf"(?:{WARD_POS}, )?{WARD_WHO} cannot be destroyed by (?P<dby>{BY_RE})\.",
    rf"{WARD_WHO} cannot be destroyed by battle or (?:by )?(?P<bdby>{BY_RE})\.",
    rf"{WARD_WHO} cannot be targeted by, or destroyed by, (?P<tdby>{BY_RE})\.",
    rf"Your opponent cannot target {WARD_WHO} with (?P<tby>{WITH_RE})\.",
    # Substitoad: both sides ("you control" is SHIELD_RE)
    r"(?P<who>\"[^\"]+\") monsters(?P<side>) cannot be destroyed by (?P<battle>battle)\.",
]
# Belial - Marquis of Darkness and Altergeist Fifinellag: neither attacked nor targeted, except the monsters with this
# name (the name is in the text; it must be the card's own)
WARD_SCREEN_RE = [
    r'Your opponent cannot target any face-up monster(?P<who>) you control, except "(?P<name>[^"]+)", for an attack, '
    rf"or with (?P<tby>{WITH_RE})\.",
    rf"Monsters your opponent controls cannot target (?P<who>\"[^\"]+\") monsters you control for attacks, except "
    r'"(?P<name>[^"]+)", also your opponent cannot target (?P=who) monsters you control with (?P<tby>card effects), '
    r'except "(?P=name)"\.']
# Alpacaribou: two effects, by its Battle Position, on the monsters in the same Position
WARD_POS_RE = (r"● While in (?P<pos>Attack|Defense) Position: (?P=pos) Position (?P<who>" + RACES_OR_RE +
               r") monsters you control cannot be (?:destroyed by (?P<battle>battle)|"
               r"targeted by, or be destroyed by, (?P<tdby>card effects))\.")


# `c:IsDualState()`: the Gemini monsters that are not Normal Monsters now
GEMINI_WARD = ("Gemini monsters you control that are being treated as Effect Monsters cannot be destroyed by card "
               "effects.")


# Aria the Melodious Diva: `IsSummonType(SUMMON_TYPE_SPECIAL)` of this card (`Shield.special`), the effects of both
# players (value 1). Elegy the Melodious Diva: of the protected monsters (`MonsterFilter.came`)
BORN_WARD = (r"While this Special Summoned card is on the field, (?P<who>\"[^\"]+\") monsters you control cannot be "
             r"targeted by card effects, or be destroyed by battle\.")
BORN_WARD_TO = r"Special Summoned (?P<who>\"[^\"]+\") monsters you control cannot be destroyed by card effects\."


def ward_rec(target: str | None = None, by: str | None = None, battle: bool = False) -> tuple[str, str]:
    """A `Ward` and its Chinese: `target` is the effects that cannot target (WARD_TARGET_BY, always the opponent's
    ones unless `by` has the same words), `by` those that cannot destroy (WARD_DESTROY_BY)."""
    fs, zh = {}, []
    if battle:
        fs["battle"] = "true"
        zh.append("不会被战斗破坏")
    if target is not None:
        fs["target"] = "true"
    if by is not None:
        fs["destroy"] = "true"
    same = target is not None and by is not None and target == by
    if target is not None and not same:
        if by is not None and WARD_DESTROY_BY[by] != {"foe": "true"}:
            raise Unsupported(by)
        lim = {"foe": "true"} | ({"kinds": WARD_TARGET_BY[target]} if WARD_TARGET_BY[target] else {})
    else:
        lim = WARD_DESTROY_BY[by] if by is not None else {}
    fs |= lim
    whose = ("对方的" if "foe" in lim else "") + (WARD_ZH[lim["kinds"]] if "kinds" in lim else "")
    if target is not None:
        zh.append(f"不能成为{whose}效果的对象")
    if by is not None:
        zh.append(f"不会被{'不取对象的' if 'loose' in lim else ''}{whose}效果破坏")
    return "{ " + ", ".join(f"{k} := {v}" for k, v in fs.items()) + " }", "、".join(zh)


def ward_of(sent: str, name: str) -> tuple[list[str], list[str], str] | None:
    """The `Shield`s (as Lean records), the other `MonsterSpec` fields and the Chinese of a sentence of WARD_RE,
    WARD_SCREEN_RE or WARD_POS_RE of the card `name`."""
    if sent == GEMINI_WARD:
        w, zh = ward_rec(by="card effects")
        f = "{ type := some .gemini, notType := some .normal, side := some .mine }"
        return [f"{{ f := {f}, ward := {w} }}"], [], f"自己场上再度召唤过的（当作效果怪兽使用的）二重怪兽{zh}"
    if m := re.fullmatch(BORN_WARD, sent):
        f = boost_filter(m["who"], side="some .mine")
        return ([f"{{ f := {f}, special := true, ward := {{ battle := true, target := true }} }}"], [],
                f"这张卡是特殊召唤的场合，自己场上表侧表示的 `{f}` 怪兽不会被战斗破坏、不能成为效果的对象")
    if m := re.fullmatch(BORN_WARD_TO, sent):
        w, zh = ward_rec(by="card effects")
        f = boost_filter(m["who"], side="some .mine", came=".special")
        return [f"{{ f := {f}, ward := {w} }}"], [], f"自己场上特殊召唤的表侧表示的 `{f}` 怪兽{zh}"
    m = re.fullmatch(WARD_POS_RE, sent)
    if m:
        w, zh = ward_rec(m["tdby"], m["tdby"], battle=bool(m["battle"]))
        dfn = m["pos"] == "Defense"
        f = lean_filter(m["who"], side="some .mine", defense="some true" if dfn else "some false")
        p = "守备" if dfn else "攻击"
        return ([f"{{ f := {f}, pos := some .{m['pos'].lower()}, ward := {w} }}"], [],
                f"这张卡{p}表示时，自己场上表侧{p}表示的 `{f}` 怪兽{zh}")
    for pat in WARD_SCREEN_RE:
        m = re.fullmatch(pat, sent)
        if m:
            if m["name"] != name:
                raise Unsupported(sent)
            w, zh = ward_rec(target=m["tby"])
            f = boost_filter(m["who"]) if m["who"] else "{}"
            g = boost_filter(m["who"], side="some .mine") if m["who"] else "{ side := some .mine }"
            return ([f"{{ f := {g}, others := true, ward := {w} }}"], [f"screen := some (.unlike {f})"],
                    f"自己场上同名卡以外的表侧表示的{f' `{f}` ' if m['who'] else ''}怪兽{zh}")
    for pat in WARD_RE:
        m = re.fullmatch(pat, sent)
        if not m:
            continue
        g = {k: v for k, v in m.groupdict().items() if v is not None}
        by = g.get("dby") or g.get("bdby") or g.get("nhby") or g.get("tdby")
        w, zh = ward_rec(g.get("tby") or g.get("tdby"), by, battle=any(k in g for k in ("bdby", "nhby", "battle")))
        if "who" not in g:
            fs = ["me := true"] + (["noHand := true"] if "nhby" in g else []) + \
                (["notMain2 := true"] if "m2" in g else [])
            when = "自己没有手卡时，" if "nhby" in g else "自己的主要阶段 2 以外，" if "m2" in g else ""
            return [f"{{ {', '.join(fs)}, ward := {w} }}"], [], f"{when}这张卡{zh}"
        who, mine = g["who"].strip(), g["side"] == " you control"
        if not who:
            raise Unsupported(sent)
        f = boost_filter(who, **({"side": "some .mine"} if mine else {}))
        fs = [f"f := {f}"] + (["other := true"] if "oth" in g else []) + \
            ([f"pos := some .{g['pos'].lower()}"] if "pos" in g else []) + \
            ([f"maxAtk := some {g['atk']}"] if "atk" in g else [])
        when = "" if "pos" not in g else f"这张卡{'攻击' if g['pos'] == 'Attack' else '守备'}表示时，"
        return ([f"{{ {', '.join(fs)}, ward := {w} }}"], [],
                f"{when}{'自己场上' if mine else '场上'}{'这张卡以外的' if 'oth' in g else ''}"
                + (f"攻击力 {g['atk']} 以下的" if "atk" in g else "") + f"表侧表示的 `{f}` 怪兽{zh}")
    return None


def wards_of(c: dict, text: str) -> tuple[list[str], str]:
    """The `MonsterSpec` fields of the protection sentences of `text` (`ward_of`; one `shields := [...]` for all of
    them) and the rest of the text; or nothing and `text`."""
    text = re.sub(r"\s+(?=● While in )", " ", text)
    shields, more, zh, rest = [], [], [], []
    for x in sentences(text):
        try:
            r = ward_of(x, c["name"]["en"])
        except Unsupported:
            r = None
        if r is None:
            rest.append(x)
        else:
            shields, more, zh = shields + r[0], more + r[1], zh + [r[2]]
    if not shields:
        return [], text
    k = f"shields := [{', '.join(shields)}]"
    KEYWORD_ZH_DYN[k] = "；".join(zh)
    for x in more:  # the same words as SCREEN_MORE for the same field
        f = re.fullmatch(r"screen := some \(\.unlike (.+)\)", x)[1]
        KEYWORD_ZH_DYN[x] = f"对方不能选择同名卡以外的表侧表示的{'' if f == '{}' else f' `{f}` '}怪兽作为攻击对象"
    return [k] + more, " ".join(rest)


# "This card is unaffected by the effects of Trap Cards." (`MonsterSpec.exempts`, `Exempt`; see IMMUNE_BY), also with a
# condition: "Umi" face-up on the field (`Duel.IsEnvironment`: either player's Field Zone or Spell & Trap Zone, also
# while it is being activated: `FluxWhen.count`), this card attacking (`Duel.GetAttacker()==e:GetHandler()`:
# `FluxWhen.attacks`, until the end of the Damage Step). Necrovalley is not in the model, so Gravekeeper's Heretic never
# has it. The Lady in Wight gives it to the other Level 3 or lower Zombies of both fields, with a protection from battle
# (`Shield`); "Skull Servant" in the GY is `MonsterSpec.graveName`.
EXEMPT_ME = (r"(?:(?:(?:While|As long as) \"(?P<env>[^\"]+)\" is face-up on the field, t|T)his card(?: on the field)? "
             rf"is unaffected|Unaffected) by (?P<by>{IMMUNE_RE})"
             r"(?:, as long as \"(?P<also>[^\"]+)\" is also on the field)?\.")
EXEMPT_ALSO = rf"While this card is on the field, it is unaffected by (?P<by>{IMMUNE_RE})\."
EXEMPT_ATTACK = (rf"If this card attacks, it is unaffected by (?P<by>{IMMUNE_RE}) until the end of the Damage Step\.")
EXEMPT_OTHERS = (rf"Face-up Level (?P<lv>\d+) or lower (?P<race>{RACE_RE}) monsters on the field, "
                 rf"except \"(?P<name>[^\"]+)\", "
                 rf"cannot be destroyed by battle, also they are unaffected by (?P<by>{IMMUNE_RE})\.")
GRAVE_NAME = r"This card's name becomes \"([^\"]+)\" while in the (?:GY|Graveyard)\."
# Limits of the card's own Normal Summon (`MonsterSpec.normalOk`): Dododo Bot's EFFECT_LIMIT_SUMMON_PROC (its condition
# is never true; EFFECT_LIMIT_SET_PROC is free), Troposphere's EFFECT_TRIBUTE_LIMIT (every Tribute, also for a Set)
SET_ONLY = "Cannot be Normal Summoned (but can be Normal Set)."
TRIBUTE_LIMIT = rf"If you Tribute Summon this card, the Tribute must be ({RACE_RE})(?:-Type)?\."
# Jawsman: the same with an Attribute (`MonsterSpec.tributeAttrs`)
TRIBUTE_LIMIT_ATTR = rf"If you Tribute Summon this card, all Tributes must be ({ATTR_RE})\."


# Sentences that only restrict (`restrict_of`), wherever they stand in the text.
# "Cannot be used as Synchro Material, except for the Synchro Summon of a "Majestic" monster." and the like
# (`MonsterSpec.matBans`, `MatBan`, `Monster.lends`): EFFECT_CANNOT_BE_SYNCHRO_MATERIAL (EFFECT_CANNOT_BE_XYZ_MATERIAL)
# with EFFECT_FLAG_CANNOT_DISABLE and a value function `not c:IsSetCard(...)` (`IsRace`, `IsAttribute`) of the monster
# to be Summoned. Scrap Chimera: also EFFECT_SCRAP_CHIMERA for the other materials (`MatBan.mates`). Blackwing - Kochi
# the Daybreak: the value 1 with the condition `IsSummonType(SUMMON_TYPE_SPECIAL)` (`MatBan.sp`).
MAT_BANS = [
    (r"(?:This card c|C)annot be used as (?:a )?Synchro Material(?: Monster)?, except for the Synchro Summon of an? "
     r"(?P<who>[^.]+?) (?:Synchro Monster|monster)(?P<all>, and all other materials must be (?P=who) monsters)?\.",
     "synchro"),
    (r"(?:This card c|C)annot be used as (?:an Xyz Material(?: for an Xyz Summon)?|material for an Xyz Summon), except "
     r"(?:for )?the Xyz Summon of an? (?P<who>[^.]+?) (?:Xyz Monster|monster)\.", "xyz"),
]
MAT_BAN_ZH = {"synchro": "同调", "xyz": "超量"}
MAT_BAN_SP = "If this card was Special Summoned, it cannot be used as a Synchro Material."
# `MatBan.fresh`: EFFECT_CANNOT_BE_XYZ_MATERIAL with the condition STATUS_SPSUMMON_TURN and
# `IsSummonType(SUMMON_TYPE_XYZ)`
MAT_BAN_FRESH = (r"(?:This card c|C)annot be used as (?:an Xyz )?[Mm]aterial for an Xyz Summon the turn it (?:was|is) "
                 r"Xyz Summoned\.")
# "Monsters ... cannot (declare an) attack" (`MonsterSpec.lockAttack`, `AtkLock`, `State.lockHits`): a field
# EFFECT_CANNOT_ATTACK_ANNOUNCE, or EFFECT_CANNOT_ATTACK (`AtkLock.hard`: an attack already declared stops, too). Gora
# Turtle `IsAttackAbove(1900)`; Cryomancer and Defender of the Ice Barrier with another face-up "Ice Barrier" monster
# (`AtkLock.mate`), `IsLevelAbove(4)` and `c:GetAttack()>=e:GetHandler():GetDefense()` (`AtkLock.overDef`); Cloudcastle
# a flag from EVENT_SUMMON_SUCCESS and EVENT_SPSUMMON_SUCCESS (`AtkLock.risen`) and `IsLevelBelow(8)`; Photon Delta Wing
# EFFECT_CANNOT_ATTACK_ANNOUNCE for the player.
ATK_LOCKS = [
    (r"As long as this card remains face-up on the field, monsters with an ATK equal to (?P<n>\d+) or more cannot "
     r"declare an attack\.", lambda m: ("f := { minAtk := " + m["n"] + " }", f"攻击力 {m['n']} 以上的怪兽不能攻击宣言")),
    (r'While you control another (?P<who>"[^"]+") monster, Level (?P<lv>\d+) or higher monsters cannot declare an '
     r"attack\.",
     lambda m: (f"f := {{ minLevel := {m['lv']} }}, mate := some {boost_filter(m['who'])}",
                f"自己场上有这张卡以外的{who_zh(m['who'])}怪兽存在的场合，{m['lv']} 星以上的怪兽不能攻击宣言")),
    (r'While you control another (?P<who>"[^"]+") monster, monsters your opponent controls cannot declare an attack if '
     r"their ATK is greater than or equal to this card's DEF\.",
     lambda m: (f"f := {{ side := some .opp }}, overDef := true, mate := some {boost_filter(m['who'])}",
                f"自己场上有这张卡以外的{who_zh(m['who'])}怪兽存在的场合，攻击力是这张卡的守备力以上的对方怪兽不能攻击宣言")),
    (r"Level (?P<lv>\d+) or lower monsters cannot attack the turn they are Normal or Special Summoned\.",
     lambda m: (f"f := {{ minLevel := 1, maxLevel := {m['lv']} }}, risen := true, hard := true",
                f"{m['lv']} 星以下的怪兽在召唤·特殊召唤的回合不能攻击")),
    (r'Your opponent cannot declare an attack while you control another "(?P<name>[^"]+)"\.',
     lambda m: (f"f := {{ side := some .opp }}, mate := some {{ names := [{name_zh(m['name'])}] }}",
                f"自己场上有这张卡以外的「{ZH_BY_EN[m['name']]}」存在的场合，对方不能攻击宣言")),
]
# `MonsterSpec.atkNeed` (`AtkNeed`, `State.atkNeedOk`): EFFECT_CANNOT_ATTACK on the card itself with `SetCondition`,
# `GetFieldGroupCount(tp,LOCATION_MZONE,0)>1` (Photon Thrasher) or no other face-up Dragon (Cave Dragon)
ATK_ALONE = "Cannot attack if you control another monster."
ATK_MATE = rf"This card cannot declare an attack unless you control another (?P<who>{RACE_RE})(?:-Type)? monster\."
# `MonsterSpec.sumBars` (`State.normalBars`): EFFECT_CANNOT_SUMMON with `GetFieldGroupCount(tp,LOCATION_MZONE,0)>0`
SUM_BAR = "Cannot be Normal Summoned while you control a monster."
# The "Ghostrick" monsters: the same with `not Duel.IsExistingMatchingCard(sfilter,tp,LOCATION_MZONE,0,1,nil)`, a
# face-up "Ghostrick" card (`Control.no`). They can be Set.
SUM_NEED = r'Cannot be Normal Summoned, unless you control a "(?P<need>[^"]+)" monster\.'
# `MonsterSpec.sole` (`State.soleBars`): `c:SetUniqueOnField(1,0,id)`, for both fields together `(1,1,id)`. The core
# compares the codes, so a card with another name of its own is no second one.
SOLE_OWN = r'You can only control 1 "(?P<name>[^"]+)"\.'
SOLE_FIELD = r'There can only be 1 (?:face-up )?"(?P<name>[^"]+)" on the field\.'
# `MonsterSpec.fieldName`, `.graveName` (`Monster.call`, `Card.lying`): `aux.EnableChangeCode(c, code)`, with
# LOCATION_MZONE+LOCATION_GRAVE for both; `.callName` (`Card.call`): the `alias` of the card database
FIELD_NAME = r"This card's name becomes \"([^\"]+)\" while on the field(?P<gy> or in the GY)?\."
CALL_NAME = r"\(This card's name is always treated as \"([^\"]+)\"\.\)\s*"
# `MonsterSpec.screen` (`Screen.unlike`) for the attacks of both players (EFFECT_CANNOT_BE_BATTLE_TARGET on the monsters
# of both fields: `both`, `Monster.screensFoe`)
SCREEN_UNLIKE = r'Monsters cannot attack (?P<who>"[^"]+") monsters, except "(?P<name>[^"]+)"\.'


def mat_ban_of(sent: str) -> dict[str, str] | None:
    """The `matBans` of a sentence of MAT_BANS or MAT_BAN_SP with its Chinese, or None."""
    if sent == MAT_BAN_SP:
        return {"matBans := [{ synchro := true, sp := true }]": "特殊召唤的这张卡不能作为同调素材"}
    if re.fullmatch(MAT_BAN_FRESH, sent):
        return {"matBans := [{ xyz := true, fresh := true }]": "超量召唤的回合不能作为超量素材"}
    for pat, kind in MAT_BANS:
        m = re.fullmatch(pat, sent)
        if m:
            f, zh = strict_filter(m["who"]), who_zh(m["who"])
            other = kind == "synchro" and m["all"]
            also = f", mates := some {f}" if other else ""
            return {f"matBans := [{{ {kind} := true, but := some {f}{also} }}]":
                    f"除了{zh}怪兽的{MAT_BAN_ZH[kind]}召唤以外不能作为{MAT_BAN_ZH[kind]}素材"
                    + (f"，其他的素材必须全部是{zh}怪兽" if other else "")}
    return None


# The `MonsterSpec` fields that `restrict_of` fills in (counted in the header of RealCards.lean)
RESTRICTIONS = ("matBans", "lockAttack", "atkNeed", "sumBars", "sole", "fieldName", "callName")


def restrict_of(sent: str, name: str) -> dict[str, str] | None:
    """The `MonsterSpec` fields of a sentence of the card `name` that only restricts or changes its name (MAT_BANS,
    ATK_LOCKS, ATK_ALONE, ATK_MATE, SUM_BAR, SUM_NEED, SOLE_OWN, SOLE_FIELD, FIELD_NAME, SCREEN_UNLIKE), each with its
    Chinese."""
    if r := mat_ban_of(sent):
        return r
    for pat, make in ATK_LOCKS:
        if m := re.fullmatch(pat, sent):
            k, zh = make(m)
            return {f"lockAttack := some {{ {k} }}": zh}
    if sent == ATK_ALONE:
        return {"atkNeed := some .alone": "自己场上有别的怪兽存在的场合不能攻击"}
    if m := re.fullmatch(ATK_MATE, sent):
        return {f"atkNeed := some (.mate {lean_filter(m['who'])})":
                f"自己场上没有这张卡以外的{RACE_ZH[m['who']]}怪兽存在的场合不能攻击"}
    if sent == SUM_BAR:
        return {"sumBars := [{ faceDown := true }]": "自己场上有怪兽存在的场合不能通常召唤（可以盖放）"}
    if m := re.fullmatch(SUM_NEED, sent):
        f = series_monsters(m["need"])
        return {f"sumBars := [{{ filter := {f}, no := true }}]":
                f"自己场上没有表侧表示的 `{f}` 怪兽存在的场合不能召唤（可以盖放）"}
    for pat, k, zh in ((SOLE_OWN, ".own", "自己场上"), (SOLE_FIELD, ".field", "场上")):
        if (m := re.fullmatch(pat, sent)) and m["name"] == name:
            return {f"sole := {k}": f"这张卡在{zh}只能有 1 张表侧表示存在"}
    if m := re.fullmatch(FIELD_NAME, sent):
        if m[1] not in ZH_BY_EN:
            return None
        zh = ZH_BY_EN[m[1]]
        return {f"{k} := some {json.dumps(zh, ensure_ascii=False)}": f"这张卡在{where}存在的场合，卡名当作「{zh}」使用"
                for k, where in [("fieldName", "场上")] + [("graveName", "墓地")] * bool(m["gy"])}
    if (m := re.fullmatch(SCREEN_UNLIKE, sent)) and m["name"] == name:
        return {f"screen := some (.unlike {boost_filter(m['who'])} true)":
                f"双方都不能选择「{ZH_BY_EN[name]}」以外的{who_zh(m['who'])}怪兽作为攻击对象"}
    return None


def exempt_of(sent: str, name: str) -> dict[str, str] | None:
    """The `MonsterSpec` fields of a sentence of EXEMPT_ME, EXEMPT_ALSO, EXEMPT_ATTACK, EXEMPT_OTHERS, GRAVE_NAME,
    SET_ONLY, TRIBUTE_LIMIT, TRIBUTE_LIMIT_ATTR or `restrict_of` of the card `name`, each with its Chinese."""
    if r := restrict_of(sent, name):
        return r
    if sent == SET_ONLY:
        return {"setOnly": "这张卡不能通常召唤，可以盖放"}
    if m := re.fullmatch(TRIBUTE_LIMIT, sent):
        return {f"tributeRaces := [.{RACE_LEAN[m[1]]}]": f"这张卡上级召唤的场合，解放的怪兽必须是{RACE_ZH[m[1]]}怪兽"}
    if m := re.fullmatch(TRIBUTE_LIMIT_ATTR, sent):
        return {f"tributeAttrs := [.{ATTR_LEAN[m[1]]}]":
                f"这张卡上级召唤的场合，解放的怪兽必须全部是{ATTRIBUTE_ZH[m[1]]}属性怪兽"}
    if m := re.fullmatch(GRAVE_NAME, sent):
        if m[1] not in ZH_BY_EN:
            return None
        zh = ZH_BY_EN[m[1]]
        return {f"graveName := some {json.dumps(zh, ensure_ascii=False)}": f"这张卡在墓地存在的场合，卡名当作「{zh}」使用"}
    if m := re.fullmatch(EXEMPT_OTHERS, sent):
        if m["name"] != name:
            return None
        f = lean_filter(m["race"], minLevel="1", maxLevel=m["lv"])
        who = f"场上同名卡以外的表侧表示的 `{f}` 怪兽"
        return {f"shields := [{{ f := {f}, others := true, ward := {{ battle := true }} }}]": who + "不会被战斗破坏",
                f"exempts := [{{ f := {f}, others := true, immune := {immune_rec(m['by'])} }}]":
                    who + immune_zh(m["by"])}
    if m := re.fullmatch(EXEMPT_ATTACK, sent):
        return {f"exempts := [{{ me := true, immune := {immune_rec(m['by'])}, whens := [.attacks] }}]":
                f"这张卡攻击的场合，直到伤害步骤结束时{immune_zh(m['by'])}"}
    m = re.fullmatch(EXEMPT_ME, sent) or re.fullmatch(EXEMPT_ALSO, sent)
    if not m:
        return None
    env = m.groupdict().get("env") or m.groupdict().get("also")
    if env is None:
        return {f"exempts := [{{ me := true, immune := {immune_rec(m['by'])} }}]": f"这张卡{immune_zh(m['by'])}"}
    if SORT_BY_EN.get(env) != "Spell":
        return None
    on = f".count {per(name_filter(env), 'mySpellTraps', 'oppSpellTraps')} 1"
    return {f"exempts := [{{ me := true, immune := {immune_rec(m['by'])}, whens := [{on}] }}]":
            f"只要「{ZH_BY_EN[env]}」在场上表侧表示存在，这张卡{immune_zh(m['by'])}"}


def exempts_of(c: dict, text: str) -> tuple[list[str], str]:
    """The `MonsterSpec` fields of the sentences of `text` that `exempt_of` knows, and the rest of the text; or nothing
    and `text`."""
    kws, rest = [], []
    if (m := re.match(CALL_NAME, text)) and m[1] in ZH_BY_EN:
        kws.append(f"callName := some {json.dumps(ZH_BY_EN[m[1]], ensure_ascii=False)}")
        KEYWORD_ZH_DYN[kws[0]] = f"卡名当作「{ZH_BY_EN[m[1]]}」使用"
        text = text[m.end():]
    for x in sentences(text):
        try:
            r = exempt_of(x, c["name"]["en"])
        except Unsupported:
            r = None
        if r is None:
            rest.append(x)
        else:
            KEYWORD_ZH_DYN.update(r)
            kws += r
    return (kws, " ".join(rest)) if kws else ([], text)


# "Your opponent cannot activate Quick-Play Spell Cards." and the like, as long as this card is face-up on the field
# (`MonsterSpec.hold`, `Hold`; EFFECT_CANNOT_ACTIVATE on the opponent): Invader of Darkness, with a condition: no cards
# in your hand (`Hold.noHand`), this card attacks (`Hold.attacks`, `Duel.GetAttacker()==c`) or battles
# (`Hold.battles`, also the attack target), Tribute Summoned by Tributing an X monster (`Hold.raised`, a flag set by
# EFFECT_MATERIAL_CHECK). The scripts of "until the end of the Damage Step" have no check of the step: the condition
# holds until the next attack or the end of the Battle Phase (`State.fought`).
HOLDS = [
    (rf"Your opponent cannot activate {GAG_RE}\.", "", ""),
    (rf"While you have no cards in your hand, your opponent cannot activate {GAG_RE}\.", ", noHand := true",
     "自己没有手卡的场合，"),
    # Chaos Ancient Gear Giant: `ph>=PHASE_BATTLE_START and ph<=PHASE_BATTLE` (`Hold.inBattle`; the same with "Trap
    # Cards" is `MonsterSpec.foeNoTrapsInBattle`)
    (r"Your opponent cannot activate (?P<gag>monster effects) during the Battle Phase\.", ", inBattle := true",
     "战斗阶段中，"),
    (rf"If this card attacks while you have no cards in your hand, your opponent cannot activate {GAG_RE} until after "
     r"the Damage Step\.", ", attacks := true, noHand := true", "自己没有手卡、这张卡攻击的场合，直到伤害步骤结束时"),
    (rf"If this card battles, your opponent cannot activate {GAG_RE} until the end of the Damage Step\.",
     ", battles := true", "这张卡进行战斗的场合，直到伤害步骤结束时"),
    (rf'While you control this face-up card that was Tribute Summoned by Tributing an? (?P<by>"[^"]+") monster, your '
     rf"opponent cannot activate {GAG_RE}\.", ", raised := some {by}", "把{by_zh}怪兽解放作上级召唤的这张卡在场的场合，"),
]
# "After this card was Normal Summoned, your opponent cannot activate Spell/Trap Cards for the rest of that turn."
# (`MonsterSpec.sumGag`): registered on EVENT_SUMMON_SUCCESS, it does not start a Chain. "This card's Normal Summon
# cannot be negated." (`MonsterSpec.sureSummon`): EFFECT_CANNOT_DISABLE_SUMMON. Blizzard Princess, Dodger Dragon
SUM_GAG = rf"After this card was Normal Summoned, your opponent cannot activate {GAG_RE} for the rest of that turn\."
SURE_SUMMON = "This card's Normal Summon cannot be negated."


def hold_of(sent: str) -> tuple[str, str] | None:
    """The `MonsterSpec` field of a sentence of HOLDS, SUM_GAG or SURE_SUMMON and its Chinese."""
    if sent == SURE_SUMMON:
        return "sureSummon := true", "这张卡的通常召唤不会被无效"
    if m := re.fullmatch(SUM_GAG, sent):
        return f"sumGag := some {gag_rec(m['gag'])}", f"这张卡通常召唤之后，这回合对方不能发动{gag_zh(m['gag'])}"
    for pat, fields, zh in HOLDS:
        if m := re.fullmatch(pat, sent):
            by = m.groupdict().get("by")
            return (f"hold := some {{ what := {gag_rec(m['gag'])}"
                    + (fields.replace("{by}", strict_filter(by)) if by else fields) + " }",
                    (zh.replace("{by_zh}", who_zh(by)) if by else zh) + f"对方不能发动{gag_zh(m['gag'])}")
    return None


def holds_of(c: dict, text: str) -> tuple[list[str], str]:
    """The `MonsterSpec` fields of the sentences of `text` that `hold_of` knows, and the rest of the text; or nothing
    and `text`."""
    kws, rest = [], []
    for x in sentences(text):
        if r := hold_of(x):
            KEYWORD_ZH_DYN[r[0]] = r[1]
            kws.append(r[0])
        else:
            rest.append(x)
    return (kws, " ".join(rest)) if kws else ([], text)


# "Your opponent cannot target face-up Dragon-Type monsters for attacks, except this one." (Golem Dragon) and "If you
# control another monster, monsters your opponent controls cannot target this card for attacks." (Command Knight):
# `MonsterSpec.screen` (`Screen`, see `State.screened` in YuGiOh/Rules.lean). The scripts register
# EFFECT_CANNOT_SELECT_BATTLE_TARGET on the opponent's monsters with a value `c~=e:GetHandler() and c:IsFaceup() and
# c:IsRace(...)` (`Screen.others`; a plain "monsters" is `c~=e:GetHandler()`, face-down ones too), or
# EFFECT_CANNOT_BE_BATTLE_TARGET on this card with a condition on your other monsters (`Screen.self`: a face-up
# Zombie-Type monster for Soul-Absorbing Bone Tower, any monster for Command Knight: `GetFieldGroupCount`).
# Without "except this one" (Twilight Rose Knight: "cannot target Plant monsters") it is the same only for a card that
# is not such a monster itself (SCREEN_NO_EXCEPT, checked in `classify_monster`).
SCREEN_WHO = rf"(?P<who>(?:{ATTR_RE} )?(?:{RACES_OR_RE})?(?: ?\"[^\"]+\")?) ?"
SCREEN_FOE = r"(?:Your opponent|Monsters your opponent controls|Your opponent's monsters)"
SCREEN_OTHERS_RE = (rf"{SCREEN_FOE} cannot (?:target (?:face-up )?{SCREEN_WHO}monsters for attacks"
                    rf"|attack (?:any )?{SCREEN_WHO.replace('who', 'whom')}monsters)(?P<except>, except this one)?\.")
SCREEN_SELF_RE = (rf"(?:If|While) you control another {SCREEN_WHO}monster, "
                  r"(?:monsters your opponent controls|your opponent's monsters|your opponent) "
                  r"cannot target this card for attacks\.")
# The older wording, on a card that is no such monster itself (Arcane Archer of the Forest, a Warrior)
SCREEN_SELF_OLD_RE = (rf"While there is an? {SCREEN_WHO}monster on your side of the field, this card cannot be "
                      r"attacked\.")
# Grave Ohja: EFFECT_CANNOT_BE_BATTLE_TARGET with `IsExistingMatchingCard(Card.IsPosition,tp,LOCATION_MZONE,0,1,nil,
# POS_FACEDOWN_DEFENSE)`
SCREEN_HIDDEN = ("While there is a face-down Defense Position monster(s) on your side of the field, no player can "
                 "select this card as an attack target.")
# More wordings: EFFECT_CANNOT_BE_BATTLE_TARGET on this card without a condition (Vindikite R-Genex) or with one
# on the opponent's cards (Majioshaleon), on every monster of a kind (`Screen.group`: Queen's
# Bodyguard, `IsPosition(POS_FACEDOWN_DEFENSE)` for Hieracosphinx), and EFFECT_CANNOT_SELECT_BATTLE_TARGET with
# `not c:IsCode(...)` (`Screen.unlike`). (?P<me>) is the name of the card itself.
SCREEN_ME = r'"(?P<me>[^"]+)"'
SCREEN_MORE = [
    (r"Your opponent cannot select this card as an attack target\.",
     lambda m: ("(.cond { count := 0 })", "对方不能选择这张卡作为攻击对象")),
    (r"Your opponent cannot select this card as an attack target while they control any Spell/Trap Cards\.",
     lambda m: ("(.cond { filter := { sort := .spellTrap }, faceDown := true, foe := true })",
                "对方场上有魔法·陷阱卡存在的场合，对方不能选择这张卡作为攻击对象")),
    (rf"While you control another face-up {SCREEN_WHO}monster, your opponent cannot select this card as an attack "
     r"target\.|This card cannot be attacked if there is another " + SCREEN_WHO.replace("who", "whom")
     + r"monster on your side of the field\.",
     lambda m: (f"(.self {boost_filter(m['who'] or m['whom'])})",
                f"自己场上有这张卡以外的表侧表示的{who_zh(m['who'] or m['whom'])}怪兽存在的场合，"
                "对方不能选择这张卡作为攻击对象")),
    (rf"While you control an? {SCREEN_WHO}monster other than {SCREEN_ME}, your opponent's monsters cannot target this "
     r"card for attacks\.",
     lambda m: (f"(.self {boost_filter(m['who'], notNames=this_name(m['me']))})",
                f"自己场上有同名卡以外的表侧表示的{who_zh(m['who'])}怪兽存在的场合，对方不能选择这张卡作为攻击对象")),
    (r"While you control this face-up Attack Position card, your opponent cannot select a monster other than "
     rf"{SCREEN_ME} as an attack target\.",
     lambda m: (f"(.others {{ faceDown := true, notNames := {this_name(m['me'])} }} true)",
                "这张卡表侧攻击表示存在的场合，对方不能选择同名卡以外的怪兽作为攻击对象")),
    (rf"{SCREEN_WHO}monsters on your side of the field cannot be selected as an attack target\.",
     lambda m: (f"(.group {boost_filter(m['who'])})", f"对方不能选择自己场上的表侧表示的{who_zh(m['who'])}怪兽作为攻击对象")),
    (r"Your opponent cannot select a face-down Defense Position monster as an attack target\.",
     lambda m: ("(.group { faceDown := true } true)", "对方不能选择里侧守备表示的怪兽作为攻击对象")),
    (r"While this card is face-up on your side of the field, your opponent cannot select a face-up monster as an "
     rf"attack target except {SCREEN_ME}\.|"
     rf"Your opponent cannot select an? {SCREEN_WHO}monster you control as an attack target "
     rf"\(except {SCREEN_ME.replace('me', 'mee')}\)\.",
     lambda m: (f"(.unlike {boost_filter(m['who']) if this_name(m['me'] or m['mee']) and m['who'] else '{}'})",
                f"对方不能选择同名卡以外的表侧表示的{who_zh(m['who']) if m['who'] else ''}怪兽作为攻击对象")),
]


def this_name(en: str) -> str:
    """The list with the Chinese name of the card whose text is read, which the text calls by its name `en`."""
    if en != THIS_CARD[0]:
        raise Unsupported(en)
    return f"[{name_zh(json.dumps(en, ensure_ascii=False))}]"


SCREEN_NO_EXCEPT: dict[str, str] = {}  # `screen := ...` without "except this one" -> the "who" of the sentence


def screen_of(sent: str) -> str | None:
    """`screen := some (.others f)` of a sentence matched with SCREEN_OTHERS_RE, `screen := some (.self f)` of
    SCREEN_SELF_RE."""
    m = re.fullmatch(SCREEN_OTHERS_RE, sent)
    if m:
        who = (m["who"] or m["whom"] or "").strip()
        f = boost_filter(who) if who else "{ faceDown := true }"
        if not who and not m["except"]:
            raise Unsupported(sent)
        k = f"screen := some (.others {f})"
        KEYWORD_ZH_DYN[k] = f"对方不能选择这张卡以外的{f'表侧表示的 `{f}` ' if who else ''}怪兽作为攻击对象"
        # for the card whose text is read now (Prickle Fairy and Block Spider have the same `screen`)
        if m["except"]:
            SCREEN_NO_EXCEPT.pop(k, None)
        else:
            SCREEN_NO_EXCEPT[k] = who
        return k
    m = re.fullmatch(SCREEN_SELF_RE, sent) or re.fullmatch(SCREEN_SELF_OLD_RE, sent)
    if m:
        who = m["who"].strip()
        f = boost_filter(who) if who else "{ faceDown := true }"
        k = f"screen := some (.self {f})"
        KEYWORD_ZH_DYN[k] = (f"自己场上有这张卡以外的{f'表侧表示的 `{f}` ' if who else ''}怪兽存在的场合，"
                             "对方不能选择这张卡作为攻击对象")
        return k
    if sent == SCREEN_HIDDEN:
        k = "screen := some .hidden"
        KEYWORD_ZH_DYN[k] = "自己场上有里侧守备表示的怪兽存在的场合，不能选择这张卡作为攻击对象"
        return k
    for pat, make in SCREEN_MORE:
        if m := re.fullmatch(pat, sent):
            lean, zh = make(m)
            KEYWORD_ZH_DYN[k := f"screen := some {lean}"] = zh
            return k
    return None


# "If you have no cards in your hand, this card can attack your opponent directly." (Infernity Archer) and the like:
# `MonsterSpec.directIf` (`DirectCond`, see `State.canDirect` in YuGiOh/Rules.lean). The scripts register
# EFFECT_DIRECT_ATTACK on this card with the condition as `SetCondition`: Drillago `GetFieldGroupCount(tp,0,
# LOCATION_SZONE)==0` and no face-down monster or one with less than 1600 ATK; Shadowslayer no Attack Position monster;
# Rocket Jumper both (Black Tyranno says the same, "If the only cards your opponent controls are Defense Position
# monsters", but its script does not look at the Spell & Trap Zone: left out until a ruling decides);
# Cyber Tutu no face-down monster or one with ATK <= this card's; Dewdark of the Ice Barrier no face-up monster of
# yours with Level 0 or more than 2; Infernity Archer `GetFieldGroupCount(tp,LOCATION_HAND,0)==0`; Elemental HERO
# Mariner a face-down card in your Spell & Trap Zone with `GetSequence()~=5` (not the Field Zone).
DIRECT_TAIL = r", this card can attack (?:your opponent |your opponent's Life Points )?directly\."
DIRECT_IF: list[tuple[str, str, str]] = [
    (r"If the only cards your opponent controls are face-up monsters with (?P<n>\d+) or more ATK", ".foeStrong {n}",
     "对方场上只有攻击力 {n} 以上的表侧表示的怪兽的场合"),
    (r"If the only cards on your opponent's side of the field are Defense Position monsters",
     ".foeDefense true", "对方场上只有守备表示的怪兽的场合"),
    (r"If all monsters your opponent controls are in Defense Position", ".foeDefense false",
     "对方场上的怪兽都是守备表示的场合"),
    (r"If the ATK of each monster your opponent controls is higher than this card's", ".foeHigher",
     "对方场上的怪兽的攻击力都比这张卡高的场合"),
    (r"If the only face-up monsters you control are Level (?P<n>\d+) or lower", ".ownLevel {n}",
     "自己场上的表侧表示的怪兽只有 {n} 星以下的怪兽的场合"),
    (r"If you have no cards in your hand", ".noHand", "自己手卡是 0 张的场合"),
    (r"While you have any Set card\(s\) in your Spell & Trap Zone", ".ownSet", "自己的魔法与陷阱区有盖放的卡存在的场合"),
]


def direct_of(sent: str) -> str | None:
    """`directIf := some c` of a sentence "<condition>, this card can attack (your opponent) directly." (DIRECT_IF)."""
    for cond, lean, zh in DIRECT_IF:
        m = re.fullmatch(cond + DIRECT_TAIL, sent)
        if m:
            k = f"directIf := some ({lean.format(**m.groupdict())})"
            KEYWORD_ZH_DYN[k] = zh.format(**m.groupdict()) + "，这张卡可以直接攻击"
            return k
    return None


# 'While "Umi" is face-up on the field, this card can attack twice during the same Battle Phase.' (Mermaid Knight;
# `MonsterSpec.twiceWith`, `State.environment`): EFFECT_EXTRA_ATTACK with the condition `Duel.IsEnvironment(code)`, a
# face-up card with that code in either player's Field Zone or Spell & Trap Zone (also with its effects negated). The
# name must be a Spell in the data; a card that is "always treated as" it (A Legendary Ocean) is not in the model.
TWICE_WITH = (r'While "([^"]+)" is face-up on the field, this card can attack twice during (?:the same|each) '
              r'Battle Phase\.')


def twice_with_of(sent: str) -> str | None:
    """`twiceWith := some n` of a sentence matched with TWICE_WITH."""
    m = re.fullmatch(TWICE_WITH, sent)
    if not m or SORT_BY_EN.get(m[1]) != "Spell":
        return None
    zh = ZH_BY_EN[m[1]]
    k = f"twiceWith := some {json.dumps(zh, ensure_ascii=False)}"
    KEYWORD_ZH_DYN[k] = f"只要「{zh}」在场上表侧表示存在，这张卡在同 1 次的战斗阶段中可以作 2 次攻击"
    return k


# "During your Battle Phase, if you control an "Ultimate Tyranno" that can attack, monsters other than "Ultimate
# Tyranno" cannot attack." (`MonsterSpec.attackFirst`, `State.crowded`): EFFECT_CANNOT_ATTACK on your other monsters
# while a monster with this card's name is `IsAttackable()` and `GetAttackableTarget()` gives something
FIRST_ATTACK = (r'During your Battle Phase, if you control an? "([^"]+)" that can attack, monsters other than '
                r'"([^"]+)" cannot attack\.')


def first_attack_of(sent: str) -> str | None:
    """`attackFirst` of a sentence matched with FIRST_ATTACK (about this card's own name)."""
    m = re.fullmatch(FIRST_ATTACK, sent)
    if not m or not m[1] == m[2] == THIS_CARD[0]:
        return None
    KEYWORD_ZH_DYN["attackFirst"] = f"自己场上有可以攻击的「{ZH_BY_EN[m[1]]}」的场合，别的怪兽不能攻击"
    return "attackFirst"


# "Negate the effects of monsters destroyed by battle with ..." (`MonsterSpec.hush`, `State.hush`): a Continuous
# EVENT_BATTLED effect gives a monster that is STATUS_BATTLE_DESTROYED EFFECT_DISABLE and EFFECT_DISABLE_EFFECT, with
# a reset (0x17a0000) that leaves them on in the GY. The fields of the `Hush`, and the Chinese: which monsters of yours
# (`by`), only Flip monsters (`flip`), only when this card is not destroyed by the same battle (`alive`: the scripts of
# the cards with these texts check `not c:IsStatus(STATUS_BATTLE_DESTROYED)`), and the condition.
HUSH = [
    (r"[Nn]egate the effects of (?:Effect M|m)onsters destroyed by battle with (?P<by>\w+) monsters you control\.",
     lambda m: ([f"«by» := some {lean_filter(m['by'])}"], f"和自己场上的{RACE_ZH[m['by']]}族怪兽战斗而被破坏的怪兽")),
    (r"While you control another (?P<by>\w+) monster, negate the effects of Flip monsters destroyed by battle with "
     r"this card\.", lambda m: (["flip := true", f"cond := .ally {card_filter(m['by'])}"],
                           f"自己场上有别的{RACE_ZH[m['by']]}族怪兽的场合，被这张卡战斗破坏的反转怪兽")),
    (r"If you control no other monsters, the effects of Flip monsters destroyed by battle with this card are negated\.",
     lambda m: (["flip := true", "cond := .alone"], "自己场上没有别的怪兽的场合，被这张卡战斗破坏的反转怪兽")),
    (r"Negate the effects of Effect Monsters destroyed by battle with this card\."
     r"|The effects of Effect Monsters that this card destroys are negated\.",
     lambda m: ([], "被这张卡战斗破坏的怪兽")),
    (r"Negate the effects of an opponent's monster destroyed by battle with this card \(including in the GY\)\."
     r"|Negate the effects of your opponent's monsters destroyed by battle with this card\.",
     lambda m: (["alive := true"], "这张卡没有一起被破坏的话，被这张卡战斗破坏的对方怪兽")),
    # The "Element" monsters (ELEMENT_FX)
    (rf"While there is a (?P<a>{ATTR_RE}) monster on the field, negate the effects? of (?:Effect Monsters destroyed by "
     r"battle with this card|an Effect Monster that this card destroyed by battle)\.",
     lambda m: (["alive := true", f"cond := .field {lean_filter(m['a'])}"],
                f"场上有{ATTRIBUTE_ZH[m['a']]}属性怪兽、这张卡没有一起被破坏的话，被这张卡战斗破坏的怪兽")),
]


def hush_of(sent: str) -> str | None:
    """`hush := ...` of a sentence of HUSH."""
    for pat, f in HUSH:
        if m := re.fullmatch(pat, sent):
            fields, zh = f(m)
            k = "hush := some " + ("{ " + ", ".join(fields) + " }" if fields else "{}")
            KEYWORD_ZH_DYN[k] = zh + "的效果无效（墓地里也是）"
            return k
    return None


# "This card gains effects based on the number of "Laval" monsters in your Graveyard:" (Laval Dual Slasher), one line
# per effect: `MonsterSpec.rerun` and `MonsterSpec.pierceIf` with a `GraveCond` (the scripts' conditions
# `Duel.GetMatchingGroupCount(Card.IsSetCard,tp,LOCATION_GRAVE,0,nil,0x39)>=n`, which also count "Laval" Spells and
# Traps in the GY; the text says monsters, as the model does)
COUNTED_FX = (r'This card gains effects based on the number of (?P<w>"[^"]+") monsters in your (?:GY|Graveyard):\s*'
              r"●\s*(?P<a>\d+)\+: Once per turn, if this card attacks a Defense Position monster, it can attack once "
              r"again in a row\.\s*●\s*(?P<b>\d+)\+: If this card attacks a Defense Position monster, inflict piercing "
              r"[Bb]attle [Dd]amage to your opponent\.")


def counted_of(text: str) -> list[str] | None:
    """The `MonsterSpec` fields of a text matched with COUNTED_FX."""
    m = re.fullmatch(COUNTED_FX, text)
    if not m:
        return None
    f = card_filter(m["w"])
    kws = [f"rerun := some {{ f := {f}, least := {m['a']} }}", f"pierceIf := some {{ f := {f}, least := {m['b']} }}"]
    KEYWORD_ZH_DYN[kws[0]] = (f"自己墓地有 {m['a']} 只以上的{who_zh(m['w'])}怪兽的场合，向守备表示怪兽攻击的场合，"
                              "只再 1 次可以继续攻击")
    KEYWORD_ZH_DYN[kws[1]] = f"自己墓地有 {m['b']} 只以上的{who_zh(m['w'])}怪兽的场合，贯穿"
    return kws


def screen_ok(c: dict, kws: list[str]) -> bool:
    """False when a `screen := ...` without "except this one" (SCREEN_NO_EXCEPT) names monsters like this card itself
    (`Screen.others` leaves this card out) or an archetype."""
    for k in kws:
        who = SCREEN_NO_EXCEPT.get(k)
        if who is None:
            continue
        if '"' in who or c.get("attribute") in re.findall(ATTR_RE, who) or \
                (c.get("typeLine") or [""])[0] in re.findall(RACE_RE, who):
            return False
    return True


# "This card can be treated as 2 Tributes for the Tribute Summon of a LIGHT monster." (Kaiser Sea Horse) and "If you
# Tribute Summon a LIGHT Normal Monster, you can treat this 1 monster as 2 Tributes." (Light Effigy):
# `MonsterSpec.doubleTribute`, see `Monster.tributeWeight` in YuGiOh/Rules.lean. The scripts register
# EFFECT_DOUBLE_TRIBUTE with a value function on the monster to be Summoned (`c:IsAttribute(ATTRIBUTE_LIGHT)`,
# `c:IsType(TYPE_NORMAL)`, `c:IsRace(RACE_PLANT)`, `c:IsSetCard(0x100a)`) and
# `(ec:IsFaceup() or c:GetControler()==ec:GetControler())`, which always holds for your own monsters.
DOUBLE_TRIBUTE_RE = (r"This card can be treated as 2 Tributes for the Tribute Summon of an? (?P<who>.+?) ?"
                     r"(?P<noun>monster|Normal Monster)\.",
                     r"If you Tribute Summon an? (?P<who>.+?) ?(?P<noun>monster|Normal Monster), "
                     r"you can treat this 1 monster as 2 Tributes\.")


def double_tribute_of(sent: str) -> str | None:
    """`doubleTribute := some <filter>` of a sentence matched with DOUBLE_TRIBUTE_RE."""
    for pat in DOUBLE_TRIBUTE_RE:
        m = re.fullmatch(pat, sent)
        if m:
            f = strict_filter(m["who"], **({"normal": "true"} if m["noun"] == "Normal Monster" else {}))
            k = f"doubleTribute := some {f}"
            KEYWORD_ZH_DYN[k] = f"上级召唤 `{f}` 怪兽的场合，这张卡可以作为 2 只的数量解放"
            return k
    return None


# "If this card attacks, it gains 1200 ATK during the Damage Step only." and the like: this card's own
# `MonsterSpec.inBattle` (`BattleMod`, see `State.battleMod` in YuGiOh/Rules.lean). The scripts register
# EFFECT_UPDATE_ATTACK on the card itself with the condition `ph==PHASE_DAMAGE or ph==PHASE_DAMAGE_CAL` and
# `Duel.GetAttacker()==e:GetHandler()` (Dash Warrior), plus `Duel.GetAttackTarget()~=nil` (Phoenix Beast Gairuda) or
# `Duel.GetAttackTarget()==nil` (Etoile Cyber); "is attacked" is `e:GetHandler()==Duel.GetAttackTarget()` (Steamroid,
# Black Veloci); "battles a LIGHT monster" is `bc:IsFaceup() and bc:IsAttribute(ATTRIBUTE_LIGHT)` for the battle
# target `bc` (Penumbral Soldier Lady, Luminous Soldier; Ally of Justice Garadholg checks the attacker's Attribute
# when it is attacked, and the attacker is face-up); Leotaur `not bc:IsType(TYPE_NORMAL)`; Re: EX
# `bc:GetSequence()>=5` (also EFFECT_UPDATE_DEFENSE).
IN_BATTLE_WHEN = [
    (r"attacks", lambda m: ".attacks"),
    (r"attacks an opponent's monster", lambda m: ".attacksMonster"),
    (r"attacks directly", lambda m: ".direct"),
    (r"is attacked by an opponent's monster", lambda m: ".attacked"),
    (rf"battles an? (?P<attr>{ATTR_RE}) monster", lambda m: f"(.battlesAttr [.{ATTR_LEAN[m['attr']]}])"),
    (r"battles a non-Normal Monster", lambda m: ".battlesNonNormal"),
    (r"battles a monster in the Extra Monster Zone", lambda m: ".battlesEmz"),
    # Blackwing Armed Wing: `d:IsDefensePos()`
    (r"attacks a Defense Position monster", lambda m: ".attacksDefense"),
]
IN_BATTLE_RE = (r"If this card (?P<when>.+?), (?:it|this card) (?P<dir>gains|loses) (?P<n>\d+) "
                r"(?P<stat>ATK|ATK and DEF) during the Damage Step only\.",
                rf"If this card (?P<when>battles an? {ATTR_RE} monster), increase the ATK of this card by (?P<n>\d+) "
                r"points during the Damage Step only\.",
                r"If this card (?P<when>attacks a Defense Position monster), it gains (?P<n>\d+) (?P<stat>ATK) during "
                r"the Damage Step only, also inflict (?P<pierce>piercing battle damage) to your opponent\.")
IN_BATTLE_ZH = {".attacks": "这张卡攻击的场合", ".attacksMonster": "这张卡攻击对方怪兽的场合",
                ".direct": "这张卡直接攻击的场合", ".attacked": "这张卡被对方怪兽攻击的场合",
                ".battlesNonNormal": "这张卡和通常怪兽以外的怪兽战斗的场合",
                ".battlesEmz": "这张卡和额外怪兽区的怪兽战斗的场合",
                ".attacksDefense": "这张卡攻击守备表示怪兽的场合"}


def in_battle_of(sent: str) -> str | None:
    """`inBattle := [...]` of a sentence matched with IN_BATTLE_RE."""
    # Insect Soldiers of the Sky: the script looks at `Duel.GetCurrentPhase()` like the others
    m = re.fullmatch(rf"The ATK of this card increases by (\d+) points whenever it attacks an? ({ATTR_RE}) monster\.",
                     sent)
    if m:
        k = f"inBattle := [{{ when := (.attacksAttr [.{ATTR_LEAN[m[2]]}]), atkUp := {m[1]} }}]"
        KEYWORD_ZH_DYN[k] = f"这张卡攻击{ATTRIBUTE_ZH[m[2]]}属性的表侧表示怪兽的场合，伤害步骤内攻击力上升 {m[1]}"
        return k
    for pat in IN_BATTLE_RE:
        m = re.fullmatch(pat, sent)
        if not m:
            continue
        w = next((f(mw) for p, f in IN_BATTLE_WHEN for mw in [re.fullmatch(p, m["when"])] if mw), None)
        if w is None:
            return None
        down = m.groupdict().get("dir") == "loses"
        dfn = m.groupdict().get("stat") == "ATK and DEF"
        if down and dfn:
            return None
        n = m["n"]
        fields = [f"when := {w}", f"{'atkDown' if down else 'atkUp'} := {n}"] + ([f"defUp := {n}"] if dfn else [])
        k = "inBattle := [{ " + ", ".join(fields) + " }]"
        where = IN_BATTLE_ZH.get(w) or \
            f"这张卡和{ATTRIBUTE_ZH[re.search(ATTR_RE, m['when'])[0]]}属性的表侧表示怪兽战斗的场合"
        zh = f"{where}，伤害步骤内{'攻击力·守备力' if dfn else '攻击力'}{'下降' if down else '上升'} {n}"
        if m.groupdict().get("pierce"):
            k, zh = k + ", piercing := true", zh + "，给与贯穿伤害"
        KEYWORD_ZH_DYN[k] = zh
        return k
    return None


# "Neither player can Special Summon monsters, except DARK monsters." and the like: `MonsterSpec.spLock`, an `Oath`
# (see `State.spLocks`, `State.maySpecial` in YuGiOh/Rules.lean). The scripts register a field
# EFFECT_CANNOT_SPECIAL_SUMMON in the Monster Zone with EFFECT_FLAG_PLAYER_TARGET and target range (1,1), or (0,1)
# for "Your opponent cannot ..." (Vanity's Ruler); the target function is `c:GetAttribute()~=ATTRIBUTE_DARK`
# (Barrier Statues), `Card.IsAttribute` (Ally of Justice Quarantine), `c:IsAttackAbove(1800)` (Testudo erat Numen),
# `c:IsAttackBelow(1800)` (Numen erat Testudo), none at all (Vanity's Fiend).
SP_LOCK_RE = [
    (r"(?P<who>Neither player can|Your opponent cannot) Special Summon monsters\.", lambda m: ("", "")),
    (rf"(?P<who>Neither player) can Special Summon monsters, except (?P<a>{ATTR_RE}) monsters\.",
     lambda m: (f"attrs := [.{ATTR_LEAN[m['a']]}]", f"{ATTRIBUTE_ZH[m['a']]}属性以外的")),
    (rf"(?P<who>Neither player) can Special Summon (?P<a>{ATTR_RE})(?: or (?P<b>{ATTR_RE}))? monsters\.",
     lambda m: ("notAttrs := [" + ", ".join(f".{ATTR_LEAN[x]}" for x in (m["a"], m["b"]) if x) + "]",
                "或".join(f"{ATTRIBUTE_ZH[x]}属性" for x in (m["a"], m["b"]) if x))),
    (r"(?P<who>Neither player) can Special Summon monsters with (?P<n>\d+) or more ATK\.",
     lambda m: (f"maxAtk := some {int(m['n']) - 1}", f"攻击力 {m['n']} 以上的")),
    (r"(?P<who>Neither player) can Special Summon monsters with (?P<n>\d+) or less ATK\.",
     lambda m: (f"minAtk := some {int(m['n']) + 1}", f"攻击力 {m['n']} 以下的")),
]


def sp_lock_of(sent: str) -> str | None:
    """`spLock := some { noSpecial := true, ... }` (and `spLockFoe := true`) of a sentence matched with SP_LOCK_RE."""
    for pat, f in SP_LOCK_RE:
        m = re.fullmatch(pat, sent)
        if not m:
            continue
        exc, zh = f(m)
        foe = m["who"] == "Your opponent cannot"
        # `IsAttackAbove` and `IsAttackBelow` are both false for "?" (-2 off the field): never locked
        exc += ", orAny := true" if "Atk" in exc else ""
        k = "spLock := some { noSpecial := true" + (f", spExcept := some {{ {exc} }}" if exc else "") + " }" + \
            (", spLockFoe := true" if foe else "")
        KEYWORD_ZH_DYN[k] = ("对方" if foe else "双方") + (f"不能把{zh}怪兽特殊召唤" if zh else "不能特殊召唤怪兽")
        return k
    return None


def keyword_of(sent: str) -> str | None:
    """The `MonsterSpec` field of an ability sentence: a name in KEYWORD_SENTENCES (a `Bool` field), `atkPer := ...`
    for ATK_PER_RE, `boosts := ...` for BOOST_CLAUSE, `fluxes := ...` (`fluxes_of`), `battleProof := ...` or
    `shields := ...` (`battle_of`),
    `doubleTribute := ...` (`double_tribute_of`), `inBattle := ...` (`in_battle_of`); None for any other sentence."""
    if sent in KEYWORD_SENTENCES:
        return KEYWORD_SENTENCES[sent]
    try:
        return atk_per_of(sent) or boosts_of(sent) or battle_of(sent) or double_tribute_of(sent) or \
            in_battle_of(sent) or sp_lock_of(sent) or screen_of(sent) or direct_of(sent) or twice_with_of(sent) or \
            first_attack_of(sent) or hush_of(sent) or fluxes_of(sent)
    except Unsupported:
        return None


def merge_boosts(kws: list[str]) -> list[str]:
    """Several `boosts := [...]` sentences (Little Chimera: "All FIRE monsters on the field gain 500 ATK. All WATER
    monsters on the field lose 400 ATK.") make one field; so do several `fluxes := [...]` sentences (Batteryman AA) and
    several `inBattle := [...]` sentences (Steamroid: "If
    this card attacks an opponent's monster, this card gains 500 ATK during the Damage Step only. If this card is
    attacked by an opponent's monster, this card loses 500 ATK during the Damage Step only.")."""
    for field in ("boosts", "fluxes", "inBattle"):
        bs = [k for k in kws if k.startswith(f"{field} := [")]
        if len(bs) < 2:
            continue
        k = f"{field} := [" + ", ".join(b[len(f"{field} := ["):-1] for b in bs) + "]"
        KEYWORD_ZH_DYN[k] = ("，" if field == "boosts" else "；").join(KEYWORD_ZH_DYN[b] for b in bs)
        kws = [x for x in kws if x not in bs] + [k]
    return kws


def keyword_zh(k: str) -> str:
    """The Chinese name of an ability from `keyword_of`."""
    if k.startswith("proc := "):
        return proc_zh(k)
    if k.startswith("graveFx := "):
        return "墓地发动的效果"
    if k.startswith("rise := "):
        return "把自己特殊召唤的效果"
    return KEYWORD_ZH_DYN[k] if k in KEYWORD_ZH_DYN else KEYWORD_ZH[k]


# "If only your opponent controls a monster, you can Special Summon this card (from your hand)." (Cyber Dragon) and the
# like (`MonsterSpec.proc`, see `State.procSummon` in YuGiOh/Rules.lean): a Special Summon by the card's own procedure
# (EFFECT_SPSUMMON_PROC), which starts no chain and is no effect. The scripts count face-down monsters for "controls a
# monster", "no monsters" and "more monsters" (`GetFieldGroupCount`), but "control a <X> monster" needs a face-up one
# (`ProcCond.control`). "in (face-up) Attack/Defense Position" fixes the position (EFFECT_FLAG_SPSUM_PARAM); otherwise
# it is face-up Attack or Defense. "by discarding 1 card" (The Tricky) and "by Tributing 1 WATER monster" (Sharkraken)
# are the costs (`ProcCost`); the Tribute is one of your own monsters, face-down ones too. A closing "You can only
# Special Summon "<this card>" once per turn this way." is `Proc.once` (EFFECT_COUNT_CODE_OATH). "If you have 3 or more
# "Laval" monsters with different names in your Graveyard" (Laval Burner, Laval Coatl) counts the names
# (`GetClassCount(Card.GetCode)`, `ProcCond.grave`). Any other number of cards somewhere is `ProcCond.count` with the
# places of a `StatPer` (see PROC_COUNTS); "and", "or" are `ProcCond.both` and `.either`. A restriction for the rest of
# the turn after the Summon (PROC_OATHS) is `Proc.oath`. Other costs and drawbacks are left out.
# "but its original ATK/DEF become halved" (Vice Dragon: EFFECT_SET_BASE_ATTACK and EFFECT_SET_BASE_DEFENSE in the
# operation, RESET_EVENT+0xff0000) is `MonsterSpec.madeStat`.
PROC_TAIL = (r"you can Special Summon (?:this card|it) (?:\(from your hand\)|from your hand)"
             r"(?: in (?:face-up )?(?P<pos>Attack|Defense) Position)?"
             r"(?P<half>, but its original ATK(?:/DEF| and DEF) become halved)?\.")
PROC_CONTROL = (rf'(?:an?|(?P<n>\d+) or more) (?:face-up )?(?:Level (?P<lv>\d+) )?(?P<who>(?:{ATTR_RE} )?(?:{RACES_RE})?{SERIES_RE}) ?'
                rf'(?P<noun>monsters?|Normal Monster)(?: other than "(?P<other>[^"]+)")?')


def proc_control(m: re.Match, opp_has: bool) -> str:
    """The `ProcCond.control` of PROC_CONTROL: "a DARK monster", "2 or more "Heraldic Beast" monsters", "a LIGHT
    Normal Monster", "a "Gagaga" monster other than "Gagaga Clerk"", "a Level 3 monster"."""
    if (m["n"] is None) != (m["noun"] != "monsters"):
        raise Unsupported(m[0])
    extra = level_is(m["lv"])
    if m["noun"] == "Normal Monster":
        extra["normal"] = "true"
    if m["other"]:
        if m["other"] not in ZH_BY_EN:
            raise Unsupported(m["other"])
        extra["except"] = f'[{json.dumps(ZH_BY_EN[m["other"]], ensure_ascii=False)}]'
    return f'.control {strict_filter(m["who"], **extra)} {m["n"] or 1} {"true" if opp_has else "false"}'


# How many cards there are in some places (`ProcCond.count`, `State.perCount`): the monsters of a player's field are
# the face-up ones and a GY has "Normal Monsters" with its Gemini monsters (`Card.IsType(TYPE_NORMAL)`), as in the
# scripts. "exactly" is a lower and an upper bound.
PROC_NOUN = r"(?P<noun>monsters?|Normal Monsters?|(?:(?P<how>Fusion|Synchro|Xyz|Link|Ritual) Monsters?))"
PROC_WHO = rf"(?P<who>(?:{ATTR_RE} )?(?:{RACES_RE})?(?: ?\"[^\"]+\")?) ?"
NO_CARD = "{ sort := .any }"


def count_cond(f: str, places: str, least: int | str = 1, most: int | str | None = None) -> str:
    """`ProcCond.count` of the cards `f` in `places` (Boolean `StatPer` fields)."""
    return f".count {{ f := {f}, " + ", ".join(f"{p} := true" for p in places.split()) + f" }} {least}" + \
        (f" (some {most})" if most is not None else "")


def both(*conds: str) -> str:
    """`ProcCond.both` of the conditions, in order."""
    return conds[0] if len(conds) == 1 else f".both ({conds[0]}) ({both(*conds[1:])})"


def either(*conds: str) -> str:
    """`ProcCond.either` of the conditions, in order."""
    return conds[0] if len(conds) == 1 else f".either ({conds[0]}) ({either(*conds[1:])})"


def proc_filter(m: re.Match, **extra: str) -> str:
    """The `CardFilter` of PROC_WHO and PROC_NOUN ("DARK monsters", "Normal Monsters", "Synchro Monster")."""
    if m["how"]:
        extra["how"] = f"some .{m['how'].lower()}"
    elif m["noun"].startswith("Normal"):
        extra["normal"] = "true"
    return strict_filter(m["who"], **extra)


def grave_cond(m: re.Match) -> str:
    """PROC_GRAVE: "exactly 3 DARK monsters in your GY", "5 or more DARK monsters in your Graveyard while you control no
    monsters", "4 or more "Lightsworn" monsters with different names in your GY" (`ProcCond.grave`)."""
    if (m["ex"] is None) == (m["more"] is None):
        raise Unsupported(m[0])
    if m["diff"]:
        c = f".grave {proc_filter(m)} {m['k']}"
    else:
        c = count_cond(proc_filter(m), "myGrave", m["k"], m["k"] if m["ex"] else None)
    return both(c, ".noMonsters false") if m["alone"] else c


PROC_GRAVE = (rf"(?P<ex>exactly )?(?P<k>\d+)(?P<more> or more)? {PROC_WHO}{PROC_NOUN}"
              r"(?P<diff> with different names)? in your (?:GY|Graveyard)"
              r"(?P<alone>,? (?:and|while you) control no monsters)?")
OPP_NONE = r"(?P<alone>,? and you control no monsters)?"


def alone(m: re.Match, cond: str) -> str:
    """`cond`, and "and you control no monsters" (OPP_NONE)."""
    return both(cond, ".noMonsters false") if m["alone"] else cond


PROC_COUNTS = [
    # Neo Flamvell Origin: "except "<itself>"", and "your opponent has 3 or less cards in their GY"
    (rf'you control an? (?P<who>"[^"]+") monster, except "(?P<other>[^"]+)", and your opponent has (?P<k>\d+) or less '
     r"cards in their (?:GY|Graveyard)",
     lambda m: both(f".control {strict_filter(m['who'], **{'except': '[' + name_zh(m['other']) + ']'})} 1 false",
                    count_cond(NO_CARD, "oppGrave", 0, m["k"]))),
    # Ally of Justice Cosmic Gateway: the number counts face-down monsters, the LIGHT one is face-up
    (rf"your opponent controls (?P<k>\d+) or more monsters including an? (?P<who>{ATTR_RE}) monster",
     lambda m: both(f".oppAtLeast {m['k']}", count_cond(strict_filter(m["who"]), "oppField"))),
    (r"your opponent controls (?P<k>\d+) or more monsters" + OPP_NONE,
     lambda m: alone(m, f".oppAtLeast {m['k']}")),
    # Reed Butterfly
    (r"your opponent controls a face-up (?P<how>Fusion|Synchro|Xyz|Link|Ritual) Monster\(s\) "
     r"and you control no face-up (?P=how) Monsters",
     lambda m: both(count_cond(f"{{ how := some .{m['how'].lower()} }}", "oppField"),
                    count_cond(f"{{ how := some .{m['how'].lower()} }}", "myField", 0, 0))),
    # Grandram, Bite Bug, Radius, the Half-Moon Dragon
    (r"your opponent controls a face-up (?P<how>Fusion|Synchro|Xyz|Link|Ritual) Monster",
     lambda m: count_cond(f"{{ how := some .{m['how'].lower()} }}", "oppField")),
    # Gimmick Puppet Magnet Doll: no face-down monster and none of another archetype, at least one
    (r'your opponent controls a monster, and all monsters you control are face-up (?P<who>"[^"]+") monsters '
     r'\(min\. 1\)',
     lambda m: both(".oppAtLeast 1", f".control {strict_filter(m['who'])} 1 false",
                    f".onlyMine {strict_filter(m['who'])}")),
    # Jabbing Panda: face-up monsters of both players
    (rf"(?P<k>\d+) or more {PROC_WHO}(?P<noun>monsters)(?P<how>)? are on the field",
     lambda m: count_cond(proc_filter(m), "myField oppField", m["k"])),
    # "a Synchro Monster", "an Xyz Monster": Guldfaxe of the Nordic Beasts, Moon Magician
    (rf"your opponent controls an? {PROC_WHO}{PROC_NOUN}" + OPP_NONE,
     lambda m: alone(m, ".oppAtLeast 1" if not m["who"] and m["noun"] == "monster" else
                     count_cond(proc_filter(m), "oppField"))),
    (rf"you control an? (?:face-up )?(?:Level (?P<lv>\d+) or higher )?{PROC_WHO}(?P<noun>(?P<how>Fusion|Synchro|Xyz|"
     r"Link|Ritual) Monster)",
     lambda m: f".control {proc_filter(m, **({'minLevel': m['lv']} if m['lv'] else {}))} 1 false"),
    # Boost Warrior: `IsType(TYPE_TUNER)`. "a Fiend Tuner with 1500 or less ATK" (Wandering King Wildwind) is left out:
    # the script reads its current ATK, a `CardFilter` the printed one
    (rf"you control an? (?P<who>(?:{ATTR_RE} )?(?:{RACES_RE})?) ?Tuner",
     lambda m: ".control " + strict_filter(m["who"], only="some .tuner") + " 1 false"),
    # Spright Blue, Spright Jet: `c:IsLevel(2) or c:IsRank(2)`
    (r"you control a Level/Rank (?P<k>\d+) monster",
     lambda m: f".control {{ only := some (.levelRank {m['k']}) }} 1 false"),
    (rf"an? (?:face-up )?{PROC_WHO}(?P<noun>(?P<how>Fusion|Synchro|Xyz|Link|Ritual) Monster) is on the field",
     lambda m: count_cond(proc_filter(m), "myField oppField")),
    (r"there are no monsters on the field", lambda m: both(".noMonsters false", ".oppNone")),
    # Chronomaly Tula Guardian: `Card.IsFaceup` in LOCATION_FZONE of both players
    (r"there is a face-up Field Spell(?: Card)? on the field",
     lambda m: ".fields [{ filter := { sort := .spell (some .field) }, both := true }]"),
    (rf"you have (?:an? )?{PROC_WHO}(?P<noun>monster|(?P<how>Synchro|Xyz) Monster) in your field or (?:GY|Graveyard)",
     lambda m: count_cond(proc_filter(m), "myField myGrave")),
    (r"you have " + PROC_GRAVE, grave_cond),
    (r"you have no Spell/Trap Cards in your (?:GY|Graveyard)",
     lambda m: count_cond("{ sort := .spellTrap }", "myGrave", 0, 0)),
    # Lightray Madoor
    (rf"(?P<k>\d+) or more of your {PROC_WHO}(?P<noun>monsters)(?P<how>)? are banished",
     lambda m: count_cond(proc_filter(m), "myBanished", m["k"])),
    # Blackwing - Gladius the Midnight Sun: exactly one face-up monster, and it is one of these
    (rf'the only face-up monster you control is 1 (?P<who>"[^"]+") monster other than "(?P<other>[^"]+)"',
     lambda m: both(count_cond("{}", "myField", 1, 1),
                    f".control {strict_filter(m['who'], **{'except': '[' + name_zh(m['other']) + ']'})} 1 false")),
    # Brotherhood of the Fire Fist - Coyote: a face-up card in the Spell & Trap Zones
    (r'you control an? (?P<who>"[^"]+") Spell/Trap,? and no monsters',
     lambda m: both(count_cond(strict_filter(m["who"], sort=".spellTrap"), "mySpellTraps"), ".noMonsters false")),
    # Chronomaly Moai Carrier, Escher the Frost Vassal (not the Field Zone, `c:GetSequence()<5`): Set cards count
    (r"your opponent controls a card and you control no cards",
     lambda m: both(count_cond(NO_CARD, "myField mySpellTraps faceDown", 0, 0),
                    count_cond(NO_CARD, "oppField oppSpellTraps faceDown"))),
    (r"your opponent controls (?P<k>\d+) or more cards in their Spell & Trap Zones",
     lambda m: count_cond(NO_CARD, "oppSpellTraps faceDown noField", m["k"])),
    (r'you control an? (?P<names>"[^"]+"(?:, "[^"]+")*,? or "[^"]+")',
     lambda m: either(*(f".control {name_filter(x)} 1 false" for x in re.findall(r'"([^"]+)"', m["names"])))),
    (r'you control "(?P<nm>[^"]+)"', lambda m: f".control {name_filter(m['nm'])} 1 false"),
    # Priestess of the Ashened City: a face-up Field Spell of either player
    (r'"(?P<nm>[^"]+)" is in the Field Zone',
     lambda m: count_cond(name_filter(m["nm"]), "mySpellTraps oppSpellTraps")),
    # Radiant Typhoon: any Spell/Trap of the opponent, face-down ones and Pendulum Zones too (`IsType` on their field)
    (r'you have "(?P<nm>[^"]+)" in your (?:GY|Graveyard), or your opponent controls no Spells/Traps',
     lambda m: either(count_cond(name_filter(m["nm"]), "myGrave"),
                      count_cond(NO_CARD, "oppSpellTraps faceDown", 0, 0))),
    # Cipher Twin Raptor (`ProcCond.fields`, `Control.came`): `IsSummonLocation(LOCATION_EXTRA)` and face-up, no monster
    # of your own, not even a face-down one
    (r"your opponent controls a face-up monster that was Special Summoned from the Extra Deck and you control no "
     r"monsters", lambda m: ".fields [{ came := .extra, foe := true }, { no := true, faceDown := true }]"),
    # Gouki Riscorpio (`ProcCond.onlyMine`): face-down monsters are not "Gouki" monsters
    (r'you control no monsters, or all monsters you control are (?P<who>"[^"]+") monsters',
     lambda m: f".onlyMine {strict_filter(m['who'])}"),
]


PROC_TEMPLATES = [
    (r"If only your opponent controls a monster, " + PROC_TAIL, lambda m: ".noMonsters true"),
    (r"If your opponent controls a monster and you control no monsters, " + PROC_TAIL,
     lambda m: ".noMonsters true"),
    (r"If you control no monsters, " + PROC_TAIL, lambda m: ".noMonsters false"),
    (r"If your opponent controls no monsters, " + PROC_TAIL, lambda m: ".oppNone"),
    # Elemental HERO Bubbleman: `Duel.GetFieldGroupCount(c:GetControler(),LOCATION_HAND,0)==1`
    (r"If this is the only card in your hand, " + PROC_TAIL, lambda m: ".handOnly"),
    (r"If you have (?P<k>\d+) LP or less, " + PROC_TAIL, lambda m: f'.lpAtMost {m["k"]}'),
    (r"If your opponent controls more monsters than you do, " + PROC_TAIL, lambda m: ".oppMore 1"),
    (r"If your opponent controls at least (?P<k>\d+) more monsters than you do, " + PROC_TAIL,
     lambda m: f'.oppMore {m["k"]}'),
    (r"If your opponent controls a monster with (?P<k>\d+) or more ATK, " + PROC_TAIL, lambda m: f'.oppAtk {m["k"]}'),
    (rf"If you control {PROC_CONTROL}, " + PROC_TAIL, lambda m: proc_control(m, False)),
    # Cyberse White Hat: two face-up monsters of one Type (`Card.IsRace` of the other's `GetRace()`)
    (r"If you control (?P<k>\d+) or more monsters with the same Type, " + PROC_TAIL, lambda m: f'.sameRace {m["k"]}'),
    (rf"If your opponent controls a monster and you control {PROC_CONTROL}, " + PROC_TAIL,
     lambda m: proc_control(m, True)),
    (r'If you control an? "(?P<name>[^"]+)", ' + PROC_TAIL, lambda m: f'.control {name_filter(m["name"])} 1 false'),
    (r'If you have (?P<k>\d+) or more (?P<who>"[^"]+") monsters with different names in your (?:Graveyard|GY), '
     + PROC_TAIL, lambda m: f'.grave {strict_filter(m["who"])} {m["k"]}'),
    (r"You can Special Summon this card \(from your hand\) by discarding 1 card\.", lambda m: ("", ".discard")),
    (rf"You can Special Summon this card \(from your hand\) by Tributing 1 {MON_WHO}monster\.",
     lambda m: ("", f".tribute {strict_filter(m[1])}")),
] + [("If " + pat + ", " + PROC_TAIL, f) for pat, f in PROC_COUNTS] + [
    # Knight of the Red Lotus: a condition and a cost, "by removing from play 2 Normal Monsters from your Graveyard"
    (r"If you have " + PROC_GRAVE + r", you can Special Summon this card from your hand by removing from play "
     r"(?P<what>[^.]+?) from your Graveyard\.",
     lambda m: (grave_cond(m), f".banish [{', '.join(banish_filters(m['what']))}]")),
]


# What the player cannot do for the rest of the turn after this Summon (`Proc.oath`; EFFECT_FLAG_OATH effects in the
# operation of the procedure, which do not look back): Battlin' Boxer Sparrer,
# Superheavy Samurai Big Waraji, Sword Ryzeal.
PROC_OATHS = [
    (r"If you do, you cannot conduct your Battle Phase for the rest of this turn\.", lambda m: "noBattle := true"),
    (r'After this card was Special Summoned this way, you cannot Special Summon monsters for the rest of this turn, '
     r'except (?P<who>"[^"]+") monsters\.',
     lambda m: f"noSpecial := true, spExcept := some {strict_filter(m['who'])}"),
    (r"If Summoned this way, you cannot Special Summon (?:monsters )?from the Extra Deck for the rest of this turn, "
     r"except (?:Rank (?P<rk>\d+) )?(?P<how>Fusion|Synchro|Xyz|Link) Monsters\.",
     lambda m: "noSpecial := true, spExcept := some { " + f"how := some .{m['how'].lower()}" +
               (f", only := some (.levelRank {m['rk']})" if m["rk"] else "") + " }, spExtra := true"),
]


def proc_oath(sent: str) -> str:
    """The `Oath` fields of a PROC_OATHS sentence, or nothing."""
    for pat, f in PROC_OATHS:
        m = re.fullmatch(pat, sent)
        if m:
            return f(m)
    return ""


def made_stat(atk: int, dfn: int) -> str:
    """`madeStat := some (...)` (`MonsterSpec.madeStat`)."""
    k = f"madeStat := some ({atk}, {dfn})"
    KEYWORD_ZH_DYN[k] = f"用这个方法出场的话，原本的攻击力·守备力变成 {atk}/{dfn}"
    return k


# What becomes of the summoned monster (`Proc.made`), right after the sentence of the procedure. EFFECT_CHANGE_LEVEL
# (Radius, the Half-Moon Dragon, Dododo Buster), EFFECT_SET_ATTACK (Montage Dragon, Legendary Maju Garzett) and
# EFFECT_UPDATE_ATTACK (Machina Cannon) registered in the operation of the procedure on the card itself, with
# RESET_EVENT+0xff0000 (lost when it is negated or turned face-down: `OwnStat`, `Fix.own`).
PROC_MADE = [
    (r"(?:If you do, this card's|If Summoned this way, its) Level becomes (\d+)\.", lambda m: f".level {m[1]}"),
    (r"This card's ATK becomes the combined original Levels of the sent monsters x (\d+)\.",
     lambda m: f".atkTo (.level {m[1]})"),
    (r"This card's ATK becomes the combined original ATK of the Tributed monsters\.", lambda m: ".atkTo .atk"),
    (r"Gains (\d+) ATK for each monster sent to the GY for this Special Summon\.", lambda m: f".atkUp (.each {m[1]})"),
]
# Outside the modelled turn: D.D. Sprite
PROC_LATER = r"If you Summon this way, during your next Standby Phase: Return the banished monster to the field\."


def proc_tail_of(c: dict, fields: list[str], rest: list[str]) -> tuple[list[str], list[str]]:
    """The fields of a `Proc` with those of the sentences right after the one of the procedure (PROC_MADE, PROC_LATER,
    PROC_OATHS, "You can only Special Summon "<this card>" once per turn this way."), and the sentences left. A trigger
    effect "When you do: ..." becomes "When this card is Special Summoned this way: ..."."""
    fields = list(fields)
    for pat, f in PROC_MADE:
        m = re.fullmatch(pat, rest[0]) if rest else None
        if m:
            fields.append(f"made := {f(m)}")
            rest = rest[1:]
            break
    if rest and re.fullmatch(PROC_LATER, rest[0]):
        rest = rest[1:]
    oath = proc_oath(rest[0]) if rest else ""
    rest = rest[1:] if oath else rest
    if rest and rest[0] == f'You can only Special Summon "{c["name"]["en"]}" once per turn this way.':
        fields.append("once := true")
        rest = rest[1:]
    if oath:
        fields.append(f"oath := {{ {oath} }}")
    if rest and rest[0].startswith("When you do: "):
        rest = ["When this card is Special Summoned this way: " + rest[0].removeprefix("When you do: ")] + rest[1:]
    return fields, rest


def proc_of(c: dict, text: str) -> tuple[list[str], str]:
    """The `Proc` (Lean) of the first sentence of `text` if it is a summon procedure in PROC_TEMPLATES (with a
    closing "You can only Special Summon "<this card>" once per turn this way." right after it), with the changed
    original ATK/DEF (`made_stat`), and the rest of the text; or nothing and `text`."""
    sents = sentences(text)
    if not sents:
        return [], text
    for pat, result in PROC_TEMPLATES:
        m = re.fullmatch(pat, sents[0])
        if m:
            try:
                r = result(m)
            except Unsupported:
                return [], text
            break
    else:
        return [], text
    cond, cost = r if isinstance(r, tuple) else (r, "")
    fields = ([f"cond := {cond}"] if cond else []) + ([f"cost := {cost}"] if cost else [])
    if m.groupdict().get("pos"):
        fields.append(f'pos := some .{m["pos"].lower()}')
    fields, rest = proc_tail_of(c, fields, sents[1:])
    half = [made_stat(c["atk"] // 2, c["def"] // 2)] if m.groupdict().get("half") else []
    return ["proc := some { " + ", ".join(fields) + " }"] + half, " ".join(rest)


# "Cannot be Normal Summoned/Set. Must first be Special Summoned (from your hand) by banishing 1 FIRE monster from your
# GY." (Inferno) and the like: a summon procedure (EFFECT_SPSUMMON_PROC) whose cost banishes cards from the GY
# (`ProcCost.banish`, one `CardFilter` per card; the scripts' `IsAbleToRemoveAsCost` always holds in the model):
# "1 FIRE monster", "2 Insect monsters", "1 LIGHT and 1 DARK monster" (Chaos Sorcerer: `SelectSubGroup` with
# `aux.gfcheck`, two different cards), "1 FIRE and 2 WATER monsters" (Frost and Flame Dragon: `SelectSubGroupEach`),
# "2 "Six Samurai" monsters", "1 Spell Card" (Spell Striker). "Cannot be Normal Summoned/Set." (`MonsterSpec.nomi`,
# TYPE_SPSUMMON with `EnableReviveLimit`) goes with "Must (first) be Special Summoned": no Normal Summon or Set, and
# another effect can Special Summon the card only once it was properly Summoned (`Card.proper`); "Must be" without
# "first" is also EFFECT_SPSUMMON_CONDITION (`MonsterSpec.noSpecial`: never by an effect, the procedure still works).
# "You can Special Summon this card (from your hand) by banishing ..." (Spell Striker, Beetrooper Assault Roller) is
# a procedure of a monster that can also be Normal Summoned. A closing "You can only Special Summon "<this card>"
# once per turn this way." is `Proc.once`. The other effects are classified as if the procedure were not there.
NOMI_RE = r"(?:This card cannot|Cannot) be Normal Summoned(?:/| or )Set\."
BANISH_PROC_RE = (r"(?:Must (?P<first>first )?be Special Summoned|You can Special Summon this card)(?: \(from your "
                  r"hand\))? by banishing (?P<what>.+?) from your (?:GY|Graveyard)"
                  r"(?P<only>, and cannot be Special Summoned by other ways)?\.")


def banish_filters(what: str) -> list[str]:
    """One `CardFilter` per card of a GY cost "1 FIRE monster", "1 FIRE and 2 WATER monsters", "1 Spell Card"."""
    m = re.fullmatch(r"(\d+) Spell Cards?", what)
    if m:
        return ["{ sort := .spell none }"] * int(m[1])
    m = re.fullmatch(rf"(\d+) (?P<who>(?:{RACES_RE} )?)Normal Monsters?", what)
    if m:
        return [strict_filter(m["who"].strip(), normal="true") if m["who"] else "{ normal := true }"] * int(m[1])
    m = re.fullmatch(r"(.+?) monsters?", re.sub(r"(?:-Type)? monsters?(?= and \d+ )", "", what))
    if not m:
        raise Unsupported(what)
    out = []
    for part in m[1].split(" and "):
        p = re.fullmatch(r"(\d+) (.+)", part)
        if not p:
            raise Unsupported(part)
        out += [strict_filter(p[2])] * int(p[1])
    return out


# "Must first be Special Summoned (from your hand) by having only Machine-Type monsters in your Graveyard (min. 1)."
# (Gearspring Spirit, `ProcCond.graveOnly`): `g:GetCount()>0 and not g:IsExists(cfilter,1,nil)` on the monsters of the
# GY, the filter being `c:GetRace()~=RACE_MACHINE`. Only after NOMI_RE.
GRAVE_ONLY_PROC_RE = (r"Must (?P<first>first )?be Special Summoned \(from your hand\) by having only "
                      rf"(?P<w>{RACES_OR_RE}) monsters in your (?:GY|Graveyard) \(min\. 1\)\.")


# "Must be Special Summoned (from your hand) by having exactly 3 DARK monsters in your GY." (Dark Armed Dragon, the
# Elemental Lords, The Dark Creator, Judgment Dragon, Woodland Archer): the condition of PROC_GRAVE (`ProcCond.count`,
# `ProcCond.grave`). Only after NOMI_RE; without "first" also EFFECT_SPSUMMON_CONDITION (`MonsterSpec.noSpecial`).
# Other conditions after "Must (first) be Special Summoned (from your hand)": XX-Saber Faultroll (face-up monsters),
# Magicians of Bonds and Unity (any cards in the GY).
FIELD_PROC_RE = (r"Must (?P<first>first )?be Special Summoned \(from your hand\) (?:"
                 r"by controlling (?P<k>\d+) or more (?P<who>\"[^\"]+\") monsters|"
                 r"by having (?P<n>\d+) or more cards in your (?:GY|Graveyard)|"
                 r"(?P<none>while you control no monsters))\.")


HAVING_PROC_RE = (r"(?:Must (?P<first>first )?be Special Summoned \(from your hand\)|"
                  rf"This card cannot be Special Summoned except) by having {PROC_GRAVE}"
                  r"(?:, and cannot be Special Summoned by other ways)?\.")


SEND_PROC_RE = (r"Must be Special Summoned \(from your hand\) by sending 1 face-up Trap your opponent controls to the "
                r"(?:GY|Graveyard)\.")


# "Must be Special Summoned (from your hand) by Tributing 1 "Armed Dragon LV7"." (`ProcCost.tribute`): the scripts
# Release a monster with that code (`Duel.GetReleaseGroup(tp,false,REASON_SPSUMMON)`, your own face-down ones too) that
# leaves a free Monster Zone. "This card cannot be Special Summoned except by ..." is the older wording of "Must be".
# Both have EFFECT_SPSUMMON_CONDITION. "You can Special Summon this card by ..." (Cranium Fish, Helios Duo Megistus) can
# also be Normal Summoned.
TRIBUTE_PROC_RE = (r"(?:Must (?P<first>first )?be Special Summoned \(from your hand\)|This card cannot be Special "
                   r"Summoned except|(?P<free>You can Special Summon this card)(?: \(from your hand\))?) by "
                   r"Tributing 1 \"(?P<name>[^\"]+)\"\.")


# Procedures that pay like the cost of an activation (`ProcCost.pay`, a `Cost`; the cards leave with REASON_SPSUMMON):
# discarding a certain card (Dark Grepher, Threshold Borg, Gimmick Puppet Bisque Doll), sending cards from the hand
# (Deep-Space Cruiser IX, Montage Dragon; Machina Cannon: 1 or more, `CancelableSelect(tp,1,g:GetCount())`) or from
# the hand or the field (Ice Ryzeal), a Tribute that is no Pendulum Monster (Performapal Sleight Hand Magician) or whose
# ATK counts (Turret Warrior), one Tribute of each name (Gate Guardian, `CheckSubGroupEach`), all your monsters
# (Legendary Maju Garzett, `g:FilterCount(Card.IsReleasable)==g:GetCount()`), banishing a face-up monster (D.D.
# Sprite). "other" is no restriction: the card itself has left the hand (`Player.without`). A free Monster Zone is
# needed after paying (`Duel.GetMZoneCount(tp,c)`). Costs that return a monster to the hand and procedures in the GY
# could be repeated for ever and are left out.
PAY_PROC_RE = (r"(?:Must (?P<first>first )?be Special Summoned|(?P<free>If (?P<alone>you control no monsters), you|You)"
               r"(?(free) can Special Summon this card)) \(from your hand\) by (?P<what>.+?)"
               r"(?:, and cannot be Special Summoned by other ways)?\.")


def pay_of(what: str) -> list[str]:
    """The fields `cost := .pay ...` (and `made`) of a `Proc` for the cost `what` of PAY_PROC_RE, or nothing."""
    def pick(f: str, *places: str, n: str = "1", how: str = "", more: bool = False) -> str:
        return ".pay (.pick { " + (f"n := {n}, " if n != "1" else "") + f"f := {f}, " + \
            ", ".join(f"{x} := true" for x in places) + (f", how := .{how}" if how else "") + \
            (", more := true" if more else "") + " })"
    try:
        if m := re.fullmatch(r"discarding 1 (?!card$)(.+)", what):
            return [f"cost := .pay (.discard 1 {cost_filter(m[1])})"]
        if m := re.fullmatch(r"sending (?P<n>\d+)(?P<more> or more)? other (?P<who>.+?) from your hand to the "
                             r"(?:GY|Graveyard)", what):
            return ["cost := " + pick(cost_filter(m["who"]), "hand", n=m["n"], more=bool(m["more"]))]
        if re.fullmatch(r"sending 1 card from your hand or field to the (?:GY|Graveyard)", what):
            return ["cost := " + pick(NO_CARD, "hand", "field", "down")]
        if m := re.fullmatch(r'Tributing 1 (?P<who>"[^"]+") monster, except a Pendulum Monster', what):
            return ["cost := " + pick(strict_filter(m["who"], only="some .noPendulum"), "field", "down", how="tribute")]
        if m := re.fullmatch(r"Tributing 1 (?P<who>.+?) monster, and if you do, it gains ATK equal to the Tributed "
                             r"monster's original ATK", what):
            return ["cost := " + pick(strict_filter(m["who"]), "field", "down", how="tribute"), "made := .atkUp .atk"]
        if m := re.fullmatch(r'Tributing 1 ("[^"]+"(?:, "[^"]+")*,? and "[^"]+")', what):
            names = re.findall(r'"([^"]+)"', m[1])
            return ["cost := " + pick("{}", "field", "down", n=str(len(names)), how="tribute")
                    + f" [{', '.join(name_filter(x) for x in names)}]"]
        # Sorcerer of Dark Magic: `c:IsLevelAbove(6)`
        if m := re.fullmatch(r"Tributing (\d+) Level (\d+) or higher (?P<who>.+?) monsters", what):
            return ["cost := " + pick(strict_filter(m["who"], minLevel=m[2]), "field", "down", n=m[1], how="tribute")]
        if what == "Tributing all monsters you control":
            return ["cost := " + pick("{}", "field", "down", how="tribute", more=True).removesuffix(" })")
                    + ", all := true })"]
        if what == "banishing 1 face-up monster you control":
            return ["cost := " + pick("{}", "field", how="banish")]
        # Garbage Lord: `Duel.CheckLPCost(tp,2000)`
        if m := re.fullmatch(r"paying (\d+) (?:LP|Life Points)", what):
            return [f"cost := .pay (.payLP {m[1]})"]
        # Anteatereatingant (its text in OLD_WORDS): `LOCATION_ONFIELD`, Set cards too
        if m := re.fullmatch(r"sending (\d+) Spells/Traps you control to the GY", what):
            return ["cost := " + pick("{ sort := .spellTrap }", "field", "down", n=m[1])]
    except Unsupported:
        pass
    return []


# "Must (first) be Special Summoned with "X" (and cannot be Special Summoned by other ways)." (`MonsterSpec.only`): only
# an effect that counts as that card's ("calls", `calls_lean`) can Special Summon the monster; with "first" other
# effects can, once it was (`CompleteProcedure`; `nomi`). Harpie Lady Sisters, Wall Shadow; Masked HEROes, Evil HEROes
# (Extra Deck monsters), the "/Assault Mode" monsters, Silent Swordsman LV7 (the card can be a monster).
ONLY_WITH_RE = (r'Must (?P<first>first )?be Special Summoned (?:with|by) "(?P<n>[^"]+)"'
                r"(?:,? and cannot be Special Summoned by other ways)?\.")


def banish_proc_of(c: dict, text: str) -> tuple[list[str] | None, str]:
    """The abilities (`nomi`, `noSpecial`, `proc := some { cost := .banish [...] }`) of the leading sentences of
    `text` if they are a summon procedure that banishes cards from the GY (BANISH_PROC_RE, after NOMI_RE for "Must
    (first) be"), that looks at the whole GY (GRAVE_ONLY_PROC_RE) or that Tributes a named monster (TRIBUTE_PROC_RE),
    and the rest of the text; or None and `text`."""
    sents = sentences(text)
    nomi = bool(sents) and re.fullmatch(NOMI_RE, sents[0]) is not None
    rest = sents[1:] if nomi else sents
    m = re.fullmatch(ONLY_WITH_RE, rest[0]) if rest else None
    if m and m["n"] in ZH_BY_EN:
        only = f"only := some {name_zh(m['n'])}"
        KEYWORD_ZH_DYN[only] = f"{'首先' if m['first'] else ''}必须用「{ZH_BY_EN[m['n']]}」特殊召唤"
        return (["nomi"] if nomi else []) + (["noSpecial"] if not m["first"] else []) + [only], " ".join(rest[1:])
    m = re.fullmatch(GRAVE_ONLY_PROC_RE, rest[0]) if nomi and rest else None
    if m:
        return ["nomi"] + (["noSpecial"] if not m["first"] else []) + \
            [f"proc := some {{ cond := .graveOnly {strict_filter(m['w'])} }}"], " ".join(rest[1:])
    m = re.fullmatch(HAVING_PROC_RE, rest[0]) if nomi and rest else None
    if m:
        try:
            cond = grave_cond(m)
        except Unsupported:
            return None, text
        rest = rest[1:]
        once = bool(rest) and rest[0] == f'You can only Special Summon "{c["name"]["en"]}" once per turn this way.'
        return ["nomi"] + (["noSpecial"] if not m["first"] else []) + \
            [f"proc := some {{ cond := {cond}{', once := true' if once else ''} }}"], " ".join(rest[once:])
    m = re.fullmatch(FIELD_PROC_RE, rest[0]) if nomi and rest else None
    if m:
        cond = ".noMonsters false" if m["none"] else count_cond(NO_CARD, "myGrave", m["n"]) if m["n"] else \
            f".control {strict_filter(m['who'])} {m['k']} false"
        fields, rest = proc_tail_of(c, [f"cond := {cond}"], rest[1:])
        return ["nomi"] + (["noSpecial"] if not m["first"] else []) + \
            ["proc := some { " + ", ".join(fields) + " }"], " ".join(rest)
    m = re.fullmatch(PAY_PROC_RE, rest[0]) if rest else None
    if m and nomi == (not m["free"]) and (pay := pay_of(m["what"])):
        fields, rest = proc_tail_of(c, (["cond := .noMonsters false"] if m["alone"] else []) + pay, rest[1:])
        return (["nomi"] if nomi else []) + (["noSpecial"] if nomi and not m["first"] else []) + \
            ["proc := some { " + ", ".join(fields) + " }"], " ".join(rest)
    # Trap Eater (`ProcCost.send`): a face-up card on the opponent's field sent to the GY by the procedure
    if nomi and rest and re.fullmatch(SEND_PROC_RE, rest[0]):
        return ["nomi", "noSpecial", "proc := some { cost := .send { sort := .trap none } }"], " ".join(rest[1:])
    m = re.fullmatch(TRIBUTE_PROC_RE, rest[0]) if rest else None
    if m and nomi == (not m["free"]) and m["name"] in ZH_BY_EN:
        return (["nomi"] if nomi else []) + (["noSpecial"] if nomi and not m["first"] else []) + \
            [f"proc := some {{ cost := .tribute {name_filter(m['name'])} }}"], " ".join(rest[1:])
    m = re.fullmatch(BANISH_PROC_RE, rest[0]) if rest else None
    if not m or nomi != m[0].startswith("Must"):
        return None, text
    try:
        fs = banish_filters(m["what"])
    except Unsupported:
        return None, text
    fields = [f"cost := .banish [{', '.join(fs)}]"]
    rest = rest[1:]
    if rest and rest[0] == f'You can only Special Summon "{c["name"]["en"]}" once per turn this way.':
        fields.append("once := true")
        rest = rest[1:]
    kws = (["nomi"] if nomi else []) + (["noSpecial"] if nomi and not m["first"] else [])
    return kws + ["proc := some { " + ", ".join(fields) + " }"], " ".join(rest)


# "If you control a WATER monster, you can Normal Summon this card without Tributing." (Cyber Shark) and the like
# (`MonsterSpec.freeSummon`, see `State.freeSummonOk` in YuGiOh/Rules.lean): EFFECT_SUMMON_PROC with the condition
# `minc==0 and c:IsLevelAbove(5) and Duel.GetLocationCount(c:GetControler(),LOCATION_MZONE)>0` and the condition. It
# is a Normal Summon only: without EFFECT_SET_PROC the card cannot be Set without Tributing. The conditions are those
# of PROC_TEMPLATES, a face-up "<name>" (Genex Furnace: `c:IsFaceup() and c:IsCode(...)`), "your opponent controls 2
# or more monsters" (`ProcCond.oppAtLeast`, face-down ones count: `GetFieldGroupCount`) and "this is the only card in
# your hand" (`ProcCond.handOnly`, `Duel.GetFieldGroupCount(c:GetControler(),LOCATION_HAND,0)==1`, this card still in
# the hand). Without a condition, a closing End Phase sentence (Majestic Mech - Ohka: send it to the GY; Mist
# Archfiend: destroy it and take 1000 damage) is outside the modelled turn. Drawbacks ("but its original ATK becomes
# 1900", "its Level becomes 4"), "Normal Summon/Set" and other effects that mention "Tribute Summon" or "Summoned this
# way" are left out.
# "but its original ATK becomes 1300" (Hundred-Footed Horror; Fusilier Dragon, the Dual-Mode Beast: "its original ATK
# and DEF become halved") is EFFECT_SET_BASE_ATTACK in the operation, `MonsterSpec.madeStat`; "Normal Summon/Set" is
# also EFFECT_SET_PROC, `MonsterSpec.freeSet`.
FREE_TAIL = (r"you can Normal Summon(?P<set>/Set)? this card without Tributing(?:, but its original (?:"
             r"(?P<half>ATK and DEF become halved)|ATK becomes (?P<na>\d+)))?\.")
FREE_TEMPLATES = [(pat.removesuffix(PROC_TAIL) + FREE_TAIL, f)
                  for pat, f in PROC_TEMPLATES if pat.endswith(PROC_TAIL)] + [
    (r'If you control an? face-up "(?P<name>[^"]+)", ' + FREE_TAIL,
     lambda m: f'.control {name_filter(m["name"])} 1 false'),
    (r"If your opponent controls (?P<k>\d+) or more monsters, " + FREE_TAIL, lambda m: f'.oppAtLeast {m["k"]}'),
    ("Y" + FREE_TAIL[1:], lambda m: ".free"),
]
FREE_END_PHASE = (r"If you do, during the End Phase: Send it to the (?:Graveyard|GY)\.",
                  r"Once per turn, during the End Phase, if this card was Summoned this way: "
                  r"Destroy this card, and if you do, take \d+ damage\.")


def free_summon_of(c: dict, text: str) -> tuple[list[str], str]:
    """`freeSummon := some <ProcCond>` of the first sentence of `text` if it is in FREE_TEMPLATES (with an End Phase
    sentence of FREE_END_PHASE after it when there is no condition), with `freeSet` and the changed original ATK/DEF
    (`made_stat`), and the rest of the text; or nothing and `text`."""
    sents = sentences(text)
    if not sents:
        return [], text
    for pat, result in FREE_TEMPLATES:
        m = re.fullmatch(pat, sents[0])
        if m:
            try:
                cond = result(m)
            except Unsupported:
                return [], text
            break
    else:
        return [], text
    rest = sents[1:]
    if cond == ".free" and rest and any(re.fullmatch(p, rest[0]) for p in FREE_END_PHASE):
        rest = rest[1:]
    k = f"freeSummon := some ({cond})" if " " in cond else f"freeSummon := some {cond}"
    zh = proc_cond_zh(cond)
    KEYWORD_ZH_DYN[k] = (f"{zh}的场合，" if zh else "") + "这张卡可以不用解放作召唤"
    more = ["freeSet"] if m["set"] else []
    if m["half"]:
        more.append(made_stat(c["atk"] // 2, c["def"] // 2))
    elif m["na"]:
        more.append(made_stat(int(m["na"]), c["def"]))
    return [k] + more, " ".join(rest)


# "You can Tribute Summon this card by Tributing 1 Fairy-Type monster." and the like (`MonsterSpec.oneTribute`, see
# `State.oneTributeOk` in YuGiOh/Rules.lean): another way to Tribute Summon a Level 7 or higher monster. The scripts are
# EFFECT_SUMMON_PROC with `c:IsLevelAbove(7) and minc<=1 and Duel.CheckTribute(c,1,1,mg)`, `mg` being the monsters that
# match (your own face-down ones too: `c:IsControler(tp) or c:IsFaceup()`), always in Attack Position; only Darklord
# Desire's is also EFFECT_SET_PROC (its text does not tell: ONE_TRIBUTE_SET). With a condition: "If your opponent
# controls a monster" (Evil HERO Malicious Edge, face-down ones count), "If you have 4 or more DARK monsters with
# different names in your GY" (Darklord Zerato).
ONE_TRIBUTE_RE = (
    r"(?:(?P<opp>If your opponent controls a monster, )|If you have (?P<k>\d+) or more (?P<gw>.+?) monsters with "
    r"different names in your (?:GY|Graveyard), )?(?:[Yy]ou can (?:Tribute|Normal) Summon(?: \(but not Set\))? this "
    r"(?:card|monster)|This card can be Tribute Summoned)(?: face-up| in (?:face-up )?Attack Position)? "
    r"(?:with 1 Tribute|by Tributing 1 (?P<who>.+?) monster)\.")
ONE_TRIBUTE_SET = ("Darklord Desire",)


def one_tribute_of(c: dict, text: str) -> tuple[list[str], str]:
    """`oneTribute := some {...}` of the first sentence of `text` if it is ONE_TRIBUTE_RE ("Cannot be Special
    Summoned." may stand before it: `noSpecial`), and the rest of the text; or nothing and `text`."""
    sents = sentences(text)
    nosp = bool(sents) and sents[0] == "Cannot be Special Summoned."
    rest = sents[nosp:]
    m = re.fullmatch(ONE_TRIBUTE_RE, rest[0]) if rest else None
    if not m or c["level"] < 7:
        return [], text
    try:
        f = strict_filter(m["who"]) if m["who"] else ""
        cond = ".oppAtLeast 1" if m["opp"] else f".grave {strict_filter(m['gw'])} {m['k']}" if m["k"] else ""
    except Unsupported:
        return [], text
    fields = ([f"f := {f}"] if f else []) + ([f"cond := {cond}"] if cond else []) + \
        (["set := true"] if c["name"]["en"] in ONE_TRIBUTE_SET else [])
    k = "oneTribute := some { " + ", ".join(fields) + " }" if fields else "oneTribute := some {}"
    zh = proc_cond_zh(cond) if cond else ""
    KEYWORD_ZH_DYN[k] = (f"{zh}的场合，" if zh else "") + f"这张卡可以把 1 只{f' `{f}` ' if f else ''}怪兽解放作上级召唤" + \
        ("（盖放也可以）" if "set := true" in fields else "")
    return (["noSpecial"] if nosp else []) + [k], " ".join(rest[1:])


PROC_COND_ZH = [
    (re.escape(".fields [{ filter := { sort := .spell (some .field) }, both := true }]"),
     lambda m: "双方场上有表侧表示的场地魔法"),
    (r"\.onlyMine (.+)", lambda m: f"自己场上的怪兽全部是表侧表示的 `{m[1]}` 怪兽（没有怪兽也可以）"),
    (r"\.graveOnly (.+)", lambda m: f"自己墓地有怪兽、都满足 `{m[1]}`"),
    (r"\.free", lambda m: ""),
    (r"\.fields \[\{ came := \.extra, foe := true \}, \{ no := true, faceDown := true \}\]",
     lambda m: "对方场上有从额外卡组特殊召唤的表侧表示的怪兽、自己场上没有怪兽"),
    (r"\.fields \[\{ filter := (\{.*\}), came := \.extra \}\]",
     lambda m: f"自己场上有从额外卡组特殊召唤的表侧表示的 `{m[1]}` 怪兽"),
    (r"\.sameRace (\d+)", lambda m: f"自己场上有 {m[1]} 只以上同种族的表侧表示怪兽"),
    (r"\.oppAtLeast (\d+)", lambda m: f"对方场上有 {m[1]} 只以上怪兽"),
    (r"\.handOnly", lambda m: "这张卡是自己唯一的手卡"),
    (r"\.noMonsters true", lambda m: "只有对方场上有怪兽"),
    (r"\.noMonsters false", lambda m: "自己场上没有怪兽"),
    (r"\.lpAtMost (\d+)", lambda m: f"自己的基本分在 {m[1]} 以下"),
    (r"\.behind", lambda m: "自己的基本分比对方少"),
    (r"\.oppNone", lambda m: "对方场上没有怪兽"),
    (r"\.oppMore 1", lambda m: "对方场上的怪兽比自己多"),
    (r"\.oppMore (\d+)", lambda m: f"对方场上的怪兽比自己多 {m[1]} 只以上"),
    (r"\.oppAtk (\d+)", lambda m: f"对方场上有攻击力 {m[1]} 以上的怪兽"),
    (r"\.grave (\{.*\}) (\d+)", lambda m: f"自己墓地有 {m[2]} 种以上卡名不同的 `{m[1]}` 怪兽"),
    (r"\.control (\{.*\}) (\d+) (true|false)",
     lambda m: ("对方场上有怪兽、" if m[3] == "true" else "") + f"自己场上有表侧表示的 `{m[1]}` 怪兽" +
     (f" {m[2]} 只以上" if m[2] != "1" else "")),
]


COUNT_ZH = {"myField": "自己的怪兽区", "oppField": "对方的怪兽区", "myGrave": "自己墓地", "oppGrave": "对方墓地",
            "myBanished": "自己除外的卡", "mySpellTraps": "自己的魔法与陷阱区", "oppSpellTraps": "对方的魔法与陷阱区"}


def proc_cond_zh(cond: str) -> str:
    """The Chinese description of a `ProcCond`."""
    if m := re.fullmatch(r"\.both \(\.control (\{.+\}) 1 false\) \(\.onlyMine \1\)", cond):
        return f"自己场上有怪兽，而且全部是表侧表示的 `{m[1]}` 怪兽"
    m = re.match(r"\.(both|either) \(", cond)
    if m:
        # the first argument ends at its closing parenthesis
        i, depth = m.end(), 1
        while depth:
            depth += {"(": 1, ")": -1}.get(cond[i], 0)
            i += 1
        return proc_cond_zh(cond[m.end():i - 1]) + ("、而且" if m[1] == "both" else "、或者") + proc_cond_zh(cond[i + 2:-1])
    m = re.fullmatch(r"\.count \{ f := (\{.*?\}), ((?:\w+ := true(?:, )?)+) \} (\d+)(?: \(some (\d+)\))?", cond)
    if m:
        keys = re.findall(r"(\w+) := true", m[2])
        down = "（里侧表示的也算" + ("，不算场地区域" if "noField" in keys else "") + "）" if "faceDown" in keys else ""
        what = "里的卡" if m[1] == NO_CARD else f"里的 `{m[1]}` 卡" if m[1] != "{}" else "里表侧表示的怪兽"
        num = f"正好 {m[3]} 张" if m[3] == m[4] else f"不超过 {m[4]} 张" if m[4] else f" {m[3]} 张以上"
        return "、".join(COUNT_ZH[k] for k in keys if k in COUNT_ZH) + what + down + \
            ("一张都没有" if m[4] == "0" else f"有{num}")
    return next(f(m) for pat, f in PROC_COND_ZH for m in [re.fullmatch(pat, cond)] if m)


def proc_made_zh(made: str) -> str:
    """The Chinese description of a `ProcMade`."""
    if m := re.fullmatch(r"\.level (\d+)", made):
        return f"等级变成 {m[1]} 星"
    m = re.fullmatch(r"\.atk(Up|To) (?:(\.atk)|\(\.(each|level) (\d+)\))", made)
    what = "原本攻击力的合计" if m[2] else "的数量×" + m[4] if m[3] == "each" else "原本等级的合计×" + m[4]
    return f"攻击力{'上升' if m[1] == 'Up' else '变成'}作为代价的怪兽{what}"


def proc_zh(k: str) -> str:
    """The Chinese description of a `proc := some { ... }` from `proc_of`."""
    parts = []
    cond = re.search(r"cond := (.*?)(?:, cost := |, pos := |, made := |, once := |, oath := | \}$)", k)
    if cond:
        parts.append(proc_cond_zh(cond[1]))
    cost = re.search(r"cost := (\.discard|\.(?:tribute|send) \{.*?\}|\.banish \[.*?\])"
                     r"(?:, pos := |, made := |, once := |, oath := | \}$)", k)
    pay = re.search(r"cost := \.pay \((.*?)\)(?: \[(.*?)\])?(?:, pos := |, made := |, once := |, oath := | \}$)", k)
    if pay:
        parts.append((pick_zh(pay[1]) if pay[1].startswith(".pick") else ign_cost_zh(pay[1]))
                     + (f"，正好是 `{pay[2]}`" if pay[2] else ""))
    elif cost and cost[1].startswith(".banish"):
        parts.append(f"从自己墓地除外 `{cost[1].removeprefix('.banish ')}`")
    elif cost and cost[1].startswith(".send"):
        parts.append(f"把对方场上 1 张表侧表示的 `{cost[1].removeprefix('.send ')}` 送去墓地")
    elif cost:
        parts.append("丢弃 1 张手卡" if cost[1] == ".discard" else f"解放 1 只 `{cost[1].removeprefix('.tribute ')}` 怪兽")
    made = re.search(r"made := (.*?)(?:, once := |, oath := | \}$)", k)
    if made:
        parts.append(proc_made_zh(made[1]))
    pos = re.search(r"pos := some \.(attack|defense)", k)
    if pos:
        parts.append({"attack": "只能表侧攻击表示", "defense": "只能表侧守备表示"}[pos[1]])
    if "once := true" in k:
        parts.append("1 回合 1 次")
    oath = re.search(r"oath := \{ (.*) \} \}$", k)
    if oath:
        o = tuple(x for x in re.findall(r"(\w+) := (some \{.*?\}|true)(?=, |$)", oath[1]))
        parts.append("之后这回合自己" + oath_zh(o))
    return "召唤规则的特殊召唤（" + "，".join(parts) + "）"


RITUAL_REMINDER = (r'(?:You can Ritual Summon this card with "[^"]+"\.|This (?:card|monster) can only be Ritual Summoned '
                   r'with the Ritual Spell Card, "[^"]+"\.(?: You must also offer monsters whose total Level Stars equal '
                   r'\d+ or more as a Tribute from the field or your hand\.)?)')


# "During your Main Phase, except the turn this card was sent to the GY: You can banish this card from your GY, then
# target 1 face-up Spell/Trap on the field; destroy it." (Galaxy Cyclone) and the like at the end of a card's text: an
# effect activated in the GY by banishing the card itself as its cost (`GraveFx`, `Action.activateGrave`; ygopro's
# `aux.bfgcost`, or a cost that banishes it and then discards: Luna Light Perfume). Without a timing it is an ignition
# effect (EFFECT_TYPE_IGNITION in LOCATION_GRAVE: Mezuki, The Phantom Knights of Silent Boots), and so is "During your
# Main Phase"; "During your turn" (Skill Successor) and "During either player's turn" are quick effects
# (EFFECT_TYPE_QUICK_O, `Trigger.free`; `GraveFx.myTurn` for the turn player's). "except the turn this card was sent to
# the GY" is `aux.exccon` (`GraveFx.notFresh`: only a card that was in the GY when the turn began, `Card.old`), and a
# closing "You can only use this effect of "<this card>" once per turn." is `GraveFx.once` (SetCountLimit(1, code) on
# this effect alone). The rest after "then" (or after ";") must be a Normal Spell's text (`SPELL_TEMPLATES`) whose
# effect does not use the card itself (GRAVE_EFFECTS: it has been banished, `Link.card` is `none`), with no cost but
# discarding cards (`Cost.graveOk`). The rest of the card's text is classified as if the sentence were not there; a
# card that also has "You can only activate 1 "<this card>" per turn." (`Card.once`) is left out, since its name lock
# (`Player.locked`) would also stop the GY effect, which ygopro counts apart (EFFECT_COUNT_CODE_OATH). Other conditions
# and costs: GRAVE_IF, GRAVE_PAY below.
GRAVE_RE = (r"(?:^|(?<=\. ))(?:(?P<when>During your Main Phase|During your turn|During either player's turn|"
            r"When an opponent's monster declares an attack|During your opponent's turn|"
            r"If you have an? (?P<have>\"[^\"]+\") monster in your (?:GY|Graveyard))"
            r"(?P<fresh>, except the turn this card was sent to the (?:GY|Graveyard))?: )?"
            r"You can banish this card from your (?:GY|Graveyard)(?P<sep>, then |; | and send 1 (?P<sent>\"[^\"]+\") "
            r"monster from your hand to the (?:GY|Graveyard); )(?P<body>.+?)"
            r'(?: You can only use this effect of "(?P<once>[^"]+)" once per turn\.)?')
GRAVE_WHEN = {None: (".main", False), "During your Main Phase": (".main", False), "During your turn": (".free", True),
              "During either player's turn": (".free", False),
              "When an opponent's monster declares an attack": ("(.attack false)", False),
              "During your opponent's turn": (".free", False)}
GRAVE_EFFECTS = (".noAttacks ", ".relief ", ".jam ", ".destroyCard ", ".recover ", ".graves ", ".search ", ".dump ",
                 ".reborn ", ".pump ", ".ward ", ".draw ", ".summonCard ", ".raise ", ".repos ", ".fusion ",
                 ".fromExtra ", ".more ")
# Quick effects in the GY at a time of the opponent's turn (`GraveFx.trigger`): Electromagnetic Turtle
GRAVE_TIMES = {"During your opponent's Battle Phase (Quick Effect)": "(.foeTurn true)"}


def gy_who(what: str, exc: str | None = None) -> str:
    """The `CardFilter` of the cards `what` of a GY effect ("\"Heroic\" card", "Fiend monster with 2000 or less ATK",
    "\"Speedroid\" Tuner"), except the card named `exc`."""
    if m := re.fullmatch(r'"([^"]+)"', what):
        f = name_filter(m[1])
    elif m := re.fullmatch(rf"({RACE_RE}|{ATTR_RE}) monster with (\d+) or less ATK", what):
        f = card_filter(m[1], maxAtk=f"some {m[2]}")
    elif m := re.fullmatch(r'("[^"]+") Tuner', what):
        f = card_filter(m[1], only="some .tuner")
    elif m := re.fullmatch(r'("[^"]+") card or "Forbidden" Quick-Play Spell', what):
        # Darklord Djehuty: every "Forbidden" card is a Quick-Play Spell
        f = card_filter(f'{m[1]} or "Forbidden"', sort=".any")
    else:
        f = cost_filter(what)
    return f.removesuffix(" }") + f", except := [{name_zh(exc)}] }}" if exc else f


# The effects of GY effects that no Normal Spell has: Phantom Beast Thunder-Pegasus (EVENT_ATTACK_ANNOUNCE, the attacker
# controlled by the opponent; at resolution only `tc:IsRelateToEffect(e)`)
GRAVE_TEMPLATES = [
    (r"End the Battle Phase\.", lambda m: ".noAttacks true"),
    (r'Target 1 "([^"]+)" monster you control; that monster you control cannot be destroyed by battle this turn\.',
     lambda m: ".ward (.one " + series_monsters(m[1]).removesuffix(" }") + ", side := some .mine } false) "
     "[{ battle := true }]"),
    # Xyz Agent, Galaxy-Eyes Cloudragon, Lyrilusc - Celestine Wagtail: this card in the GY (`GraveFx.stay`)
    (STACK_ME, lambda m: stack(m, ".grave")),
    # Overlay Eater: the material and the monster are both chosen on resolution (`Whose.free`)
    ("Take " + STEAL + r"an Xyz Monster you control as Xyz Material\.",
     lambda m: ".more (.stack { f := { side := some .mine, type := some .xyz }, what := .steal, on := .free })"),
    # Starry Knight Rayel
    (rf'Target 1 ("[^"]+") monster in your (?:GY|Graveyard), except "([^"]+)"; Special Summon it\.',
     lambda m: f".reborn true {card_filter(m[1], **{'except': '[' + name_zh(m[2]) + ']'})}"),
    # Heraldic Beast Unicorn, Hibernation Dragon, Rank-Up-Magic Skip Force
    (rf"Target 1 ({RACE_RE}|{ATTR_RE}|{ATTR_RE} {RACE_RE}|\"[^\"]+\") (Fusion|Synchro|Xyz|Link) Monster in your "
     rf"(?:GY|Graveyard); Special Summon it{NEGATED}?\.",
     lambda m: f".reborn true {card_filter(m[1], how='some .' + m[2].lower())}" + (" false true" if m["neg"] else "")),
    # Lefty Driver
    (r'Add 1 "([^"]+)" from your Deck to your hand\.',
     lambda m: f'.search {{ name := some {name_zh(m[1])} }} false false'),
    # Interceptomato (effect damage only)
    (r"This turn, any effect damage you take becomes 0 \(this is a Quick Effect\)\.",
     lambda m: ".relief { hurt := some { battle := false } }"),
    # Holding Legs: EFFECT_CANNOT_TRIGGER on the card (still face-down at resolution) for this turn and the next
    (r"Target 1 Set Spell/Trap your opponent controls; it cannot be activated until the end of the next turn\.",
     lambda m: f".jam [{JAM_FOE}]"),
    # Heroic Envoy, Marincess Pascalus, Darklord Djehuty, Heraldic Beast Aberconway
    (r"Target 1 ([^;]+) in your (?:GY|Graveyard); add (?:it|that target) to your hand\.",
     lambda m: f".recover {gy_who(m[1])}"),
    # Ghost Sleeper, the Underworld Princess
    (r"Target 1 of your banished ([^;]+); add it to your hand\.", lambda m: f".recover {gy_who(m[1])} .banished"),
    # Magnet Conversion
    (r"Target 1 of your banished ([^;]+ monsters); Special Summon it\.",
     lambda m: f".reborn true {cost_filter(m[1])} (pile := .banished)"),
    # Stygian Street Patrol, Speedroid Den-Den Daiko Duke, Evil HERO Sinister Necrom, Destiny HERO - Malicious, Orcust
    # Brass Bombard, Orcust Harp Horror
    (r'Special Summon 1 ([^;,]+?) from your (hand|Deck|hand or Deck|hand or GY)(?:, except "([^"]+)")?\.',
     lambda m: f".summonCard {SUMMON_SRC[m[2]][0]} {gy_who(m[1], m[3])} none"),
    # Rose Lover (EFFECT_IMMUNE_EFFECT on the monster, `SummonFrom.immune`)
    (r"Special Summon 1 ([^;,]+?) from your hand, and if you do, it is unaffected by (your opponent's Trap effects) "
     r"this turn\.",
     lambda m: f".summonCard {{ fromHand := true, immune := some {immune_rec(m[2])} }} {gy_who(m[1])} none"),
    # Drytron Eclipse, The Terminus of the Burning Abyss
    (r'Target 1 "([^"]+)" monster (you control|on the field); it gains (\d+) ATK( and DEF)? until the end of your '
     r"opponent's (?:next )?turn\.",
     lambda m: ".pump { f := " + (series_monsters(m[1]).removesuffix(" }") + ", side := some .mine }"
                                  if m[2] == "you control" else series_monsters(m[1]))
     + f", n := {m[3]}" + (", dfn := true" if m[4] else "") + " }"),
    # Revival Swarm (EFFECT_INDESTRUCTABLE_BATTLE and _EFFECT on the target)
    (rf"Target 1 ({RACE_RE}) monster you control; it cannot be destroyed by battle or card effects, until the end of "
     r"the next turn\.", lambda m: f".ward (.one {lean_filter(m[1], side='some .mine')} false) {WARD_TURN}"),
    # Diamond Core of Koa'ki Meiru (EFFECT_INDESTRUCTABLE on the field: the monsters that come later too)
    (r'For the rest of this turn, "([^"]+)" monsters you control cannot be destroyed\.',
     lambda m: f".ward (.field {series_monsters(m[1])}) {WARD_TURN}"),
    # Gimmick Puppet Bisque Doll: EFFECT_CANNOT_BE_EFFECT_TARGET with `aux.tgoval` on the field, the monsters that come
    # later too
    (r'Your opponent cannot target "([^"]+)" monsters you control with card effects this turn\.',
     lambda m: f".ward (.field {series_monsters(m[1])}) [{{ target := true, foe := true }}]"),
    # A/D Changer: `Duel.ChangePosition(tc,POS_FACEUP_DEFENSE,POS_FACEDOWN_DEFENSE,POS_FACEUP_ATTACK,POS_FACEUP_ATTACK)`
    (r"Target 1 monster on the field; change its battle position\.",
     lambda m: ".repos true true { atk := true, dfn := true, down := some true }"),
    # Bujingi Boar
    (r"Target 1 face-up Attack Position monster your opponent controls; change it to face-up Defense Position\.",
     lambda m: ".repos false true { atk := true }"),
]
# Necro Defender (old wording): `Duel.IsExistingTarget(nil,tp,LOCATION_MZONE,0,1,nil)`, face-down monsters too
GRAVE_OLD = [
    (r"During your Main Phase, you can remove from play this card from your Graveyard to select 1 monster you control"
     r"\. Until your opponent's next End Phase, that monster cannot be destroyed by battle, and you take no Battle "
     r"Damage from battles involving it\.",
     f".ward (.one {{ faceDown := true, side := some .mine }} false) {CALM_WARD}"),
    # Shield Warrior: `Duel.GetAttacker()` or `Duel.GetAttackTarget()` of the player, in a direct attack too
    (r"During damage calculation, in either player's turn: You can banish this card from your Graveyard; monsters you "
     r"control cannot be destroyed by this battle\.",
     (brawl(True, "{}", foe=False), fight(safe=True))),
]


# The other wordings of a GY effect: "<condition>: You can <cost><effect>" (`grave_more`). The conditions (GRAVE_IF) are
# checked when the effect is activated, before the cost (`GraveFx.cond`, `State.graveCond`; the scripts' SetCondition),
# seen from the player who activates it.
GY_RE = r"(?:GY|Graveyard)"
GRAVE_FRESH = rf", except the turn (?:it|this card) was sent (?:there|to the {GY_RE})"
GRAVE_IF = [
    # Haunted Shrine
    (r"If you control no monsters", lambda m: ".noMonsters false"),
    # Heroic Envoy
    (r"If your LP are (\d+) or less", lambda m: f".lpAtMost {m[1]}"),
    # Bujingi Quilin, Bujingi Centipede, Bujingi Boar, Darklord Djehuty (face-up monsters)
    (rf'If you control an? ((?:{ATTR_RE} )?(?:{RACES_RE} ?)?(?:"[^"]+" )?)(Fusion|Synchro|Xyz|Link)? ?[Mm]onster',
     lambda m: f".control {strict_filter(m[1], **({'how': f'some .{m[2].lower()}'} if m[2] else {}))} 1 false"),
    # Hibernation Dragon
    (r"While you control no (Fusion|Synchro|Xyz|Link) Monsters",
     lambda m: count_cond(f"{{ how := some .{m[1].lower()} }}", "myField", 0, 0)),
    # Laval Lakeside Lady (`GetClassCount(Card.GetCode)`)
    (rf'If this card is in your {GY_RE} and you have (\d+) or more ("[^"]+") monsters with different names in your '
     rf"{GY_RE}", lambda m: f".grave {strict_filter(m[2])} {m[1]}"),
    (rf"(?:(?:During your Main Phase, i|I)f this card is in (?:your|the) {GY_RE}|During your Main Phase)",
     lambda m: None),
]
# What is paid (`Cost`, other `GraveFx` fields; `other`: the name of the card itself). Either the card banishes itself,
# maybe with another cost, or it stays in the GY and only another cost is paid (`GraveFx.stay`).
GRAVE_PAY = [
    (rf"banish (?:it|this card)(?: from your {GY_RE})?(?:; |, then )", lambda m: (None, {})),
    # Ghost Sleeper, the Underworld Princess
    (rf"banish this card(?: from your {GY_RE})? and discard (\d+) cards?, then ", lambda m: (f".discard {m[1]}", {})),
    # The Phantom Knights of Fragile Armor (`Duel.DiscardHand` without REASON_DISCARD)
    (rf'banish this card from your {GY_RE} and send 1 ("[^"]+") card from your hand to the {GY_RE}; ',
     lambda m: (f".discard 1 {strict_filter(m[1], sort='.any')}", {"send": True})),
    # Laval Lakeside Lady
    (rf'banish this card and 1 other ("[^"]+") monster from your {GY_RE} to ',
     lambda m: (f".banishGY 1 {strict_filter(m[1])}", {})),
    # Rank-Up-Magic Raid Force (a card in the hand), Rank-Up-Magic Skip Force
    (rf'banish this card from your {GY_RE} and 1 ("[^"]+") card from your hand, then ',
     lambda m: (f".banish 1 {strict_filter(m[1], sort='.any')}", {})),
    (rf'banish this card and 1 ("[^"]+") monster from your {GY_RE}, then ',
     lambda m: (f".banishGY 1 {strict_filter(m[1])}", {})),
    # Heraldic Beast Aberconway
    (rf'banish 1 other "(?P<other>[^"]+)" from your {GY_RE}, then ',
     lambda m: (f".banishGY 1 {name_filter(m['other'])}", {"stay": True})),
    # Divine Sword - Phoenix Blade, Gem-Knight Fusion, Beetrooper Landing
    (rf"banish (\d+) ([^;,]+?) from your {GY_RE}; ",
     lambda m: (f".banishGY {m[1]} {cost_filter(m[2])}", {"stay": True})),
    # Destruction Swordsman Fusion (`Duel.DiscardHand` without REASON_DISCARD)
    (rf"send (\d+) cards? from your hand to the {GY_RE}; (?=add this card to your hand)",
     lambda m: (f".discard {m[1]}", {"send": True, "stay": True})),
    # Xyz Agent: no cost, the effect attaches the card itself
    (r"(?=target 1 [^;]+; attach this card )", lambda m: (None, {"stay": True})),
    # Metalfoes Fusion: no cost, the effect shuffles the card itself (`Effect.selfRef`)
    (r"(?=shuffle it into the Deck, then draw \d+ cards?\.)", lambda m: (None, {"stay": True})),
    # Volcanic Shell
    (r"pay (\d+) (?:LP|Life Points); ", lambda m: (f".payLP {m[1]}", {"stay": True})),
    # Adamancipator Mates
    (r"place (\d+) cards? from your hand on top of the Deck; ",
     lambda m: (f".bottom {m[1]} {NO_CARD} (top := true)", {"stay": True})),
    # Fabled Kushano
    (rf'discard (\d+) ([^;,]+?) to the {GY_RE}, except "(?P<other>[^"]+)"; ',
     lambda m: (f".discard {m[1]} {gy_who(m[2], m['other'])}", {"stay": True})),
]


def grave_more(c: dict, text: str) -> tuple[str, dict | None]:
    """`grave_of` for the conditions of GRAVE_IF and the costs of GRAVE_PAY. How often it can be used: "this effect" or
    "the effect" once per turn is `GraveFx.once`; "each effect" is that too, and for a Spell or Trap the activation of
    the card is counted apart (`Card.once`, `GraveFx.apart`); "only 1 effect per turn, and only once that turn" is
    `GraveFx.share` (one SetCountLimit code for the card and the effect)."""
    en, st = c["name"]["en"], c["cardType"] != "Monster"
    for end, fields in ((f' You can only use this effect of "{en}" once per turn.', {"once": True}),
                        (f' You can only use the effect of "{en}" once per turn.', {"once": True}),
                        (f' You can only use each effect of "{en}" once per turn.', {"once": True, "apart": st}),
                        (f' You can only use this effect of "{en}" once per Duel.', {"once": True}),
                        (f' You can only use the effect of "{en}" once per Duel.', {"once": True}),
                        (f' You can only use 1 "{en}" effect per turn, and only once that turn.', {"share": True}),
                        (" (Once per turn.)", {"each": True}),
                        ("", {})):
        if text.endswith(end):
            break
    if fields.get("share") and not st:
        return text, None
    last = sentences(text.removesuffix(end))[-1]
    rest = text.removesuffix(end).removesuffix(last).strip()
    m = re.fullmatch(rf"(?:(?P<if>[^:;]+?)(?P<fresh>{GRAVE_FRESH})?: )?You can (?P<do>.+)", last)
    if not m:
        return text, None
    if m["if"] and not m["fresh"] and re.search(r"\b[Ww]hen .*\bactivate", m["if"]):
        # "When a card or effect is activated that targets a "Bujin" monster you control": Bujingi Hare's kin
        fx = chain_grave(m["if"], m["do"]) | fields
        if fields.get("apart") or fields.get("share"):
            return text, None
        if rest and end.startswith(" You can only use each effect"):
            rest += f' You can only use this effect of "{en}" once per turn.'
        return rest, fx
    cond, time = None, GRAVE_TIMES.get(m["if"])
    if m["if"] and not time:
        for pat, make in GRAVE_IF:
            if x := re.fullmatch(pat, m["if"]):
                cond = make(x)
                break
        else:
            return text, None
    for pat, make in GRAVE_PAY:
        if x := re.match(pat, m["do"]):
            break
    else:
        return text, None
    if x.groupdict().get("other", en) != en:
        return text, None
    cost, more = make(x)
    body = m["do"][x.end():]
    body, half = body[0].upper() + body[1:], None
    if more.get("stay") and body == "Add this card to your hand.":
        # `Duel.SendtoHand(e:GetHandler())`: the card itself, no target (`GraveFx.me`)
        effect, more = f".recover {NO_CARD}", more | {"me": True}
    elif cost is None and more.get("stay") and (y := re.fullmatch(r"Shuffle it(, then draw \d+ cards?)\.", body.replace(
            " into the Deck", ""))):
        half = follow_of(f"Shuffle it into the Deck{y[1]}.")[1]
        effect, more = f".graves {{ fs := [({NO_CARD}, 1)], to := .deck }}", more | {"me": True}
    elif more.get("stay") and not m["if"] and "other" not in x.groupdict():
        # "You can banish 1 Machine monster from your GY; add 1 "Outrigger Extension" from your Deck to your hand.":
        # nothing says that the card itself is in the GY, an ignition effect on the field (Infinitrack Crab Crane)
        return text, None
    else:
        r = match_template(GRAVE_TEMPLATES, body) or match_template(SPELL_TEMPLATES, body)
        if r is None:
            body, half = follow_of(body)
            r = match_template(GRAVE_TEMPLATES, body) or match_template(SPELL_TEMPLATES, body) if half else None
        if r is None or isinstance(r, dict) or as_tuple(r)[1:] not in ((), (None,)):
            return text, None
        effect = as_tuple(r)[0]
        if not effect.startswith(GRAVE_EFFECTS):
            return text, None
    # The scripts of the Traps register a quick effect (EVENT_FREE_CHAIN), but not after "During your Main Phase"
    quick = c["cardType"] == "Trap" and not (m["if"] or "").startswith("During")
    fx = {"trigger": time or (".free" if quick else ".main"), "effect": effect, "cost": cost,
          "notFresh": bool(m["fresh"]),
          "once": False, "myTurn": False, "cond": cond} | more | fields
    if half:
        fx["follow"] = lean_follow(half, effect)
    if not rest:
        return "", fx
    if fields.get("apart") or fields.get("share"):
        rest += f' You can only activate 1 "{en}" per turn.'
    elif end.startswith(" You can only use each effect"):
        rest += f' You can only use this effect of "{en}" once per turn.'
    return rest, fx


def grave_of(c: dict, text: str) -> tuple[str, dict | None]:
    """The text `text` of `c` without a closing GY effect (GRAVE_RE, `grave_more`), and the `GraveFx` (as a dict) if it
    had one."""
    # "You can only activate 1 "X" per turn." behind the GY effect is about the card itself (Infernity Paranoia)
    act = f' You can only activate 1 "{c["name"]["en"]}" per turn.'
    if text.endswith(act) and c["cardType"] != "Monster" and "banish this card from your GY" in text:
        rest, fx = grave_of(c, text.removesuffix(act))
        return (rest + act, dict(fx, act=True)) if fx else (text, None)
    rest, fx = grave_plain(c, text)
    if fx or not re.search(r"\b(?:GY|Graveyard)\b", text):
        return rest, fx
    try:
        return grave_more(c, text)
    except Unsupported:
        return text, None


def grave_plain(c: dict, text: str) -> tuple[str, dict | None]:
    """`grave_of` for the wordings of GRAVE_RE and GRAVE_OLD."""
    for r, fx in GRAVE_OLD:
        if m := re.search(r + "$", text):
            when, fx = fx if isinstance(fx, tuple) else (".main", fx)
            return text[:m.start()].strip(), {"trigger": when, "effect": fx, "cost": None, "notFresh": False,
                                              "once": False, "myTurn": False}
    m = re.search(GRAVE_RE + "$", text)
    # "You can only use each effect of "X" once per turn." (a monster): as in `rise_of`. Starry Knight Rayel
    each = f' You can only use each effect of "{c["name"]["en"]}" once per turn.'
    if c["cardType"] == "Monster" and text.endswith(each):
        this = each.replace("each effect", "this effect")
        rest, fx = grave_plain(c, text.removesuffix(each) + this)
        return (rest + this if rest else rest, fx) if fx and fx["once"] else (text, None)
    if not m or (m["once"] and m["once"] != c["name"]["en"]):
        return text, None
    body = m["body"][0].upper() + m["body"][1:]
    r = match_template(GRAVE_TEMPLATES, body) or match_template(SPELL_TEMPLATES, body)
    if r is None or isinstance(r, dict):
        return text, None
    t = as_tuple(r)
    cost = t[1] if len(t) > 1 else None
    if not t[0].startswith(GRAVE_EFFECTS) or (cost and not cost.startswith(".discard")) or send_cost(body, cost) \
            or (cost and m["sep"] != ", then "):
        return text, None
    # "If you have a "Raidraptor" monster in your GY" (`GraveFx.ifGrave`, a quick effect in the script), "and send 1
    # "Bujin" monster from your hand to the GY" (a cost, not a discard: `GraveFx.send`)
    trigger, my_turn = (".free", False) if m["have"] else GRAVE_WHEN[m["when"]]
    if t[0].startswith(".fromExtra "):  # Noble Arms - Excaliburn's "During your turn": EFFECT_TYPE_IGNITION
        trigger, my_turn = ".main", False
    if m["sent"]:
        cost = f".discard 1 {strict_filter(m['sent'])}"
    return text[:m.start()].strip(), {"trigger": trigger, "effect": t[0], "cost": cost, "notFresh": bool(m["fresh"]),
                                      "once": bool(m["once"]), "myTurn": my_turn, "send": bool(m["sent"]),
                                      "oppTurn": m["when"] == "During your opponent's turn",
                                      "ifGrave": strict_filter(m["have"]) if m["have"] else None}


def grave_lock(g: dict) -> bool:
    """Whether the activation of a Spell or Trap with the GY effect `g` is once per turn too (`Card.once`)."""
    return bool(g.get("apart") or g.get("share") or g.get("act"))


def grave_row(c: dict) -> dict | None:
    """The GY effect (GRAVE_RE) of a card the model covers, if it has one."""
    THIS_CARD[0] = c["name"]["en"]
    return grave_of(c, drop_need(c).get("text", {}).get("en", ""))[1]


def lean_grave(g: dict) -> str:
    """The `GraveFx` as a Lean structure instance."""
    return ("{ " + (f'trigger := {g["trigger"]}, ' if g["trigger"] != ".main" else "") + f'effect := {g["effect"]}'
            + (f', cost := {g["cost"]}' if g["cost"] else "") + (f', cond := {g["cond"]}' if g.get("cond") else "")
            + "".join(f", {k} := true" for k in ("notFresh", "once", "each", "myTurn", "oppTurn", "send", "stay", "me",
                                                 "share", "apart") if g.get(k))
            + (f', ifGrave := some {g["ifGrave"]}' if g.get("ifGrave") else "") + follow_field(g) + " }")


def grave_zh(g: dict) -> str:
    """When the GY effect `g` can be activated, for COVERAGE.md."""
    when = "自己的主要阶段（起动效果）" if g["trigger"] == ".main" else \
        trigger_zh(g["trigger"]) + "（诱发即时效果）" if g["trigger"] in CHAINING_ZH | BRAWL_ZH else \
        "对方怪兽宣言攻击时（诱发即时效果）" if g["trigger"] == "(.attack false)" else \
        "自己的回合（诱发即时效果）" if g["myTurn"] else "对方的回合（诱发即时效果）" if g.get("oppTurn") else \
        "双方的回合（诱发即时效果）"
    have = f'自己墓地有 `{g["ifGrave"]}` 怪兽' if g.get("ifGrave") else ""
    cond = proc_cond_zh(g["cond"]) if g.get("cond") else ""
    return "、".join(x for x in (when, have, cond, "这张卡送去墓地的回合不能发动" if g["notFresh"] else "",
                                 "这张卡不除外，留在墓地" if g.get("stay") else "", "1 回合 1 次" if g["once"] else "",
                                 "这张卡 1 回合 1 次" if g.get("each") else "",
                                 "和卡的发动合起来 1 回合 1 次" if g.get("share") else "") if x)


# A Spell or Trap whose text ends with an effect that activates when it leaves the field (`Card.leaveFx`, `LeaveFx`,
# `Card.leaveFires`): "When/If this card is sent from the field to the GY:" (EVENT_TO_GRAVE with
# `IsPreviousLocation(LOCATION_ONFIELD)`: Black Pendant, Fuhma Shuriken, Magic Formula), "If this face-up card is sent
# from the field to the GY:" (also `IsPreviousPosition(POS_FACEUP)`, `LeaveFx.faceUp`: Vylon Material) or "When this
# card is destroyed and sent to the GY:" (`IsReason(REASON_DESTROY)` only, `LeaveFx.destroyed`: Ancient Gear Tank),
# then one effect of TRIG_DOES, which a Spell or Trap's controller activates. "You can" is optional, only after "If":
# a "When ...: You can" effect could miss the timing, which `LeaveFx` does not have. The rest of the text is classified
# as if the sentence were not there; it must put the card on the field with no effect on activation or attach it
# (`.nothing`, `.attach`), with no hard once per turn (`Card.once`) and no GY effect (`GraveFx`).
LEAVE_RE = (r"(?:^|(?<=\. ))(?P<wi>When|If) this (?P<fu>face-up )?card is (?:(?P<ds>destroyed and sent)|sent from the "
            r"field) to the (?:GY|Graveyard): (?P<body>.+)")


def leave_of(text: str) -> tuple[str, dict | None]:
    """The text `text` without a closing leave-the-field effect (LEAVE_RE), and the `LeaveFx` (as a dict) if it had
    one."""
    m = re.search(LEAVE_RE + "$", text)
    if not m:
        return text, None
    body, half = follow_of(m["body"])
    for pat, make in TRIG_DOES:
        d = re.fullmatch(pat, body)
        if d:
            break
    else:
        return text, None
    optional = d["opt"].lower().startswith("you can")
    if optional and m["wi"] == "When":
        return text, None
    try:
        effect = make(d)
        follow = {"follow": lean_follow(half, effect)} if half else {}
    except Unsupported:
        return text, None
    return text[:m.start()].strip(), {"effect": effect, "optional": optional, "destroyed": bool(m["ds"]),
                                      "faceUp": bool(m["fu"])} | follow


def leave_row(c: dict) -> dict | None:
    """The leave-the-field effect (LEAVE_RE) of a card the model covers, if it has one."""
    return leave_of(c.get("text", {}).get("en", ""))[1]


def lean_leave(f: dict) -> str:
    """The `LeaveFx` as a Lean structure instance."""
    return "{ effect := " + f["effect"] + "".join(f", {k} := true" for k in ("optional", "destroyed", "faceUp")
                                                    if f[k]) + follow_field(f) + " }"


def leave_zh(f: dict) -> str:
    """When the leave-the-field effect `f` activates, for COVERAGE.md."""
    return ("表侧表示的这张卡" if f["faceUp"] else "这张卡") + ("被破坏送去墓地时" if f["destroyed"] else "从场上送去墓地时")


def with_leave(r: dict | None, lfx: dict) -> dict | None:
    """The classification `r` of the rest of a card's text with the leave-the-field effect `lfx` (LEAVE_RE), or None if
    the rest does not keep the card on the field quietly."""
    if r is None or r.get("once") or r.get("grave") or r.get("alt") or r.get("cost") \
            or not (r["effect"] == ".nothing" or r["effect"].startswith(".attach ")):
        return None
    return dict(r, leave=lfx)


# The effects that a face-up Continuous Spell, Field Spell or Continuous Trap has on the field and that its controller
# activates (`Card.fieldFx`, `FieldFx`): "Once per turn: You can ...", "You can ... You can only use this effect of "X"
# once per turn." Those of a Spell are ignition effects (`Trigger.main`: EFFECT_TYPE_IGNITION with LOCATION_SZONE or
# LOCATION_FZONE), those of a Continuous Trap are quick effects (`Trigger.free`: EFFECT_TYPE_QUICK_O with
# EVENT_FREE_CHAIN). FIELD_FX_RE is the first sentence, FIELD_FX_TAIL what a sentence right after it says about it.
FIELD_FX_RE = (r"(?:(?P<once>Once per turn)"
               r"(?P<when>, during (?:the|your) Main Phase(?: or your opponent's Battle Phase)?)?"
               r"(?:, if (?P<cond>[^:]+?))?(?:: You|, you) can "
               r"|(?:During your Main Phase: )?You can (?!only))(?P<body>.+)")
FIELD_TIMES = {"": None, ", during the Main Phase": ".main",
               ", during your Main Phase or your opponent's Battle Phase": ".mainOrFoeBattle"}
FIELD_FX_TAIL = {
    'You can only use this effect of "%s" once per turn.': ("nameOnce",),
    'You can only activate this effect of "%s" once per Chain.': ("chainOnce",),
    # Call of the Mummy, Valhalla, Hall of the Fallen: `GetFieldGroupCount(tp,LOCATION_MZONE,0)` in the target
    # (`chk==0`) and again in the operation
    "You must control no monsters to activate and to resolve this effect.": ("noMonsters", "still"),
}
# "if your opponent controls a monster and you control no monsters": Herculean Power's script checks it again at
# resolution (`FieldFx.still`), Teleport's does not
FIELD_ALONE = "your opponent controls a monster and you control no monsters"
FIELD_STILL = ("Herculean Power",)
# Old texts with no limit on how often: the cost, then "to ..."
FIELD_FX_OLD = r"(?:Tribute|Discard) \d+ .+ to inflict \d+ points of damage to your opponent's Life Points\."
THEN = r"(?:; |, then | to )"
FIELD_COSTS = [
    (PICK_COST + THEN, pick_cost),
    (r"Discard (\d+) (.+?)(?: Card from your hand)?" + THEN, lambda m: field_hand(m[1], m[2])),
    (r"Send (\d+) (.+?) from your hand to the (?:GY|Graveyard)" + THEN, lambda m: field_hand(m[1], m[2])),
    (r"Banish (?:a total of )?(\d+) (.+?) from your (?:GY|Graveyard)" + THEN,
     lambda m: f".banishGY {m[1]} {cost_filter(m[2].replace(' and/or ', ' or '))}"),
    (r"Tribute (\d+) (.+?)(?: you control| on your side of the field)?" + THEN, lambda m: spell_tribute(m[1], m[2])),
    (r"Pay (\d+) (?:LP|Life Points)" + THEN, lambda m: f".payLP {m[1]}"),
]
FIELD_DOES = [
    # the three "Sealing Ceremony" traps
    (r"Target 1 " + GRAVE_WHAT + r" in your opponent's (?:GY|Graveyard); banish that target\.",
     lambda m: f".banishGrave {grave_filter(m[1])}"),
    (r"Target up to (\d+) cards in the opponent's (?:GY|Graveyard); banish those targets\.",
     lambda m: f".graves {{ fs := [({{ sort := .any }}, {m[1]})], up := true, side := some .opp, to := .banish }}"),
    # Core Transport Unit
    (r'Add 1 "([^"]+)" from your Deck to your hand\.', lambda m: f".search {name_filter(m[1])} false false"),
    # Ocean of Regeneration (it is destroyed during the End Phase): `c:IsAttackBelow(1000)` of a card in the GY
    (rf"Target 1 ({ATTR_RE}|{RACE_RE}) monster with (\d+) or less (ATK|DEF) in your (?:GY|Graveyard); "
     r"Special Summon it\.",
     lambda m: f".reborn true {card_filter(m[1], **stat_limit(m[2], m[3]))}"),
    # Core Overclock: `Duel.IsExistingMatchingCard(...,LOCATION_MZONE,0,1,nil)`, no target
    (r'Have all face-up ("[^"]+") monsters you control gain (\d+) ATK, until the end of this turn\.',
     lambda m: f".raise {{ f := {boost_filter(m[1])}, n := {m[2]}, need := true }}"),
]


# The trigger effects of a face-up Continuous Spell, Field Spell or Continuous Trap (`Card.fieldTrig`, `FieldTrig`): a
# time (FIELD_TRIG_WHEN, the `FieldWhen`) and an effect (FIELD_TRIG_DOES, the `TrigEffect`). The scripts:
# EFFECT_TYPE_FIELD+EFFECT_TYPE_TRIGGER_F or _TRIGGER_O with the range LOCATION_SZONE or LOCATION_FZONE, so they start
# a chain; the "each time ..." effects of old cards that do not (EFFECT_TYPE_CONTINUOUS: Spell Absorption) are not
# here. "When ...: You can" is without EFFECT_FLAG_DELAY and can miss the timing (`FieldTrig.canMiss`: Card of Safe
# Return), "If ...: You can" has it.
WATCH_EACH = r"(?P<pre>Once per turn, when|Each time|When|If)"
WATCH_WHO = rf"(?P<who>(?:Level \d+ or lower )?(?:{RACE_RE}(?:-Type)?|\"[^\"]+\")? ?)monster"
WATCH_DMG = r"(?: \(except during the Damage Step\))?"
FIELD_TRIG_WHEN = [
    # Cyber Summon Blaster ("while this card is already face-up": the card must be there before the Summon, which the
    # script does not say but the core does, `STATUS_EFFECT_ENABLED`), Everliving Underworld Cannon, Wattcannon
    (rf"{WATCH_EACH} an? {WATCH_WHO}(?:\(s\))? is (?P<how>Normal or Special|Normal|Special) Summoned"
     r"(?P<to> to (?:your side of the field|your field|the field))?(?:, while this card is already face-up in your "
     r"Spell & Trap Zone)?(?:: |, )",
     lambda m: watch_summon(m["how"], watch_filter(m["who"], ".mine" if "your" in (m["to"] or "") else None))),
    # Synchro and Xyz Summons by the controller (`eg:GetFirst():IsControler(tp)`): Synch Realm, Galaxy Wave
    (rf"{WATCH_EACH} you (?P<how>Synchro|Xyz) Summon(?: a Synchro Monster)?: ",
     lambda m: f".summon {{ f := {{ side := some .mine }}, hows := [.{m['how'].lower()}] }}"),
    # Card of Safe Return: `c:IsPreviousLocation(LOCATION_GRAVE) and c:IsPreviousControler(tp)`
    (rf"{WATCH_EACH} a monster\(s\) is Special Summoned from your GY{WATCH_DMG}: ",
     lambda m: ".summon { fromGrave := true }"),
    # Heritage of the Light: another face-up monster that is a Ritual, Fusion, Synchro or Xyz Monster like it
    (rf"{WATCH_EACH} a monster is Ritual, Fusion, Synchro, or Xyz Summoned, while a monster with the same card type "
     r"\(Ritual, Fusion, Synchro, or Xyz\) is on the field: ",
     lambda m: ".summon { hows := [.ritual, .fusion, .synchro, .xyz], twin := true }"),
    # Pinpoint Landing: `#eg==1`
    (rf"{WATCH_EACH} exactly 1 monster is Special Summoned, from the hand to your field{WATCH_DMG}: ",
     lambda m: ".summon { f := { side := some .mine }, fromHand := true, single := true }"),
    # Precious Cards from Beyond: also a Tribute Set (EVENT_MSET), so the monster may be face-down
    (rf"{WATCH_EACH} you Tribute Summon a monster using (?P<n>\d+) or more Tributes: ",
     lambda m: f".summon {{ normal := true, special := false, f := {{ side := some .mine, faceDown := true }}, "
               f"tributes := {m['n']} }}"),
    # Junk Sleep: `c:IsSummonPlayer(1-tp)`
    (rf"{WATCH_EACH} your opponent Normal or Special Summons a monster\(s\): ",
     lambda m: ".summon { normal := true, foe := true }"),
    # Battle damage to the opponent: Poison Fangs, Wattcine, Robbin' Zombie (`FieldWhen.damage` is about own monsters
    # only: no others damage the opponent in battle)
    (rf"{WATCH_EACH} (?:your |an? ){WATCH_WHO}(?: you control)? inflicts [Bb]attle [Dd]amage to your opponent(?:: |, )",
     lambda m: f".damage {watch_filter(m['who'])}"),
    # Battle destruction: Howl of the Wild (EVENT_BATTLE_DESTROYING), Pride of the Weak (EVENT_BATTLE_DESTROYED);
    # the own monster is still on the field in both (`IsRelateToBattle`)
    (rf"{WATCH_EACH} (?:your |an? ){WATCH_WHO}(?: you control)? destroys an opponent's monster by battle and sends it "
     r"to the (?:GY|Graveyard)(?:: |, )(?P<bare>if you have no cards in your hand, )?",
     lambda m: f".kill {watch_filter(m['who'])}"),
    # After damage calculation (EVENT_BATTLED), the attacker or the attack target: Madolche Waltz
    (rf"{WATCH_EACH} an? {WATCH_WHO} you control attacks or is attacked, after damage calculation: ",
     lambda m: f".fought {watch_filter(m['who'])}"),
    # The attack declaration (EVENT_ATTACK_ANNOUNCE), the attacker or the attack target: Reinforcement of the Army's
    # Troops
    (rf"{WATCH_EACH} an attack is declared involving your {WATCH_WHO}: ",
     lambda m: f".attack {watch_filter(m['who'])}"),
    # Astral Barrier (the effect itself wants an attack target), Double Defender
    (r"(?P<pre>If) your opponent's monster attacks a monster you control: ", lambda m: ".foeAttack"),
    (rf"{WATCH_EACH} an opponent's monster declares an attack(?: while you control (?P<dn>\d+) or more face-up Defense "
     r"Position monsters)?: ", lambda m: ".foeAttack"),
    # Insect Neglect; Hexatellarknight (EVENT_BE_BATTLE_TARGET)
    (r"(?P<pre>When) your opponent's monster declares an attack: ", lambda m: ".foeAttack"),
    (r'(?P<pre>When) an? (?P<who>"[^"]+") Xyz Monster you control is targeted for an attack: ',
     lambda m: f".targeted {boost_filter(m['who'], type='some .xyz')} none"),
]
FIELD_TRIG_DOES = [
    (r"[Ii]nflict (\d+) damage to your opponent\.", lambda m: f".damage {m[1]} 0"),
    # `Duel.GetMatchingGroupCount` again at resolution; with none of them the effect still activates (`Tally.need`)
    (r"[Ii]nflict (\d+) damage to your opponent for each (.+ monster) you control\.",
     lambda m: tally(m[1], f"face-up {m[2].removeprefix('face-up ')} you control", need=False)),
    (r"(?:You can )?[Dd]raw (\d+) cards?\.", lambda m: f".draw {m[1]}"),
    (r"gain Life Points equal to the damage inflicted\.", lambda m: ".hurtGain"),
    (r"Send the top card of their Deck to the GY\.", lambda m: ".mill 0 1"),
    (r"You can change all face-down Defense Position monsters you control to face-up Attack Position\.",
     lambda m: ".positions true false { down := some true }"),
    (rf"You can Special Summon 1 Level (\d+) or lower ({RACE_RE}) monster from your hand\.",
     lambda m: f".summonCard .hand {card_filter(m[2], minLevel='1', maxLevel=m[1])} none"),
    # `Duel.ChangeAttackTarget(nil)`: Astral Barrier; a target and `Duel.NegateAttack()`: Double Defender
    (r"You can make the attack a direct attack instead\.", lambda m: ".redirect .direct"),
    (r"You can target the attacking monster; negate that attack\.", lambda m: ".negateAttack true"),
    (r"You can negate (?:the|that) attack\.", lambda m: ".negateAttack"),
]
# The quick effects (EFFECT_TYPE_QUICK_O) that a face-up Continuous Trap has at an attack declaration: (trigger, cost,
# effect, flags of `FieldFx`). Firewall (EVENT_ATTACK_ANNOUNCE, a direct attack, no target), Lightsworn Barrier
# (EVENT_BE_BATTLE_TARGET, the attacking monster is the target; `EFFECT_COUNT_CODE_CHAIN`: once per Chain for each
# copy). Firewall's condition is `not e:GetHandler():IsStatus(STATUS_CHAINING)`: once per Chain as well, and not while
# the card itself is being activated.
FIELD_QUICK = [
    (r"When your opponent declares a direct attack: You can banish (\d) (.+?) in your (?:GY|Graveyard); negate the "
     r"attack\.",
     lambda m: ("(.attack true)", f".banishGY {m[1]} {cost_filter(m[2])}", ".negateAttack false .none false",
                {"chainSelf", "apart"})),
    (r'When an? "([^"]+)" monster you control is targeted for an attack: You can send the top (\d) cards of your Deck '
     r"to the (?:GY|Graveyard), then target the attacking monster; negate the attack\.",
     lambda m: (f"(.targeted {series_monsters(m[1])})", f".mill {m[2]}", ".negateAttack false .none", {"chainSelf"})),
]
# Sargasso the D.D. Battlefield: `Duel.SetTargetPlayer(eg:GetFirst():GetSummonPlayer())`, written as two effects, one
# for the Summons of each player
FIELD_TRIG_BOTH = r"Each time a monster is Xyz Summoned: The Summoning player takes (\d+) damage\."


def watch_filter(who: str, side: str | None = None) -> str:
    """The `MonsterFilter` of WATCH_WHO."""
    extra = {}
    if m := re.match(r"Level (\d+) or lower ", who):
        extra, who = {"minLevel": "1", "maxLevel": m[1]}, who[m.end():]
    if side:
        extra["side"] = f"some {side}"
    return boost_filter(who.strip(), **extra)


def watch_summon(how: str, f: str) -> str:
    fields = ["normal := true"] * ("Normal" in how) + ["special := false"] * (how == "Normal") + \
        [f"f := {f}"] * (f != "{}")
    return ".summon { " + ", ".join(fields) + " }"


def field_trig(x: str) -> list[dict]:
    """The trigger effects (`FieldTrig`, as dicts) of the sentence `x` of a Continuous or Field Spell or a Continuous
    Trap, also with a cost ("When ...: You can <cost>; <effect>", `FieldTrig.cost`, as in `trig_pays`)."""
    if out := field_trig_plain(x):
        return out
    for y, cost in trig_pays(x):
        out = field_trig_plain(y)
        if out and all("optional" in t["flags"] for t in out):
            return [dict(t, cost=cost) for t in out]
    return []


def field_trig_plain(x: str) -> list[dict]:
    """`field_trig` without a cost (FIELD_TRIG_WHEN with FIELD_TRIG_DOES, or FIELD_TRIG_BOTH); none if it is something
    else."""
    if m := re.fullmatch(FIELD_TRIG_BOTH, x):
        return [{"when": f".summon {{ f := {{ side := some {side} }}, hows := [.xyz] }}", "effect": e, "flags": set()}
                for side, e in ((".mine", f".damage 0 {m[1]}"), (".opp", f".damage {m[1]} 0"))]
    # A monster destroyed: Supply Squad, Backfire, Chain Ignition, Cynet Recovery (LOSS_WHEN), with the effects of
    # TRIG_DOES too. An optional one "destroyed by battle" has EFFECT_FLAG_DAMAGE_STEP (`FieldTrig.damage`).
    if m := re.match(LOSS_WHEN, x):
        body = x[m.end():]
        opt = body.startswith("You can ")
        flags = {k for k, v in (("optional", opt), ("canMiss", opt and m["pre"].lower().endswith("when")),
                                ("once", m["pre"].startswith("Once per turn")),
                                ("damage", opt and "by battle" in m["loss"])) if v}
        try:
            when, effect = loss_watch(m, THIS_CARD[0]), match_template(FIELD_TRIG_DOES + TRIG_DOES, body)
        except Unsupported:
            return []
        return [{"when": when, "effect": effect, "flags": flags}] if effect else []
    for pat, make in FIELD_TRIG_WHEN:
        if m := re.match(pat, x):
            opt = x[m.end():].startswith("You can ")
            flags = {k for k, v in (("optional", opt), ("canMiss", opt and m["pre"] == "When"),
                                    ("once", m["pre"].startswith("Once per turn")),
                                    ("noHand", m.groupdict().get("bare"))) if v}
            effect = match_template(FIELD_TRIG_DOES, x[m.end():])
            if effect and (dn := m.groupdict().get("dn")):  # only when it triggers (`FieldTrig.ifControl`)
                return [{"when": make(m), "effect": effect, "flags": flags, "ifControl":
                         (f", ifControl := [{{ filter := {{}}, count := {dn}, dfn := true }}]",
                          f"自己场上有表侧守备表示的怪兽 {dn} 只以上")}]
            return [{"when": make(m), "effect": effect, "flags": flags}] if effect else []
    return []


def field_hand(n: str, what: str) -> str:
    """The `Cost.discard` of a field effect: also a card by its name (""Iron Core of Koa'ki Meiru"")."""
    if (m := re.fullmatch(r'"([^"]+)"', what)) and m[1] in ZH_BY_EN:
        return f".discard {n} {name_filter(m[1])}"
    # Dark Contract with the Witch: ""D/D" or "Dark Contract" card", `c:IsSetCard(0xaf,0xae)`, Spells and Traps too
    if m := re.fullmatch(r'("[^"]+" or "[^"]+") card', what):
        return f".discard {n} {card_filter(m[1], sort='.any')}"
    return hand_cost(n, what)


def field_does(body: str) -> tuple[str, str | None]:
    """The `Effect` and the `Cost` of the text of a field effect: one of FIELD_COSTS and then a text of FIELD_DOES or of
    a Normal Spell without a cost (`SPELL_TEMPLATES`)."""
    body, cost = body[0].upper() + body[1:], None
    for pat, make in FIELD_COSTS:
        if m := re.match(pat, body):
            cost, body = make(m), body[m.end()].upper() + body[m.end() + 1:]
            break
    r = match_template(FIELD_DOES, body) or match_template(SPELL_TEMPLATES, body)
    if r is None or isinstance(r, dict) or (len(as_tuple(r)) > 1 and as_tuple(r)[1]):
        raise Unsupported(body)
    from_hand = (".summonCard .hand", ".summonCard { fromHand")
    if cost and cost.startswith(".discard") and as_tuple(r)[0].startswith(from_hand):
        raise Unsupported(f"a hand cost before a Special Summon from the hand: {body}")     # as in `hand_cost_spell`
    return as_tuple(r)[0], cost


def field_fx_of(c: dict, text: str) -> tuple[str, list[dict]]:
    """The text `text` of a Continuous or Field Spell or a Continuous Trap without the effects it has on the field
    (FIELD_FX_RE, FIELD_FX_OLD, `field_trig`), and those effects (`FieldFx`, and `FieldTrig` with a "when", as dicts).
    """
    trap, name = c["cardType"] == "Trap", c["name"]["en"]
    THIS_CARD[0] = name
    tails = {k.replace("%s", name): v for k, v in FIELD_FX_TAIL.items()}
    rest, out, sents = [], [], sentences(text)
    while sents:
        x = sents.pop(0)
        # Dark Contract with the Swamp King: a second sentence about the materials, behind the "once per turn"
        if "Fusion Summon 1 " in x:
            for y in [y for y in sents[:2] if re.fullmatch(FUSION_ALSO, y)]:
                sents.remove(y)
                x += " " + y
        if trigs := field_trig(x):
            once = sents and re.fullmatch(r'You can only use (?:this|each) effect of "([^"]+)" once per turn\.',
                                          sents[0])
            if once and once[1] == name:
                sents.pop(0)
                trigs = [dict(t, flags=t["flags"] | {"nameOnce"}) for t in trigs]
            out += trigs
            continue
        if trap and (quick := match_template(FIELD_QUICK, x)):
            out.append(dict(zip(("trigger", "cost", "effect", "flags"), quick), send=False))
            continue
        m = re.fullmatch(FIELD_FX_RE, x)
        if trap and not m and re.search(r"\b[Ww]hen .+ activated\b", x):
            try:
                out.append(chain_field(x))
                continue
            except Unsupported:
                pass
        flags, extra = {"once"} if m and m["once"] else set(), {}
        n = 0
        while m and n < len(sents) and sents[n] in tails:
            flags |= set(tails[sents[n]])
            n += 1
        try:
            if not m and not re.fullmatch(FIELD_FX_OLD, x):
                raise Unsupported(x)
            if m and m["when"] and m["when"] != ", during your Main Phase":
                extra["time"] = FIELD_TIMES[m["when"]]
            elif m and trap and (m["when"] or x.startswith("During your Main Phase")):
                raise Unsupported(x)
            if m and m["cond"] == FIELD_ALONE:
                flags |= {"noMonsters", "oppMonsters"} | ({"still"} if name in FIELD_STILL else set())
            elif m and m["cond"]:
                extra["ifControl"] = field_cond(m["cond"])
            effect, cost = field_does(m["body"] if m else x)
        except Unsupported:
            rest.append(x)
            continue
        del sents[:n]
        out.append({"trigger": ".free" if trap else ".main", "effect": effect, "cost": cost,
                    "send": send_cost(x[:1].lower() + x[1:], cost), "flags": flags, **extra})
    return (" ".join(rest), out) if out else (text, [])


def with_field(c: dict, classify, rest: str, fxs: list[dict]) -> dict | None:
    """The classification of a card whose text is `rest` and the field effects `fxs`: the rest must put the card on the
    field with no effect on activation (`.nothing`, also with `Aura`s) and have no hard once per turn (`Card.once`:
    `Player.locked` would stop the field effects too)."""
    # Celestia: "All Wyrm-Type monsters gain" without "on the field" (both fields in the script)
    rest = re.sub(r"^All (\S+) monsters gain ", r"All \1 monsters on the field gain ", rest)
    r = {"effect": ".nothing", "cost": None, "once": False, "oath": (), "cond": "", "send": False} if not rest \
        else classify(dict(c, text=dict(c["text"], en=rest)))
    if (r is None or r["effect"] != ".nothing"
            or any(r.get(k) for k in ("once", "oath", "limit", "mercy", "alt", "field"))):
        return None
    return dict({"trigger": ".free"} if c["cardType"] == "Trap" else {}, **dict(r, field=fxs))


def lean_field_trig(t: dict) -> str:
    """The `FieldTrig` as a Lean structure instance."""
    return (f'{{ when := {t["when"]}, effect := {t["effect"]}'
            + "".join(f", {k} := true" for k in ("optional", "canMiss", "once", "nameOnce", "noHand", "damage")
                      if k in t["flags"])
            + (t["ifControl"][0] if t.get("ifControl") else "")
            + (f', cost := {t["cost"]}' if t.get("cost") else "") + " }")


def lean_field(f: dict) -> str:
    """The `FieldFx` as a Lean structure instance."""
    ctl = f"{f['ifControl'][1]}" if f.get("ifControl") else ""
    return ("{ " + (f'trigger := {f["trigger"]}, ' if f["trigger"] != ".main" else "") + f'effect := {f["effect"]}'
            + (f', cost := {f["cost"]}' if f["cost"] else "") + (", send := true" if f["send"] else "")
            + "".join(f", {k} := true" for k in ("noMonsters", "oppMonsters", "still") if k in f["flags"]) + ctl
            + (f', time := {f["time"]}' if f.get("time") else "")
            + "".join(f", {k} := true" for k in ("once", "nameOnce", "chainOnce", "chainSelf", "apart")
                      if k in f["flags"]) + " }")


def field_zh(f: dict) -> str:
    """When the field effect `f` can be activated, for COVERAGE.md."""
    if "when" in f:
        limits = [("optional", "可以不发动"), ("canMiss", "会错过时点"), ("noHand", "自己没有手卡"),
                  ("once", "1 回合 1 次"), ("nameOnce", "按卡名 1 回合 1 次"), ("damage", "伤害步骤也能发动")]
        return "、".join([f'诱发效果：`{f["when"]}`'] + ([f["ifControl"][1]] if f.get("ifControl") else [])
                        + [z for k, z in limits if k in f["flags"]]
                        + (["代价：" + ign_cost_zh(f["cost"])] if f.get("cost") else []))
    when = "自己的主要阶段（起动效果）" if f["trigger"] == ".main" else \
        {None: "双方的回合", ".main": "双方的主要阶段",
         ".mainOrFoeBattle": "自己的主要阶段、对方的战斗阶段"}[f.get("time")] + "（诱发即时效果）"
    if f["trigger"] not in (".main", ".free"):
        when = trigger_zh(f["trigger"]) + "（诱发即时效果）"
    conds = [("noMonsters", "自己场上没有怪兽"), ("oppMonsters", "对方场上有怪兽"), ("still", "效果处理时也要满足")]
    limits = [("once", "1 回合 1 次"), ("nameOnce", "按卡名 1 回合 1 次"), ("chainOnce", "按卡名同一连锁上 1 次"),
              ("chainSelf", "这张卡同一连锁上 1 次"), ("apart", "发动这张卡的同时不能用")]
    return "、".join([when] + [z for k, z in conds if k in f["flags"]]
                     + ([f["ifControl"][2]] if f.get("ifControl") else []) + [z for k, z in limits if k in f["flags"]])


FIELD_KINDS = (("fieldFx", lean_field, False), ("fieldTrig", lean_field_trig, True))


# Spirit monsters (`MonsterSpec.spirit`): "Cannot be Special Summoned." (EFFECT_SPSUMMON_CONDITION with aux.FALSE,
# `MonsterSpec.noSpecial`) and the return to the hand during the End Phase of the turn the card was Normal Summoned or
# flipped face-up (`aux.EnableSpiritReturn`), after the turn the model covers, in any order with the other effects;
# Sacred Spirit of the Ice Barrier replaces the return by another End Phase effect. Yamato-no-Kami is Special Summoned
# by banishing 1 Spirit monster (`SPIRIT_PROC`: `EnableReviveLimit`, EFFECT_SPSUMMON_CONDITION with no value and
# EFFECT_SPSUMMON_PROC).
SPIRIT_RETURN = "|".join((
    r"(?:During the End Phase of the turn this card (?:is|was) Normal Summoned or flipped face-up|Once per turn, "
    r"during the End Phase, if this card was Normal Summoned or flipped face-up this turn): Return (?:it|this card) "
    r'to the hand\.(?: If you control another "[^"]+" monster, this card\'s End Phase effect instead becomes '
    r'"[^"]+"\.)?',
    r"This card returns to (?:its|the) owner's hand during the End Phase of the turn (?:that this card|it) is "
    r"(?:Normal Summoned or flipped face-up|Special Summoned)\."))
SPIRIT_NOSP = r"(?:This card cannot|Cannot) be Special Summoned\."
SPIRIT_PROC = (r"This card cannot be Normal Summoned or Set\. This card cannot be Special Summoned except by removing "
               r"from play 1 Spirit monster from your Graveyard\.")


def spirit_of(text: str) -> tuple[list[str], str] | None:
    """The abilities of the Spirit monster sentences of `text` (SPIRIT_NOSP or SPIRIT_PROC, and SPIRIT_RETURN) and the
    rest of the text, or None if it does not have them."""
    m = re.match(rf"(?:({SPIRIT_PROC})|{SPIRIT_NOSP})\s*", text)
    if not m:
        return None
    rest, n = re.subn(rf"(?:^|(?<=\. ))(?:{SPIRIT_RETURN})(?:\s+|$)", "", text[m.end():])
    if n != 1:
        return None
    proc = ["nomi", "noSpecial", "proc := some { cost := .banish [{ only := some .spirit }] }"]
    return (proc if m[1] else ["noSpecial"]), rest.strip()


# "You can send 1 other LIGHT monster from your hand to the GY; Special Summon this card from your hand in Defense
# Position." (Galaxy Soldier) and "If this card is in your GY: You can place 1 card from your hand on the top of the
# Deck; Special Summon this card, but banish it when it leaves the field." (Plaguespreader Zombie): an ignition effect
# in the hand or the GY that Special Summons the card itself (`MonsterSpec.rise`, `Rise`; the scripts:
# EFFECT_TYPE_IGNITION
# with SetRange(LOCATION_HAND) or LOCATION_GRAVE and, on resolution, `if c:IsRelateToEffect(e) then
# Duel.SpecialSummon(c,...)`). A summon procedure (PROC_TAIL) has no ":" or ";" and starts no chain. The parts:
# * the place ("If this card is in your hand or GY", "from your hand") and a condition (RISE_CONDS, looked at on
#   activation only);
# * a cost (RISE_COSTS) that leaves the field alone; the card itself is never chosen for it, whether the text says
#   "other" or not (`IsExistingMatchingCard(...,1,e:GetHandler())`);
# * "Special Summon this card", "in Defense Position", "but banish it when it leaves the field"
#   (EFFECT_LEAVE_FIELD_REDIRECT, `Rise.ban`), "also you cannot Special Summon ... for the rest of this turn, except
#   ..." (registered on resolution, with or without a Summon: `Rise.oath`);
# * another effect after it ("then the targeted monster loses 1000 ATK") or before it (RISE_FIRST, `Rise.first`: "return
#   it to the hand, and if you do, Special Summon this card").
# 'You can only use this effect of "X" once per turn.' right after it, or "once per Duel", is `Rise.once`.
RISE_WHERE = r"(?:this card is in your (?P<place>hand or (?:GY|Graveyard)|hand|GY|Graveyard)(?: and )?)?(?P<cond>.+?)?"
SERIES_WHO = rf"(?:{ATTR_RE} )?(?:{RACES_RE})?{SERIES_RE}"
RISE_IF = rf"(?:During your Main Phase(?:: |, )|If {RISE_WHERE}: )?"
RISE_SELF = (r"[Ss]pecial Summon this card(?:(?P<fh> from your hand)|(?P<fg> from your (?:GY|Graveyard)))?"
             r"(?: in (?:face-up )?(?P<pos>Defense) Position)?")
RISE_OATH = (rf"(?:, also you cannot Special Summon (?:monsters )?(?P<ox>from the Extra Deck )?for the rest of this "
             rf"turn, except (?P<oe>(?:{ATTR_RE} )?(?:{RACES_RE})?{SERIES_RE}) ?monsters)?")
RISE_END = r"(?P<ban>, but banish it when it leaves the field)?" + RISE_OATH + r"\."
RISE_ONCE = r'You can only use (?:this|the) effect of "([^"]+)" once per (?:turn|Duel)\.'
# Sentry Soldier of Stone: "If all monsters you control are Rock-Type monsters (min. 1) while this card is in your GY"
RISE_WHILE = r"If (.+?) while this card is in your (hand or (?:GY|Graveyard)|hand|GY|Graveyard): "
RISE_CONDS = [
    (r"you control no monsters", lambda m: ".noMonsters false"),
    # Dyna Base, the Gold Pride monsters: `Duel.GetLP(tp)<Duel.GetLP(1-tp)`
    (r"your LP are lower than your opponent's", lambda m: ".behind"),
    # Blazing Cartesia, the Virtuous: a face-up card on the field or a card in the GY
    (r'you have "(?P<nm>[^"]+)" in your field or GY',
     lambda m: f".either (.control {name_filter(m['nm'])} 1 false) (.grave {name_filter(m['nm'])} 1)"),
    # Doodle Beast - Stego: `not g:IsExists(cfilter,1,nil)`, a face-down monster does not count as a Dinosaur
    (rf"you control no monsters, or (?:if )?all monsters you control are (?P<who>{SERIES_WHO}) ?monsters",
     lambda m: f".onlyMine {strict_filter(m['who'])}"),
    (rf"all monsters you control are (?P<who>{SERIES_WHO}) ?monsters \(min\. 1\)",
     lambda m: both(f".control {strict_filter(m['who'])} 1 false", f".onlyMine {strict_filter(m['who'])}")),
    # Cursed Fire King Doom Burst
    (rf"you control an? (?P<who>{SERIES_WHO}) ?Tuner",
     lambda m: f".control {strict_filter(m['who'], only='some .tuner')} 1 false"),
    # Performapal Sky Magician Girl: a face-up one
    (r"you control a Continuous Spell", lambda m: count_cond("{ sort := .spell (some .continuous) }", "mySpellTraps")),
    # Backup @Ignister: `IsSummonLocation(LOCATION_EXTRA)` and face-up
    (rf"you control an? (?P<who>{SERIES_WHO}) ?monster that was Special Summoned from the Extra Deck",
     lambda m: f".fields [{{ filter := {strict_filter(m['who'])}, came := .extra }}]"),
    # Nordic Smith Ivaldi: two archetypes
    (rf'you control an? (?P<who>"[^"]+"(?: or "[^"]+")?) monster',
     lambda m: f".control {strict_filter(m['who'])} 1 false"),
    (r'you control "(?P<nm>[^"]+)"', lambda m: f".control {name_filter(m['nm'])} 1 false"),
    # The Simorghs: `Duel.IsExistingMatchingCard(c96214561.cfilter,tp,0,LOCATION_SZONE,1,nil)` with
    # `c:GetSequence()<5`, so Set cards count and the Field Zone does not
    (r"your opponent controls no cards in their Spell & Trap Zone",
     lambda m: count_cond(NO_CARD, "oppSpellTraps faceDown noField", 0, 0)),
]
RISE_GY = r"(?:GY|Graveyard)"


def rise_hand_cost(m: re.Match) -> str:
    """`Cost.discard` of "send 1 other LIGHT monster from your hand to the GY", "send 1 Level 1 monster, except this
    card, from your hand to the Graveyard", "send 2 cards from your hand to the GY, except "Fabled Soulkius""."""
    f = cost_filter(m["what"])
    if m["exc"]:
        if m["exc"] not in ZH_BY_EN:
            raise Unsupported(m["exc"])
        exc = f'except := [{json.dumps(ZH_BY_EN[m["exc"]], ensure_ascii=False)}]'
        f = "{ " + (f[2:-2] + ", " if f != "{}" else "") + exc + " }"
    return f".discard {m['n']}" + ("" if f == "{ sort := .any }" else f" {f}")


# (the pattern, the `Cost`, `Rise.send`)
RISE_COSTS = [
    # World Carrotweight Champion, Brotherhood of the Fire Fist - Buffalo, D/D Lamia
    (PICK_COST, pick_cost, False),
    # the Libromancers: `ConfirmCards`, then `ShuffleHand`
    (r"reveal 1 Ritual Monster in your hand",
     lambda m: ".pick { f := { only := some .ritual }, hand := true, how := .reveal }", False),
    # Jet Warrior: `CheckReleaseGroup` with `IsLevelBelow(2)`, a face-down monster too
    (r"Tribute 1 Level (?P<lv>\d+) or lower monster",
     lambda m: f".tribute 1 {{ minLevel := 1, maxLevel := {m['lv']}, faceDown := true }}", False),
    # Infinitrack Tunneler: `CheckReleaseGroup` with `IsRace`, `IsAttribute`, a face-down monster too
    (rf"Tribute 1 (?P<who>(?:{ATTR_RE} )?{RACES_RE}|{ATTR_RE}) monster",
     lambda m: f".tribute 1 {lean_filter(m['who'], faceDown='true')}", False),
    # Archfiend's Origin: `CheckReleaseGroupEx` with the hand, a face-down monster too
    (r"Tribute 1 (?:other )?(?P<what>[^,;]*monster) from your hand or field",
     lambda m: f".pick {{ f := {cost_filter(m['what'])}, hand := true, field := true, down := true, how := .tribute }}",
     False),
    (rf"send (?P<n>\d+) (?:other )?(?P<what>.+?)(?:, except this card,)? from your hand to the {RISE_GY}"
     r'(?:, except "(?P<exc>[^"]+)")?', rise_hand_cost, True),
    (r"discard (?P<n>\d+) (?:other )?(?P<what>[^,;]+)(?P<exc>)?", rise_hand_cost, False),
    # ("1 other": Gimmick Puppet Dreary Doll; the card itself is never chosen)
    (rf"banish (?P<n>\d+) (?:other )?(?P<what>[^,;]+?) from your {RISE_GY}",
     lambda m: f".banishGY {m['n']} {cost_filter(re.sub(r'Tuners?$', 'Tuner monster', m['what']))}", False),
    (r"place (?P<n>\d+) cards? from your hand on the top of the Deck",
     lambda m: f".bottom {m['n']} {{ sort := .any }} true", False),
    # Time Thief Winder
    (r"detach 1 material from an Xyz Monster you control", lambda m: ".detach 1", False),
]
# The effect after the Summon, on 1 monster chosen on activation (`Effect.pump`): T.G. Gear Zombie, Gouki Headbatt
# ("and if you do"; both scripts change the ATK only after a Special Summon)
RISE_AIM = rf'target 1 (?P<aim>"[^"]+") monster you control'
RISE_PUMP = (r"(?:, then|, and if you do,) the targeted monster (?P<ud>loses|gains) (?P<amt>\d+) ATK"
             r"(?: until the end of this turn)?")
# The other effects of this kind, with the `Effect` and the fields of the rest: Mathmech Addition and Subtraction,
# Catche Eve L2 (the Level is looked at again on resolution, `SetStat.again`), Amazoness Spiritualist, Magical Hound,
# Glow-Up Bulb. All but the first change something first and Summon the card only "if you do" (`Rise.first`).
RISE_OTHERS = [
    (r"You can target 1 face-up monster on the field; you cannot Special Summon monsters (?P<ox>from the Extra Deck )"
     rf"for the rest of this turn, except (?P<oe>{RACES_RE}) monsters, also Special Summon this card"
     r"(?P<fh> from your hand) \(but it cannot attack this turn\), and if you do, the targeted monster "
     r"(?P<ud>gains|loses) (?P<amt>\d+) ATK until the end of this turn\.",
     lambda m: {"effect": rise_pump("{}", m), "lim": ".noAttack"}),
    (rf"{RISE_IF}You can target 1 Level (?P<lv>\d+) or higher monster you control; reduce its Level by exactly "
     r"(?P<dn>\d+), and if you do, Special Summon this card\.",
     lambda m: {"effect": f".setStat {{ who := .one {{ minLevel := {m['lv']}, side := some .mine }}, val := .same, "
                          f"atk := false, lv := some (.op (.down {m['dn']})), again := true }}", "first": True}
     if int(m["lv"]) == int(m["dn"]) + 1 else {}),
    (rf'{RISE_IF}You can target 1 (?P<aim>"[^"]+") card you control, except "(?P<exc>[^"]+)"; return it to the hand, '
     r"and if you do, Special Summon this card(?: in (?P<pos>Defense) Position)?"
     r"(?P<ban>, but banish (?:it|this card) when it leaves the field)?" + RISE_OATH + r"\.",
     lambda m: {"effect": f".bounce {{ side := some .mine, faceDown := false, card := some "
                          f"{card_filter(m['aim'], sort='.any', **{'except': '[' + name_zh(m['exc']) + ']'})} }}",
                "first": True}),
    (rf"{RISE_IF}You can target 1 face-up Spell/Trap your opponent controls; return it to the hand, and if you do, "
     r"Special Summon this card\.",
     lambda m: {"effect": ".bounce { monsters := false, side := some .opp, faceDown := false }", "first": True}),
    (rf"{RISE_IF}You can send the top card of your Deck to the {RISE_GY}, and if you do, Special Summon this card\.",
     lambda m: {"effect": ".mill 1 0 true", "first": True}),
    # Battlin' Boxer Shadow; Goblin Biker Dugg Charger, Goblin Biker Mean Merciless
    (rf"{RISE_IF}You can detach 1 (?:Xyz )?[Mm]aterial from (?:an? (?P<aim>\"[^\"]+\") Xyz Monster you control|"
     rf"a monster on either field), and if you do, {RISE_SELF}(?P<ban>, but banish it when it leaves the field)?\.",
     lambda m: {"effect": ".more (.strip { f := " + (series_monsters(m["aim"].strip('"')).removesuffix(" }")
                + ", side := some .mine }" if m["aim"] else "{ faceDown := true }") + " })", "first": True}),
]
RISE_RE = (rf"{RISE_IF}[Yy]ou can "
           rf"(?:(?P<cost>(?!target )[^;:]+?)(?:; |: |, then (?=target 1 )| to (?=Special Summon this)))?"
           rf"(?:{RISE_AIM}; )?{RISE_SELF}(?:{RISE_PUMP}\.|{RISE_END})")


# The same as a trigger effect (`Rise.on`): "When you Normal Summon a Level 4 monster: You can Special Summon this card
# from your hand." (Kagetokage), "If a face-up Level 5 or higher Plant monster(s) you control is destroyed while this
# card is in the GY: You can Special Summon this card from the GY." (Revival Rose). The scripts:
# EFFECT_TYPE_FIELD+EFFECT_TYPE_TRIGGER_O with SetRange(LOCATION_HAND) or LOCATION_GRAVE (never _TRIGGER_F) and the same
# operation. The parts of RISE_ON:
# * the time (RISE_ON_WHEN, a `FieldWhen`), as in WATCH_WHEN and FIELD_TRIG_WHEN. "When ...: You can" is without
#   EFFECT_FLAG_DELAY and can miss the timing (`Watch.canMiss`), "If ...: You can" has it. Only "by battle", "you take
#   battle damage" and "inflicts battle damage" can be activated in the Damage Step (`Watch.damage`:
#   EFFECT_FLAG_DAMAGE_STEP, or an event of the battle itself, which needs no flag); Revival Rose does not see a
#   destruction by battle in its script;
# * the place: "from your hand", "while this card is in your GY";
# * a cost in LP (Green Baboon, Defender of the Forest);
# * another effect after the Summon (RISE_ON_DOES, a `TrigEffect`), the limit on Special Summons (RISE_OATH) and
#   "banish it when it leaves the field".
RISE_KIND = rf"(?P<kind>(?:{ATTR_RE} )?(?:{RACES_RE} ?)?(?:\"[^\"]+\" ?)?)"
RISE_MON = (r"(?:an?|another|your) (?P<up>face-up )?(?P<dfn>Defense Position )?"
            rf"(?:Level (?P<lv>\d+) (?:or (?P<lvto>higher|lower) )?)?{RISE_KIND}(?P<tuner>Tuner ?)?"
            r"(?P<link>Link )?(?P<xyz>Xyz )?(?:[Mm]onster)?(?:\(s\))?(?P<orig> that was originally (?P<oattr>[A-Z]+))?"
            r"(?P<where> you control| on the field)?(?:, except \"(?P<exc>[^\"]+)\",?)?")
RISE_IN = r"(?:hand or (?:GY|Graveyard)|hand|GY|Graveyard)"
RISE_ON = (r"(?P<pre>When|If) (?P<what>.+?)(?:: |, )[Yy]ou can (?:pay (?P<lp>\d+) LP; )?[Ss]pecial Summon this card"
           rf"(?: from (?:your|the) (?P<from>{RISE_IN}))?"
           r"(?: in (?:face-up |(?P<down>face-down (?=Defense)))?(?P<pos>Attack|Defense) Position)?"
           r"(?P<does>,? (?:and if you do, |then,? ).+?)?"
           + RISE_END.removesuffix(r"\.") + r"(?<!\.)\."
           r"(?P<ban2> If Summoned this way, banish (?:this card|it) when it leaves the field\."
           r"| If you do, remove this card from play when it is removed from the field\.)?"
           r"(?P<safe> This card cannot be destroyed by that battle\.)?")
# Construction Train Signal Red: `Duel.CalculateDamage(a,c)`, with EFFECT_INDESTRUCTABLE_BATTLE until the end of the
# Damage Step (`Lure.safe`)
RISE_LURE = "change the attack target to this card and proceed to damage calculation"
RISE_SUM = r"(?P<how>Normal or Special|Normal|Special)"
RISE_LOSS = (("destroyed by battle and sent to the GY", ".battle", True),
             ("destroyed by battle or card effect and sent to the GY", ".destroyed", True),
             ("destroyed by a card effect and sent to the GY", ".effect", True),
             ("destroyed and sent to the GY", ".destroyed", True),
             ("destroyed by battle or card effect", ".destroyed", False),
             ("destroyed by an opponent's card effect", "(.byFoe false)", False),
             ("destroyed by card effect", ".effect", False), ("destroyed by battle", ".battle", False),
             ("destroyed", ".destroyed", False))
RISE_LOST = "|".join(x for x, _, _ in RISE_LOSS)
RISE_ON_WHEN = [
    # The player who Summons (`ep==tp`, `c:IsSummonPlayer(tp)`), wherever the monster is (`SumWatch.own`)
    (rf"you {RISE_SUM} Summon {RISE_MON}", lambda m: rise_summon(m, rise_mon(m), own="true")),
    # Synchro Magnet, Stardust Xiaolong: one monster (`eg:GetCount()==1`, `eg:GetFirst()`)
    (r"you Synchro Summon (?:a Synchro Monster|\"(?P<nm>[^\"]+)\")",
     lambda m: ".summon { " + (f"f := {{ side := some .mine, names := [{name_zh(m['nm'])}] }}" if m["nm"] else
                               "f := { side := some .mine }") + ", hows := [.synchro] }"),
    # Naturia Beans... "Normal Summons/Sets": EVENT_SUMMON_SUCCESS and EVENT_MSET with `ep~=tp`
    (r"your opponent Normal Summons/Sets a monster",
     lambda m: ".summon { normal := true, special := false, set := true, f := { faceDown := true }, foe := true }"),
    # Cyber Dinosaur: `c:IsSummonPlayer(1-tp) and c:IsPreviousLocation(LOCATION_HAND)`
    (r"your opponent Special Summons a monster(?:\(s\))? from their hand",
     lambda m: ".summon { fromHand := true, foe := true }"),
    # Whose field the monster is on (`c:IsControler(tp)`)
    (rf"{RISE_MON} is {RISE_SUM} Summoned(?P<to> to (?:your side of the field|your field|your opponent's field))?",
     lambda m: rise_summon(m, rise_mon(m, side="" if not m["to"] else ".opp" if "opponent" in m["to"] else ".mine"))),
    (r"you take battle damage", lambda m: ".hurt"),
    (r"(?:an opponent's monster declares|your opponent declares) an? (?P<direct>direct )?attack",
     lambda m: "(.foeAttack true)" if m["direct"] else ".foeAttack"),
    # Vic Viper T301: `Duel.GetAttackTarget()` is not nil, the own monster of the two is face-up
    (r"an attack is declared involving your face-up monster and an opponent's monster", lambda m: ".attack {} true"),
    (rf"{RISE_MON} inflicts battle damage to your opponent", lambda m: f".damage {rise_mon(m)}"),
    (rf"{RISE_MON} is (?P<loss>{RISE_LOST})", lambda m: rise_loss(m)),
    # The "Subterror Behemoth" monsters (`FieldWhen.hid`): EVENT_CHANGE_POS with `IsPreviousPosition(POS_FACEUP)`,
    # `IsFacedown()` and `IsControler(tp)`; "no face-up monsters" is in the target function too (`FieldWhen.now`)
    (r"a face-up monster you control is flipped face-down, if you control no face-up monsters",
     lambda m: "(.hid true)"),
    # Ghostrick Specter: `rp==1-tp` and by an effect, or by battle as the attack target (`LossHow.struck`); from the
    # player's field to the player's GY (EVENT_TO_GRAVE, `LossWatch.home`)
    (r"a \"(?P<nm>[^\"]+)\" monster is destroyed by an opponent's card effect, or by battle with their attacking "
     r"monster, and sent to your GY",
     lambda m: f".lost {{ f := {hide_series(m['nm'])}, how := .struck, grave := true, home := true }}"),
]
RISE_ON_DOES = [
    # Battle Fader, Tasuke Knight
    (r"end the Battle Phase", lambda m, c: ".endBattle"),
    # Ghostrick Specter: `Duel.IsPlayerCanDraw(tp,1)` in the target function too
    (r"draw (\d) cards?", lambda m, c: f".draw {m[1]}"),
    (r"gain Life Points equal to the damage you took", lambda m, c: ".hurtGain"),
    # Checksum Dragon: `math.ceil(c:GetDefense()/2)` right after the Summon
    (r"gain LP equal to half this card's DEF", lambda m, c: f".gainLP {(int(c['def']) + 1) // 2}"),
    # Speedroid OMKe... "change all face-up monsters your opponent controls to Defense Position"
    (r"change all face-up monsters your opponent controls to Defense Position",
     lambda m, c: ".positions false true { atk := true, down := some false }"),
]


def rise_mon(m: re.Match, side: str = "") -> str:
    """The `MonsterFilter` of RISE_MON; a monster with no word about it may be face-down when it is lost."""
    extra = {}
    if m["lv"]:
        extra = {"minLevel": m["lv"] if m["lvto"] != "lower" else "1"} | \
            ({"maxLevel": m["lv"]} if m["lvto"] != "higher" else {})
    if m[0].startswith("your ") or m["where"] == " you control":
        side = ".mine"
    extra["side"] = f"some {side}" if side else ""
    extra["defense"] = "true" if m["dfn"] else ""
    extra["type"] = "some .tuner" if m["tuner"] else "some .link" if m["link"] else "some .xyz" if m["xyz"] else ""
    extra["notNames"] = f"[{name_zh(m['exc'])}]" if m["exc"] else ""
    who = m["kind"].strip()
    if m["orig"]:
        if who or m["oattr"] not in ATTR_LEAN:
            raise Unsupported(m[0])
        who = m["oattr"]
    if "loss" in m.groupdict() and not (m["up"] or m["dfn"] or m["lv"] or m["kind"] or extra["type"]):
        extra["faceDown"] = "true"
    return flux_who(who, **extra)


def rise_summon(m: re.Match, f: str, **more: str) -> str:
    """The `FieldWhen.summon` of a RISE_ON_WHEN match with the group "how"."""
    fields = ({"normal": "true"} if "Normal" in m["how"] else {}) | \
        ({} if "Special" in m["how"] else {"special": "false"}) | ({"f": f} if f != "{}" else {}) | more
    return ".summon { " + ", ".join(f"{k} := {v}" for k, v in fields.items()) + " }"


def rise_loss(m: re.Match) -> str:
    """The `FieldWhen.lost` of a RISE_ON_WHEN match with the group "loss"."""
    how, grave = next((h, g) for x, h, g in RISE_LOSS if x == m["loss"])
    f = rise_mon(m)
    fields = [f"f := {f}"] * (f != "{}") + [f"how := {how}"] * (how != ".destroyed") + ["grave := true"] * grave
    return ".lost { " + ", ".join(fields) + " }"


def rise_on_match(c: dict, sent: str) -> dict | None:
    """The fields of the `Rise` of the trigger effect `sent` of `c` (RISE_ON; without "once"), or None."""
    m = template_re(RISE_ON).fullmatch(sent)
    if not m:
        return None
    what = re.sub(r"(?: \(except during the Damage Step\)|, except during the Damage Step)$", "", m["what"])
    where = m["from"]
    if g := re.search(rf",? while this card is in (?:your|the) ({RISE_IN})$", what):
        if where and where != g[1]:
            return None
        where, what = g[1], what[:g.start()]
    # Tasuke Knight: `Duel.GetFieldGroupCount(tp,LOCATION_HAND,0)==0` in the condition only
    bare = re.search(rf", while you have no cards in your hand and this card is in (?:your|the) ({GY_RE})$", what)
    if bare:
        if where and where != bare[1]:
            return None
        where, what = bare[1], what[:bare.start()]
    what = re.sub(r"to the Graveyard$", "to the GY", re.sub(r" \(except during the Damage Step\)$", "", what))
    if not where:
        return None
    r = {"hand": "hand" in where, "grave": where != "hand"}
    if bare:
        r["cond"] = count_cond("{ sort := .any }", "myHand", 0, 0)
    try:
        for pat, make in RISE_ON_WHEN:
            if w := template_re(pat).fullmatch(what):
                when = make(w)
                break
        else:
            return None
        effect, lure = ".gainLP 0", None
        does = re.sub(r"^,? (?:and if you do, |then,? )", "", m["does"] or "")
        if does == RISE_LURE:
            lure = "{ now := true, safe := true }" if m["safe"] else LURE_NOW
        elif m["safe"]:
            return None
        elif does:
            for pat, make in RISE_ON_DOES:
                if d := re.fullmatch(pat, does):
                    effect = make(d, c)
                    break
            else:
                return None
        if m["oe"]:
            r["oath"] = "noSpecial := true, spExcept := some " + strict_filter(m["oe"]) + \
                (", spExtra := true" if m["ox"] else "")
    except Unsupported:
        return None
    if m["lp"]:
        r["cost"] = f".payLP {m['lp']}"
    r |= {"dfn": m["pos"] == "Defense", "down": bool(m["down"]), "atk": m["pos"] == "Attack",
          "ban": bool(m["ban"] or m["ban2"])}
    battle = "by battle" in what or "battle damage" in what
    flags = {k for k, v in (("canMiss", m["pre"] == "When"), ("damage", battle)) if v}
    r["on"] = {"when": when, "effect": effect, "flags": flags, "lure": lure}
    return r


# "Cannot be Normal Summoned/Set. Must first be Special Summoned by its own effect.": `EnableReviveLimit` and
# `Duel.SpecialSummon(c,0,tp,tp,true,false,...)` with `CompleteProcedure`, only with a trigger effect of RISE_ON.
RISE_NOMI = (r"(?:This card cannot|Cannot) be Normal Summoned(?:/Set| or Set)\."
             r"(?: Must first be Special Summoned by its own effect\.)?(?: |$)")


def rise_pump(f: str, m: re.Match) -> str:
    """The `Effect.pump` of RISE_PUMP on a monster `f` (a `MonsterFilter`)."""
    return ".pump { " + (f"f := {f}, " if f != "{}" else "") + ("up := false, " if m["ud"] == "loses" else "") + \
        f"n := {m['amt']} }}"


def rise_match(sent: str) -> dict | None:
    """The fields of the `Rise` of the text `sent` (without "once"), or None."""
    sent = re.sub("^" + RISE_WHILE, r"If this card is in your \2 and \1: ", sent)
    sent = re.sub("^During your Main Phase, if this card is in your ", "If this card is in your ", sent)
    for pat, other in [(RISE_RE, None), *RISE_OTHERS]:
        m = template_re(pat).fullmatch(sent)
        if m:
            break
    else:
        return None
    g = {k: v for k, v in m.groupdict().items() if v}
    try:
        r = {}
        place = "hand" if "fh" in g else g.get("place", "")
        if not place or ("fh" in g and "place" in g and g["place"] != "hand"):
            return None
        if "fg" in g and place not in ("GY", "Graveyard"):
            return None
        r |= {"hand": "hand" in place, "grave": place != "hand"}
        if g.get("cond"):
            r["cond"] = first_match(RISE_CONDS, g["cond"])
        if g.get("cost"):
            for cp, cost, send in RISE_COSTS:
                if cm := re.fullmatch(cp, g["cost"]):
                    r |= {"cost": cost(cm), "send": send}
                    break
            else:
                return None
        if other:
            x = other(m)
            if not x:
                return None
            r |= x
        elif g.get("aim"):
            if "ud" not in g:
                return None
            aim = series_monsters(g["aim"].strip('"')).removesuffix(" }")
            r["effect"] = rise_pump(aim + ", side := some .mine }", m)
        elif "ud" in g:
            return None
        r |= {"dfn": "pos" in g, "ban": "ban" in g}
        if g.get("oe"):
            r["oath"] = "noSpecial := true, spExcept := some " + strict_filter(g["oe"]) + \
                (", spExtra := true" if g.get("ox") else "")
        return r
    except Unsupported:
        return None


def rise_of(c: dict, text: str) -> tuple[str, dict | None]:
    """The text `text` of `c` without its effect that Special Summons the card itself (RISE_RE, RISE_OTHERS) and the
    `Rise` (as a dict), or `text` and None. "You can only use each effect of "X" once per turn." at the end is about
    this effect and the others (each counted apart): the rest has "this effect" instead, which means the same if it has
    one effect (`classify_monster` checks that)."""
    en = c["name"]["en"]
    each = f' You can only use each effect of "{en}" once per turn.'
    # Cursed Fire King Doom Burst: "A. You can only use each of the following effects of "X" once per turn. B. C.", with
    # this effect as B: the same as B, C and A with the limit on B and C
    follows = f' You can only use each of the following effects of "{en}" once per turn. '
    if text.startswith(follows[1:]):
        # Vala, Seidhr of the Generaider Bosses (nothing in front of it)
        text = " " + text
    if text.count(follows) == 1 and len(two := sentences(text.split(follows)[1])) == 2 and rise_match(two[0]):
        rest, r = rise_of(c, two[0])
        return f'{text.split(follows)[0]} {two[1]} You can only use this effect of "{en}" once per turn.'.lstrip(), \
            r and r | {"once": True}
    body = text.removesuffix(each)
    sents = sentences(body)
    for i in range(len(sents)):
        for j in range(i + 1, min(i + 3, len(sents)) + 1):
            r = rise_match(" ".join(sents[i:j])) or rise_on_match(c, " ".join(sents[i:j]))
            if r is None or (j < len(sents) and sents[j].startswith(
                    ("If Summoned this way", "If you do, ", "This card cannot be destroyed by that battle"))):
                continue
            # (not sentence by sentence: "T.G. Gear Zombie")
            after = " ".join(sents[j:])
            o = re.match(RISE_ONCE + r"(?: |$)", after)
            if o and o[1] == en:
                r["once"], after = True, after[o.end():]
            rest = " ".join(x for x in (*sents[:i], after) if x)
            if "on" in r and (o := re.match(RISE_NOMI, rest)):
                r["nomi"], rest = True, rest[o.end():]
            if body != text:
                if r.get("once"):
                    return text, None
                r["once"] = True
                rest += f' You can only use this effect of "{en}" once per turn.' if rest else ""
            return rest, r
    return text, None


# When a trigger effect of a card with "but banish it when it leaves the field" can come: never on leaving the field
RISE_WHEN = (".summoned", ".spSummoned", ".summonedOrFlip", ".flip", "(.summoned", "(.spSummoned", "(.born")


def one_effect(r: tuple) -> bool:
    """Whether the classification `r` (`classify_monster`) has at most one effect that is activated: then "this effect"
    in the text is about it (`rise_of`, `grave_of`)."""
    return sum(x is not None for x in r[1:]) + sum(k.startswith(OFF_FIELD_FX) for k in r[0]) <= 1


def with_rise(c: dict, r: tuple | None, fx: dict, rest: str) -> tuple | None:
    """The classification `r` of the rest `rest` of a card's text with the effect `fx` (`rise_of`), or None if they do
    not go together."""
    # (with an effect in the GY only if this one is in the hand: The Phantom Knights of Fragile Armor)
    bad = ("rise", "nomi", "noSpecial") + ("graveFx",) * bool(fx["grave"])
    if r is None or r[1] or any(k.split(" := ")[0] in bad for k in r[0]) or (r[4] and r[4].get("noSpecial")):
        return None
    if "each effect" in c["text"]["en"] and "each effect" not in rest and not one_effect(r):
        return None
    if fx["ban"] and r[2] and not r[2]["when"].startswith(RISE_WHEN):
        return None
    return ["nomi"] * bool(fx.get("nomi")) + r[0] + ["rise := some " + lean_rise(fx)], *r[1:]


# The trigger effect of a monster on the field that watches other cards (`MonsterSpec.watch`, `Watch`): a time
# (WATCH_WHEN, the `FieldWhen`) and an effect (TRIG_DOES, the same as those of the triggers of the card itself). The
# scripts: EFFECT_TYPE_FIELD+EFFECT_TYPE_TRIGGER_F or _TRIGGER_O with the range LOCATION_MZONE; the condition is
# checked when it happens (`eg`), never for this card itself (`not eg:IsContains(e:GetHandler())`; the core only looks
# at cards that were there before, `STATUS_EFFECT_ENABLED`). The same times for Continuous Spells and Traps are in
# FIELD_TRIG_WHEN (LOSS_WHEN).
WATCH_KIND = rf"(?P<kind>{ATTR_RE}|{RACE_RE}(?:-Type)?|Link|\"[^\"]+\")"
WATCH_MON = (r"(?:(?:another|an?) (?P<pos>face-up |Defense Position )?(?:Level (?P<lo>\d+) or lower )?"
             rf"(?:{WATCH_KIND} )?"
             r"[Mm]onster(?:\(s\))?|another (?P<nm>\"[^\"]+\"))")
WATCH_WHERE = r"(?P<where> on the field| you control| on your side of the field| your opponent controls)?"
WATCH_SIDE = {" you control": ".mine", " on your side of the field": ".mine", " your opponent controls": ".opp"}
WATCH_PRE = (r"(?P<pre>Once per turn, when|Once per turn, if|Each time|When|If|While you control this face-up card, "
             r"when)")
WATCH_TAIL = (r"(?:,? while (?:you control this (?:face-up )?(?:card|monster)|this card is face-up on the field))?"
              r"(?: \(except during the Damage Step\))?(?:: |, )")
# How a monster is lost (`LossWatch`): "destroyed" is EVENT_DESTROYED or `IsReason(REASON_DESTROY)`, "sent to the GY"
# is EVENT_TO_GRAVE or `IsLocation(LOCATION_GRAVE)`; "by your opponent's card effect" is `IsReason(REASON_EFFECT)` with
# `rp==1-tp`.
LOSS_HOW = (("destroyed by battle and sent to the GY", ".battle", True), ("destroyed and sent to the GY", ".destroyed",
            True), ("sent from the field to the GY", ".any", True), ("sent to the GY", ".any", True),
            ("destroyed by battle or card effect", ".destroyed", False),
            ("destroyed by battle or an opponent's card effect", "(.byFoe true)", False),
            ("destroyed by your opponent's card effect", "(.byFoe false)", False),
            ("destroyed by battle", ".battle", False), ("destroyed", ".destroyed", False))
LOSS_RE = "|".join(x.replace("GY", "(?:GY|Graveyard)") for x, _, _ in LOSS_HOW)
LOSS_WHEN = rf"{WATCH_PRE} {WATCH_MON}{WATCH_WHERE} is (?P<loss>{LOSS_RE}){WATCH_TAIL}"
# Scripts that look at the owner of the GY too (`c:IsControler(tp)` of a card in the GY, `LossWatch.home`)
LOSS_HOME = ("Backfire",)


def watch_mon(m: re.Match, side: str | None, down: bool = False) -> str:
    """The `MonsterFilter` of WATCH_MON; any monster (`down`: with no word about it) may be face-down."""
    fields = {"side": f"some {side}"} if side else {}
    if m["nm"]:
        return lean_filter(None, names=f"[{name_zh(m['nm'])}]", **fields)
    if m["pos"] == "Defense Position ":
        fields["defense"] = "true"
    if m["lo"]:
        fields |= {"minLevel": "1", "maxLevel": m["lo"]}
    if m["kind"] == "Link":
        return lean_filter(None, type="some .link", **fields)
    if down and not (m["pos"] or m["lo"] or m["kind"]):
        fields["faceDown"] = "true"
    return boost_filter(m["kind"] or "", **fields)


def loss_watch(m: re.Match, name: str) -> str:
    """The `FieldWhen.lost` of a LOSS_WHEN match on the card `name`."""
    how, grave = next((h, g) for x, h, g in LOSS_HOW if x == m["loss"].replace("Graveyard", "GY"))
    f = watch_mon(m, WATCH_SIDE.get(m["where"]), down=True)
    fields = [f"f := {f}"] * (f != "{}") + [f"how := {how}"] * (how != ".destroyed") + ["grave := true"] * grave + \
        ["home := true"] * (name in LOSS_HOME)
    return ".lost { " + ", ".join(fields) + " }" if fields else ".lost {}"


def sum_watch(m: re.Match, **more: str) -> str:
    """The `FieldWhen.summon` of a WATCH_WHEN match with the group "how"."""
    how = m["how"].split(" or ")
    kinds = [x for x in how if x not in ("Normal", "Flip", "Special")]
    fields = {"normal": "true"} if "Normal" in how else {}
    fields |= {"flip": "true"} if "Flip" in how else {}
    fields |= {} if "Special" in how or kinds else {"special": "false"}
    fields |= {"hows": "[" + ", ".join(f".{x.lower()}" for x in kinds) + "]"} if kinds else {}
    f = more.pop("f", "{}")
    fields |= {"f": f} if f != "{}" else {}
    return ".summon { " + ", ".join(f"{k} := {v}" for k, v in (fields | more).items()) + " }"


SUM_HOW = r"(?P<how>Normal or Special|Normal or Flip|Normal|Flip|Special|Fusion|Ritual|Synchro|Xyz|Link) Summoned"
WATCH_WHEN = [
    (LOSS_WHEN, lambda m: loss_watch(m, THIS_CARD[0])),
    # "If a monster is Synchro Summoned" (T.G. Hyper Librarian: `eg:GetCount()==1`)
    (rf"{WATCH_PRE} a monster is (?P<how>Synchro) Summoned{WATCH_TAIL}", lambda m: sum_watch(m, single="true")),
    # Witch Doctor of Sparta: `c:IsPreviousLocation(LOCATION_DECK)`, a face-down monster too
    (rf"{WATCH_PRE} a monster\(s\) is (?P<how>Special) Summoned from either player's Deck{WATCH_TAIL}",
     lambda m: sum_watch(m, f="{ faceDown := true }", fromDeck="true")),
    # Genex Ally Crusher: the Attribute of this card (WATCH_ATTR; an Attribute never changes in the model)
    (rf"{WATCH_PRE} a monster with the same Attribute as this card is (?P<how>Normal) Summoned to your side of the "
     rf"field{WATCH_TAIL}",
     lambda m: sum_watch(m, f=f"{{ attrs := [{WATCH_ATTR[0]}], side := some .mine }}")),
    # Mysterious Puppeteer, Grave Ohja, the "Fur Hire" monsters: another monster, on either field unless the text says
    # where
    (rf"{WATCH_PRE} {WATCH_MON}{WATCH_WHERE} is {SUM_HOW}(?P<to> to your (?:side of the )?field)?{WATCH_TAIL}",
     lambda m: sum_watch(m, f=watch_mon(m, ".mine" if m["to"] else WATCH_SIDE.get(m["where"])))),
    # The player who Summons (`c:IsSummonPlayer(1-tp)`, `ep~=tp`), a face-down monster too: Naturia Antjaw, Naturia
    # Guardian
    (rf"{WATCH_PRE} your opponent (?P<how>Normal or Special|Normal|Special) Summons a monster(?:\(s\))?{WATCH_TAIL}",
     lambda m: sum_watch(m, f="{ faceDown := true }" if "Special" in m["how"] else "{}", foe="true")),
    # Archfiend Interceptor: `Duel.GetTurnPlayer()~=tp`, face-up Attack Position then and at resolution (`Watch.attack`)
    (r"(?P<pre>While you control this face-up Attack Position card, when) an opponent's monster declares an attack, ",
     lambda m: ".foeAttack"),
    # Wind-Up Knight: EVENT_BE_BATTLE_TARGET with a condition on the attacked monster (itself, too)
    (rf"{WATCH_PRE} a face-up (?P<kind>\"[^\"]+\") monster you control is targeted for an attack{WATCH_TAIL}",
     lambda m: f".targeted {boost_filter(m['kind'])} none"),
    # Ghost Gardna: another monster (`c~=bt`; its own effect wants itself not to be the target already)
    (r"(?P<pre>When) a face-up monster you control is selected as an attack target, ",
     lambda m: ".targeted {} (some false)"),
    # The attack declaration (`Watch.cost`, ATTACK_DOES): Naturia Butterfly, Number 39: Utopia Roots (either player's
    # attack), Bravedrive (your attacking monster, `FieldWhen.declares`)
    (r"(?P<pre>Once per turn, when|When) your opponent's monster declares an attack: ", lambda m: ".foeAttack false"),
    (r"(?P<pre>When) any player's monster declares an attack: ", lambda m: ".foeAttack false true"),
    (rf"(?P<pre>Once per turn, when|When) your ({RACE_RE}) monster declares an attack: ",
     lambda m: f".declares {boost_filter(m[2])}"),
]
# What an effect of an attack declaration does to that attack or to the attacking monster (`FieldWhen.foeAttack`,
# `FieldWhen.declares`)
ATTACK_DOES = [
    (r"[Yy]ou can negate (?:the|that) attack\.", ".negateAttack"),
    # `a:IsFaceup() and a:IsType(TYPE_XYZ)`: `a:GetRank()*500`, on this card (EFFECT_UPDATE_ATTACK without an end)
    (r"[Yy]ou can negate the attack, and if you negated an Xyz Monster's attack, this card gains ATK equal to that "
     r"monster's Rank x (\d+)\.", lambda m: f".negateAttack false false (.rank {m[1]})"),
    # The attacking monster if it is still face-up and in battle (`tc:IsRelateToBattle()`), no target
    (r"[Yy]ou can that attacking monster gains (\d+) ATK, until the end of this turn\.",
     lambda m: f".setStat {{ who := .fight {{ gain := some (.flat {m[1]}) }}, val := .same }}"),
]
# "When this face-up Attack Position card is targeted for an attack: ..." (`FieldWhen.targeted`): a mandatory
# EVENT_BE_BATTLE_TARGET trigger (EFFECT_TYPE_SINGLE) unless the text says "You can". `Watch.ready`: the condition
# `IsAttackPos()`, not checked again at resolution. The bodies are the ones that say what "this card" does (`selfPos`:
# `Duel.ChangePosition` on the card itself if it is still face-up on the field) and those of TRIG_DOES.
AIMED = (r"(?P<once>Once per turn, )?(?:[Ww]hen|[Ii]f) this "
         r"(?P<pos>face-up Attack Position |Attack Position |face-up )?"
         r"card is (?:targeted for an attack: |selected as an attack target, )")
AIMED_DOES = [
    # Krebons (the cost: `Watch.cost`)
    (r"[Nn]egate the attack\.", ".negateAttack"),
    (r"[Cc]hange (?:it|this card) to Defense Position\.", ".selfPos { atk := true }"),
    (r"[Cc]hange (?:its battle position|the battle position of this card)\.",
     ".selfPos { atk := true, dfn := true }"),
    # Performapal Skeeter Skimmer: `Duel.NegateAttack()` only if the position was changed
    (r"[Cc]hange this card to face-up Defense Position, and if you do, negate that attack\.",
     ".selfPos { atk := true } true"),
    # Cyber Larva: EFFECT_AVOID_BATTLE_DAMAGE for its controller until the End Phase
    (r"[Yy]ou take no battle damage for the rest of this turn\.", ".relief { avoid := true }"),
    (r"[Dd]raw (\d+) cards?\.", lambda m: f".draw {m[1]}"),
    (r"[Ii]nflict (\d+) damage to your opponent\.", lambda m: f".damage {m[1]} 0"),
    # A monster Special Summoned becomes the attack target (`Watch.lure`): Decoy Dragon; Chocolate Magician Girl, Lemon
    # Magician Girl (EFFECT_FLAG_DELAY)
    (rf"Target 1 Level (?P<lv>\d+) or higher (?P<who>{RACE_RE}) monster in your GY; Special Summon it, and if you do, "
     r"change the attack target to it and perform damage calculation\.",
     lambda m: (f".reborn {card_filter(m['who'], minLevel=m['lv'])} false", LURE_NOW)),
    (rf"target 1 (?P<who>{RACE_RE}) monster in your GY(?P<exc>, except \"[^\"]+\")?; Special Summon it" + LURE_HALF_RE,
     lambda m: (f".reborn {card_filter(m['who'], **excepts(m))} false", LURE_HALF)),
    (rf"Special Summon 1 (?P<who>{RACE_RE}-Type) monster from your hand, but its effects \(if any\) are negated"
     + LURE_HALF_RE,
     lambda m: (f".summonCard {{ fromHand := true, negate := true }} {card_filter(m['who'])} none", LURE_HALF)),
]


def aimed_match(x: str) -> dict | None:
    """The `Watch` (as a dict) of the sentence `x` if it is "When this card is targeted for an attack: ...", or None."""
    m = re.match(AIMED, x)
    if not m:
        return None
    body = x[m.end():]
    opt = body.startswith("You can ")
    body = body.removeprefix("You can ")
    for pat, fx in AIMED_DOES:
        if d := re.fullmatch(pat, body):
            effect = fx if isinstance(fx, str) else fx(d)
            effect, lure = effect if isinstance(effect, tuple) else (effect, None)
            flags = {"ready"} if "Attack Position" in (m["pos"] or "") else set()
            if m["once"]:
                flags.add("once")
            if opt:
                flags |= {"optional"} | ({"canMiss"} if x.startswith("When") else set())
            return {"when": ".targeted", "effect": effect, "flags": flags, "lure": lure}
    return None


WATCH_ATTR: list[str] = [""]  # the Attribute of the card being classified
# "This card must be face-up on the field to activate and to resolve this effect." (`Watch.stays`); the script of Witch
# Doctor of Sparta checks it too (`e:GetHandler():IsRelateToEffect(e)`, `IsFacedown()`), without the sentence
# "This effect can only be used once while this card is face-up on the field." (SetCountLimit(1) with
# EFFECT_FLAG_NO_TURN_RESET): within one turn the same as "Once per turn" (`Watch.once`). Wind-Up Knight
WATCH_ONCE = "This effect can only be used once while this card is face-up on the field."
WATCH_STAYS = "This card must be face-up on the field to activate and to resolve this effect."
STAYS_TOO = ("Witch Doctor of Sparta",)
# "When ...: You can" with EFFECT_FLAG_DELAY in the script, which cannot miss the timing
WATCH_DELAY = ("Biofalcon",)
# The effects of TRIG_DOES that belong to a timing of the card itself (the battle damage, the monster it fought, the
# monster it was used for)
OWN_ONLY = (".hurtGain", ".foe ", ".foe(", ".later", ".foeDo ", ".destroyFoe", ".banishFoe", "mat := true")


def watch_match(c: dict, x: str) -> dict | None:
    """The `Watch` (as a dict) of the sentence `x` of the monster `c`, or None: also with a cost ("When ...: You can
    <cost>; <effect>", `Watch.cost`, as in `trig_pays`) or with a second half (FOLLOWS, `Watch.follow`)."""
    if w := watch_plain(c, x):
        return w
    for y, cost in trig_pays(x):
        w = watch_plain(c, y)
        if w and "optional" in w["flags"] and not w.get("lure"):
            return dict(w, cost=cost)
    y, half = follow_of(x)
    w = watch_plain(c, y) if half else None
    if w is None or w.get("lure"):
        return None
    if "optional" in w["flags"] and re.fullmatch(r"\.mill \d \d", w["effect"]):
        w["effect"] += " true"      # `Duel.IsPlayerCanDiscardDeck` in the target function
    try:
        return dict(w, follow=lean_follow(half, w["effect"]))
    except Unsupported:
        return None


def watch_plain(c: dict, x: str) -> dict | None:
    """`watch_match` without a cost and a second half."""
    WATCH_ATTR[0] = "." + ATTR_LEAN[c["attribute"]] if c.get("attribute") else ""
    if w := aimed_match(x):
        return w
    # "Inflict 500 damage to your opponent each time ...": the other order
    if m := re.fullmatch(r"(.+?) each time (.+)\.", x):
        x = f"Each time {m[2]}, {m[1]}."
    for pat, make in WATCH_WHEN:
        if not (m := re.match(pat, x)):
            continue
        body = x[m.end():]
        opt = body[:7].lower() == "you can"
        try:
            when = make(m)
            does = ATTACK_DOES + TRIG_DOES if when.startswith((".foeAttack ", ".declares ")) else TRIG_DOES
            effect = next((e for b in (body, body[0].lower() + body[1:], body[0].upper() + body[1:])
                           if (e := match_template(does, b))), None)
        except Unsupported:
            continue
        if effect is None or any(k in effect for k in OWN_ONLY):
            continue
        name, pre = c["name"]["en"], m["pre"]
        battle = "by battle" in x[:m.end()]
        flags = {k for k, v in (("optional", opt), ("once", pre.startswith("Once per turn")),
                                ("canMiss", opt and pre.lower().endswith("when") and name not in WATCH_DELAY),
                                ("stays", name in STAYS_TOO), ("attack", when == ".foeAttack"),
                                ("damage", opt and battle)) if v}
        return {"when": when, "effect": effect, "flags": flags}
    return None


def watch_of(c: dict, text: str) -> tuple[str, dict | None]:
    """The text `text` of `c` without its trigger effect that watches other cards and the `Watch` (`watch_match`), or
    `text` and None. "You can only use each effect of "X" once per turn." as in `rise_of`."""
    en = c["name"]["en"]
    each = f' You can only use each effect of "{en}" once per turn.'
    body = text.removesuffix(each)
    sents = sentences(body)
    for i, x in enumerate(sents):
        w = watch_match(c, x)
        if w is None:
            continue
        after = sents[i + 1:]
        if after and after[0] == WATCH_STAYS:
            w["flags"].add("stays")
            after = after[1:]
        if after and after[0] == WATCH_ONCE:
            w["flags"].add("once")
            after = after[1:]
        if after and (o := re.fullmatch(RISE_ONCE, after[0])) and o[1] == en:
            w["flags"].add("nameOnce")
            after = after[1:]
        rest = " ".join(sents[:i] + after)
        if body != text:
            if "nameOnce" in w["flags"]:
                return text, None
            w["flags"].add("nameOnce")
            rest += f' You can only use this effect of "{en}" once per turn.' if rest else ""
        return rest, w
    return text, None


WATCH_ROWS: dict[str, dict] = {}  # the `watch` field -> its parts, for COVERAGE.md


def with_watch(c: dict, r: tuple | None, w: dict) -> tuple | None:
    """The classification `r` of the rest of a card's text with the effect `w` (`watch_of`), or None if they do not go
    together."""
    if r is None or any(k.startswith("watch := ") for k in r[0]):
        return None
    if "each effect" in c["text"]["en"] and not one_effect(r):
        return None
    k = "watch := some " + lean_watch(w)
    WATCH_ROWS[k] = w
    KEYWORD_ZH_DYN[k] = "自己的召唤的另一个诱发效果" if "me" in w["flags"] else "看别的卡的诱发效果"
    return r[0] + [k], *r[1:]


WATCH_FLAGS = ("optional", "canMiss", "once", "nameOnce", "stays", "attack", "ready", "damage", "me")


def lean_watch(w: dict) -> str:
    """The `Watch` as a Lean structure instance."""
    return (f'{{ when := {w["when"]}, effect := {w["effect"]}'
            + "".join(f", {k} := true" for k in WATCH_FLAGS if k in w["flags"])
            + (f', lure := some {w["lure"]}' if w.get("lure") else "")
            + (f', cost := {w["cost"]}' if w.get("cost") else "") + follow_field(w) + " }")


def watch_row(c: dict) -> dict | None:
    """The trigger effect that watches other cards (`watch_of`) of a card the model covers, if it has one."""
    if c["cardType"] != "Monster":
        return None
    text = drop_need(c).get("text", {}).get("en", "")
    if any(k in c["typeLine"] for k in EXTRA):
        text = text.partition("\n")[2].strip()
    THIS_CARD[0] = c["name"]["en"]
    text = in_turn(plain_text(text))
    for x in (text, reword(text)):
        if w := watch_of(c, x)[1]:
            return w
    return None


def watch_zh(w: dict) -> str:
    """When the effect `w` triggers, for COVERAGE.md."""
    names = (("optional", "可以不发动"), ("canMiss", "会错过时点"), ("once", "1 回合 1 次"),
             ("nameOnce", "按卡名 1 回合 1 次"), ("stays", "结算时也要表侧表示在场上"),
             ("me", "只看这张卡自己"), ("attack", "这张卡是攻击表示"), ("ready", "发动时这张卡是攻击表示"), ("damage", "伤害步骤也能发动"))
    lure = {None: [], LURE_HALF: ["攻击对象转移为那只怪兽，攻击怪兽的攻击力变成一半"]}.get(
        w.get("lure"), ["攻击对象转移为那只怪兽，马上进行伤害计算"])
    pay = ["代价：" + ign_cost_zh(w["cost"])] if w.get("cost") else []
    return "、".join([f'`{w["when"]}`'] + [z for k, z in names if k in w["flags"]] + lure + pay)


def rise_row(c: dict) -> dict | None:
    """The effect that Special Summons the card itself (`rise_of`) of a card the model covers, if it has one."""
    text = in_turn(drop_need(c).get("text", {}).get("en", "")) if c["cardType"] == "Monster" else ""
    for x in (text, reword(text)):
        if (r := rise_of(c, x)[1]):
            return r
    return None


def lean_rise(r: dict) -> str:
    """The `Rise` as a Lean structure instance."""
    fields = [f"{k} := true" for k in ("hand", "grave") if r.get(k)]
    fields += [f"{k} := {r[k]}" for k in ("cond", "cost") if r.get(k)] + (["send := true"] if r.get("send") else [])
    fields += [f"effect := {r['effect']}"] if r.get("effect") else []
    fields += [f"{k} := true" for k in ("first", "dfn", "down", "atk", "ban") if r.get(k)]
    fields += [f"lim := {r['lim']}"] if r.get("lim") else []
    fields += [f"oath := {{ {r['oath']} }}"] if r.get("oath") else []
    fields += ["once := true"] if r.get("once") else []
    fields += [f"on := some {lean_watch(r['on'])}"] if r.get("on") else []
    return "{ " + ", ".join(fields) + " }"


def pick_zh(cost: str) -> str:
    """A `Cost.pick` for COVERAGE.md."""
    m = re.fullmatch(r"\.pick \{ (?:n := (\d+), )?f := (\{.*?\}), ([^{}]*?)(?:, how := \.(\w+))? \}", cost)
    src = "、".join(zh for k, zh in (("hand", "手卡"), ("field", "场上"), ("deck", "卡组")) if f"{k} := true" in m[3])
    if "all := true" in m[3]:       # only the player's monsters (Legendary Maju Garzett)
        return "解放自己场上的全部怪兽（1 只以上）"
    what = f"{src}的 {m[1] or 1} 张{'以上的' if 'more := true' in m[3] else ''}卡 `{m[2]}`"
    return {None: f"把{what} 送去墓地", "banish": f"除外{what}", "reveal": f"给对方看{what}",
            "tribute": f"解放{what}"}[m[4]] + ("（里侧表示的也可以）" if "down := true" in m[3] else "")


def rise_cost_zh(r: dict) -> str:
    """The cost of a `Rise` for COVERAGE.md."""
    cost = r.get("cost", "")
    if cost.startswith(".pick"):
        return pick_zh(cost)
    if m := re.fullmatch(r"\.tribute (\d+) (\{.*\})", cost):
        return f"解放 {m[1]} 只 `{m[2]}`"
    if m := re.fullmatch(r"\.payLP (\d+)", cost):
        return f"支付 {m[1]} 基本分"
    if m := re.fullmatch(r"\.detach (\d+)", cost):
        return f"取除自己场上的怪兽的 {m[1]} 个超量素材"
    m = re.fullmatch(r"\.(discard|banishGY|bottom) (\d+)(?: (\{.*?\}))?(?: true)?", cost)
    if not m:
        return ""
    what = "" if not m[3] or m[3] == NO_CARD else f" `{m[3]}`"
    if m[1] == "banishGY":
        return f"除外自己墓地 {m[2]} 张卡" + what
    if m[1] == "bottom":
        return f"{m[2]} 张手卡放回卡组最上面"
    return ("从手卡把 {} 张卡送去墓地" if r.get("send") else "丢弃 {} 张手卡").format(m[2]) + what


def rise_notes_zh(r: dict) -> str:
    """The other fields of a `Rise` for COVERAGE.md."""
    o = tuple(x for x in re.findall(r"(\w+) := (some \{.*?\}|true)(?=, |$)", r.get("oath", "")))
    return "、".join(x for x in (
        "里侧守备表示" if r.get("down") else "守备表示" if r.get("dfn") else "攻击表示" if r.get("atk") else "",
        "从场上离开的场合除外" if r.get("ban") else "",
        "这回合不能攻击" if r.get("lim") else "", "这回合自己" + oath_zh(o) if o else "") if x)


def trigger_and_ignition(c: dict, text: str, hard: bool = False) -> tuple[list[str], dict | None, dict] | None:
    """An ignition effect with keyword sentences and at most one trigger, in any order (the fields of `MonsterSpec` do
    not depend on each other): Karakuri Shogun mdl 00 "Burei", Jurrac Tyrannus, Piercing Moray, Number 17: Leviathan
    Dragon.
    `hard`: the text had a closing "You can only use this effect of "<this card>" once per turn.", which is about the
    last effect only, here the ignition effect (Gagaga Sister). "You can only use each effect of "<this card>" once per
    turn." is about both, each counted apart (`SetCountLimit(1,id)` and `SetCountLimit(1,id+1)`; `State.used` has the
    kind of the effect as well): Galaxy Summoner."""
    each = f' You can only use each effect of "{c["name"]["en"]}" once per turn.'
    if text.endswith(each) and not hard:
        r = trigger_and_ignition(c, text.removesuffix(each), hard=True)
        return (r[0], dict(r[1], once=True), r[2]) if r and r[1] else None

    only = f'You can only use this effect of "{c["name"]["en"]}" once per turn.'

    def go(sents: list[str], kws: list[str], t: dict | None, g: dict | None):
        if not sents:
            return (kws, t, g) if g else None
        k = keyword_of(sents[0])
        if k:
            r = go(sents[1:], kws + [k], t, g)
            if r:
                return r
        for n in range(1, len(sents) + 1):
            part = " ".join(sents[:n])
            x = match_template(MONSTER_TRIGGER_TEMPLATES, part) if t is None else None
            # the sentence right after the trigger is about the trigger alone: Vision HERO Vyon
            k = n + (len(sents) > n and sents[n] == only)
            r = go(sents[k:], kws, dict(x, once=k > n), g) if x and not x.get("tribute") else None
            if r:
                return r
            x = ignition_of(part) if g is None else None
            # ... and right after the ignition effect about that alone: Thoroughbred Elf
            named = {"nameOnce": True} if k > n else {}
            r = go(sents[k:], kws, t, dict(x, send=send_cost(part, x["cost"]), **named)) if x else None
            if r:
                return r
        return None

    sents = sentences(text)
    r = go(sents, [], None, None)
    if r and hard:
        # the ignition effect is the last one
        if not r[1] or r[2]["nameOnce"] or not any(ignition_of(" ".join(sents[k:]))
                                       for k in range(1, len(sents))):
            return None
        r = (r[0], r[1], dict(r[2], nameOnce=True))
    if not r or not (r[2]["once"] or r[2]["nameOnce"] or r[2]["cost"] != ".none"):
        return None
    kws = r[0]
    names = [k.split(" := ")[0] for k in kws]
    if len(names) != len(set(names)) or not screen_ok(c, kws) or r[2]["effect"] == ".trig .turnSet":
        return None
    return r


# Gemini monsters (`MonsterSpec.gemini`, aux.EnableDualAttribute): "This card is treated as a Normal Monster while
# face-up on the field or in the GY. While this card is a Normal Monster on the field, you can Normal Summon it to have
# it become an Effect Monster with this effect." (GEMINI_RE), then the effects, one "● ..." each, which are those of an
# Effect Monster. `Monster.doze` and `Monster.wake` (YuGiOh/Basic.lean) say when it has them.
GEMINI_RE = (r"This card is treated as a Normal Monster while face-up on the field or in the (?:GY|Graveyard)\. While "
             r"this card is (?:face-up|a Normal Monster) on the field, you can Normal Summon it to have it "
             r"(?:be treated as|become) an Effect Monster with (?:this effect|these effects)[.:]\s*")
# "The original ATK of this card becomes 2100." (EFFECT_SET_BASE_ATTACK with the condition `aux.IsDualState`):
# `MonsterSpec.madeStat`, which `Monster.wake` puts in force. Goggle Golem, Dawnbreak Gardna, Phantom Dragonray Bronto
GEMINI_STAT_RE = r"The original (ATK|DEF) of this card becomes (\d+)\.\s*"


def classify_gemini(c: dict):
    """`classify_monster` of a Gemini monster: the effects it has as an Effect Monster."""
    text = c.get("text", {}).get("en", "")
    m = re.match(GEMINI_RE, text)
    if not m or c.get("typeLine", [])[1:] not in (["Gemini"], ["Gemini", "Effect"]):
        return None
    rest = " ".join(x.strip().removeprefix("●").strip() for x in text[m.end():].split("\n") if x.strip())
    # Phantom Dragonray Bronto's sentences as the ones of Goblin Attack Force (KEYWORD_SENTENCES)
    made, rest = [], rest.replace(". This card's battle position cannot", ", and its battle position cannot").replace(
        "your next turn, except with a card effect.", "your next turn.")
    if s := re.match(GEMINI_STAT_RE, rest):
        atk, dfn = (s[2], c["def"]) if s[1] == "ATK" else (c["atk"], s[2])
        made, rest = [f"madeStat := some ({atk}, {dfn})"], rest[s.end():]
        KEYWORD_ZH_DYN[made[0]] = f"再度召唤后原本的攻击力·守备力是 {atk}/{dfn}"
    r = classify_monster(dict(c, typeLine=[c["typeLine"][0], "Effect"], text=dict(c["text"], en=rest))) if rest \
        else ([], None, None, None, None)
    # Its effects are only those on the field.
    if r is None or r[1] or any(k.split(" := ")[0] in GEMINI_NOT for k in r[0]):
        return None
    return made + r[0], *r[1:]


# What `Monster.doze` does not take away: conditions of being Summoned and effects in the hand or the GY
GEMINI_NOT = ("proc", "freeSummon", "oneTribute", "noSpecial", "nomi", "noSpDeck", "graveFx", "rise", "madeStat",
              "tributeAttrs", "doubleTribute")


# The abilities that are effects activated in the hand or the GY: they have their own tables in COVERAGE.md
OFF_FIELD_FX = ("graveFx := ", "rise := ", "watch := ", "burial := ", "exile := ")
# Sentences about what happens before or after the part of the turn the model covers (from the start of Main Phase 1 to
# the end of Main Phase 2), or cannot happen in it: the "Fortune Lady" monsters' Level goes up in the Standby Phase, and
# only then (nothing in the model changes a Level); Fortune Lady Every and Leafplace Plaice come back in the opponent's
# End Phase and in your Standby Phase.
OUT_OF_TURN = "|".join((
    r"(?:Once per turn, during your Standby Phase: Increase this card's Level by 1 \(max\. 12\)|During each of your "
    r"Standby Phases, increase the Level of this card by 1 \(max 12\))(?:, then, you can banish 1 face-up monster your "
    r"opponent controls)?\.",
    r"When the Level of this card increases, inflict \d+ damage to your opponent\.",
    r"During your opponent's End Phase, if this card is in your GY: You can banish 1 other Spellcaster monster from "
    r'your GY; Special Summon this card\. You can only use this effect of "[^"]+" once per turn\.',
    r"During your Standby Phase, if this card is in your hand or GY and your opponent has more cards in their GY than "
    r'you: You can Special Summon this card\. You can only use this effect of "[^"]+" once per turn\.',
    # Watch Cat: "during your End Phase", and the closing sentence is about each effect apart
    r"During your End Phase, if this card was Special Summoned this turn: You can banish this card; Set 1 Continuous "
    r"Spell directly from your Deck\.",
    # The Elemental Lords: a later turn
    r"If this face-up card leaves the field, skip the Battle Phase of your next turn\.",
    # Odin, Father of the Aesir: by its effect in the End Phase; Ultimate Insect LV1: in the Standby Phase
    r"When Summoned this way: You can draw 1 card\.",
    # Majestic Mech - Goryu, Pyrotech Mech - Shiryu: Tribute Summoned with 1 Tribute (ONE_TRIBUTE_RE)
    r"If Summoned this way, during (?:the|each) End Phase: (?:Send it to the (?:GY|Graveyard)|You take \d+ damage)\.",
    r"\(You cannot activate this effect the turn this card is Normal Summoned, Special Summoned, or flipped "
    r"face-up\.\)",
    # Giant Orc, Goblin Black Ops, Indomitable Fighter Lei Lei (`defAtBattleEnd` for the sentence before it): it
    # attacked, so its battle position cannot be changed by hand this turn anyway
    r"(?:This card's battle position cannot be changed until the end of your next turn, except with a card effect"
    r"|It cannot change its battle position until the end of your next turn)\."))
# Both hands are open in the model (the solver sees every card), so EFFECT_PUBLIC changes nothing: Ceremonial
# Bell, Mind on Air, Thousand-Eyes Jellyfish.
HANDS_SHOWN = r"(?:Your opponent must play with|Both players must keep) their hands? revealed\."
OUT_OF_TURN += "|" + HANDS_SHOWN
# Destiny HERO - Double Dude: an effect in the Standby Phase, and the sentence about it
OUT_OF_TURN += ("|" + r'During your Standby Phase, if this card was destroyed since your last Standby Phase: You can '
                r'Special Summon 2 "Double Dude Tokens" \([^()]+\)\. This card must be in your (?:GY|Graveyard) to '
                r"activate and to resolve this effect\.")
# Also whole sentences about a Draw Phase, a Standby Phase or an End Phase: "Once per turn, during your Standby Phase:
# ...", "During the End Phase, if ...: ...", "At the beginning of your Draw Phase, ...". The first two are over when the
# part of the turn the model covers begins, the End Phase comes after it.
PHASE_SENTENCE = (
    r"(?:Once per turn, |Once )?(?:during|at the (?:beginning|start) of) (?:the|each|either|your|each of your|"
    r"your next|your opponent's|each player's|either player's)(?: next)? (?:Draw|Standby|End) Phases?\b.*",
    r"As long as this card remains (?:in )?face-up (?:Attack Position |Defense Position )?on your side of the field, "
    r"increase your Life Points by \d+ points during each of your Standby Phases\.",
    r"This card's controller takes \d+ damage during each of their Standby Phases\.",
    r"If this card is in face-up Defense Position during your End Phase, .*",
    r"If this card was Normal Summoned, during the End Phase of the Summoning player's next turn: .*",
    r"The banished monster returns to the opponent's field during the End Phase of this turn\.",
    r"This card is destroyed during your second Standby Phase after activation\.",
    r"While this card is face-up on the field, you can .* instead of conducting your normal draw during your Draw "
    r"Phase\.")
NO_SP_DECK = "Cannot be Special Summoned from the Deck. "
NO_SPECIAL = ("Cannot be Special Summoned.", "This card cannot be Special Summoned.")


def phase_out(sents: list[str]) -> list[bool]:
    """Which of the sentences are PHASE_SENTENCE, or 'You can only use this effect of "X" once per turn.' right after
    one (it is about that effect: Sinister Serpent, Focused Aquamirror, Knight Day Grepher; the same for "You cannot
    Special Summon during the turn you activate this effect, except by the effect of ...": Rank-Up-Magic Astral
    Force), or the condition "to activate and to resolve this effect" (NEED_RE) right after one: Red Dragon
    Archfiend."""
    out = [any(re.fullmatch(p, x, re.I | re.S) for p in PHASE_SENTENCE) for x in sents]
    return [o or (i > 0 and out[i - 1] and re.fullmatch(r'You can only use this effect of "[^"]+" once per turn\.|You '
                                                        r"cannot Special Summon during the turn you activate this "
                                                        r'effect, except by the effect of "[^"]+"\.|' + NEED_RE, x)
                  is not None) for i, (o, x) in enumerate(zip(out, sents))]


OF_EACH = ("You can only activate 1 ", "You can only use each effect of ")


def in_turn(text: str) -> str:
    """`text` without the sentences of OUT_OF_TURN and PHASE_SENTENCE. Left as it is: a text with damage to the opponent
    in the End Phase (it could still win the turn: Elemental HERO Lady Heat), and one with "You can only ..." later on
    (it can be about the effect that would be left out), except right after such a sentence (`phase_out`)."""
    text = re.sub(rf"(?:^|(?<=\. ))(?:{OUT_OF_TURN})(?:\s+|$)", "", text).strip()
    sents = sentences(text)
    out = phase_out(sents)
    if not any(out) or any(o and "End Phase" in x and "nflict" in x for o, x in zip(out, sents)) \
            or any(x.startswith("You can only ") and not x.startswith(OF_EACH) and not o
                   for o, x in list(zip(out, sents))[out.index(True):]):
        return text
    return " ".join(x for o, x in zip(out, sents) if not o)


# Parts of a sentence about the End Phase: "..., also destroy it during the End Phase", "banish it until the End Phase"
# (it comes back after the part of the turn the model covers).
END_CLAUSE = (
    r"(?:,|;) (?:but|and|also|then),? (?:(?:it is |they are )?(?:destroyed|banished|returned)|(?:destroy|banish|return|"
    r"shuffle|send) (?:it|them|that (?:monster|target)))(?: (?:to|into) the (?:hand|Deck|Extra Deck|GY))? during "
    r"the End Phase(?: of this turn)?(?=\.)",
    r", also skip your next Draw Phase(?=\.)",
    r"(?<=banish it) until the End Phase(?=\.)", r"(?<=banish that target) until the End Phase(?=\.)")
PHASE_TIME = r"until (?:the End Phase(?: of this turn)?|your next Standby Phase)(?=\.)"

# Black Luster Soldier - Envoy of the Beginning: its first effect only without an attack announced this turn (the cost's
# `GetAttackAnnouncedCount()==0`), and then the card cannot attack, so "1 of these effects" is the first one once per
# turn and the second one whenever it attacked.
ONE_OF_THESE = (r"(Once per turn)(?:, y|: Y)ou can activate 1 of these effects\.\s*● Target( [^●]+?)\s*"
                r"●\s*(If this attacking card destroys [^●]+)$")
# Blackwing - Tornado the Reverse Wind: "you cannot ... for the rest of this turn, ..., also Special Summon that
# monster" with the restriction behind the Special Summon, as the scripts register it (FOLLOWS)
OATH_FIRST = (r"(?<=; )(you cannot Special Summon monsters from the Extra Deck for the rest of this turn, except "
              r'"[^"]+" monsters), also (Special Summon that monster, but its effects are negated)(?=\.)')
# Element Dragon and the other "Element" monsters: one effect per Attribute that a face-up monster on the field has
ELEMENT_LINE = rf"● ({ATTR_RE}): ([^●]+?)\s*(?=●|$)"
ELEMENT_FX = (r"(?:This monster gets|Gains) the following effect\(s\) while there is a monster\(s\) with the following "
              rf"Attribute\(s\) on the field[.:]\s+((?:● {ATTR_RE}: [^●]+)+)")


# Older wordings with the newer one: the scripts of the effects have EFFECT_FLAG_CARD_TARGET: Iron Chain
# Repairman, Sky Scourge Enrise, Anteatereatingant.
OLD_WORDS = [
    # Unifrog
    (r"(?:^|(?<=[.\n] )|(?<=\n))Can attack directly\.", "This card can attack directly."),
    # Catnipped Kitty: `aux.nzdef` (SET_SCRIPT), a face-up monster
    (r"Once per turn, you can make the DEF of 1 monster on your opponent's side of the field 0 until the end of this "
     r"turn\.", "Once per turn: You can target 1 monster your opponent controls; its DEF becomes 0 until the end of "
     "this turn."),
    # Duelittle Chimera and the other Link-2 monsters of the Attributes: two sentences like Little Chimera
    (r"(All [^.,]+? monsters on the field gain \d+ (?:ATK/DEF|ATK and DEF)), also all ", r"\1. All "),
    # Watthopper: EFFECT_CANNOT_SELECT_BATTLE_TARGET and EFFECT_CANNOT_BE_EFFECT_TARGET (`aux.tgoval`)
    (r'Your opponent cannot select another face-up ("[^"]+" monster) as an attack target, or target them with card '
     r"effects\.", r"Your opponent cannot target face-up \1s for attacks, except this one. Your opponent cannot target "
     r"other face-up \1s with card effects."),
    # Chain Dog
    (r"If this card is in the Graveyard: You can Special Summon this card, and if you do, banish it when it leaves the "
     r"field\.", "If this card is in your GY: You can Special Summon this card, but banish it when it leaves the "
     "field."),
    (r"This card cannot be Special Summoned except by removing from play (.+?) (?:in|from) your Graveyard\.",
     r"Must be Special Summoned (from your hand) by banishing \1 from your GY."),
    (r"This card cannot be Special Summoned except by sending (\d+) Spell or Trap Cards you control to the Graveyard\.",
     r"Must be Special Summoned (from your hand) by sending \1 Spells/Traps you control to the GY."),
    (r"(When this card destroys a monster by battle and sends it to the (?:Graveyard|GY)), inflict", r"\1: Inflict"),
    (r'Once per turn, you can Special Summon 1 ([^.,]+? monster) from your Graveyard(, except "[^"]+")?\.',
     r"Once per turn: You can target 1 \1 in your GY\2; Special Summon it."),
    (r"Once per turn, you can remove from play 1 face-up monster on the field\.",
     r"Once per turn: You can target 1 face-up monster on the field; banish it."),
    (r"Once per turn, you can destroy 1 Spell or Trap Card your opponent controls\.",
     r"Once per turn: You can target 1 Spell/Trap your opponent controls; destroy it."),
    # The negations of `chain_fx`. The scripts of Curse of Royal and Carrierroid ask for a target and for destroying
    # Spells and Traps apart from each other
    (r"Negate the activation and the effect of a Spell or Trap Card that includes the effect of destroying 1 Spell or "
     r"Trap Card and destroy it\.",
     r"When a Spell/Trap Card is activated that targets and would destroy exactly 1 Spell/Trap on the field (and no "
     r"other cards): Negate the activation, and if you do, destroy it."),
    (r"Negate the activation of a Spell, Trap, or Effect Monster's effect that targets a card\(s\) in the Graveyard, "
     r"and destroy it\.",
     r"When a Spell/Trap Card, or monster effect, is activated that targets a card(s) in the GY: Negate the "
     r"activation, and if you do, destroy it."),
    (r'You can only activate this card when ("[^"]+") is activated\. (Negate the effect of the \1 )',
     r"When \1 is activated: \2"),
    (r"When an Effect Monster's effect to destroy a Spell or Trap Card\(s\) on the field is activated, you can send 1 "
     r"card from your hand to the Graveyard to negate its activation and destroy the card\.",
     r"When a monster effect is activated that would destroy a Spell/Trap(s) on the field (Quick Effect): You can send "
     r"1 card from your hand to the GY; negate the activation, and if you do, destroy that card."),
    (r"When an opponent activates a card's effect that targets and destroys a Spell or Trap Card\(s\) you control, you "
     r"can discard 1 card to negate its activation and destroy the card\.",
     r"When your opponent activates a card or effect that targets and would destroy a Spell/Trap(s) you control (Quick "
     r"Effect): You can discard 1 card; negate the activation, and if you do, destroy that card."),
    # `re:IsHasType(EFFECT_TYPE_ACTIVATE)` or a monster's effect: no effects of face-up Spells and Traps
    (r"When your opponent activates a card's effect that inflicts damage, you can discard this card to negate its "
     r"activation and destroy it\.",
     r"When your opponent activates a Spell/Trap Card, or monster effect, that inflicts damage (Quick Effect): You can "
     r"discard this card; negate the activation, and if you do, destroy it."),
    (r"(Once per turn, when a Special Summoned monster your opponent controls activates its effect), you can negate "
     r"the activation\.", r"\1 (Quick Effect): You can negate the activation."),
    # Ash Blossom & Joyous Spring, Ghost Belle & Haunted Mansion: the bullets of one of them stand for the whole list
    (r"that includes any of these effects (\(Quick Effect\): You can discard this card; negate that effect\.)"
     r"\s*● Add a card from the Deck to the hand\.\s*● Special Summon from the Deck\.\s*● Send a card from the Deck to "
     r"the GY\.\s*", r"that would add, Special Summon or send a card from the Deck \1 "),
    (r"that includes any of these effects (\(Quick Effect\): You can discard this card; negate that activation\.)"
     r"\s*● Add a card\(s\) from the GY to the hand, Deck, and/or Extra Deck\.\s*● Special Summon a Monster Card\(s\) "
     r"from the GY\.\s*● Banish a card\(s\) from the GY\.\s*",
     r"that would add, Special Summon or banish a card from the GY \1 ")]


def reword(text: str) -> str:
    """`text` with OLD_WORDS in the newer wording, without END_CLAUSE, with ONE_OF_THESE and ELEMENT_FX as sentences of
    their own, and "until the End Phase" (PHASE_TIME) as "until the end of this turn" (also "ATK and DEF" as
    "ATK/DEF": Wild Tornado's text has both)."""
    for p, new in OLD_WORDS:
        text = re.sub(p, new, text)
    for p in END_CLAUSE:
        text = re.sub(p, "", text)
    text = re.sub(ONE_OF_THESE, r"\1: You can target\2 \3", text)
    text = re.sub(OATH_FIRST, r"\2, also \1", text)
    if m := re.fullmatch(ELEMENT_FX, text):
        text = " ".join(f"While there is a {a} monster on the field, {x[0].lower()}{x[1:]}"
                        for a, x in re.findall(ELEMENT_LINE, m[1]))
    return re.sub(PHASE_TIME, "until the end of this turn", text).replace(" ATK and DEF ", " ATK/DEF ")


def reword_once(c: dict, text: str) -> str:
    """`text` of `c` with two wordings of "once per turn" changed. "A. You can only use each of the following effects of
    "X" once per turn. B. C.", if A has no activated effect (no ":" or ";": Cyber Dragon, the Luminous Mech Dragon), is
    "A. B. C. You can only use each effect of "X" once per turn.". A Spell/Trap with "each effect" or "1 "X" effect per
    turn" whose other effect is only used outside the turn of the model (`left_out`: Branded in White, Witchcrafter
    Confusion Confession) can only be activated once per turn."""
    en = c["name"]["en"]
    follows = f'You can only use each of the following effects of "{en}" once per turn. '
    a, sep, b = text.partition(follows)
    if sep and c["cardType"] == "Monster" and not re.search("[:;]", a):
        return f'{a}{b} You can only use each effect of "{en}" once per turn.'
    if c["cardType"] != "Monster" and len(left_out(c)) == 1:
        for end in (f' You can only use each effect of "{en}" once per turn.',
                    f' You can only use 1 "{en}" effect per turn, and only once that turn.'):
            rest = text.removesuffix(end)
            if rest != text and "banish this card" not in rest:
                return f'{rest} You can only activate 1 "{en}" per turn.'
    return text


def used_up(c: dict) -> bool:
    """Whether the once per turn of a Spell/Trap is one of its effects ("You can only use each effect of ...",
    `reword_once`), not of its activation: a negated activation counts too (`Card.usedUp`)."""
    return c["cardType"] != "Monster" and reword_once(c, c["text"]["en"]) != c["text"]["en"]


# Kinds of monsters that a filter names and that the templates do not have: the `CardFilter` fields between « and »
# stand for the words (`card_filter`), so every template with an archetype (SERIES_RE, WHO_RE) reads them. The scripts:
# `IsType(TYPE_TUNER)`, `not c:IsType(TYPE_TUNER)` (Gusto Egul), `IsType(TYPE_PENDULUM)` (Performapal Salutiger),
# `IsType(TYPE_FLIP)` (Spirit of the Fall Wind), `IsType(TYPE_RITUAL)`, `IsType(TYPE_SPIRIT)`, `IsType(TYPE_EFFECT)`
# (Genex Power Planner), "Level 3, 4 or 5" (Mermaid Shark). The text of the materials is left alone.
KIND_WORDS = [
    (r'("[^"]+") monster from your Deck to your hand, except a Pendulum Monster', r"\1 «only some .noPendulum» monster "
     "from your Deck to your hand"),
    (rf'non-Tuner ((?:{ATTR_RE} )?(?:{RACES_RE})? ?(?:"[^"]+"(?: or "[^"]+")?)?) ?monster',
     r"\1 «only some .noTuner» monster"),
    (r"\bTuner(?: monster| Monster|(?=[;,. ]))", "«only some .tuner» monster"),
    (r"\bPendulum Monster", "«only some .pendulum» monster"),
    (r"\bRitual Monster", "«only some .ritual» monster"),
    (r"\bEffect Monster", "«only some .effect» monster"),
    (r"\b[Ss]pirit monster", "«only some .spirit» monster"),
    (r"\b(?:Flip|FLIP) monster", "«only some .flip» monster"),
    (r"\b(Fusion|Synchro|Xyz|Link) Monster", lambda m: f"«how some .{m[1].lower()}» monster"),
    (rf"\bLevel (\d+), (\d+) or (\d+) ({RACE_RE})(?:-Type)? monster", lambda m:
     f"{m[4]} «minLevel {m[1]}, maxLevel {m[3]}» monster" if int(m[3]) - int(m[1]) == 2 else m[0]),
]


def or_kind(classify):
    """`classify`, and if it does not know the text of a card, once more with the kinds of monsters in it marked for
    `card_filter` (KIND_WORDS); the result must have the fields of every mark."""
    @functools.wraps(classify)
    def f(c: dict):
        r = classify(c)
        text = c.get("text", {}).get("en", "")
        head, body = "", text
        if any(k in c.get("typeLine", []) for k in EXTRA):
            head, sep, body = text.partition("\n")
            head += sep
        new = body
        for pat, mark in KIND_WORDS:
            new = re.sub(pat, mark, new)
        if r is not None or new == body:
            return r
        new = re.sub(" +", " ", new)
        r = classify(dict(c, text=dict(c["text"], en=head + new)))
        marks = [x.replace(" ", " := ", 1) for m in re.findall("«([^»]+)»", new) for x in m.split(", ")]
        return r if all(str(r).count(x) >= marks.count(x) for x in marks) else None
    return f


def or_reworded(classify):
    """`classify`, and if it does not know the text of a card, once more with the text changed by `reword` and
    `reword_once`."""
    @functools.wraps(classify)
    def f(c: dict):
        r = classify(c)
        text = c.get("text", {}).get("en", "")
        if r is None and (new := reword(reword_once(c, text))) != text:
            return classify(dict(c, text=dict(c["text"], en=new)))
        return r
    return f


# The monsters of "except ... monsters" in an oath
OATH_FILTER_RE = rf"(?:{ATTR_RE} )?(?:{RACES_RE})?{SERIES_RE}"
# The second half of an effect, handled right after the first (`Follow`, `State.followed`), without a choice: "...;
# destroy it, then ..." (`Follow.wait`: `Duel.BreakEffect`), "..., and if you do, ...", "..., also ..." (at the same
# time). The first half is classified as if the second were not there; what it must have done (`Did`) follows from its
# effect (`did_of`), and "also you cannot ... for the rest of this turn" (`Effect.swear`, registered by the operation of
# the scripts in any case) needs nothing. (pattern, lambda m: (`Next`, other `Follow` fields))
SWEAR_SP = (rf"you cannot Special Summon(?: monsters)? for the rest of this turn, except (?P<f>{OATH_FILTER_RE}) "
            rf"?monsters")
# The cards to choose from in a second half with a choice (`Next.pick`), read by `cost_filter`
PICK_RE = r"(?:[^.,;]*? )?(?:card|[Mm]onster|Spell|Trap)"
# After a first half that only aims at a monster (`More.aim`): what is Special Summoned is tied to it (`Kin.tie`).
# `IsRelateToEffect(e) and IsFaceup()` (`Did.still`) on resolution; on activation there has to be a free zone and a
# monster for the target (`Follow.room`, `Follow.mate`). Machine Duplication; Raidraptor - Call; Windwitch Chimes;
# Ljosalf of the Nordic Alfar; Asceticism of the Six Samurai (`IsAttack(atk)`, destroyed after the modelled turn).


def tie_half(e: str, **tie: str) -> tuple[str, dict]:
    """The second half of AIM_FOLLOWS with the effect `e`."""
    return f".pick ({e}) false (.tie {tie_lean(**tie)})", {"did": "still", "room": "true", "mate": "true"}


AIM_FOLLOWS = [
    (r"; Special Summon up to (\d) monsters from your Deck with the same name as that face-up monster",
     lambda m: tie_half(f".swarm {{ f := {{}}, most := {m[1]} }}", name="some true")),
    (r"; Special Summon 1 monster with the same name as that monster on the field from your hand or Deck in Defense "
     r"Position", lambda m: tie_half(".summonCard .handOrDeck {} (some .defense)", name="some true")),
    (r'; Special Summon 1 ("[^"]+") monster with a different name from your Deck in Defense Position',
     lambda m: tie_half(f".summonCard .deck {strict_filter(m[1])} (some .defense)", name="some false")),
    (r'; Special Summon 1 ("[^"]+") monster from your hand with a Level less than or equal to that face-up monster\'s '
     r"Level", lambda m: tie_half(f".summonCard .hand {strict_filter(m[1])} none", lv="some (.most 0)")),
    (r'; Special Summon 1 ("[^"]+") monster from your Deck with the same ATK but a different name, and if you do, '
     r"destroy it during the End Phase of this turn",
     lambda m: tie_half(f".summonCard .deck {strict_filter(m[1])} none", name="some false", atk="true")),
]
# "if you have 3 or more Spells in your GY"
SPELLS_IN_GY = r"if you have (\d+) or more Spells in your GY"
FOLLOWS = AIM_FOLLOWS + [
    # Psychokinesis
    (r", and if you do, take (\d+) damage", lambda m: (f".fx (.damage 0 {m[1]})", {})),
    # Soul Taker (the opponent gains the LP, `Next.fx` with `foe`)
    (r", then your opponent gains (\d+) LP", lambda m: (f".fx (.gainLP {m[1]}) .none true", {})),
    # Stamping Destruction (the damage goes to the controller of the destroyed card)
    (r", and if you do, inflict (\d+) damage to its controller", lambda m: (f".burn {m[1]}", {})),
    # Assault on GHQ
    (r", then send (\d+) cards from the top of your opponent's Deck to the (?:GY|Graveyard)",
     lambda m: (f".fx (.mill 0 {m[1]})", {})),
    # Solar Recharge: it can only be activated with 4 cards in the Deck (`Follow.deck`: 2 to draw, 2 to send)
    (r"(?<=draw 2 cards), then send the top (\d+) cards of your Deck to the (?:GY|Graveyard)",
     lambda m: (f".fx (.mill {m[1]} 0)", {"deck": 2 + int(m[1])})),
    # Gogogo Giant, Gogogo Ghost, Superheavy Samurai Magnet, Goblindbergh
    (r"(?:, then|, also, after that,) change this card to Defense Position",
     lambda m: (".fx (.selfPos { atk := true }) .me", {})),
    # Mathmech Equation
    (r", and if you do, it gains (\d+) ATK until the end of this turn",
     lambda m: (f".fx (.pump {{ n := {m[1]} }}) .landed", {})),
    # Ayers Rock Sunrise
    (rf", and if you do, all face-up monsters your opponent currently controls lose (\d+) ATK for each "
     rf"(?P<r>{RACES_RE}) monster currently in your GY, until the end of this turn",
     lambda m: (f".fx (.raise {{ mine := false, opp := true, up := false, n := {m[1]}, per := some {{ myGrave := "
                f"some {card_filter(m['r'])} }} }})", {})),
    # Masked HERO Acid: the face-up ones there are then
    (r"(?<=Destroy as many Spells and Traps your opponent controls as possible), and if you do, all monsters they "
     r"control lose (\d+) ATK",
     lambda m: (f".fx (.raise {{ mine := false, opp := true, up := false, n := {m[1]} }})", {"did": "swept"})),
    # Sky Striker Ace - Azalea: counted on resolution, the destroyed card is in the GY then; this card is sent if it is
    # still on the field (`IsRelateToEffect`)
    (r", then, if you have (\d+) or less Spells in your GY, send this card to the (?:GY|Graveyard)",
     lambda m: (".fx (.sendMonster { f := { faceDown := true } }) .me",
                {"piles": f"[{{ f := {{ sort := .spell none }}, most := some {m[1]} }}]"})),
    # Thoroughbred Elf
    (r", then this card gains (\d+) ATK until the end of your opponent's turn",
     lambda m: (f".fx (.grow {{ n := {m[1]} }}) .me", {})),
    # Heroic Champion - Kusanagi (`IsRelateToEffect(e) and IsFaceup()`)
    (r", then this card gains (\d+) ATK", lambda m: (f".fx (.grow {{ n := {m[1]} }}) .me", {})),
    # Number 65: Djinn Buster, Xyz Reflect
    (r"(?<=egate the activation), and if you do, inflict (\d+) damage to your opponent",
     lambda m: (f".fx (.damage {m[1]} 0)", {})),
    (r"(?<=if you do, destroy it), then inflict (\d+) damage to your opponent",
     lambda m: (f".fx (.damage {m[1]} 0)", {})),
    # Karma Cut
    (r", then banish all cards with the same name as that monster from your opponent's (?:GY|Graveyard)",
     lambda m: (".twins", {})),
    # Power Bond
    (r", and it gains ATK equal to its original ATK", lambda m: (".boost", {})),
    # Pyrorex the Elemental Lord: `math.floor(atk/2)` to both players at once (`Duel.RDComplete`)
    (r", and if you do, both players take damage equal to half the original ATK of the destroyed monster",
     lambda m: (".burnAtk true", {})),
    # Faustian Bargain: the monster to Summon is chosen on resolution, but the hand must have one and there must be a
    # free zone when the card is activated (`Follow.hand`, `Follow.room`)
    (r"(?<=; send it to the GY), and if you do, Special Summon 1 Level (\d+) or lower Normal Monster from your hand",
     lambda m: pick(f"(.summonCard .hand {card_filter(maxLevel=m[1], normal='true')} none)",
                    hand=card_filter(maxLevel=m[1], normal="true"), room="true")),
    # Number C15: Gimmick Puppet Giant Hunter
    (r", then, if it was a monster, inflict damage to your opponent equal to its original ATK",
     lambda m: (".burnAtk", {})),
    # Squib Draw (`Duel.IsPlayerCanDraw(tp,2)` when it is activated)
    (r"(?<=monster you control; destroy it), and if you do, draw (\d+) cards?",
     lambda m: (f".fx (.draw {m[1]})", {"deck": m[1]})),
    # Ancient Gear Explosive (`math.floor(tc:GetBaseAttack()/2)`)
    (r", and if you do, inflict damage to your opponent equal to (?P<h>half )?its original ATK",
     lambda m: (".burnAtk false .half" if m["h"] else ".burnAtk", {})),
    # Edge Hammer (`Duel.Destroy(tc)>0`, then `Duel.Damage`)
    (r" and inflict damage to your opponent equal to that target's original ATK", lambda m: (".burnAtk", {})),
    # Number C105, Number C39: Utopia Ray V (`BurnBy.field`: 0 for a face-down monster)
    (r", and if (?:you destroyed a face-up monster|it was face-up), inflict damage to your opponent equal to the ATK "
     r"(?:that|the destroyed) monster had on the field", lambda m: (".burnAtk false .field", {})),
    # Batteryman 9-Volt
    (r", and if you do, this card's ATK and DEF become double its original ATK and DEF",
     lambda m: (".fx (.setStat { who := .me, val := .orig 2, dfn := true, own := true }) .me", {})),
    # Bujingi Boar (EFFECT_SET_DEFENSE_FINAL on the target, if `Duel.ChangePosition` changed it)
    (r", and if you do, its DEF becomes 0 until the end of this turn",
     lambda m: (".fx (.setStat { who := .one {}, val := .const 0, atk := false, dfn := true }) .same", {})),
    # Splash Mage, Aquarium Set, Windwitch - Glass Bell
    (rf", also {SWEAR_SP}",
     lambda m: (f".fx (.swear {{ noSpecial := true, spExcept := some {card_filter(m['f'])} }})", {"did": "always"})),
    # Blackwing - Tornado the Reverse Wind (`Oath.spExtra`)
    (rf", also you cannot Special Summon monsters from the Extra Deck for the rest of this turn, except "
     rf"(?P<f>{OATH_FILTER_RE}) ?monsters",
     lambda m: (f".fx (.swear {{ noSpecial := true, spExcept := some {card_filter(m['f'])}, spExtra := true }})",
                {"did": "always"})),
    # Dracotail Mululu, Stratiae the Stratasmasher Dino, Rahu Dracotail
    (rf", also (?:for the rest of this turn after this card resolves, you cannot Special Summon(?: monsters)? from the "
     rf"Extra Deck|you cannot Special Summon from the Extra Deck for the rest of this turn), except "
     rf"(?P<f>Fusion |{OATH_FILTER_RE}) ?[Mm]onsters",
     lambda m: (".fx (.swear { noSpecial := true, spExcept := some "
                + ("{ how := some .fusion }" if m["f"] == "Fusion " else card_filter(m["f"])) + ", spExtra := true })",
                {"did": "always"})),
    # Angraecum Umbrella: registered outside the check of the target
    (r", also for the rest of this turn, you cannot Special Summon monsters from the Extra Deck, except "
     r"(?P<f>Synchro|Fusion|Xyz|Link) Monsters",
     lambda m: (f".fx (.swear {{ noSpecial := true, spExcept := some {{ how := some .{m['f'].lower()} }}, "
                "spExtra := true })", {"did": "always"})),
    # Fusion Destiny
    (rf", also for the rest of this turn after this card resolves, you cannot Special Summon monsters, except "
     rf"(?P<f>{OATH_FILTER_RE}) ?monsters",
     lambda m: (f".fx (.swear {{ noSpecial := true, spExcept := some {card_filter(m['f'])} }})", {"did": "always"})),
    # Geargiauger
    (rf", also you cannot declare attacks, nor Special Summon monsters except (?P<f>{OATH_FILTER_RE}) ?monsters, for "
     rf"the rest of this turn",
     lambda m: (f".fx (.swear {{ noSpecial := true, spExcept := some {card_filter(m['f'])}, noDeclare := true }})",
                {"did": "always"})),
    # World Legacy's Memory: registered by the operation of the script first, whatever else happens
    (rf"\. For the rest of this turn after this card resolves, you cannot Special Summon monsters, except "
     rf"(?P<f>{OATH_FILTER_RE}) ?monsters",
     lambda m: (f".fx (.swear {{ noSpecial := true, spExcept := some {card_filter(m['f'])} }})", {"did": "always"})),
    # Satellarknight Altair
    (rf", also monsters you control cannot attack for the rest of this turn, except (?P<f>{OATH_FILTER_RE}) ?monsters",
     lambda m: (f".fx (.swear {{ atkOnly := some {card_filter(m['f'])} }})", {"did": "always"})),
    # Brotherhood of the Fire Fist - Spirit: only if the Summon succeeded
    (rf", and if you do, monsters you control cannot attack for the rest of this turn, except "
     rf"(?P<f>{OATH_FILTER_RE}) ?monsters",
     lambda m: (f".fx (.swear {{ atkOnly := some {card_filter(m['f'])} }})", {})),
    # Shadow Vampire (`Pump.solo`): EFFECT_CANNOT_ATTACK on the others, only if the Summon succeeded
    # Cyberload Fusion
    (r", but monsters you control cannot attack for the rest of this turn, except that (?:Special|Fusion) Summoned "
     r"monster",
     lambda m: (".fx (.pump { n := 0, solo := true }) .landed", {})),
    # Dekoichi the Battlechanted Locomotive
    (r', then draw 1 additional card for each face-up "([^"]+)" you control',
     lambda m: (f".drawPer {{ filter := {name_filter(m[1])} }}", {})),
    # Shuffling cards into the Deck, then drawing (`Did.returned`: `g:FilterCount(Card.IsLocation,nil,LOCATION_DECK+
    # LOCATION_EXTRA)`, then `Duel.BreakEffect`). The scripts look for the cards to draw when activated
    # (`Duel.IsPlayerCanDraw(tp,2)`, `Follow.deck`), but not those of the mandatory effects: Flame Ruler's guard and
    # Ryko's cousin. Pot of Avarice, Jar of Avarice, Gladiator's Return
    (r"(?:(?<=shuffle all 4 into the Deck)|(?<=shuffle that target into your Deck)), then draw (\d+) cards?",
     lambda m: (f".fx (.draw {m[1]})", {})),
    (r"(?:(?<=into the Deck)|(?<=into your Deck)|(?<=to the Extra Deck)), then draw (\d+) cards?",
     lambda m: (f".fx (.draw {m[1]})", {"deck": m[1]})),
    (r"(?<=into the Deck), then each player draws 1 card", lambda m: (".fx (.draws 1 1 0)", {"deck": 1})),
    # From here on: second halves with one more choice at resolution (`Next.pick`, `State.sequel`). "you can": the
    # scripts ask first (`Duel.SelectYesNo`), then `Duel.BreakEffect`.
    # Dark World Lightning, Charge Into a Dark World, Dark Corridor: the scripts need the card to discard when activated
    # (`Follow.hand`), but not if the first half brings one to the hand.
    (rf", then discard 1 (?P<f>{PICK_RE})",
     lambda m: pick(f"(.more (.toss {cost_filter(m['f'])} .discard))", hand=cost_filter(m["f"]))),
    # Laval Dragunity: sent, not discarded (`Duel.SendtoGrave`)
    (rf", then send 1 (?P<f>{PICK_RE}) from your hand to the (?:GY|Graveyard)",
     lambda m: pick(f"(.more (.toss {cost_filter(m['f'])} .send))")),
    # Assault Mercenary
    (r", then return 1 card from your hand to the bottom of the Deck",
     lambda m: pick("(.more (.toss { sort := .any } .bottom))")),
    # Flowerbot, Rock Band Xenoguitar: "place 1 card from your hand on the top (bottom) of the Deck": SEQ_DECKTOP,
    # SEQ_DECKBOTTOM
    (r", then place 1 card from your hand on (?:the )?(top|bottom) of (?:the|your) Deck",
     lambda m: pick(f"(.more (.toss {{ sort := .any }} .{m[1]}))")),
    # Fiend Griefing, Cards of the Red Stone
    (rf", then,? you can send 1 (?P<f>{PICK_RE}) from your Deck to the (?:GY|Graveyard)",
     lambda m: pick(f"(.dump {cost_filter(m['f'])})", may=True)),
    # Whirlwind of Gusto: the Deck must have such a monster and there must be a free zone when it is activated
    # (`Follow.seek`, `Follow.room`)
    (rf"(?<=into the Deck), then Special Summon 1 (?P<f>{PICK_RE}) with (?P<v>\d+) or less DEF from your Deck",
     lambda m: pick(f"(.summonCard .deck {strict_filter(m['f'].removesuffix(' monster'), maxDef='some ' + m['v'])} "
                    "none)",
                    seek=strict_filter(m["f"].removesuffix(" monster"), maxDef="some " + m["v"]), room="true")),
    # Dragon Shrine (no `Duel.BreakEffect` in the script)
    (rf", then, if that monster in your GY is an? (?P<g>{PICK_RE}), you can send 1 more (?P<f>{PICK_RE}) "
     rf"from your Deck to the GY",
     lambda m: pick(f"(.dump {cost_filter(m['f'])})", may=True, did=f"picked {cost_filter(m['g'])}", wait=False)),
    # Generation Shift
    (r", then add 1 card with the same name as the destroyed card from your Deck to your hand",
     lambda m: pick("(.search {} false false)", kin="same", twin="true")),
    # Vessel for the Dragon Cycle
    (r', then if you control a face-up non-Effect Monster, you can add from your Deck to your hand 1 "([^"]+)" monster '
     r"with a different name from the monster sent to the GY",
     lambda m: pick(f"(.search {card_filter(chr(34) + m[1] + chr(34))} false false)", may=True, kin="other",
                    ifs="[{ filter := { only := some .plain } }]")),
    # Lyrilusc - Bird Call: the monster that was added or sent (`Did.drew`, `Kin.other`)
    (r', then you can Special Summon 1 "([^"]+)" monster with a different name from your hand',
     lambda m: pick(f"(.summonCard .hand {card_filter(chr(34) + m[1] + chr(34))} none)", may=True, kin="other")),
    # Synchro Creed
    (r", then, if (\d+) or more (Fusion|Synchro|Xyz|Link) Monsters are on the field, you can draw (\d+) more cards?",
     lambda m: pick(f"(.more (.mayDraw {m[3]}))", may=True,
                    ifs=f"[{{ filter := {{ how := some .{m[2].lower()} }}, count := {m[1]}, both := true }}]")),
    # The "Sky Striker" Spells: the Spells in the GY are counted then, this card itself is not there yet
    # (`Follow.piles`, `State.graveNow`). Sky Striker Mobilize - Engage!
    (rf", then, {SPELLS_IN_GY}, you can draw (\d+) cards?",
     lambda m: pick(f"(.more (.mayDraw {m[2]}))", may=True, piles=f"[{spells_gy(m[1])}]")),
    # Sky Striker Maneuver - Afterburners!, Sky Striker Maneuver - Jamming Waves! (`Duel.SelectYesNo`, no target)
    (rf", then, {SPELLS_IN_GY}, you can destroy 1 (monster|Spell/Trap) on the field",
     lambda m: pick(f"(.more (.wreck {field_filter(None, m[2], 'on the field')}))", may=True,
                    piles=f"[{spells_gy(m[1])}]")),
    # Miracle Rupture: the monster that was sent must be in the GY
    (r', then, if "([^"]+)" is in your GY, draw (\d+) cards?',
     lambda m: (f".fx (.draw {m[2]})", {"piles": f"[{{ f := {name_filter(m[1])}, least := 1 }}]"})),
    # Silvervine Senri
    (r", then you can Special Summon 1 Level (\d+) monster from your hand with a different Attribute than the monster "
     r"Special Summoned by this effect",
     lambda m: pick(f"(.summonCard .hand {{ minLevel := {m[1]}, maxLevel := {m[1]} }} none)", may=True,
                    kin="otherAttr")),
    # Dark Fusion; D - Fusion; Greater Polymerization's kin
    (r"(?:(?<=as Fusion Material)|(?<=as material))\. Your opponent cannot target it with card effects this turn",
     lambda m: (".fx (.ward (.one { side := some .mine } false) [{ target := true, foe := true }]) .landed", {})),
    (r"(?<=as Fusion Material), and if you do, it cannot be destroyed by battle or card effects this turn",
     lambda m: (".fx (.ward (.one { side := some .mine } false) [{ battle := true, destroy := true }]) .landed", {})),
    # Branded in Black's kin: "The monster Special Summoned by this effect gains 1000 ATK"
    (r"\. The monster Special Summoned by this effect gains (\d+) ATK",
     lambda m: (f".fx (.pump {{ n := {m[1]} }}) .landed", {})),
    # Double Fusion; Extra Fusion's kin: one more Fusion Summon
    (r", then(?P<if>,? if your opponent controls a monster,)? you can Fusion Summon 1 (?P<fu>[^●.]+)",
     lambda m: pick(f"({fuse(m['fu'].removeprefix('more ') + '.')})", may=True,
                    **({"ifs": "[{ foe := true, faceDown := true }]"} if m["if"] else {}))),
    (r", then you can apply (?:this|the following) effect\.\s*● Fusion Summon 1 (?P<fu>[^●.]+)",
     lambda m: pick(f"({fuse(m['fu'] + '.')})", may=True)),
    # Rank-Up-Magic Barian's Force, Xyz Revenge: the material of a monster the opponent controls, if there is one
    (r", then(?:, if possible,)? detach " + STEAL + r"(?:the Summoned monster|that monster as an Xyz Material)",
     lambda m: pick("(.more (.stack { what := .steal, on := .free }))")),
    # Xyz Gift: `Duel.IsPlayerCanDraw(tp,2)` on activation; it draws only if 2 materials were detached
    (r"(?<=from a monster you control) and draw (\d+) cards", lambda m: (f".fx (.draw {m[1]})", {"deck": m[1]})),
    # Kurivolt: a free zone and the monster in the Deck on activation
    (r'(?<=detach 1 material from it), and if you do, Special Summon 1 "([^"]+)" from your Deck',
     lambda m: pick(f"(.summonCard .deck {name_filter(m[1])} none)", seek=name_filter(m[1]), room="true")),
    # Heraldry Change
    (r", then end the Battle Phase", lambda m: (".fx (.noAttacks true)", {})),
    # Kid Guard: the monster must be in the Deck on activation too, and it is added only if the attack was negated
    (r'(?<=negate the attack), then add 1 ("[^"]+") monster from your Deck to your hand',
     lambda m: pick(f"(.search {strict_filter(m[1])} false false)", seek=strict_filter(m[1]))),
    # Naturia Butterfly: `Duel.DiscardDeck(tp,1,REASON_EFFECT)~=0`, then the attack that was declared
    (r"(?<=of your Deck to the GY), and if you do, negate that attack",
     lambda m: (".fx (.negateAttack false .none false) .attacker", {})),
    # Nimble Sunfish
    (r'\. Then, you can Special Summon 1 "([^"]+)" from your Deck',
     lambda m: pick(f"(.summonCard .deck {name_filter(m[1])} none)", may=True)),
]


def pick(e: str, may: bool = False, kin: str = "", **more) -> tuple[str, dict]:
    """A second half of FOLLOWS that chooses one more card (`Next.pick`), with the other `Follow` fields `more`."""
    return f".pick {e}" + (" true" if may or kin else "") * may + (" false" if kin and not may else "") \
        + (f" .{kin}" if kin else ""), more


def did_of(effect: str) -> str:
    """The `Did` of a first half with the effect `effect`: its target is gone, a monster was Special Summoned, cards
    came from the Deck, a card came from the GY to the hand, a card was sent from the Deck to the GY, the target is in
    the GY, or cards of the GY were
    returned or banished."""
    if ".more (.strip " in effect:
        return "stripped"
    if effect.startswith(".graves ") and "to := .banish" in effect:
        return "banished"
    if ".more (.either " in effect and "to := .call" not in effect:
        return "drew"
    head = re.match(r"\(?(?:\.trig )?\(?\.(\w+)", effect)
    for did, heads in (("gone", ("destroyCard", "destroyMonster", "destroySpellTrap", "removeSpellTrap")),
                       ("landed", ("reborn", "summonCard", "fusion", "fromExtra")), ("returned", ("graves",)),
                       ("drew", ("search", "draw", "mill")), ("gained", ("recover",)), ("picked", ("dump",)),
                       ("turned", ("repos",)),
                       ("buried", ("sendMonster",)), ("halted", ("negateAttack",)),
                       ("always", ("negateActivation",))):
        if head and head[1] in heads:
            return did
    raise Unsupported(f"first half {effect}")


def follow_of(text: str) -> tuple[str, tuple | None]:
    """`text` without the second half of its effect (FOLLOWS), and that half as a pair (match, builder)."""
    for pat, make in FOLLOWS:
        if len(ms := list(re.finditer(rf"{pat}(?=\.)", text))) == 1:
            return text[:ms[0].start()] + text[ms[0].end():], (ms[0], make)
    return text, None


def lean_follow(half: tuple, effect: str) -> str:
    """The `Follow` of the second half `half` (as `follow_of` gives it) after the effect `effect`."""
    m, make = half
    nxt, more = make(m)
    did = more.get("did") or did_of(effect)
    if did == "drew":
        more.pop("hand", None)
    wait = more.get("wait", m[0].startswith((", then", ". Then")))
    return ("{ " + (f"did := .{did}, " if did != "always" else "") + ("wait := true, " if wait else "")
            + f"next := {nxt}" + "".join(f", {k} := {'some ' * (k in ('hand', 'seek'))}{more[k]}"
                                         for k in ("deck", "ifs", "piles", "hand", "twin", "seek", "room", "mate")
                                         if k in more)
            + " }")


def follow_zh(f: str | None) -> str:
    """The second half `f` of an effect for COVERAGE.md, behind the first."""
    return f"，接着处理 `{f}`" if f else ""


def follow_field(x: dict) -> str:
    """The `follow` field of a `TrigAbility`, an `IgnAbility`, a `LeaveFx` or a `Card`."""
    return f", follow := some {x['follow']}" if x.get("follow") else ""


def with_follow(r, half: tuple, alone=None):
    """The classification `r` of a card (`classify_monster`, `classify_spell`, `classify_trap`) without the second half
    of its effect, with that half. Of a monster only if it has exactly one effect, a trigger or an ignition effect; if
    it has both, the half goes with the one that the sentence of the half has (its classification `alone`)."""
    if r is None:
        return None
    try:
        if isinstance(r, dict):
            if r.get("alt") or r.get("auras") or r.get("grave") or r.get("field") or r.get("lure") or r.get("bond"):
                return None
            return dict(r, follow=lean_follow(half, r["effect"]))
        k, hand, trig, ign, quick = r
        if hand or quick or (trig is None and ign is None) or any(x.startswith(OFF_FIELD_FX) for x in k):
            return None
        if trig and ign:
            # Naturia Marron: "then draw 1 card" goes with the only effect that returns cards to the Deck
            deck = [i for i, x in enumerate((trig, ign)) if ".graves " in x["effect"]]
            two = [trig, ign]
            if len(deck) != 1 or not lean_follow(half, two[deck[0]]["effect"]).startswith("{ did := .returned"):
                # Thoroughbred Elf
                if not isinstance(alone, tuple) or alone[0] or alone[1] or alone[4]:
                    return None
                deck = [i for i, x in enumerate(alone[2:4]) if x and x["effect"] == two[i]["effect"]]
                if len(deck) != 1 or alone[3 - deck[0]] or two[deck[0]].get("follow"):
                    return None
            two[deck[0]] = dict(two[deck[0]], follow=lean_follow(half, two[deck[0]]["effect"]))
            return (k, None, *two, None)
        x = trig or ign
        x = dict(x, follow=lean_follow(half, x["effect"]))
        return (k, None, x, None, None) if trig else (k, None, None, x, None)
    except Unsupported:
        return None


def or_followed(classify):
    """`classify`, and if it does not know the text of a card, once more without the second half of its effect
    (`follow_of`), which is added to the result (`with_follow`)."""
    @functools.wraps(classify)
    def f(c: dict):
        r = classify(c)
        if r is None:
            text = c.get("text", {}).get("en", "")
            rest, half = follow_of(text)
            if half and (s := classify(dict(c, text=dict(c["text"], en=rest)))):
                one = follow_of(next((x for x in sentences(text.replace("\n", " ")) if half[0][0] in x), ""))[0]
                one += f' You can only use this effect of "{c["name"]["en"]}" once per turn.'
                r = with_follow(s, half, classify(dict(c, text=dict(c["text"], en=one)))
                                if isinstance(s, tuple) and s[2] and s[3] else None)
        return r
    return f


def left_out(c: dict) -> list[str]:
    """The sentences of a card that `in_turn` leaves out. Not of a Spirit monster (SPIRIT_RETURN)."""
    if "Spirit" in c.get("typeLine", []):
        return []
    out = []
    for text in c.get("text", {}).get("en", "").split("\n"):
        out += [m[0].strip() for m in re.finditer(rf"(?:^|(?<=\. ))(?:{OUT_OF_TURN})(?=\s|$)", text)]
        text = re.sub(rf"(?:^|(?<=\. ))(?:{OUT_OF_TURN})(?:\s+|$)", "", text)
        sents = sentences(text)
        out += [x for o, x in zip(phase_out(sents), sents) if o]
    return out


def plain_text(en: str) -> str:
    """The "Fur Hire" cards have the archetype behind the noun: 'a monster "Fur Hire"' is 'a "Fur Hire" monster'.
    Mysterious Puppeteer: '(This card is not treated as a "Puppet" card.)' only says what it is not (the archetypes come
    from the data). Gravekeeper's Stele, Rite of Spirit, Gravekeeper's Headman: Necrovalley is not in the model, so
    what it cannot negate does
    not matter. Xyz Revenge has "Xyz monster in your Graveyard"."""
    en = en.replace("Xyz monster in your", "Xyz Monster in your")
    en = re.sub(r" (?:This effect cannot be negated by the effect of|This effect is unaffected by|This card's "
                r'activation and effect are unaffected by) "Necrovalley"\.$', "", en)
    return re.sub(r'^\(This card is not treated as an? "[^"]+" card\.\)\s+', "",
                  en.replace('monster "Fur Hire"', '"Fur Hire" monster'))


# "If this card is sent to the GY: ..." (`MonsterSpec.burial`, `Burial`): the trigger effect of a card when it goes to
# the GY (or is destroyed), next to `MonsterSpec.trigger`, also from the hand, the Deck and from under an Xyz Monster.
# The scripts: EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_F or _TRIGGER_O with EVENT_TO_GRAVE (EVENT_DESTROYED,
# EVENT_BATTLE_DESTROYED, EVENT_RELEASE, EVENT_LEAVE_FIELD, EVENT_BE_MATERIAL) and the conditions
#   IsPreviousLocation(LOCATION_ONFIELD / LOCATION_HAND / LOCATION_DECK / LOCATION_OVERLAY)   `Burial.from`
#   IsPreviousControler(tp)                                                                    `Burial.home`
#   IsReason(REASON_EFFECT / _DESTROY / _BATTLE / _RELEASE / _DISCARD), rp==1-tp                `Burial.how`
# The core lets a SINGLE trigger effect be activated in the Damage Step without EFFECT_FLAG_DAMAGE_STEP
# (`effect::is_activateable`). A card whose text an older template knows (TRIG_WHEN: only from the field) stays a
# `MonsterSpec.trigger`.
GY_RE = r"(?:GY|Graveyard)"
# "this Xyz Summoned card": `IsSummonType(SUMMON_TYPE_XYZ)`, `Burial.born`
BURY_HEAD = (r"(?P<pre>When|If) this (?P<born>(?:Fusion|Synchro|Xyz|Link) Summoned )?card"
             r"(?P<where> on the field| you control| in your possession| in its owner's (?:control|possession))? is ")
BURY_FROM = {"the field": "[.field]", "your field": "[.field]", "the hand": "[.hand]", "your hand": "[.hand]",
             "your hand or Deck": "[.hand, .deck]", "the hand or Deck": "[.hand, .deck]"}
BURY_BY = {None: ".any", "card effect": ".effect", "a card effect": ".effect",
           "an opponent's card effect": ".foe", "your opponent's card effect": ".foe",
           "your opponent's card": "(.foe true)", "an opponent's card": "(.foe true)"}
BURY_BROKE = {None: ".broken", "battle": "(.broke true false)", "battle or card effect": "(.broke true true)",
              "card effect": "(.broke false true)", "a card effect": "(.broke false true)",
              "an opponent's card": "(.broke true true true)",
              "your opponent's card (either by battle or by card effect)": "(.broke true true true)",
              "an opponent's card effect": "(.broke false true true)",
              "battle, or if this card in its owner's possession is destroyed by an opponent's card effect":
              "(.broke true true true)"}
BURY_WHEN = [
    # "..., or by being destroyed by battle": Archfiend Heiress (`IsReason(REASON_EFFECT) or IsReason(REASON_BATTLE)`)
    (BURY_HEAD + rf"sent to the {GY_RE} by card effect, or by being destroyed by battle: ",
     lambda m: {"how": "(.effect true)"}),
    (BURY_HEAD + rf"sent (?:from (?P<src>{'|'.join(BURY_FROM)}) )?to (?:the|your) {GY_RE}"
     rf"(?: by (?P<by>{'|'.join(x for x in BURY_BY if x)}))?(?:: |, )",
     lambda m: {"from": BURY_FROM.get(m["src"]), "how": BURY_BY[m["by"]], "home": m["src"] == "your field"}),
    (BURY_HEAD + rf"destroyed(?: by (?P<by>{'|'.join(re.escape(x) for x in BURY_BROKE if x)}))?"
     rf"(?P<gy> and sent to (?:the|your) {GY_RE})?(?:: |, )",
     lambda m: {"how": BURY_BROKE[m["by"]], "grave": bool(m["gy"])}),
    # Noble Knight Joan (`aux.dogcon`)
    (BURY_HEAD + rf"destroyed by your opponent's card and sent to your {GY_RE}: ",
     lambda m: {"how": "(.broke true true true)", "grave": True}),
    # Cyber Angel Benten (EVENT_RELEASE), Kujakujaku
    # "by a card effect": Great Sorcerer of the Nekroz (`bit.band(r,REASON_EFFECT)~=0`)
    (BURY_HEAD + rf"Tributed(?P<fx> by a card effect)?(?P<gy> and sent to the {GY_RE})?: ",
     lambda m: {"how": "(.released true)" if m["fx"] else ".released", "grave": bool(m["gy"])}),
    # `Card.discardFires`: IsPreviousLocation(LOCATION_HAND) and REASON_DISCARD (0x4000), with REASON_EFFECT 0x4040
    (BURY_HEAD + rf"discarded to the {GY_RE}(?P<by> by card effect)?: ",
     lambda m: {"how": f"(.discarded {'true' if m['by'] else 'false'} false)"}),
    (BURY_HEAD + rf"sent to the {GY_RE} as a Fusion Material for a Fusion Summon: ", lambda m: {"how": ".fused"}),
    (BURY_HEAD + rf"detached from an Xyz Monster and sent to the {GY_RE} to activate that monster's effect: ",
     lambda m: {"how": ".detached"}),
]
# "If this card is banished: ..." and "If this face-up card leaves the field: ..." (`MonsterSpec.exile`,
# `Card.exileFx`): the same kind of effect (`Burial`), next to the one when the card is sent to the GY. The scripts:
# EVENT_REMOVE (`Burial.ban`; only face-up, `effect::is_activateable`) and EVENT_LEAVE_FIELD (`Burial.away`,
# `Burial.up` is IsPreviousPosition(POS_FACEUP)), the other conditions as above. "Special Summoned" cards that leave the
# field are not read (`Burial.born` knows one way only).
EXILE_FROM = {"hand or GY": "[.hand, .grave]", "field or GY": "[.field, .grave, .zone]", "GY": "[.grave]",
              "hand or field": "[.hand, .field, .zone]", "field": "[.field, .zone]"}
EXILE_BY = {None: ".any", "card effect": ".effect", "an opponent's card effect": ".foe",
            "an opponent's card": "(.foe true)",
            "your opponent's card (either by battle or by card effect)": "(.foe true)"}
EXILE_WHEN = [
    (rf"(?P<pre>When|If) this card is (?:banished|removed from play)(?P<fx> by a card effect)?"
     rf"(?: from (?:the|your) (?P<src>{'|'.join(EXILE_FROM)}))?(?: and (?P<has>you control an? [^:.]+))?(?:: |, )",
     lambda m: {"ban": True, "from": EXILE_FROM.get(m["src"]), "has": m["has"],
                "how": ".effect" if m["fx"] else ".any"}),
    (r"(?P<pre>When|If) this (?P<up>face-up )?(?P<born>(?:Fusion|Synchro|Xyz|Link) Summoned )?card"
     r"(?P<where> you control(?:led while face-up)?| in its owner's control)? leaves the field"
     rf"(?: (?:by|because of) (?P<by>{'|'.join(re.escape(x) for x in EXILE_BY if x)}))?"
     r"(?P<still> and is still in your possession)?: ",
     lambda m: {"away": True, "up": bool(m["up"]) or m["where"] == " you controlled while face-up",
                "how": EXILE_BY[m["by"]], "home": bool(m["where"] or m["still"])}),
]
# "If this card is banished, or sent from the field to the GY: ..." (Thunder Dragondark): both effects do the same
EXILE_OR_BURY = (r"If this card is (?:banished, or sent (?P<a>from the field )?to the GY|"
                 r"sent (?P<b>from the field )?to the GY(?:,)? or banished): ")
# `IsPreviousControler(tp)` in the script without a word about it in the text
BURY_HOME = ("Wattdragonfly",)
# `IsPreviousPosition(POS_FACEUP)` in the script without a word about it in the text
EXILE_UP = ("Elemental HERO Absolute Zero",)
BURY_SELF = (r"(?P<opt>[Yy]ou can )?[Ss]pecial Summon (?:this card|it)(?: from (?:your|the) (?:GY|Graveyard))?"
             r"(?: in (?:face-up |(?P<down>face-down (?=Defense)))?(?P<pos>Attack|Defense) Position)?"
             r"(?P<ban>, but banish it when it leaves the field)?\.")
BURY_ROWS: dict[str, dict] = {}  # the `burial` field -> its parts, for COVERAGE.md


def burial_match(c: dict, x: str) -> dict | None:
    """The `Burial` (as a dict) of the sentence `x` of the card `c`, or None. With "twin" if it is two effects
    (EXILE_OR_BURY): this is the one when the card is sent to the GY."""
    if m := re.match(EXILE_OR_BURY, x):
        b = burial_match(c, f"If this card is sent {m['a'] or m['b'] or ''}to the GY: " + x[m.end():])
        return b and b | {"twin": True}
    for pat, make in BURY_WHEN + EXILE_WHEN:
        if not (m := re.match(pat, x)):
            continue
        body, b = x[m.end():], make(m)
        where = m.groupdict().get("where")
        if where in (" on the field", " you control"):
            b["from"] = "[.field]"
        b["home"] = b.get("home") or where in (" you control", " in your possession", " in its owner's control",
                                                  " in its owner's possession") or \
            c["name"]["en"] in BURY_HOME
        b = {"from": None, "how": ".any", "grave": not (b.get("ban") or b.get("away")), "effect": ".gainLP 0",
             "cond": ".free", "born": bool(m.groupdict().get("born"))} | b
        if b["home"] and b.get("away"):
            b["from"] = None
        b["up"] = b.get("up") or bool(b.get("away")) and c["name"]["en"] in EXILE_UP
        if s := re.fullmatch(BURY_SELF, body):
            b["optional"] = bool(s["opt"])
            b["rise"] = {"grave": True, "dfn": s["pos"] == "Defense", "down": bool(s["down"]),
                         "atk": s["pos"] == "Attack", "ban": bool(s["ban"])}
            if b.get("has"):
                try:
                    b["cond"] = f"(.control {strict_filter(re.sub('^you control an? ', '', b['has']))})"
                except Unsupported:
                    return None
        else:
            # the effect as that of a monster with this effect only (every template of the triggers, `follow_of` too)
            r = classify_monster(dict(c, cardType="Monster", typeLine=["Beast", "Effect"], level=4, atk=0, buried=True,
                                      **{"def": 0},
                                      text=dict(c["text"], en="If this card is sent from the field to the GY: "
                                                + body[0].upper() + body[1:])))
            THIS_CARD[0] = c["name"]["en"]
            if r is None or r[0] or r[1] or r[2] is None or r[3] or r[4] or not r[2]["when"].startswith(".toGrave") or \
                    any(k in r[2]["effect"] for k in OWN_ONLY) or b.get("has"):
                return None
            b |= {k: r[2][k] for k in ("effect", "optional", "cond")} | {k: r[2].get(k) for k in ("follow", "cost")}
        b["canMiss"] = b["optional"] and m["pre"] == "When"
        return b
    return None


def burial_of(c: dict, text: str) -> tuple[str, dict | None]:
    """The text `text` of `c` without its effect when it is sent to the GY and the `Burial` (`burial_match`), or `text`
    and None. "You can only use each effect of "X" once per turn." as in `rise_of`; with "You can only use 1 "X" effect
    per turn, and only once that turn." the effects are counted together (`Burial.shared`: one SetCountLimit code)."""
    en = c["name"]["en"]
    each = f' You can only use each effect of "{en}" once per turn.'
    one = f' You can only use 1 "{en}" effect per turn, and only once that turn.'
    body = text.replace("\n", " ")
    # Dotscaper: once per Duel each, but only one of them per turn anyway
    body = body.removesuffix(f' You can only use each effect of "{en}" once per Duel.') if one in body else body
    ends = next((x for x in (each, one) if body.endswith(x)), "")
    sents = sentences(body.removesuffix(ends))
    for i, x in enumerate(sents):
        b = burial_match(c, x)
        if b is None:
            continue
        after = sents[i + 1:]
        if after and (o := re.fullmatch(RISE_ONCE, after[0])) and o[1] == en:
            b["once"] = True
            after = after[1:]
        rest = " ".join(sents[:i] + after)
        if ends:
            if b.get("once") or not rest:
                return text, None
            b["once"], b["shared"] = True, ends == one
            rest += f' You can only use this effect of "{en}" once per turn.'
        return rest, b
    return text, None


def lean_burial(b: dict) -> str:
    """The `Burial` as a Lean structure instance. "twin": the same `Burial.key` as the effect when the card is sent to
    the GY (nothing to write there, and nothing with `Burial.shared`)."""
    fields = [f"«from» := {b['from']}"] * bool(b["from"]) + [f"how := {b['how']}"] * (b["how"] != ".any") + \
        ["grave := false"] * (not b["grave"]) + [f"{k} := true" for k in ("ban", "away", "up") if b.get(k)] + \
        ["twin := true"] * bool(b.get("ban") and b.get("twin") and not b.get("shared")) + \
        ["home := true"] * bool(b["home"]) + ["born := some .extra"] * b["born"] + \
        [f"effect := {b['effect']}"] * ("rise" not in b)
    fields += [f"{k} := true" for k in ("optional", "canMiss", "once", "shared") if b.get(k)]
    fields += [f"cond := {b['cond']}"] * (b["cond"] != ".free")
    fields += [f"rise := some {lean_rise(b['rise'])}"] if "rise" in b else []
    return "{ " + ", ".join(fields) + (f", follow := some {b['follow']}" if b.get("follow") else "") + \
        (f", cost := {b['cost']}" if b.get("cost") else "") + " }"


def exile_key(b: dict) -> str:
    """The field of `MonsterSpec` for the effect `b`."""
    return "exile" if b.get("ban") or b.get("away") else "burial"


def add_burial(keys: list[str], b: dict) -> list[str]:
    """The abilities `keys` with the effect `b` (noted for COVERAGE.md)."""
    k = f"{exile_key(b)} := some " + lean_burial(b)
    KEYWORD_ZH_DYN[k] = "被除外时的效果" if b.get("ban") else "离场时的效果" if b.get("away") else \
        "被送去墓地时的效果" if b["grave"] else "被解放时的效果" if b["how"] == ".released" else "被破坏时的效果"
    BURY_ROWS[k] = b
    return keys + [k]


def with_burial(c: dict, r: tuple | None, b: dict) -> tuple | None:
    """The classification `r` of the rest of a card's text with the effect `b` (`burial_of`), or None if they do not go
    together. An ignition effect from the hand sends this card to the GY as its cost, which `State.toll` sees too (Neo
    Kaiser Glider); another effect from the hand only if `b` does not look at cards sent there from the hand."""
    out = b["from"] == "[.field]" or b.get("ban") or b.get("away")
    if r is None or (r[1] and r[1][0] != ".main" and not out) or b.get("twin") and b.get("rise"):
        return None
    taken = (f"{exile_key(b)} := ",) + ("exile := ",) * bool(b.get("twin"))
    if any(k.startswith(taken) for k in r[0]):
        return None
    if "each effect" in c["text"]["en"] and not one_effect(r):
        return None
    keys = r[0]
    if b.get("shared") and (r[1] or keys or any(r[2:])):
        # the other effect counts together with this one (`Card.sharing`)
        if not one_effect(r):
            return None
        other = [k for k in keys if k.startswith(("burial := ", "exile := "))]
        if other:
            if not (o := BURY_ROWS[other[0]]).get("once"):
                return None
            keys = add_burial([k for k in keys if k != other[0]], o | {"shared": True})
        elif not (r[1] and r[1][2] or r[2] and r[2]["once"]):
            return None
    if b.get("twin"):
        keys = add_burial(keys, b)
        b = b | {"from": None, "grave": False, "ban": True}
    return add_burial(keys, b), *r[1:]


def or_buried(classify):
    """`classify`, and if it does not know the text of a monster, once more without its effect when it is sent to the GY
    (`burial_of`), which is added to the result (`with_burial`). A second trigger effect about its own Summon
    (`or_second`) is the last resort: Mathematician, Gouki Suprex."""
    @functools.wraps(classify)
    def f(c: dict):
        r = classify(dict(c, second=True) if c["cardType"] == "Monster" else c)
        if r is None and c["cardType"] == "Monster" and not c.get("buried") and "Pendulum" not in c.get("typeLine", []):
            THIS_CARD[0] = c["name"]["en"]
            text = c.get("text", {}).get("en", "")
            rest, b = burial_of(c, text)
            if b is None:
                rest, b = burial_of(c, reword(text))
            if b:
                r = classify_monster(dict(c, text=dict(c["text"], en=rest))) if rest else ([], None, None, None, None)
                r = with_burial(c, r, b)
                # Gouki Iron Claw: a hand trap and only this effect, read as its trigger effect
                if r and r[1] and r[1][0] != ".main" and not (b.get("ban") or b.get("away") or b.get("twin")):
                    r = None
        return r if r is not None or c["cardType"] != "Monster" else classify(c)
    return f


# "When this card is Normal Summoned: ... When this card is Special Summoned: ...": two trigger effects of one monster.
# The one about its own Summon becomes a `Watch` that looks only at the card itself (`Watch.me`, `State.watchOk`), the
# other one stays `MonsterSpec.trigger`. The core lets a SINGLE trigger effect be activated in the Damage Step without
# EFFECT_FLAG_DAMAGE_STEP (`Watch.damage`). Ninja Grandmaster Hanzo, El Shaddoll Construct; Darkblaze Dragon
# (`IsPreviousLocation(LOCATION_GRAVE)`, `SumWatch.born`).
SELF_SUM = (r"(?P<pre>When|If) this card is "
            r"(?P<how>(?:Normal|Flip|Special)(?:(?:, | or |, or )(?:Normal|Flip|Special))*|Fusion|Synchro|Xyz|Link) "
            r"Summoned(?: successfully)?"
            r"(?P<src> from (?:the|your) (?:GY|Graveyard))?(?:: |, )")


def self_watch_match(x: str) -> dict | None:
    """The `Watch` (as a dict) of the sentence `x` if it is a trigger effect of SELF_SUM, or None."""
    m = re.match(SELF_SUM, x)
    if not m:
        return None
    body = x[m.end():]
    opt = body[:7].lower() == "you can"
    effect = next((e for b in (body, body[0].lower() + body[1:], body[0].upper() + body[1:])
                   if (e := match_template(TRIG_DOES, b))), None)
    if effect is None or any(k in effect for k in OWN_ONLY):
        return None
    fields = {k.lower(): "true" for k in ("Normal", "Flip") if k in m["how"]}
    if m["how"] in EXTRA:
        # `IsSummonType(SUMMON_TYPE_XYZ)` and the like
        fields["hows"] = f"[.{m['how'].lower()}]"
    else:
        fields |= {} if "Special" in m["how"] else {"special": "false"}
    fields |= {"born": "some .grave"} if m["src"] else {}
    flags = {"me"} | ({"optional", "damage"} if opt else set()) | ({"canMiss"} if opt and m["pre"] == "When" else set())
    when = ".summon { " + ", ".join(f"{k} := {v}" for k, v in fields.items()) + " }" if fields else ".summon {}"
    return {"when": when, "effect": effect, "flags": flags}


def self_watches(c: dict, text: str):
    """The ways to split `text` into a trigger effect of SELF_SUM (its `Watch`) and the rest of the text. "You can only
    use each effect of "X" once per turn." as in `rise_of`."""
    en = c["name"]["en"]
    each = f' You can only use each effect of "{en}" once per turn.'
    text = text.replace("\n", " ")
    sents = sentences(text.removesuffix(each))
    for i, x in enumerate(sents):
        w = self_watch_match(x)
        # Sky Striker Ace - Azalea: this effect has a second half (`Watch.follow`)
        if w is None and (half := follow_of(x))[1] and (w := self_watch_match(half[0])):
            try:
                w["follow"] = lean_follow(half[1], w["effect"])
            except Unsupported:
                continue
        if w is None:
            continue
        after = sents[i + 1:]
        if after and (o := re.fullmatch(RISE_ONCE, after[0])) and o[1] == en:
            w["flags"].add("nameOnce")
            after = after[1:]
        rest = " ".join(sents[:i] + after)
        if not rest or (text.endswith(each) and "nameOnce" in w["flags"]):
            continue
        if text.endswith(each):
            w["flags"].add("nameOnce")
            rest += f' You can only use this effect of "{en}" once per turn.'
        yield w, rest


def or_second(classify):
    """`classify`, and if it does not know the text of a monster, once more without a trigger effect about its own
    Summon (`self_watches`): the rest must have another trigger effect."""
    @functools.wraps(classify)
    def f(c: dict):
        r = classify(c)
        if r is None and c["cardType"] == "Monster" and not c.get("buried") and not c.get("second") and \
                "Pendulum" not in c.get("typeLine", []):
            THIS_CARD[0] = c["name"]["en"]
            text = in_turn(plain_text(c.get("text", {}).get("en", "")))
            for t in dict.fromkeys((text, reword(text))):
                for w, rest in self_watches(c, t):
                    s = classify_monster(dict(c, second=True, text=dict(c["text"], en=rest)))
                    THIS_CARD[0] = c["name"]["en"]
                    if s and s[2] and (s := with_watch(c, s, w)):
                        return s
        return r
    return f


# The cost of a trigger effect: "When ...: You can <cost>; <effect>" (`TrigAbility.cost`, `Burial.cost`)
TRIG_PAY = re.compile(r"(?P<head>FLIP: |(?:When|If|Each time|At the|After|Once per turn, (?:when|if|at the)) "
                      r"[^●]*?(?:: |, ))"
                      r"(?P<you>[Yy]ou can )(?P<pay>[^●]+)")


def trig_pays(x: str):
    """The ways to read the sentence `x` as a trigger effect with a cost (IGN_PAYS): the sentence without the cost, and
    the `IgnCost`. "send 1 card from your hand to the GY" does not discard it (`IgnCost.pick`)."""
    m = TRIG_PAY.fullmatch(x)
    if m is None:
        return
    for sep in re.finditer(IGN_THEN, m["pay"]):
        # ", then" and "to" can also be in the effect (as in `ign_parts`)
        if sep[0] == ", then " and not m["pay"][sep.end():].startswith("target "):
            continue
        what = m["pay"][:sep.start()]
        try:
            cost = match_template(IGN_PAYS, what)
        except Unsupported:
            continue
        if cost is None:
            continue
        if d := what.startswith("send ") and re.fullmatch(r"\.discard (\d+) (\{.*\})", cost):
            cost = ".pick { " + (f"n := {d[1]}, " if d[1] != "1" else "") + f"f := {d[2]}, hand := true }}"
        yield m["head"] + m["you"] + m["pay"][sep.end():], cost


def with_trig_cost(r: tuple | None, alone: tuple | None, cost: str) -> tuple | None:
    """The classification `r` of a monster without the cost of its trigger effect, with this cost. `alone` is that of
    the sentence of the trigger effect: a `MonsterSpec.trigger` or a `MonsterSpec.burial`, optional and nothing else."""
    if r is None or alone is None or alone[1] or alone[3] or alone[4]:
        return None
    if (t := alone[2]) and not alone[0]:
        if not t["optional"] or t.get("cost") or not r[2] or (r[2]["when"], r[2]["effect"]) != (t["when"], t["effect"]):
            return None
        return (*r[:2], dict(r[2], cost=cost), *r[3:])
    bury = [k for k in alone[0] if k.startswith(("burial := ", "exile := "))]
    mine = [k for k in r[0] if bury and k.startswith(bury[0].split(" := ")[0] + " := ")]
    if t or len(alone[0]) != 1 or not bury or not mine:
        return None
    b, whole = BURY_ROWS[bury[0]], BURY_ROWS[mine[0]]
    if not b["optional"] or b.get("cost") or (b["how"], b["effect"]) != (whole["how"], whole["effect"]):
        return None
    b = dict(whole, cost=cost)
    k = f"{exile_key(b)} := some " + lean_burial(b)
    KEYWORD_ZH_DYN[k], BURY_ROWS[k] = KEYWORD_ZH_DYN[mine[0]], b
    return ([k if x == mine[0] else x for x in r[0]], *r[1:])


def or_costed(classify):
    """`classify`, and if it does not know the text of a monster, once more without the cost of its trigger effect
    (`trig_pays`), which is added to the result (`with_trig_cost`)."""
    @functools.wraps(classify)
    def f(c: dict):
        r = classify(c)
        if r is None and c["cardType"] == "Monster" and not c.get("costed") and \
                "Pendulum" not in c.get("typeLine", []) and "Gemini" not in c.get("typeLine", []):
            THIS_CARD[0] = c["name"]["en"]
            text = in_turn(plain_text(c.get("text", {}).get("en", ""))).replace("\n", " ")
            sents = sentences(text)
            for i, x in enumerate(sents):
                for y, cost in trig_pays(x):
                    free = dict(c, costed=True)
                    s = classify_monster(dict(free, text=dict(c["text"], en=" ".join(sents[:i] + [y] + sents[i + 1:]))))
                    if s is None:
                        continue
                    alone = classify_monster(dict(free, text=dict(c["text"], en=y)))
                    THIS_CARD[0] = c["name"]["en"]
                    if s := with_trig_cost(s, alone, cost):
                        return s
        return r
    return f


BURY_HOW_ZH = {".any": "", ".effect": "被卡的效果", "(.effect true)": "被卡的效果或者战斗破坏", ".foe": "被对方的效果",
               "(.foe true)": "被对方的卡", ".broken": "被破坏", "(.broke true false)": "被战斗破坏",
               "(.broke true true)": "被战斗或者卡的效果破坏", "(.broke false true)": "被卡的效果破坏",
               "(.broke true true true)": "被战斗或者对方的效果破坏", "(.broke false true true)": "被对方的效果破坏",
               ".released": "被解放", "(.released true)": "被卡的效果解放", ".fused": "作为融合召唤的素材", ".detached": "为发动超量怪兽的效果被取除",
               "(.discarded false false)": "被丢弃", "(.discarded true false)": "被卡的效果丢弃"}


def burial_zh(b: dict) -> str:
    """When the effect `b` triggers, for COVERAGE.md."""
    src = {None: "", "[.field]": "从场上", "[.hand]": "从手卡", "[.hand, .deck]": "从手卡、卡组", "[.deck]": "从卡组",
           "[.grave]": "从墓地", "[.field, .zone]": "从场上", "[.field, .grave, .zone]": "从场上、墓地",
           "[.hand, .field, .zone]": "从手卡、场上", "[.hand, .grave]": "从手卡、墓地"}[b["from"]]
    if b["how"] in (".broken",) or b["how"].startswith("(.broke"):
        src = "在场上" if src else ""
    end = "除外" if b.get("ban") else "离场" if b.get("away") else "送去墓地" if b["grave"] else ""
    return "、".join(x for x in (src + BURY_HOW_ZH[b["how"]] + end, "表侧表示的" if b.get("up") else "",
                                 "自己控制的" if b["home"] else "",
                                 "从额外卡组召唤的" if b.get("born") else "",
                                 "可以不发动" if b["optional"] else "", "会错过时点" if b["canMiss"] else "",
                                 "和诱发效果一共 1 回合 1 次" if b.get("shared") else
                                 "按卡名 1 回合 1 次" if b.get("once") else "") if x)


def burial_fx_zh(b: dict) -> str:
    """What the effect `b` does, for COVERAGE.md."""
    pay = f'（代价：{ign_cost_zh(b["cost"])}）' if b.get("cost") else ""
    if "rise" in b:
        return "把这张卡特殊召唤" + "".join(f"，{x}" for x in [rise_notes_zh(b["rise"])] if x) + pay
    return f'`{b["effect"]}`' + follow_zh(b.get("follow")) + pay


# The sentence of `IgnAbility.noAttack` (see NO_ATTACK) after an ignition effect that no template with NO_ATTACK knows
NO_ATTACK_SENT = (r"This card cannot (?:declare an )?attack (?:during )?the turn (?:you activate this effect|this "
                  r"effect is activated)\.|If you activate this effect, this card cannot attack during this turn\.")


# "If this card has "Number 104: Masquerade" as material, it gains this effect. ● ..." (`TrigAbility.mat`,
# `IgnAbility.mat`, `QuickAbility.mat`; `Monster.hasMat`): the condition of the effect in the scripts is
# `GetOverlayGroup():IsExists(Card.IsCode,1,nil,...)` (or `IsSetCard`, `IsType(TYPE_XYZ)`), checked only when it is
# activated.
MAT_FX = re.compile(r"(?P<pre>.*?)\s*(?:If|While) this card has (?:(?P<name>\"[^\"]+\")|an? (?P<who>(?:\"[^\"]+\" )?)"
                    r"(?P<kind>Xyz Monster|monster|card)) as (?:an? )?(?:Xyz )?[Mm]aterial, it gains (?:this effect|"
                    r"these effects)\.(?P<do>(?:\s*●[^●]+)+)", re.S)


def mat_filter(m: re.Match) -> str:
    """The `CardFilter` of the material in MAT_FX."""
    if m["name"]:
        return name_filter(m["name"].strip('"'))
    return strict_filter(m["who"], **({"how": "some .xyz"} if m["kind"].startswith("Xyz") else
                                      {"sort": ".any"} if m["kind"] == "card" else {}))


def or_mated(classify):
    """`classify`, and if it does not know the text of a monster, once more with the effect that it has only with a
    certain Xyz Material (MAT_FX) as an ordinary effect, which then gets the material (`mat`)."""
    @functools.wraps(classify)
    def f(c: dict):
        r = classify(c)
        text = c.get("text", {}).get("en", "")
        if r is not None or c["cardType"] != "Monster" or not (m := MAT_FX.fullmatch(text)):
            return r
        THIS_CARD[0] = c["name"]["en"]
        try:
            mat = mat_filter(m)
        except Unsupported:
            return None
        # A closing "You can only use each effect of "X" once per turn." is about both effects
        each = f'You can only use each effect of "{c["name"]["en"]}" once per turn.'
        do, pre = " ".join(x.strip() for x in m["do"].split("●")[1:]), m["pre"].strip()
        end = " " + each if do.endswith(each) and pre else ""
        do = do.removesuffix(each).strip() if end else do
        this = " " + each.replace("each", "this", 1) if end else ""
        alone = classify_monster(dict(c, text=dict(c["text"], en=do + this)))
        head = classify_monster(dict(c, text=dict(c["text"], en=pre + this))) if pre else ([], None, None, None, None)
        THIS_CARD[0] = c["name"]["en"]
        if alone is None or head is None or alone[0] or alone[1] or head[1] \
                or sum(x is not None for x in alone[2:]) != m["do"].count("●"):
            return None
        w = None
        if alone[2] and head[2]:
            # Two trigger effects: the one about this card's own Summon is its `MonsterSpec.watch` (`or_second`)
            w = self_watch_match(pre)
            if w is None or this:
                return None
            head = ([], None, None, None, None)
        if any(x is not None and y is not None for x, y in zip(alone[2:], head[2:])):
            return None
        r = *head[:2], *(dict(x, mat=mat) if x is not None else y for x, y in zip(alone[2:], head[2:]))
        return with_watch(c, r, w) if w else r
    return f


def or_no_attack(classify):
    """`classify`, and if it does not know the text of a monster, once more without its sentence NO_ATTACK_SENT, which
    must follow its ignition effect: Volcanic Hammerer, Iron Chain Repairman, Volcanic Slicer."""
    @functools.wraps(classify)
    def f(c: dict):
        r = classify(c)
        sents = sentences(c.get("text", {}).get("en", ""))
        at = [i for i, x in enumerate(sents) if re.fullmatch(NO_ATTACK_SENT, x)]
        if r is not None or len(at) != 1 or at[0] == 0:
            return r
        i = at[0]
        # Anteatereatingant's text does not say "once per turn", its script does (`SetCountLimit(1)`)
        if sents[i].startswith("If you activate") and sents[i - 1].startswith("You can "):
            sents[i - 1] = "Once per turn, y" + sents[i - 1][1:]
        rest = " ".join(sents[:i] + sents[i + 1:])
        r = classify(dict(c, text=dict(c["text"], en=rest)))
        alone = classify(dict(c, text=dict(c["text"], en=sents[i - 1])))
        if r is None or r[1] or not r[3] or r[4] or r[3]["noAttack"] or alone is None or not alone[3]:
            return None
        return (*r[:3], dict(r[3], noAttack=True), None)
    return f


# "You must control another Beast monster to activate and to resolve this effect.", "This card must be face-up on the
# field to activate and to resolve this effect.": the condition of the one activated effect of the card, looked at when
# it is activated and again when it resolves (`MonsterSpec.need`, `Card.need`, `Need`, `State.needOff`; `FieldFx.still`
# for the effect of a Spell or Trap on the field): the operation of the scripts returns at once when it does not hold
# any more (`if not c:IsRelateToEffect(e) or c:IsFacedown() then return end`, the function of the condition once more).
# The sentence is taken out and the rest classified. Behind an effect in a phase the model leaves out it says nothing
# more. The script of Chain Dog looks only when it is activated, which is laxer than the text; the model follows the
# text.
NEED_END = r" (?:for you )?to activate and (?:to )?resolve (?:this effect|these effects)\."
NEED_RE = r'(?:^|(?<=[.!)] )|(?<=\n))(?P<cond>(?:"[^"]+"|[^".●\n])+?)' + NEED_END + r"(?: |(?=\n)|$)"
# the activated effects among the abilities
NEED_OWN = ("rise := ", "graveFx := ", "burial := ", "exile := ", "watch := ")


def need_of(c: dict, x: str) -> tuple[dict[str, str], str]:
    """The fields of the `Need` of the condition `x` (NEED_RE) of the card `c`, and their Chinese description; anything
    else raises `Unsupported`."""
    if re.fullmatch(r"This (?:card|monster) must be face-up on the field|You must control this face-up card(?: on the "
                    r"field)?", x):
        return {"here": "true"}, "这张卡在场上表侧表示存在"
    if x == "You must control this face-up Attack Position card":
        return {"here": "true", "attack": "true"}, "这张卡在自己场上表侧攻击表示存在"
    if re.fullmatch(rf"This card must be in the {GY_RE}", x):
        return {"grave": "true"}, "这张卡在墓地存在"
    if x == "You must have no cards in your hand":
        return {"noHand": "true"}, "自己没有手卡"
    # Elemental HERO Bubbleman: no card in LOCATION_ONFIELD+LOCATION_HAND except `e:GetHandler()`, so itself does not
    # count when it is in the hand again (`Need.bare`)
    if x == "You must control no other cards and have no cards in your hand":
        return {"ifs": "[{ filter := { sort := .any }, faceDown := true, no := true }]", "other": "true",
                "noHand": "true"}, "自己场上没有别的卡，也没有手卡"
    if m := re.fullmatch(r"You must (?:also )?control no (cards|monsters|Spells/Traps|Spells or Traps)", x):
        sort, zh = {"cards": ("filter := { sort := .any }, ", "卡"), "monsters": ("", "怪兽")}.get(
            m[1], ("filter := { sort := .spellTrap }, ", "魔法·陷阱卡"))
        return {"ifs": f"[{{ {sort}faceDown := true, no := true }}]"}, f"自己场上没有{zh}"
    if m := re.fullmatch(r"Your opponent must have at least (\d+) cards in their hand", x):
        return {"oppHand": m[1]}, f"对方手卡 {m[1]} 张以上"
    if m := re.fullmatch(r"You must have (\d+) LP or less", x):
        return {"lp": f"some {m[1]}"}, f"自己的基本分是 {m[1]} 以下"
    # `Duel.IsExistingMatchingCard(...,tp,LOCATION_GRAVE,0,3,nil)`, `GetClassCount(Card.GetCode)`
    if m := re.fullmatch(rf"You must have (\d+) or more (.+?) monsters( with different names)? in your {GY_RE}", x):
        return {"piles": f"[{{ f := {strict_filter(m[2])}, least := {m[1]}"
                         + (", names := true" if m[3] else "") + " }]"}, \
            f"自己墓地有{'卡名不同的' if m[3] else ''}{who_zh(m[2])}怪兽 {m[1]} 只以上"
    if m := re.fullmatch(rf'"([^"]+)" must be in your {GY_RE}', x):
        return {"piles": f"[{{ f := {name_filter(m[1])}, least := 1 }}]"}, f"自己墓地有「{ZH_BY_EN[m[1]]}」"
    # `IsExistingMatchingCard(...,1,e:GetHandler())`: not the monster itself, now or later
    if m := re.fullmatch(r"(You must control|There must be) another (?:face-up )?(.+?) monster( on the field)?", x) or \
            re.fullmatch(r"(You must control) a (.+?) monster \(other than this card\)", x):
        both = m[1] == "There must be"
        return {"ifs": f"[{{ filter := {strict_filter(m[2])}" + (", both := true" if both else "") + " }]",
                "other": "true"}, f"{'' if both else '自己'}场上有这张卡以外的{who_zh(m[2])}怪兽"
    this = f"[{name_zh(json.dumps(c['name']['en'], ensure_ascii=False))}]"
    if m := re.fullmatch(r"You must control a face-up (.+?) monster with a different name", x):
        return {"ifs": f"[{{ filter := {strict_filter(m[1], **{'except': this})} }}]"}, \
            f"自己场上有这张卡的同名怪兽以外的{who_zh(m[1])}怪兽"
    # Lightray Diabolos's kin: no face-up monster of another Type, and at least one of this Type (the resolution of the
    # script asks for it again)
    if m := re.fullmatch(r"All face-up monsters you control must be (.+)", x):
        f = strict_filter(m[1])
        return {"ifs": f"[{{ filter := {f}, rest := true, no := true }}, {{ filter := {f} }}]"}, \
            f"自己场上的表侧表示怪兽只有{who_zh(m[1])}怪兽"
    if m := re.fullmatch(r"You must not control any (.+?) monsters", x):
        return {"ifs": f"[{{ filter := {strict_filter(m[1])}, no := true }}]"}, f"自己场上没有{who_zh(m[1])}怪兽"
    if m := re.fullmatch(r"You must control exactly (\d+) (.+?) monsters", x):
        f, n = strict_filter(m[2]), int(m[1])
        return {"ifs": f"[{{ filter := {f}, count := {n} }}, {{ filter := {f}, count := {n + 1}, no := true }}]"}, \
            f"自己场上的{who_zh(m[2])}怪兽正好有 {n} 只"
    # Quillbolt Hedgehog: `c:IsFaceup() and c:IsType(TYPE_TUNER)`
    if x == "You must control a Tuner":
        return {"ifs": "[{ filter := { only := some .tuner } }]"}, "自己场上有调整"
    # Unifrog: `c:IsFaceup() and c:IsSetCard(0x12) and not c:IsCode(...)`
    x = re.sub(r"^You must control a face-up (?=.+ monster other than )", "You must control a ", x)
    if m := re.fullmatch(r"(?:You must control|There must be) (.+)", x):
        r = ign_ifs("you control " + m[1] if x.startswith("You") else m[1].removesuffix(" on the field")
                    + " is on the field")
    elif m := re.fullmatch(r'("[^"]+") must be on the field', x):
        r = ign_ifs(m[1] + " is on the field")
    else:
        raise Unsupported(x)
    if set(r) != {"ifs", "ifZh"}:
        raise Unsupported(x)
    return {"ifs": r["ifs"]}, r["ifZh"]


def drop_need(c: dict) -> dict:
    """`c` without the sentence NEED_RE. Volcanic Shell: "This card must be in the GY" is the only place that says where
    its effect is activated, and "Once per turn" is about this card alone (`GraveFx.each`)."""
    text = c.get("text", {}).get("en", "")
    if not (m := re.search(NEED_RE, text)):
        return c
    head = text[:m.start()].strip(" ")
    if re.fullmatch(rf"This card must be in the {GY_RE}", m["cond"]) and head.startswith("Once per turn: You can "):
        head = head.replace("Once per turn: ", "If this card is in your GY: ", 1) + " (Once per turn.)"
    rest = text[m.end():]
    return dict(c, text=dict(c["text"], en=head + (" " if head and rest and rest[0] != "\n" else "") + rest))


def or_needed(classify):
    """`classify`; the condition for "to activate and to resolve this effect" (NEED_RE) is read apart (`need_of`) and
    goes with the one effect of the card that is activated. Texts read whole before (Call of the Mummy, T.G. Hyper
    Librarian) stay as they are."""
    @functools.wraps(classify)
    def f(c: dict):
        text = c.get("text", {}).get("en", "")
        r = classify(c)
        if r is not None or len(found := list(re.finditer(NEED_RE, text))) != 1:
            return r
        rest, before = drop_need(c), sentences(text[:found[0].start()])
        r = classify(rest)
        if r is None or before and before[-1] in left_out(rest):
            return r
        THIS_CARD[0] = c["name"]["en"]
        try:
            need, zh = need_of(c, found[0]["cond"])
        except Unsupported:
            return None
        lean = "{ " + ", ".join(f"{k} := {v}" for k, v in need.items()) + " }"
        zh = "发动时和处理时都要满足：" + re.sub(r"(?<=[\u4e00-\u9fff])(?=\d)", " ", zh)
        if c["cardType"] == "Monster":
            if sum(x is not None for x in r[1:]) + sum(k.startswith(NEED_OWN) for k in r[0]) != 1:
                return None
            KEYWORD_ZH_DYN[k := f"need := {lean}"] = zh
            return (r[0] + [k], *r[1:])
        fxs = r.get("field") or ()
        if r["effect"] != ".nothing" and not fxs and not r.get("grave") and not r.get("leave"):
            return dict(r, need=lean, needZh=zh)
        if r["effect"] == ".nothing" and len(fxs) == 1 and "when" not in fxs[0] and set(need) == {"ifs"} \
                and not fxs[0].get("ifControl") and not r.get("grave") and not r.get("leave"):
            fx = dict(fxs[0], flags=fxs[0]["flags"] | {"still"},
                      ifControl=("ctl", f", ifControl := {need['ifs']}", zh.partition("：")[2]))
            return dict(r, field=[fx])
        return None
    return f


# Cards whose text matches but which the model would play differently from their scripts, by password.
NOT_YET = {
    31456110,  # Evilswarm Golem: the target's Level and Attribute count again when the effect resolves
    79444933,  # Flame Spirit Ignis: needs a FIRE monster in the GY before the Tribute
    87622767,  # Final Psychic Ogre: its script also lets it activate when it is destroyed in the same battle
}


def hand_playable(classify):
    """None of the cards in `NOT_YET`."""
    @functools.wraps(classify)
    def f(c: dict):
        return None if c.get("password") in NOT_YET else classify(c)
    return f


def ends(g: dict) -> bool:
    """Whether the ignition effect `g` cannot be activated without end. One without a cost that is not once per turn
    uses `Player.effectsLeft` each time (`IgnAbility.bounded`): Honest, which leaves the field, and Kurivolt, which
    detaches a material each time."""
    return g["once"] or g["cost"] != ".none" or "me := true" in g["effect"] or ".more (.strip " in g["effect"]


def once_special(classify):
    """`classify`, without the sentence "You can only Special Summon "Sky Striker Ace - Kagari(s)" once per turn."
    (`MonsterSpec.spOnce`: `Card.SetSPSummonOnce`, counted by the player and the name when the Summon succeeds)."""
    @functools.wraps(classify)
    def f(c: dict):
        text = c.get("text", {}).get("en", "")
        s = f'You can only Special Summon "{c["name"]["en"]}(s)" once per turn.'
        if text.count(s) != 1:
            return classify(c)
        rest = " ".join(x for x in (y.strip() for y in text.split(s)) if x)
        r = classify(dict(c, text=dict(c["text"], en=rest))) if rest else ([], None, None, None, None)
        return (["spOnce"] + r[0], *r[1:]) if r else None
    return f


@once_special
@hand_playable
@or_needed
@or_mated
@or_kind
@or_costed
@or_quick
@or_buried
@or_second
@or_no_attack
@or_reworded
@or_followed
def classify_monster(c: dict) -> tuple[list[str], tuple[str, str] | None, dict | None, dict | None,
                                      dict | None] | None:
    """The abilities, the hand-trap effect, the trigger effect, the ignition effect and the quick effect of a
    monster the model can express exactly, or None."""
    THIS_CARD[0] = c["name"]["en"]
    tl = c.get("typeLine", [])
    en = c.get("text", {}).get("en", "")
    if (plain := plain_text(en)) != en:
        return classify_monster(dict(c, text=dict(c["text"], en=plain)))
    if "Pendulum" in tl:
        # A Pendulum Monster without a Pendulum Effect (`MonsterSpec.scale`) is classified like the same monster
        # without "Pendulum"; the model has its Pendulum Scale and Pendulum Summon, but no Pendulum Effects.
        if c.get("pendulumEffect", {}).get("en") or c.get("scale") is None:
            return None
        tl = [x for x in tl if x != "Pendulum"]
    if c["cardType"] != "Monster" or c.get("level") is None or c.get("atk") is None \
            or c.get("def") is None:
        return None
    if tl[1:] in (["Normal"], ["Tuner", "Normal"]):
        return [], None, None, None, None
    # A Ritual Monster without effects (`MonsterSpec.ritual`): its text only says which Ritual Spell Summons it
    # ("You can Ritual Summon this card with "Black Luster Ritual"." and two older wordings); the scripts have only
    # `EnableReviveLimit` (and `AddCodeList`), so the card can be Ritual Summoned by any Ritual Spell that can.
    if tl[1:] == ["Ritual"]:
        text = c.get("text", {}).get("en", "")
        if re.fullmatch(RITUAL_REMINDER, text):
            return [], None, None, None, None
        return None
    # A Ritual Monster with effects: the same reminder, then the effects of an Effect Monster (Demise, King of
    # Armageddon). Not with a hand effect or a summon procedure: none is known, and it would need its own checks.
    if tl[1:] == ["Ritual", "Effect"]:
        text = c.get("text", {}).get("en", "")
        m = re.match(RITUAL_REMINDER + r"\s+", text)
        if m is None:
            return None
        r = classify_monster(dict(c, typeLine=[tl[0], "Effect"], text=dict(c["text"], en=text[m.end():])))
        if r is None or r[1] or any(k.split(" := ")[0] in ("proc", "freeSummon", "oneTribute", "nomi", "noSpecial")
                                    for k in r[0]):
            return None
        return r
    if tl[1:] == ["Spirit", "Effect"]:
        kws, rest = spirit_of(c.get("text", {}).get("en", "")) or (None, "")
        if kws is None or not rest:
            return kws and (kws, None, None, None, None)
        r = classify_monster(dict(c, typeLine=[tl[0], "Effect"], text=dict(c["text"], en=rest)))
        if r is None or any(k.startswith(("proc := ", "freeSummon := ")) or k == "noSpecial" for k in r[0]) \
                or (r[4] and r[4]["noSpecial"]):
            return None
        return kws + r[0], *r[1:]
    if "Gemini" in tl:
        return classify_gemini(c)
    if tl[1:] in (["Effect"], ["Tuner", "Effect"], ["Flip", "Effect"], ["Flip", "Tuner", "Effect"]):
        # Sentences about what cannot happen in the part of the turn the model covers (OUT_OF_TURN)
        text = c.get("text", {}).get("en", "")
        if (rest := in_turn(text)) != text:
            r = classify_monster(dict(c, text=dict(c["text"], en=rest))) if rest else ([], None, None, None, None)
            # "You can only use each effect of ..." of one effect that is left: Guard Ghost, Dinowrestler Systegosaur
            each = f'You can only use each effect of "{c["name"]["en"]}" once per turn.'
            if r is None and rest.endswith(each):
                rest = rest.removesuffix(each) + each.replace("each", "this", 1)
                r = classify_monster(dict(c, text=dict(c["text"], en=rest)))
                r = r if r is not None and one_effect(r) else None
            return r
        # Protection from card effects (`ward_of`), "unaffected by ... effects" (`exempt_of`), anywhere in the text: the
        # other effects are classified without it.
        # (`hold_of`: "Your opponent cannot activate ..."; `response_of`: "... in response to this effect's
        # activation.", only with an ignition effect)
        rest, limit = response_of(text, "effect")
        if limit:
            r = classify_monster(dict(c, text=dict(c["text"], en=rest))) if rest else None
            if r is None or not r[3] or r[1] or r[2] or r[4] or any(k.startswith(OFF_FIELD_FX) for k in r[0]):
                return None
            return r[0], None, None, dict(r[3], limit=limit), None
        if kws := counted_of(text):
            return kws, None, None, None, None
        for split in (wards_of, exempts_of, holds_of):
            kws, rest = split(c, text)
            if kws:
                r = classify_monster(dict(c, text=dict(c["text"], en=rest))) if rest else ([], None, None, None, None)
                if r is None or {k.split(" := ")[0] for k in r[0]} & {k.split(" := ")[0] for k in kws}:
                    return None
                return kws + r[0], *r[1:]
        # "Cannot be Special Summoned from the Deck." (`MonsterSpec.noSpDeck`): EFFECT_SPSUMMON_CONDITION with the range
        # LOCATION_DECK. Night Express Knight.
        if text.startswith(NO_SP_DECK):
            r = classify_monster(dict(c, text=dict(c["text"], en=text.removeprefix(NO_SP_DECK))))
            return (["noSpDeck"] + r[0], *r[1:]) if r else None
        # An effect in the hand or the GY that Special Summons the card itself (`rise_of`, `MonsterSpec.rise`): the
        # other effects are classified without it.
        rest, fx = rise_of(c, text)
        if fx:
            this, each = (f' You can only use {x} effect of "{c["name"]["en"]}" once per turn.'
                          for x in ("this", "each"))
            r = classify_monster(dict(c, text=dict(c["text"], en=rest))) if rest else ([], None, None, None, None)
            if text.endswith(each) and rest.endswith(this) and (r is None or not one_effect(r)):
                # Archfiend's Origin: two effects are left, and the limit is on each of them
                rest = rest.removesuffix(this) + each
                r = classify_monster(dict(c, text=dict(c["text"], en=rest)))
            return with_rise(c, r, fx, rest)
        # A trigger effect that watches other cards (`watch_of`, `MonsterSpec.watch`), the same
        rest, w = watch_of(c, text)
        if w:
            r = classify_monster(dict(c, text=dict(c["text"], en=rest))) if rest else ([], None, None, None, None)
            return with_watch(c, r, w)
        # A GY effect at the end (GRAVE_RE, `MonsterSpec.graveFx`): the other effects are classified without it. Not
        # with a hand ignition effect that locks the card's name (`Card.once`, see GRAVE_RE).
        rest, gfx = grave_of(c, c.get("text", {}).get("en", ""))
        if gfx:
            r = classify_monster(dict(c, text=dict(c["text"], en=rest))) if rest else ([], None, None, None, None)
            if r is None or (r[1] and r[1][2]) or ("each effect" in c["text"]["en"] and not one_effect(r)):
                return None
            return r[0] + ["graveFx := some " + lean_grave(gfx)], *r[1:]
        # A summon procedure that banishes cards from the GY (`banish_proc_of`) before the other effects
        bp, rest = banish_proc_of(c, c.get("text", {}).get("en", ""))
        if bp:
            if not rest:
                return bp, None, None, None, None
            r = classify_monster(dict(c, text=dict(c["text"], en=rest)))
            if r is None or any(k.startswith(("proc := ", "freeSummon := ")) or k == "noSpecial" for k in r[0]) \
                    or (r[4] and r[4]["noSpecial"]):
                return None
            return bp + r[0], *r[1:]
        # "... you can Normal Summon this card without Tributing." (`MonsterSpec.freeSummon`) before the other
        # effects, which are classified as if it were not there: only for a monster that needs a Tribute
        free, rest = free_summon_of(c, c.get("text", {}).get("en", ""))
        if free:
            if c["level"] < 5 or re.search(r"Tribute Summon|this way|without Tributing", rest):
                return None
            if not rest:
                return free, None, None, None, None
            r = classify_monster(dict(c, text=dict(c["text"], en=rest)))
            if r is None or any(k.startswith("freeSummon := ") for k in r[0]):
                return None
            return free + r[0], *r[1:]
        # "You can Tribute Summon this card by Tributing 1 Fairy-Type monster." (`MonsterSpec.oneTribute`) before the
        # other effects
        one, rest = one_tribute_of(c, c.get("text", {}).get("en", ""))
        if one:
            r = classify_monster(dict(c, text=dict(c["text"], en=rest))) if rest else ([], None, None, None, None)
            if r is None or re.search(r"Tribute Summon|this way", rest) or \
                    any(k.startswith(("proc := ", "freeSummon := ", "oneTribute := ")) or k in one for k in r[0]):
                return None
            return one + r[0], *r[1:]
        # "You can only use each of the following effects of "X" once per turn." after keyword sentences only: the same
        # as "each effect" at the end. Battleguard Cadet
        sents = sentences(c.get("text", {}).get("en", ""))
        follows = f'You can only use each of the following effects of "{c["name"]["en"]}" once per turn.'
        k = sents.index(follows) if follows in sents else 0
        if k and all(keyword_of(x) for x in sents[:k]):
            each = f'You can only use each effect of "{c["name"]["en"]}" once per turn.'
            return classify_monster(dict(c, text=dict(c["text"], en=" ".join(sents[:k] + sents[k + 1:] + [each]))))
        # The self-set ignition effect (SELF_SET) in front of or behind other effects, which are classified without it.
        # A monster whose trigger effect fires when it is flipped gets `again` (`TrigEffect.turnSet`,
        # `MonsterSpec.canTurnSet`): Geargiarmor, Mahjong Munia Maidens, the "Subterror Behemoth" and "Ghostrick"
        # monsters
        at = [i for i, x in enumerate(sents) if re.fullmatch(SELF_SET, x)]
        if len(at) == 1 and len(sents) > 1:
            r = classify_monster(dict(c, text=dict(c["text"], en=" ".join(sents[:at[0]] + sents[at[0] + 1:]))))
            if r and not (r[1] or r[3] or r[4]):
                again = r[2] is not None and r[2]["when"] in ON_FLIP
                return *r[:3], ign(".trig (.turnSet true)" if again else ".trig .turnSet", once=True), None
        text, hard = hard_once(c)
        t = match_template(MONSTER_TRIGGER_TEMPLATES, text)
        if t:
            # "If this card is Tribute Summoned" is "when this card is Normal Summoned" only for a monster that
            # needs a Tribute (`tributesFor`).
            if t.pop("tribute", False) and c["level"] < 5:
                return None
            return [], None, dict(t, once=hard), None, None
        # The self-set ignition effect, alone or before a trigger (SELF_SET).
        ss = re.match(SELF_SET + r"\s*", text)
        if ss and not hard:
            rest = text[ss.end():]
            t = match_template(MONSTER_TRIGGER_TEMPLATES, rest) if rest else None
            if rest and (not t or t.get("tribute") or t["when"] in ON_FLIP):
                return None
            return [], None, t, ign(".trig .turnSet", once=True), None
        # Keyword sentences before a battle-damage trigger: Airknight Parshath (piercing), Wattcobra (direct attack).
        # Before a battle trigger: Wattmole ("can attack twice"), Marshmallon. Also before a
        # trigger when destroyed on the field: T.G. Power Gladiator (piercing), XX-Saber Garsem (ATK per "X-Saber").
        # And before a trigger when it destroys a monster by battle: Elemental HERO Shining Flare Wingman (ATK per
        # "Elemental HERO" card in the GY). And before the other triggers: Meklord Army of Granel, Meklord Army of
        # Skiel (ATK per "Meklord"), Dark Flare Knight (no battle damage).
        sents = sentences(text)
        for k in range(1, len(sents)):
            kws = [keyword_of(x) for x in sents[:k]]
            t = match_template(MONSTER_TRIGGER_TEMPLATES, " ".join(sents[k:])) if all(kws) else None
            if t and not t.get("tribute") and screen_ok(c, kws):
                return kws, None, dict(t, once=hard), None, None
        # Keyword sentences after a trigger: Photon Sabre Tiger, Deskbot 002; Valkyrie Dritte has "You can only use this
        # effect of ... once per turn." in between.
        for k in range(1, len(sents)):
            only = sents[k] == f'You can only use this effect of "{c["name"]["en"]}" once per turn.'
            kws = [keyword_of(x) for x in sents[k + only:]]
            ok = kws and all(kws) and not hard
            t = match_template(MONSTER_TRIGGER_TEMPLATES, " ".join(sents[:k])) if ok else None
            kws = merge_boosts(kws) if t else []
            names = [x.split(" := ")[0] for x in kws]
            if t and not t.get("tribute") and screen_ok(c, kws) and len(names) == len(set(names)):
                return kws, None, dict(t, once=only), None, None
        # "Cannot be Special Summoned." before a trigger (`MonsterSpec.noSpecial`, EFFECT_SPSUMMON_CONDITION with
        # aux.FALSE): Blackwing - Blizzard the Far North. With keyword sentences in between: Worm Warlord.
        if len(sents) > 1 and sents[0] in NO_SPECIAL:
            for k in range(1, len(sents)):
                kws = [keyword_of(x) for x in sents[1:k]]
                t = match_template(MONSTER_TRIGGER_TEMPLATES, " ".join(sents[k:])) if all(kws) else None
                if t and not t.get("tribute") and screen_ok(c, kws):
                    return ["noSpecial"] + kws, None, dict(t, once=hard), None, None
                # before an ignition effect: Master of the Lich Kingdom
                rest = " ".join(sents[k:])
                g = ignition_of(rest) if all(kws) and screen_ok(c, kws) else None
                if g and (hard or g["once"] or g["cost"] != ".none"):
                    g = dict(g, nameOnce=hard, send=send_cost(rest, g["cost"]))
                    return ["noSpecial"] + kws, None, None, g, None
        if "Flip" in tl:
            # A FLIP effect and an ignition effect: Penguin Ninja
            both = trigger_and_ignition(c, text, hard)
            return (both[0], None, both[1], both[2], None) if both else None
        hand = match_template(HAND_TRAP_TEMPLATES, text)
        if hand:
            return [], (*hand, hard), None, None, None
        # A hand trap with a condition on the field (`Card.ifControl`): (trigger, effect, once, condition)
        hand = match_template(HAND_TRAP_CONDS, text)
        if hand:
            return [], (*hand[:2], hard, hand[2]), None, None, None
        # An ignition effect from the hand: "You can only use this effect of ... once per turn." is `Card.once` (the
        # card name is locked when the effect is activated, also if it is negated).
        hand = match_template(HAND_IGNITION_TEMPLATES, text)
        if hand:
            return [], (*hand, hard), None, None, None
        hand = match_template(HAND_IGNITION_CONDS, text)
        if hand:
            return [], (*hand[:2], hard, hand[2]), None, None, None
        hand = match_template(HAND_IGNITION_COSTS, text)
        if hand:
            k = f"handCost := {hand[2]}"
            what = hand[2].removeprefix(".discard 1 ")
            KEYWORD_ZH_DYN[k] = "手卡发动的代价还有丢弃" + (" 1 只怪兽" if what == "{}" else f" `{what}` 1 张手卡")
            return [k], (*hand[:2], hard), None, None, None
        # ... and a trigger effect after it, which "You can only use this effect of ..." is about: Glife the Phantom
        # Bird
        for k in range(1, len(sents)):
            hand = match_template(HAND_IGNITION_TEMPLATES, " ".join(sents[:k]))
            t = match_template(MONSTER_TRIGGER_TEMPLATES, " ".join(sents[k:])) if hand else None
            if t and not t.get("tribute"):
                return [], (*hand, False), dict(t, once=hard), None, None
        # ... "You can only use each effect of ..." is about both (`SetCountLimit(1,id)`, `SetCountLimit(1,id+1)`:
        # `State.used` tells the kinds of effect apart): Nauya, the Ogdoadic Remnant
        each = f' You can only use each effect of "{c["name"]["en"]}" once per turn.'
        if text.endswith(each):
            sents = sentences(text.removesuffix(each))
            for k in range(1, len(sents)):
                hand = match_template(HAND_IGNITION_TEMPLATES, " ".join(sents[:k]))
                t = match_template(MONSTER_TRIGGER_TEMPLATES, " ".join(sents[k:])) if hand else None
                if t and not t.get("tribute"):
                    return [], (*hand, True), dict(t, once=True), None, None
            sents = sentences(text)
        # "You cannot Special Summon ... the turn you activate this effect" (`IgnAbility.oath`): only with an
        # ignition effect (the only effect left in the text).
        rest, oath = oath_of(text, "effect")
        g = ignition_of(rest)
        if g:
            g = dict(g, nameOnce=hard, oath=oath, send=send_cost(rest, g["cost"]))
            return ([], None, None, g, None) if hard or ends(g) else None
        q = match_template(QUICK_TEMPLATES, text)
        if q:
            return [], None, None, None, dict(q, nameOnce=hard)
        both = trigger_and_ignition(c, text, hard)
        if both:
            return both[0], None, both[1], both[2], None
        # Keyword sentences after an ignition effect: Kurivolt
        for k in range(1, len(sents)):
            kws = [keyword_of(x) for x in sents[k:]]
            g = ignition_of(rest := " ".join(sents[:k])) if all(kws) and not hard and screen_ok(c, kws) else None
            if g and ends(g):
                return kws, None, None, dict(g, send=send_cost(rest, g["cost"])), None
        # Keyword sentences before a quick effect (Cat Shark) or before an ignition effect once per turn by the card's
        # name (Pilgrim Reaper)
        for k in range(1, len(sents)):
            kws = [keyword_of(x) for x in sents[:k]]
            if not all(kws) or not screen_ok(c, kws):
                break
            rest = " ".join(sents[k:])
            q = match_template(QUICK_TEMPLATES, rest)
            if q and not q["noSpecial"]:
                return kws, None, None, None, dict(q, nameOnce=hard)
            g = ignition_of(rest) if hard else None
            if g:
                return kws, None, None, dict(g, nameOnce=True, send=send_cost(rest, g["cost"])), None
        # A summon procedure (`MonsterSpec.proc`), alone or with keyword abilities (Blackwing - Bora the Spear) or with
        # a trigger effect (Endless Decay).
        # Or with any other effects, classified as if the procedure were not there (Blackwing - Gale the Whirlwind, an
        # ignition effect; Heroic Challenger - Assault Halberd, piercing and a trigger).
        proc, text = proc_of(c, text)
        if proc and text:
            only = f' You can only use this effect of "{c["name"]["en"]}" once per turn.' if hard else ""
            r = classify_monster(dict(c, text=dict(c["text"], en=text + only)))
            if r is None or any(k.split(" := ")[0] in ("proc", "freeSummon", "oneTribute", "nomi", "noSpecial") or
                                k.split(" := ")[0] in [x.split(" := ")[0] for x in proc] for k in r[0]) \
                    or (r[4] and r[4]["noSpecial"]):
                return None
            return r[0] + proc, *r[1:]
        sents = sentences(text)
        # "Cannot be Special Summoned." before keyword sentences (`MonsterSpec.noSpecial`): Vanity's Fiend and Vanity's
        # Ruler, whose other sentence is a lock (`MonsterSpec.spLock`).
        nosp = not proc and len(sents) > 1 and sents[0] in NO_SPECIAL
        sents = sents[1:] if nosp else sents
        kws = [keyword_of(x) for x in sents]
        if not hard and (sents or proc) and all(kws) and screen_ok(c, kws):
            kws = (["noSpecial"] if nosp else []) + merge_boosts(sorted(set(kws)))
            # One field each (two `battleProof` sentences would not make one `MonsterSpec`).
            names = [k.split(" := ")[0] for k in kws]
            if len(names) != len(set(names)):
                return None
            return kws + proc, None, None, None, None
    return None


# "You can also Xyz Summon this card by using a Rank 5 or 6 Xyz Monster you control as material. (Transfer its materials
# to this card.)" (`MonsterSpec.over`, `Over`, `MonsterSpec.overlays`): `aux.AddXyzProcedure(c,f,lv,ct,alterf,desc,
# maxct,alterop)` with `alterf` (`IsFaceup`, `IsXyzType(TYPE_XYZ)`, `IsRank`, `IsSetCard`); "Once per turn, ... "<this
# card>"" registers a flag with its code in `alterop` (`Over.once`), "During your Main Phase 2" checks the phase there
# (`Over.main2`). Gaia Dragon, the Thunder Charger, Downerd Magician, the "Zoodiac" Xyz Monsters.
OVER_RANK = r"Rank (?P<r1>\d+)(?:(?P<low> or lower)|(?:, \d+,)? or (?P<r2>\d+))? "
OVER_RE = (r'(?P<once>Once per turn, )?(?P<m2>[Dd]uring your Main Phase 2, )?[Yy]ou can also Xyz Summon (?:this card|'
           rf'"(?P<name>[^;]+?)") by using (?:(?:an?|1) (?:{OVER_RANK})?(?P<who>{WHO_RE})?(?P<xyz>Xyz Monster|monster) '
           r'you control|(?:an? )?"(?P<card>[^"]+)" you control)(?P<ren> with a different name)?'
           r'(?: as (?:the )?(?:Xyz )?[Mm]aterial)?(?:, (?:except|other than) "(?P<ex>[^"]+)")?'
           r"(?: \(transfer its materials(?: to this card)?\))?\.(?: \((?:Transfer its materials to this card|Xyz "
           r"Materials attached to that monster also become Xyz Materials on this card|If you used an Xyz Monster, any "
           r"Xyz Materials attached to it also become Xyz Materials on this card)\.\))?")


def over_of(c: dict, text: str) -> tuple[str, dict[str, str] | None]:
    """The text `text` of the Xyz Monster `c` (after its materials) without a leading OVER_RE, and `over := ...` with
    its Chinese if it had one."""
    en = c["name"]["en"]
    m = re.match(OVER_RE + r"(?:\s+|$)", text)
    if not m or (m["name"] or en) != en or bool(m["once"]) != bool(m["name"]):
        return text, None
    extra, zh = {}, ""
    try:
        if m["card"]:
            who = f'{{ names := [{json.dumps(ZH_BY_EN[m["card"]], ensure_ascii=False)}] }}'
            zh = f"「{ZH_BY_EN[m['card']]}」"
        else:
            if m["r1"]:
                lo, hi = ("1", m["r1"]) if m["low"] else (m["r1"], m["r2"] or m["r1"])
                extra |= {"minRank": lo, "maxRank": f"some {hi}"}
                zh = f"{hi} 阶以下的" if m["low"] else f"{lo} 阶或 {hi} 阶的" if m["r2"] else f"{lo} 阶的"
            if m["xyz"] == "Xyz Monster":
                extra["type"] = "some .xyz"
            for x in (en if m["ren"] else None, m["ex"]):
                if x:
                    extra["notNames"] = f"[{json.dumps(ZH_BY_EN[x], ensure_ascii=False)}]"
                    zh = f"「{ZH_BY_EN[x]}」以外的" + zh
            who = strict_filter(m["who"] or "", **extra)
            zh += who_zh(m["who"] or "") + ("超量怪兽" if m["xyz"] == "Xyz Monster" else "怪兽")
    except (Unsupported, KeyError):
        return text, None
    flags = "".join(f", {k} := true" for k, x in (("once", m["once"]), ("main2", m["m2"])) if x)
    k = f"over := some {{ f := {who}{flags} }}"
    return text[m.end():], {k: ("1 回合 1 次，" if m["once"] else "") + ("主要阶段 2，" if m["m2"] else "")
                            + f"也可以重叠在自己场上的 1 只{zh}上面超量召唤"}


def classify_extra(c: dict) -> tuple[tuple, str] | None:
    """An Extra Deck monster (Fusion, Synchro, Xyz, Link; not Pendulum) the model can express exactly: the first
    line of its text gives the materials (`extra_kind`), the rest must be classified like a Main Deck monster by
    `classify_monster` (nothing for a monster without "Effect"). Returns the abilities and the `ExtraKind`."""
    tl = c.get("typeLine", [])
    k = next((x for x in EXTRA if x in tl), None)
    if c["cardType"] != "Monster" or k is None or "Pendulum" in tl or c.get("atk") is None:
        return None
    first, _, rest = c.get("text", {}).get("en", "").partition("\n")
    try:
        kind_lean = extra_kind(c, first.strip())
    except Unsupported:
        # Masked HEROes: no materials at all, they cannot be Fusion Summoned (`MonsterSpec.only`)
        if k != "Fusion" or not re.match(ONLY_WITH_RE, first):
            return None
        kind_lean, rest = ".fusion []", c["text"]["en"]
    rest, over = over_of(c, rest.strip()) if k == "Xyz" else (rest, None)
    if over:
        # The other effects are classified without the overlay summon
        if rest:
            r = classify_extra(dict(c, text=dict(c["text"], en=first + "\n" + rest)))
        else:
            r = (([], None, None, None, None), kind_lean)
        if r is None or any(x.startswith("over := ") for x in r[0][0]):
            return None
        KEYWORD_ZH_DYN.update(over)
        return (list(over) + r[0][0], *r[0][1:]), r[1]
    rest, only = summon_only(k, rest.strip())
    if "Effect" not in tl:
        # Archfiend Black Skull Dragon, Cyber Saurus: what the data say anyway (`Card.series`)
        m = re.fullmatch(r'\(This card is (always|not) treated as an? "([^"]+)" card\.\)', rest)
        if m and (m[1] == "always") == (m[2] in (c.get("archetypes") or [])):
            rest = ""
        return (([], None, None, None, None), kind_lean) if not rest and not only else None
    if not rest:
        return ((["noSpecial"] if only else [], None, None, None, None), kind_lean)
    fake = dict(c, text=dict(c["text"], en=rest), level=c.get("level") or 1, typeLine=[tl[0]]
                + (["Tuner"] if "Tuner" in tl else []) + ["Effect"])
    fake["def"] = c.get("def") if c.get("def") is not None else 0
    r = classify_monster(fake)
    # A summon procedure from the hand (or a Normal Summon without Tributing) is no ability of an Extra Deck monster.
    if r is None or any(x.startswith(("proc := ", "freeSummon := ", "oneTribute := ")) for x in r[0]):
        return None
    if only:
        if "noSpecial" in r[0] or (r[4] and r[4]["noSpecial"]):
            return None
        r = (["noSpecial"] + r[0], *r[1:])
    return r, kind_lean


# "Must be Fusion Summoned." (EFFECT_SPSUMMON_CONDITION with aux.fuslimit; aux.synlimit, aux.xyzlimit and
# aux.linklimit for the Synchro, Xyz and Link Monsters; Ally of Justice Field Marshal's has no value at all): the
# monster can only be Special Summoned by the Summon of its kind, from the Extra Deck, which the model's Fusion,
# Synchro, Xyz and Link Summons do not check; no effect can Special Summon it, not even after it was properly Summoned
# (`MonsterSpec.noSpecial`, `Card.canSpecial`). "and cannot be Special Summoned by other ways" says the same.
SUMMON_ONLY = r"Must be {} Summoned(?: with the above (?:Fusion )?[Mm]aterials)?(?:,? and cannot be Special Summoned " \
    r"by other ways)?\."
# What every Extra Deck monster of the model already does: "A Fusion Summon of this card can only be done with the
# above Fusion Materials." (no Fusion Substitute Monster, which the model does not have) and "This monster can only be
# Special Summoned by Fusion Summon (from the Extra Deck)." (only while in the Extra Deck: once properly Summoned it can
# be Special Summoned by effects, `Card.proper`).
# "Must first be Fusion Summoned." (Gem-Knight Amethyst: only `IsLocation(LOCATION_EXTRA)` is restricted) is the same.
SUMMON_SAME = (r"A Fusion Summon of this (?:card|monster) can only be (?:done|conducted) with the above "
               r"(?:Fusion Materials|Fusion Material Monsters|materials)\.",
               r"This monster can only be Special Summoned by Fusion Summon \(from the Extra Deck\)\.",
               r"Must first be Fusion Summoned(?: with the above Fusion Materials)?\.")


def summon_only(kind: str, text: str) -> tuple[str, bool]:
    """The text of an Extra Deck monster of the kind `kind` (after its materials) without a leading sentence that
    only restricts how it is Special Summoned (`SUMMON_ONLY`, `SUMMON_SAME`), and whether it can be Special Summoned
    only by the Summon of its kind (`MonsterSpec.noSpecial`). A leading `(This card is always treated as an
    "Archfiend" card.)` stays in front."""
    t = re.match(r'\(This card is always treated as an? "[^"]+" card\.\)\s+', text)
    head, body = (t[0], text[t.end():]) if t else ("", text)
    m = re.match(SUMMON_ONLY.format(kind) + r"\s*", body)
    if m:
        return (head + body[m.end():]).strip(), True
    for p in SUMMON_SAME if kind == "Fusion" else ():
        m = re.match(p + r"\s*", body)
        if m:
            return (head + body[m.end():]).strip(), False
    return text, False


def hard_once(c: dict) -> tuple[str, bool]:
    """The English text without a closing `You can only use this effect of "<this card>" once per turn.` (or the
    older wording `You can only use the effect of "<this card>" once per turn.`), and
    whether it had one: the effect is once per turn by card name (`TrigAbility.once`, `IgnAbility.nameOnce`,
    `QuickAbility.nameOnce`). A leading `(This card is always treated as an "Archfiend" card.)` is dropped when the
    archetype is among the card's archetypes (`Card.series` already has it)."""
    text = c.get("text", {}).get("en", "")
    t = re.match(r'\(This card is always treated as an? "([^"]+)"(?: and "([^"]+)")? card\.\)\s+', text)
    if t and all(x in c.get("archetypes", []) for x in t.groups() if x):
        text = text[t.end():]
    for suffix in (f' You can only use this effect of "{c["name"]["en"]}" once per turn.',
                   f' You can only use the effect of "{c["name"]["en"]}" once per turn.',
                   f' The effect of "{c["name"]["en"]}" can only be used once per turn.'):
        if text.endswith(suffix):
            return text[:-len(suffix)], True
    return text, False


def as_tuple(x) -> tuple:
    return x if isinstance(x, tuple) else (x,)


def once_per_turn(c: dict, text: str) -> tuple[str, bool]:
    """The English text `text` of `c` without a closing `You can only activate 1 "<this card>" per turn.`, and
    whether it had one (`Card.once`: the hard once per turn of a Spell or Trap, by its own name)."""
    for sep in (" ", "\n"):
        suffix = f'{sep}You can only activate 1 "{c["name"]["en"]}" per turn.'
        if text.endswith(suffix):
            return text[:-len(suffix)], True
    return text, False


# "You cannot Special Summon during the turn you activate this card." and the like (`Card.oath`, and
# `IgnAbility.oath` for "this effect" of a monster): the restrictions for the turn a card or an effect is activated
# that the model has, which also forbid activating it once the player has done the thing this turn.
# "You cannot Special Summon monsters the turn you activate this card, except "Melodious" monsters." (`Oath.spExcept`):
# only the other monsters cannot be Special Summoned (an archetype, an Attribute or Types, like the `CardFilter` of a
# summon). "other monsters ... except X monsters" is the same: every such effect only Summons X monsters itself.
# "You cannot Special Summon any other monsters, except by Xyz Summon, ..." (`Oath.spHows`, Gagaga Academy Emergency
# Network): the Summons by those methods are not restricted ("except from the Extra Deck": Fusion, Synchro, Xyz, Link
# and Pendulum Summons from the Extra Deck); "other" and "except by this card's effect" exempt the Summons by this card
# itself (`Oath.spSelf`). "You cannot Special Summon the turn you activate this card, except by Pendulum Summon."
# (Pot of Riches) is the same with the Pendulum Summons from the hand and from the Extra Deck.
# "You cannot Special Summon monsters from the Extra Deck the turn ..." (`Oath.spExtra`): only the Summons from the
# Extra Deck are restricted, with or without an exception. Ones with other exceptions ("except monsters that cannot
# be Normal Summoned", "except Synchro Monsters"), on other things (Setting Spells/Traps, attacking) or only on Normal
# Summons (Normal Sets allowed) are left out.
OATH_RE = (r"You cannot (Special Summon(?: monsters)?|conduct your Battle Phase|Normal Summon/Set|Special Summon or "
           r"conduct your Battle Phase) (?:during )?the turn you activate this (?P<what>card|effect)\.")
OATH_EXCEPT_RE = (rf"You cannot Special Summon(?: (?:any |other )?monsters)? (?:during )?the turn you activate this "
                  rf"(?P<what>card|effect), except (?:for )?(?P<f>{OATH_FILTER_RE}) ?monsters\.")
OATH_METHOD_RE = (r"You cannot Special Summon (?:any )?(?P<other>other )?monsters,? except (?P<how>by Xyz Summon|"
                  r"by Fusion Summon|by Synchro Summon|by Link Summon|by Pendulum Summon|from the Extra Deck|"
                  r"by this card's effect|by this effect),? (?:during )?the turn you activate this (?P<what>card|effect)\.")
OATH_METHOD_AFTER_RE = (r"You cannot Special Summon (?:monsters )?(?:during )?the turn you activate this "
                        r"(?P<what>card|effect), except (?P<how>by Pendulum Summon)\.")
OATH_EXTRA_RE = (rf"You cannot Special Summon (?:monsters )?from (?:the|your) Extra Deck(?:,? except "
                 rf"(?P<f1>Fusion |{OATH_FILTER_RE}) ?[Mm]onsters,)? (?:during )?the turn you activate this "
                 rf"(?P<what>card|effect)"
                 rf"(?:, except (?P<f2>{OATH_FILTER_RE}) ?monsters)?\.")
# "You cannot Summon other monsters the turn you activate this card (but you can Normal Set)." (`Oath.noSummon`, with
# `noSpecial` and `spSelf`: Scapegoat, Stray Lambs): no Normal Summon, Flip Summon or Special Summon but by this card,
# and none of them may have happened this turn; Setting a monster is allowed and does not count.
OATH_NOSUMMON_RE = (r"You cannot Summon other monsters the turn you activate this (?P<what>card) "
                    r"\(but you can (?:Normal )?Set\)\.")
# '"Cyber Dragon" cannot attack the turn you activate this card.' (`Oath.atkOnly`, "except" that name): Evolution Burst,
# Burst Stream of Destruction, Inferno Fire Blast (EFFECT_CANNOT_ATTACK, `AddCustomActivityCounter(id,
# ACTIVITY_ATTACK,...)`), Laval Judgment Lord (its ignition effect). "Your monsters cannot attack this turn."
# (`Oath.noDeclare`; `Duel.GetActivityCount(tp,ACTIVITY_ATTACK)==0` as the cost): Misfortune, Proof of Powerlessness.
OATH_ATTACK_RE = (r'"(?P<nm>[^"]+)" (?:you control )?cannot (?:declare an )?attack (?:during )?the turn you activate '
                  r"this (?P<what>card|effect)\.")
OATH_NO_ATTACK_RE = r"(?:Your monsters|Monsters you control) cannot (?:declare an )?attack this turn\."
OATH_FIELDS = {"Special Summon": ("noSpecial",), "Special Summon monsters": ("noSpecial",),
               "conduct your Battle Phase": ("noBattle",), "Normal Summon/Set": ("noNormal",),
               "Special Summon or conduct your Battle Phase": ("noSpecial", "noBattle")}
OATH_HOWS = {"by Xyz Summon": (".xyz",), "by Fusion Summon": (".fusion",), "by Synchro Summon": (".synchro",),
             "by Link Summon": (".link",), "by Pendulum Summon": (".pendulum false", ".pendulum true"),
             "from the Extra Deck": (".fusion", ".synchro", ".xyz", ".link", ".pendulum true")}
OATH_ZH = {"noSpecial": "不能特殊召唤", "noBattle": "不能进行战斗阶段", "noNormal": "不能通常召唤·盖放",
           "noSummon": "不能召唤·反转召唤（可以盖放）", "noDeclare": "自己的怪兽不能攻击"}
HOW_ZH = {"[.xyz]": "超量召唤", "[.fusion]": "融合召唤", "[.synchro]": "同调召唤", "[.link]": "连接召唤",
          "[.pendulum false, .pendulum true]": "灵摆召唤",
          "[.fusion, .synchro, .xyz, .link, .pendulum true]": "从额外卡组"}


def oath_fields(m: re.Match) -> tuple[tuple[str, str], ...]:
    """The `Oath` fields an oath sentence sets as (field, Lean value) pairs."""
    if m.re.pattern == OATH_RE:
        return tuple((k, "true") for k in OATH_FIELDS[m[1]])
    if m.re.pattern == OATH_NOSUMMON_RE:
        return ("noSpecial", "true"), ("spSelf", "true"), ("noSummon", "true")
    if m.re.pattern == OATH_NO_ATTACK_RE:
        return (("noDeclare", "true"),)
    if m.re.pattern == OATH_ATTACK_RE:
        if m["nm"] not in ZH_BY_EN:
            raise Unsupported(m[0])
        return (("atkOnly", f"some {{ except := [{name_zh(m['nm'])}] }}"),)
    g = m.groupdict()
    f = g.get("f") or g.get("f1") or g.get("f2")
    hows = OATH_HOWS.get(g.get("how") or "")
    # Branded Fusion: "except Fusion Monsters"
    who = "{ how := some .fusion }" if f == "Fusion " else card_filter(f) if f else ""
    return (("noSpecial", "true"),) + ((("spExcept", f"some {who}"),) if f else ()) + \
        ((("spHows", "[" + ", ".join(hows) + "]"),) if hows else ()) + \
        ((("spSelf", "true"),) if "how" in g and (g.get("other") or not hows) else ()) + \
        ((("spExtra", "true"),) if "f1" in g else ())


def oath_of(text: str, what: str = "card") -> tuple[str, tuple[tuple[str, str], ...]]:
    """The English text without its one oath sentence ("... the turn you activate this `what`"), and the `Oath`
    fields that sentence sets as (field, Lean value) pairs (the text as it is and no fields without one)."""
    sents = sentences(text)
    # Laval Judgment Lord: "the turn this effect is activated"
    you = [x.replace("this effect is activated", "you activate this effect") for x in sents]
    hits = [(x, m) for x, y in zip(sents, you)
            if (m := next((m for r in (OATH_RE, OATH_EXCEPT_RE, OATH_METHOD_RE, OATH_METHOD_AFTER_RE,
                                       OATH_EXTRA_RE, OATH_NOSUMMON_RE, OATH_ATTACK_RE, OATH_NO_ATTACK_RE)
                           if (m := re.fullmatch(r, y))), None))]
    if len(hits) != 1 or hits[0][1].groupdict().get("what", "card") != what:
        return text, ()
    x, m = hits[0]
    try:
        fields = oath_fields(m)
    except Unsupported:
        return text, ()
    return " ".join(y for y in sents if y != x), fields


def oath_lean(fields: tuple[tuple[str, str], ...]) -> str:
    """The `oath` field of a `Card` or an `IgnAbility` (nothing without a restriction)."""
    return ", oath := { " + ", ".join(f"{k} := {v}" for k, v in fields) + " }" if fields else ""


def oath_zh(fields: tuple[tuple[str, str], ...]) -> str:
    """The restrictions of an oath for COVERAGE.md."""
    d = dict(fields)
    exc = [f" `{d['spExcept'].removeprefix('some ')}` "] if "spExcept" in d else []
    exc += [HOW_ZH[d["spHows"]]] if "spHows" in d else []
    exc += ["这张卡的效果"] if "spSelf" in d else []

    def zh(k: str) -> str:
        if k == "atkOnly":
            return f"「{re.findall(chr(34) + '(.*?)' + chr(34), d[k])[0]}」不能攻击"
        if k != "noSpecial":
            return OATH_ZH[k]
        return ("不能从额外卡组特殊召唤" if "spExtra" in d else OATH_ZH[k]) + \
            (f"（除了{'、'.join(exc)}以外）" if exc else "")
    return "、".join(zh(k) for k, _ in fields if k in OATH_ZH or k == "atkOnly")


# "If you control no monsters: ..." (`Card.ifNoMonsters`): a Spell that can only be activated while its controller
# has no monster on the field (not checked again on resolution). 1st Movement Solo, Unexpected Dai.
# "If your opponent controls a monster and you control no monsters: ..." (also `Card.ifOppMonsters`).
# Gagaga Academy Emergency Network. "If only your opponent controls a monster: ..." is the same: Onslaught of the Fire
# Kings.
# "If your opponent controls a monster: ..." (only `Card.ifOppMonsters`; the script asks
# `Duel.GetFieldGroupCount(tp,0,LOCATION_MZONE)>0`): Diffusion Wave-Motion.
# "If you control no face-up cards: ..." (`Card.ifNoFaceUp`; the script counts the face-up cards in LOCATION_ONFIELD:
# the Monster Zones and the Spell & Trap Zones, Field and Pendulum Zones included). Lightning Storm.
# "Activate only while you have no cards in your hand." (`Card.ifNoHand`, `Duel.GetFieldGroupCount(tp,LOCATION_HAND,0)==0`
# in the condition): only for Traps (a Spell activated from the hand would count itself). Magical Explosion.
CONDS = {"noMonsters": "If you control no monsters: ",
         "oppOnly": ("If your opponent controls a monster and you control no monsters: ",
                     "If only your opponent controls a monster: "),
         "foeHas": "If your opponent controls a monster: ",
         "noHand": "Activate only while you have no cards in your hand. ",
         "noFaceUp": "If you control no face-up cards: "}
COND_LEAN = {"": "", "noMonsters": ", ifNoMonsters := true", "oppOnly": ", ifNoMonsters := true, ifOppMonsters := true",
             "foeHas": ", ifOppMonsters := true", "noHand": ", ifNoHand := true", "noFaceUp": ", ifNoFaceUp := true"}
COND_ZH = {"": "", "noMonsters": "自己场上没有怪兽", "oppOnly": "只有对方场上有怪兽", "foeHas": "对方场上有怪兽",
           "noHand": "自己没有手卡", "noFaceUp": "自己场上没有表侧表示的卡"}


# "If your opponent's Life Points are higher than 3000: ..." (`Card.ifLP`, `LPCond`): a condition on both players' LP
# when the card is activated, before its cost is paid (the scripts' `condition`), not checked again on resolution.
# Meteor of Destruction (`Duel.GetLP(1-tp)>3000`), Heroic Gift (`<=2000`), Hope for Escape
# (`Duel.GetLP(tp)<=Duel.GetLP(1-tp)-1000`), Life Equalizer (a difference of 8000 or more either way), Ancient Leaf
# (`Duel.GetLP(tp)>=9000`).
LP_CONDS = [
    (r"If your opponent's Life Points are higher than (\d+): ",
     lambda m: (f".oppAtLeast {int(m[1]) + 1}", f"对方基本分比 {m[1]} 多")),
    (r"If your opponent's Life Points are (\d+) or less: ", lambda m: (f".oppAtMost {m[1]}", f"对方基本分在 {m[1]} 以下")),
    (r"If your LP is lower than your opponent's: ", lambda m: (".behind 1", "自己基本分比对方少")),
    (r"If your opponent's LP is at least (\d+) higher than yours: ",
     lambda m: (f".behind {m[1]}", f"对方基本分比自己多 {m[1]} 以上")),
    (r"Activate only when the difference between both players' Life Points is (\d+) or more\. ",
     lambda m: (f".gap {m[1]}", f"双方基本分相差 {m[1]} 以上")),
    (r"If you have (\d+) or more Life Points, ", lambda m: (f".mineAtLeast {m[1]}", f"自己基本分在 {m[1]} 以上")),
]


# "If you control "Dark Magician": ...", "If you control a "Gagaga" monster: ...", "If you control 3 or more DARK
# monsters: ...", "If you control a Synchro Monster: ...", "If you control a "Bamboo Sword" Equip Spell: ...",
# "Activate only while you control an "/Assault Mode" monster.", "If a "Stardust" monster is on the field: ...",
# "If there are 4 or more monsters on the field: ..." (`Card.ifControl`, a list of `Control`): face-up cards on the
# activating player's field (on both fields for "... on the field") must be there when the card is activated, not
# again on resolution (the scripts' `condition`: `IsExistingMatchingCard` with `IsFaceup`, in LOCATION_MZONE for
# monsters and LOCATION_ONFIELD for cards, Spells and Traps; `IsEnvironment` for a Field Spell; all monsters,
# face-down ones too, for "N or more monsters on the field", `GetFieldGroupCount`). "A monster" alone is not one: the
# scripts mostly count face-down monsters too. Thousand Knives, Gagagabolt, Dark Mambele, Synch Blast Wave, Golden
# Bamboo Sword, Assault Slash, Shooting Star, Needle Ceiling.
FIELD_COND_RE = r"(?:If (?P<a>[^:]+?): |Activate only (?:if|while) (?P<b>[^.:]+?)\. )"
KIND_LEAN = {"Fusion": ".fusion", "Synchro": ".synchro", "Xyz": ".xyz", "Link": ".link", "Ritual": ".ritual"}
KIND_ZH = {"Fusion": "融合", "Synchro": "同调", "Xyz": "超量", "Link": "连接", "Ritual": "仪式"}
CTL_SORT = {"card": (".any", "卡"), "Spell/Trap": (".spellTrap", "魔法陷阱卡"),
            "Equip Spell": (".spell (some .equip)", "装备魔法卡")}


def who_zh(who: str) -> str:
    """Chinese for an archetype, an Attribute and Types ("\"Gagaga\"", "DARK", "Winged Beast-Type")."""
    rest = re.sub(r'"[^"]+"', "", who)
    return ("".join(f"「{x}」" for x in re.findall(r'"([^"]+)"', who))
            + "".join(ATTRIBUTE_ZH[a] + "属性" for a in re.findall(ATTR_RE, rest))
            + "".join(RACE_ZH[r] for r in re.findall(RACE_RE, rest)))


def ctl_item(x: str) -> tuple[str, str]:
    """One kind of card a field condition (FIELD_COND_RE) asks for: the `Control` fields but `both` and a Chinese
    description; anything else raises `Unsupported`."""
    x = re.sub(r"^(?:a |an )", "", x)
    if m := re.fullmatch(r'(?:face-up )?"([^"]+)"', x):
        return f"filter := {name_filter(m[1])}", f"「{ZH_BY_EN[m[1]]}」"
    # "3 face-up "Des Frogs"" (Des Croaking): the script asks for at least 3
    if m := re.fullmatch(r'(\d+) face-up "([^"]+)s"', x):
        return f"filter := {name_filter(m[2])}, count := {m[1]}", f"「{ZH_BY_EN[m[2]]}」 {m[1]} 只"
    # "a Rank 6 or higher Xyz Monster" (Xyz Burst, `IsRankAbove`), "a Dinosaur monster with 2500 or more ATK" (Jurrac
    # Impact, `IsAttackAbove`: the current ATK, `Control.minAtk`)
    if m := re.fullmatch(r"Rank (\d+) or higher Xyz Monster", x):
        return f"filter := {{ minRank := {m[1]} }}", f"{m[1]} 阶以上的超量怪兽"
    if m := re.fullmatch(r"(.+) monster with (\d+) or more ATK", x):
        return f"filter := {strict_filter(m[1])}, minAtk := {m[2]}", f"攻击力 {m[2]} 以上的{who_zh(m[1])}怪兽"
    # "a Level 5 or higher "Photon" or "Galaxy" monster" (Galaxy Expedition, `IsLevelAbove`)
    if m := re.fullmatch(r"(?:face-up )?Level (\d+) or higher monster", x):
        return f"filter := {{ minLevel := {m[1]} }}", f"{m[1]} 星以上的怪兽"
    if m := re.fullmatch(r"Level (\d+) or higher (.+) monster", x):
        return f"filter := {strict_filter(m[2], minLevel=m[1])}", f"{m[1]} 星以上的{who_zh(m[2])}怪兽"
    # "a Level 1 Fairy monster" (Court of Justice, `IsLevel(1)`)
    if m := re.fullmatch(r"(?:face-up )?Level (\d+) (.+) monster", x):
        return f"filter := {strict_filter(m[2], minLevel=m[1], maxLevel=m[1])}", f"{m[1]} 星的{who_zh(m[2])}怪兽"
    n = 1
    if m := re.match(r"(\d+) or more ", x):
        n, x = int(m[1]), x[m.end():]
    count = f", count := {n}" if n > 1 else ""
    if m := re.fullmatch(r'"([^"]+)" (card|Spell/Trap|Equip Spell)', x):
        if m[1] not in SERIES or n > 1:
            raise Unsupported(x)
        sort, zh = CTL_SORT[m[2]]
        return (f"filter := {{ series := some {json.dumps(m[1], ensure_ascii=False)}, sort := {sort} }}",
                f"「{m[1]}」{zh}")
    m = re.fullmatch(r"(face-up )?(Attack Position )?(.*?) ?(?:(Fusion|Synchro|Xyz|Link|Ritual) Monsters?|"
                     r"monsters?|monster\(s\))", x)
    if not m or not (m[3] or m[4]):
        raise Unsupported(x)
    f = strict_filter(m[3], **({"how": f"some {KIND_LEAN[m[4]]}"} if m[4] else {}))
    zh = ("表侧攻击表示的" if m[2] else "") + who_zh(m[3]) + (KIND_ZH[m[4]] if m[4] else "") + "怪兽"
    return f"filter := {f}{count}" + (", attack := true" if m[2] else ""), zh + (f" {n} 只以上" if n > 1 else "")


def field_cond(x: str, no_hand: bool = False) -> tuple[str, str, str]:
    """The `cond` of a field condition (FIELD_COND_RE, or the "while ..." in a Counter Trap's timing): ("ctl", the
    `Card` fields, a Chinese description); anything else raises `Unsupported`. With `no_hand` also "... and have no
    cards in your hand" (`Card.ifNoHand`: only for Traps, `CONDS`)."""
    if m := re.fullmatch(r"there are (\d+) or more monsters on the field", x):
        return "ctl", f", ifControl := [{{ count := {m[1]}, both := true, faceDown := true }}]", f"场上有怪兽 {m[1]} 只以上"
    # Oath of Companionship (`Control.came`): a monster that was turned face-down has lost its summon location
    if x == "you control no monsters that were Special Summoned from the Extra Deck":
        return ("ctl", ", ifControl := [{ came := .extra, no := true }]", "自己场上没有从额外卡组特殊召唤的怪兽")
    # Filia Diabell: `Duel.GetFieldGroupCount`, face-down ones too
    if x == "only your opponent controls a monster":
        return ("ctl", ", ifControl := [{ faceDown := true, no := true }, { faceDown := true, foe := true }]",
                "只有对方场上有怪兽")
    # The Sky Strikers: `GetSequence()<5`, face-down ones too (`Control.emz`)
    if x == "you control no monsters in your Main Monster Zone":
        return ("ctl", ", ifControl := [{ faceDown := true, no := true, emz := some false }]", "自己的主要怪兽区没有怪兽")
    # Xyz Revenge: `c:IsFaceup() and c:GetOverlayCount()>0` (only an Xyz Monster has any)
    if re.fullmatch(r"your opponent controls a face-up (?:Xyz Monster|«how some \.xyz» monster) that has Xyz Material",
                    x):
        return ("ctl", ", ifControl := [{ filter := { how := some .xyz }, foe := true, mats := true }]",
                "对方场上有持有超量素材的表侧表示的超量怪兽")
    hand = no_hand and x.endswith(" and have no cards in your hand")
    x = x.removesuffix(" and have no cards in your hand") if hand else x
    if m := re.fullmatch(r"you control (?:both )?(.+)", x):
        both, items = False, m[1]
    elif m := re.fullmatch(r"(?:both )?(.+) (?:is|are) on the field", x):
        both, items = True, m[1]
    else:
        raise Unsupported(x)
    # "monsters whose original names are "Dark Magician" and "Dark Magician Girl"" (Dark Burning Magic,
    # `IsOriginalCodeRule`): the model has no changed names
    items = re.sub(r"^monsters whose original names are ", "", items)
    # also "A", "B", and "C" (Ojama Delta Hurricane!!)
    kinds = re.split(r'(?:, and |, | and )(?=(?:[^"]*"[^"]*")*[^"]*$)', items)
    # "both LIGHT and DARK monster(s)" (Chaos Seed): a bare Attribute or Type before the last kind takes its noun
    if noun := re.search(r" (monster\(s\)|monsters?)$", kinds[-1]):
        kinds = [k + noun[0] if re.fullmatch(rf"{ATTR_RE}|{RACE_RE}(?:-Type)?", k) else k for k in kinds]
    parts = [ctl_item(p) for p in kinds]
    lean = ", ".join("{ " + f + (", both := true" if both else "") + " }" for f, _ in parts)
    return ("ctl", f", ifControl := [{lean}]" + (", ifNoHand := true" if hand else ""),
            ("场上有" if both else "自己场上有") + "和".join(z for _, z in parts) + ("，自己没有手卡" if hand else ""))


# "If your opponent has 8 or more cards in their Graveyard: ...", "If you have no Traps in your GY: ..."
# (`Card.ifGrave`, `GraveCond`): checked when the card is activated, before its cost is paid, not again on resolution.
GRAVE_CONDS = [
    (r"If your opponent has (\d+) or more cards in their (?:GY|Graveyard): ",
     lambda m: (f"{{ opp := true, least := {m[1]} }}", f"对方墓地有 {m[1]} 张以上的卡")),
    # Backup Soldier: `IsExistingMatchingCard(Card.IsType,tp,LOCATION_GRAVE,0,5,nil,TYPE_MONSTER)`
    (r"(?:If|While) there are (\d+) or more monsters in your (?:GY|Graveyard): ",
     lambda m: (f"{{ f := {{}}, least := {m[1]} }}", f"自己墓地有怪兽 {m[1]} 只以上")),
    (r"If you have no Traps in your (?:GY|Graveyard): ",
     lambda m: ("{ f := { sort := .trap none }, most := some 0 }", "自己墓地没有陷阱卡")),
    # Aqua Story - Urashima: `c:IsSetCard(0xcd) and c:IsType(TYPE_MONSTER)`
    (rf"If you have an? (\"[^\"]+\") monster in your (?:GY|Graveyard): ",
     lambda m: (f"{{ f := {strict_filter(m[1])}, least := 1 }}", f"自己墓地有{who_zh(m[1])}怪兽")),
]


# Synchro Control: no Synchro Monster on your field (`Control.no`), face-down ones too, nor in your GY
NO_SYNCHRO = ("Activate only if you have no Synchro Monsters on your side of the field or in your Graveyard. ",
              ("ctl", ", ifControl := [{ filter := { how := some .synchro }, faceDown := true, no := true }], "
                      "ifGrave := some { f := { how := some .synchro }, most := some 0 }",
               "自己场上和墓地没有同调怪兽"))


def cond_of(text: str) -> tuple[str, str | tuple[str, str, str]]:
    """The English text without a leading activation condition (`CONDS`, `LP_CONDS`, `GRAVE_CONDS`, `FIELD_COND_RE`),
    and which one it had ("" for none)."""
    for k, xs in CONDS.items():
        for x in (xs,) if isinstance(xs, str) else xs:
            if text.startswith(x):
                return text.removeprefix(x), k
    # Penalty Game! (`Card.ifOppHand`): `Duel.GetFieldGroupCount(tp,0,LOCATION_HAND)==4`
    if m := re.match(r"When your opponent has (\d+) cards in their hand: ", text):
        return text[m.end():], ("ctl", f", ifOppHand := some {m[1]}", f"对方手卡正好 {m[1]} 张")
    if text.startswith(NO_SYNCHRO[0]):
        return text.removeprefix(NO_SYNCHRO[0]), NO_SYNCHRO[1]
    # `Duel.IsMainPhase()`, either player's (`Card.mainOnly`)
    if m := re.match(r"During the Main Phase(?:: |, (?=if ))", text):
        rest, cond = text[m.end():], ""
        if rest.startswith("if "):
            rest, cond = cond_of("I" + rest[1:])
            if not cond:
                return text, ""
        return rest, ("ctl", ", mainOnly := true" + (cond_lean(cond) if cond else ""),
                      "主要阶段" + ("，" + cond_zh(cond) if cond else ""))
    for r, f in LP_CONDS:
        if m := re.match(r, text):
            return text[m.end():], ("lp", *f(m))
    for r, f in GRAVE_CONDS:
        if m := re.match(r, text):
            return text[m.end():], ("grave", *f(m))
    text = re.sub(r"^(If [^:,]+), activate (1 of these effects:)", r"\1: Activate \2", text)
    m = re.match(FIELD_COND_RE, text)
    if m:
        try:
            return text[m.end():], field_cond(m["a"] or m["b"])
        except Unsupported:
            return text, ""
    return text, ""


def cond_lean(cond: str | tuple[str, str, str]) -> str:
    if isinstance(cond, str):
        return COND_LEAN[cond]
    return f", ifLP := some ({cond[1]})" if cond[0] == "lp" else f", ifGrave := some {cond[1]}" \
        if cond[0] == "grave" else cond[1]


def cond_zh(cond: str | tuple[str, str, str]) -> str:
    return COND_ZH[cond] if isinstance(cond, str) else "" if cond[0] == "follow" else cond[2]


def conds_zh(r: dict) -> str:
    """The Chinese description of the conditions of the Spell or Trap `r`, with those of `or_needed`."""
    return "；".join(x for x in (cond_zh(r["cond"]), r.get("needZh", "")) if x)


# "Activate 1 of these effects; ● ... ● ..." (`Card.alt`, `Card.pick`): the player chooses one of the effects when
# activating the card (in the scripts `Duel.SelectOption` in the target function, offering only the effects that can
# be activated then, or one EFFECT_TYPE_ACTIVATE per effect with its description and a shared count limit). The first
# effect is the card's `Effect`, the others go to `Card.alt`. Only ones whose every effect is a whole Spell text
# (SPELL_TEMPLATES) without a cost, none of them paid or counted after the card left the hand (`Effect.costFirst`:
# Card Destruction, Hope for Escape), which would need the chosen effect in `State.targetState`. Poison of the Old Man,
# Lightning Storm, S-Force Showdown.
MODAL_RE = r"Activate 1 of (?:these|the following) effects[.;:]?\s*(●.*)"


# Spellbook of Wisdom: the target first, then `Duel.SelectOption` (`Target.alt` has both)
MODAL_IMMUNE = (rf"Target 1 ({RACE_RE}) monster on the field, then activate 1 of these effects;\s*"
                rf"● That face-up monster is unaffected by ({IMMUNE_RE}) this turn\.\s*"
                rf"● That face-up monster is unaffected by ({IMMUNE_RE}) this turn\.")


# Gladiator Taming, after its condition ("If a face-up "Gladiator Beast" monster is on the field, activate 1 of these
# effects:"). The control change does not look for room when it is activated (`IsAbleToChangeControler` only,
# `Take.full`); without room on resolution nothing happens. (The script does not check there whether the monster can be
# targeted either; the model does.)
MODAL_TAMING = (r"● Select 1 face-up monster your opponent controls, and change its battle position\.\s*"
                r'● Select 1 face-up "([^"]+)" monster your opponent controls, and take control of it until the End '
                r"Phase\.")


# "Target 1 face-up monster you control and declare a Level between 1 and 3; it becomes that Level." (Falling Current):
# one effect for each Level, declared after the target is chosen, never the Level it has now
# (`Duel.AnnounceLevel(tp,1,3,lv)`, `SetStat.lvMoves`)
DECLARE_LEVEL = rf"Target 1 {LV_WHO} and declare a Level between (?P<la>1) and (?P<lb>\d); it becomes that Level\."


def modal_of(text: str) -> list[str] | None:
    """The `Effect`s of a text matched with MODAL_RE (None if it does not match or an effect is not supported), of
    Spellbook of Wisdom (MODAL_IMMUNE) or of Falling Current (DECLARE_LEVEL)."""
    if m := re.fullmatch(MODAL_IMMUNE, text):
        return [immune_pump(m[i], lean_filter(m[1])) for i in (2, 3)]
    if m := re.fullmatch(r"Activate 1 of these effects:\s*" + MODAL_TAMING, text):
        return [".repos false true { atk := true, dfn := true }",
                f".control {series_monsters(m[1])} {{ full := true }}"]
    if m := template_re(DECLARE_LEVEL).fullmatch(text):
        return [set_level(f"(.one {level_filter(m)})", f"(.op (.to {n}))", lvMoves=True)
                for n in range(int(m["la"]), int(m["lb"]) + 1)]
    m = re.fullmatch(MODAL_RE, text, re.S)
    if not m:
        return None
    effects = []
    for b in m[1].split("●")[1:]:
        r = match_template(SPELL_TEMPLATES, b.strip())
        if r is None or isinstance(r, dict) or any(as_tuple(r)[1:]):
            return None
        effects.append(as_tuple(r)[0])
    if len(effects) < 2 or any(e.startswith((".handReset", ".lp ")) for e in effects):
        return None
    return effects


def treated_as(c: dict) -> dict | None:
    """The Spell or Trap `c` without a leading `(This card is always treated as a "Salamangreat" card.)` when that is
    one of its archetypes (`Card.series` has it), or None."""
    text = c.get("text", {}).get("en", "")
    m = re.match(r'\(This card is always treated as an? "([^"]+)" card\.\)\s+', text)
    return dict(c, text=dict(c["text"], en=text[m.end():])) if m and m[1] in c.get("archetypes", []) else None


# "..., and if you do, attach this card to it as (additional) material": the card itself becomes the material of the
# monster its effect Special Summons (`Card.hangs`, `State.hangsOn`: `Card.CancelToGrave`, `Duel.Overlay`). Xyz Reborn,
# The Phantom Knights' Rank-Up-Magic Launch
HUNG_RE = r", and if you do, attach this card to it as (?:additional )?material(?=\.)"


def or_exiled(classify):
    """`classify`, and a Spell or Trap with an effect when it is banished (`burial_of`, `Card.exileFx`) once more
    without this effect. "You can only use each effect of "X" once per turn." also limits the activation of the card
    (Filia Diabell)."""
    @functools.wraps(classify)
    def f(c: dict):
        r = classify(c)
        if r is not None:
            return r
        THIS_CARD[0] = en = c["name"]["en"]
        rest, b = burial_of(c, c.get("text", {}).get("en", ""))
        if not b or not b.get("ban") or b.get("twin") or b.get("rise") or not rest:
            return None
        rest = rest.replace(f'You can only use this effect of "{en}" once per turn.',
                            f'You can only activate 1 "{en}" per turn.')
        r = classify(dict(c, text=dict(c["text"], en=rest)))
        if r is None or r.get("grave") or r.get("field") or r.get("leave") or b.get("shared") and not r["once"]:
            return None
        return dict(r, exile=b)
    return f


def or_hung(classify):
    """`classify`, and a Spell or Trap that attaches itself to the monster it Summons (HUNG_RE) without these words,
    with `hangs`; so is one whose effect attaches it to its target (`Under.me`)."""
    @functools.wraps(classify)
    def f(c: dict):
        text = c.get("text", {}).get("en", "")
        if len(re.findall(HUNG_RE, text)) == 1:
            r = classify(dict(c, text=dict(c["text"], en=re.sub(HUNG_RE, "", text))))
            return dict(r, hangs=True) if r and r["effect"].startswith((".reborn ", ".fromExtra ")) else None
        r = classify(c)
        return dict(r, hangs=True) if r and "what := .me }" in r["effect"] else r
    return f


@or_exiled
@or_needed
@or_hung
@or_kind
@or_reworded
@or_followed
def classify_spell(c: dict) -> dict | None:
    """The `Effect`, the `Cost` and the `Aura`s of a spell the model can express exactly, or None."""
    templates = {"Normal": SPELL_TEMPLATES, "Quick-Play": SPELL_TEMPLATES, "Equip": EQUIP_TEMPLATES,
                 "Field": FIELD_TEMPLATES, "Continuous": CONTINUOUS_SPELL_TEMPLATES, "Ritual": RITUAL_TEMPLATES}
    if c["cardType"] != "Spell" or c.get("property") not in templates:
        return None
    THIS_CARD[0] = c["name"]["en"]
    if (rest := treated_as(c)) is not None:
        return classify_spell(rest)
    # Sentences about what cannot happen in the part of the turn the model covers (OUT_OF_TURN)
    text = c.get("text", {}).get("en", "")
    if (rest := in_turn(plain_text(text))) != text:
        if not rest:
            return {"effect": ".nothing", "cost": None, "once": False, "oath": (), "cond": "", "send": False} \
                if c["property"] == "Continuous" else None
        return classify_spell(dict(c, text=dict(c["text"], en=rest)))
    # A GY effect at the end (GRAVE_RE, `Card.graveFx`): the rest is classified without it.
    rest, limit = response_of(text, "card")
    if limit:
        r = classify_spell(dict(c, text=dict(c["text"], en=rest))) if rest else None
        return dict(r, limit=limit) if r is not None else None
    if m := re.search(MERCY, text):
        r = classify_spell(dict(c, text=dict(c["text"], en=text[:m.start()] + "." + text[m.end():])))
        return dict(r, mercy=True) if r is not None else None
    rest, gfx = grave_of(c, c.get("text", {}).get("en", ""))
    if gfx:
        r = classify_spell(dict(c, text=dict(c["text"], en=rest))) if rest else None
        return dict(r, grave=gfx) if r is not None and r["once"] == grave_lock(gfx) else None
    rest, lfx = leave_of(c.get("text", {}).get("en", ""))
    if lfx:
        return with_leave(classify_spell(dict(c, text=dict(c["text"], en=rest))) if rest else None, lfx)
    if c["property"] in ("Continuous", "Field"):
        rest, fxs = field_fx_of(c, text)
        if fxs:
            return with_field(c, classify_spell, rest, fxs)
    text, oath = oath_of(c.get("text", {}).get("en", ""))
    text, once = once_per_turn(c, text)
    # Violet Crystal: "(This card is not treated as a "Crystal" card.)" only says what it is not.
    text = re.sub(r'^\(This card is not treated as an? "[^"]+" card\.\)\s+', "", text)
    text, cond = cond_of(text) if c["property"] in ("Normal", "Quick-Play") else (text, "")
    if cond == "noHand":
        return None
    if c["property"] in ("Normal", "Quick-Play") and (modal := modal_of(text)):
        return {"effect": modal[0], "alt": modal[1:], "cost": None, "once": once, "oath": oath, "cond": cond,
                "send": False}
    r = match_template(templates[c["property"]], text)
    if r is None and c["property"] in ("Continuous", "Field", "Equip"):
        r = flux_auras(text, c["property"])
    if r is None:
        if c["property"] == "Quick-Play" and not cond and (x := chain_card(text, False, once, oath)):
            # My Body as a Shield, ... (`Card.timing`)
            return dict({k: v for k, v in x.items() if k != "trigger"}, timing=x["trigger"])
        return None
    if isinstance(r, dict):
        return dict(r, once=once, oath=oath, cond=cond or r.get("cond", ""))
    t = as_tuple(r)
    cost = t[1] if len(t) > 1 else None
    return {"effect": t[0], "cost": cost, "once": once, "oath": oath, "cond": cond, "send": send_cost(text, cost)}


# Karakuri Cash Shed: `IsPosition(POS_FACEUP_DEFENSE)`, checked only on activation
COUNTER_DEFENSE = (r'Activate only if you control an? ("[^"]+") monster in face-up Defense Position\. Negate the '
                   r"activation of an opponent's Spell/Trap Card and destroy it\.")
# Attack-declaration traps with a condition in the middle of the timing, checked only on activation: the timing and the
# effect, and the condition (as `cond_of` gives it). Battle Instinct (`Duel.GetFieldGroupCount(tp,LOCATION_MZONE,0)` is
# 0), Blackwing - Backlash, Koa'ki Meiru Shield
ATTACK_CONDS = [
    # Supercharge: `g:GetCount()>0 and not g:IsExists(<face-down or not a Machine "roid" monster>,1,nil)`
    (rf"If an opponent's monster declares an attack while all monsters you control are ({RACE_RE}) (\"[^\"]+\") "
     r"monsters \(min\. 1\): Draw (\d+) cards\.",
     lambda m: ("(.attack false)", f".draw {m[3]}"),
     lambda m: ("ctl", (lambda f: f", ifControl := [{{ filter := {f} }}, {{ filter := {f}, faceDown := true, "
                                  "rest := true, no := true }]")(strict_filter(f"{m[1]} {m[2]}")),
                f"自己场上的怪兽全部是表侧表示的{who_zh(m[1] + ' ' + m[2])}怪兽（1 只以上）")),
    (r"Activate only when your opponent declares a direct attack and you control no monsters\. Special Summon 1 Level "
     r"(\d+) or lower ([\w -]+?) monster from your hand, in face-up Attack Position\.",
     lambda m: ("(.attack true)", f".summonCard .hand {strict_filter(m[2], maxLevel=m[1])} (some .attack)"),
     lambda m: "noMonsters"),
    (r'When an opponent\'s monster declares a direct attack while you have (\d+) or more ("[^"]+") monsters in your '
     r"(?:GY|Graveyard): Destroy all monsters your opponent controls\.",
     lambda m: ("(.attack true)", ".destroyMonsters false true"),
     lambda m: ("grave", f"{{ f := {strict_filter(m[2])}, least := {m[1]} }}", f"自己墓地有{who_zh(m[2])}怪兽 {m[1]} 只以上")),
    (r"Activate only when your opponent's monster declares an attack if you have (\d+) or more \"([^\"]+)\" in your "
     r"(?:GY|Graveyard)\. Destroy all face-up Attack Position monsters your opponent controls\.",
     lambda m: ("(.attack false)", ".massRemoval true false"),
     lambda m: ("grave", f"{{ f := {name_filter(m[2])}, least := {m[1]} }}",
                f"自己墓地有「{name_zh(m[2]).strip(chr(34))}」{m[1]} 张以上")),
]


@or_exiled
@or_needed
@or_hung
@or_kind
@or_reworded
@or_followed
def classify_trap(c: dict) -> dict | None:
    """The `Trigger`, the `Effect`, the `Cost` and the `Aura`s of a trap the model can express exactly."""
    templates = {"Normal": TRAP_TEMPLATES, "Counter": TRAP_TEMPLATES,
                 "Continuous": CONTINUOUS_TRAP_TEMPLATES}
    if c["cardType"] != "Trap" or c.get("property") not in templates:
        return None
    THIS_CARD[0] = c["name"]["en"]
    if (rest := treated_as(c)) is not None:
        return classify_trap(rest)
    text = c.get("text", {}).get("en", "")
    if (rest := in_turn(plain_text(text))) != text:
        if not rest:
            return {"trigger": ".free", "effect": ".nothing", "cost": None, "once": False, "oath": (), "cond": "",
                    "send": False} if c["property"] == "Continuous" else None
        return classify_trap(dict(c, text=dict(c["text"], en=rest)))
    rest, limit = response_of(text, "card")
    if limit:
        r = classify_trap(dict(c, text=dict(c["text"], en=rest))) if rest else None
        return dict(r, limit=limit) if r is not None else None
    rest, gfx = grave_of(c, c.get("text", {}).get("en", ""))
    if gfx:
        r = classify_trap(dict(c, text=dict(c["text"], en=rest))) if rest else None
        return dict(r, grave=gfx) if r is not None and r["once"] == grave_lock(gfx) else None
    rest, lfx = leave_of(c.get("text", {}).get("en", ""))
    if lfx:
        return with_leave(classify_trap(dict(c, text=dict(c["text"], en=rest))) if rest else None, lfx)
    if c["property"] == "Continuous":
        rest, fxs = field_fx_of(c, text)
        if fxs:
            return with_field(c, classify_trap, rest, fxs)
    text, oath = oath_of(c.get("text", {}).get("en", ""))
    text, once = once_per_turn(c, text)
    r = match_template(templates[c["property"]], text)
    cond = ""
    if r is None and c["property"] == "Continuous" and (r := flux_auras(text, "Continuous")):
        r["trigger"] = ".free"
    if r is None and c["property"] == "Normal":
        # A Normal Trap whose text is that of a Normal Spell (`SPELL_TEMPLATES`, also after an activation condition,
        # `cond_of`) can be activated at any time it could (`Trigger.free`): Reinforcements, Jar of Greed, Gleipnir,
        # Magical Musket - Desperado.
        rest, cond = cond_of(text)
        if modal := modal_of(rest):
            return {"trigger": ".free", "effect": modal[0], "alt": modal[1:], "cost": None, "once": once,
                    "oath": oath, "cond": cond, "send": False}
        s = match_template(SPELL_TEMPLATES, rest)
        r = (".free",) + as_tuple(s) if s is not None and not isinstance(s, dict) else None
    if r is None and c["property"] == "Normal":
        for x, f, g in ATTACK_CONDS:
            if m := re.fullmatch(x, text):
                r, cond = f(m), g(m)
    if r is None and c["property"] == "Counter":
        # "When a monster(s) would be Summoned, while you control an "X-Saber" monster: ...": the condition on the
        # field (`Card.ifControl`, as in FIELD_COND_RE; also "... and have no cards in your hand", `Card.ifNoHand`) in
        # the middle of the timing. Saber Hole, Feather Wind, Gladiator Beast War Chariot, Jolt Counter, Divine
        # Punishment ("while "The Sanctuary in the Sky" is on the field"), Infernity Barrier, Imperial Tombs of
        # Necrovalley, Ultimate Fire Formation - Sinto.
        m = re.match(r"((?:During the Battle Phase, w|W)hen [^:]+?),? while ([^:]+): ", text)
        if m:
            try:
                cond = field_cond(m[2], no_hand=True)
            except Unsupported:
                cond = ""
            r = match_template(templates["Counter"], f"{m[1]}: {text[m.end():]}") if cond else None
            r = None if isinstance(r, dict) else r
        # Champion's Vigilance
        elif m := re.match(r"If you control a Level (\d+) or higher Normal Monster, when ", text):
            cond = ("ctl", f", ifControl := [{{ filter := {{ minLevel := {m[1]}, normal := true }} }}]",
                    f"自己场上有 {m[1]} 星以上的通常怪兽")
            r = match_template(templates["Counter"], "When " + text[m.end():])
        elif m := re.fullmatch(COUNTER_DEFENSE, text):
            cond = ("ctl", f", ifControl := [{{ filter := {strict_filter(m[1])}, dfn := true }}]",
                    f"自己场上有表侧守备表示的{who_zh(m[1])}怪兽")
            r = ".oppSpellTrap", ".negateActivation {}"
    if r is None:
        return chain_card(text, c["property"] == "Counter", once, oath) if c["property"] != "Continuous" else None
    if isinstance(r, dict):
        return dict(r, once=once, oath=oath, cond="")
    cost = r[2] if len(r) > 2 else None
    return {"trigger": r[0], "effect": r[1], "cost": cost, "once": once, "oath": oath, "cond": cond,
            "send": send_cost(text, cost)} | ({"lure": r[3]} if len(r) > 3 else {})


def any_stat(c: dict) -> str:
    """`MonsterSpec.anyAtk`, `MonsterSpec.anyDfn` of a monster whose ATK or DEF is "?"."""
    return "".join(f", {k} := true" for k, x in (("anyAtk", c["atk"]), ("anyDfn", c.get("def"))) if x == "?")


def lean_stat(x: int | str) -> str:
    """An ATK or DEF for `MonsterSpec.atk`, `MonsterSpec.dfn`: "?" is 0 (`card::get_base_atk_def`)."""
    return "0" if x == "?" else str(x)


def paren(x: str) -> str:
    return f"({x})" if " " in x and not x.startswith("(") else x


def lean_ident(name: str, taken: set[str], password: int | None) -> str:
    ascii_name = unicodedata.normalize("NFKD", name).encode("ascii", "ignore").decode()
    words = re.findall(r"[A-Za-z0-9]+", ascii_name.replace("'", "")) or ["card"]
    ident = words[0][0].lower() + words[0][1:] + "".join(w[0].upper() + w[1:] for w in words[1:])
    if ident[0].isdigit():
        ident = "c" + ident
    if ident in LEAN_KEYWORDS:
        ident += "Card"
    if ident in taken:
        ident += str(password)
    taken.add(ident)
    return ident


def lean_doc(text: str) -> str:
    # Lean comments nest, so `/-` inside a doc comment would open another one.
    return text.replace("/-", "/ -").replace("-/", "- /").strip()


def zh_name(c: dict) -> str:
    return c["name"].get("zh-CN") or c["name"]["en"]


def passwords(c: dict) -> str:
    pws = c.get("passwords") or ([c["password"]] if "password" in c else [])
    return " / ".join(str(pw) for pw in pws) if pws else "无"


def stats_line(c: dict) -> str:
    race = c["typeLine"][0]
    kinds = "效果怪兽" if "Effect" in c["typeLine"] else "通常怪兽"
    if "Ritual" in c["typeLine"]:
        kinds = "仪式怪兽"
    if "Tuner" in c["typeLine"]:
        kinds = "调整 · " + kinds
    if "Pendulum" in c["typeLine"]:
        kinds = f'灵摆 · {kinds} · 刻度 {c["scale"]}'
    return (f'{zh_name(c)}（{c["name"]["en"]}）· {ATTRIBUTE_ZH.get(c.get("attribute"), "?")}属性 · '
            f'{RACE_ZH.get(race, race)} · {c["level"]} 星 · 攻 {c["atk"]} / 守 {c["def"]} · {kinds} · '
            f'密码 {passwords(c)}')


LEFT_OUT_ZH = "抽卡阶段、准备阶段、结束阶段的效果在建模的回合之外，没有写进来"


HANDS_SHOWN_ZH = "双方的手卡在模型里本来就都看得见，公开手卡的效果没有写进来"


def left_out_doc(c: dict) -> str:
    out = left_out(c)
    shown = any(re.fullmatch(HANDS_SHOWN, x) for x in out)
    return f" · {HANDS_SHOWN_ZH if shown else LEFT_OUT_ZH}" if out else ""


def card_doc(c: dict, kind_zh: str) -> str:
    return (f'{zh_name(c)}（{c["name"]["en"]}）· {kind_zh} · 密码 {passwords(c)}{left_out_doc(c)}\n\n'
            + lean_doc(c.get("text", {}).get("zh-CN", "")) + "\n\n" + lean_doc(c["text"]["en"]))


def extra_args(r: dict) -> str:
    out = ""
    if r.get("cost"):
        out += f' (cost := {r["cost"]})'
    if r.get("auras"):
        out += " (auras := [" + ", ".join(r["auras"]) + "])"
    return out


def spell_kind(c: dict, r: dict) -> str:
    return f'.spell .{SPELL_KIND[c["property"]]} {paren(r["effect"])}' + extra_args(r)


def trap_kind(c: dict, r: dict) -> str:
    return f'.trap .{TRAP_KIND[c["property"]]} {paren(r["trigger"])} {paren(r["effect"])}' + extra_args(r)


def lean_trig(t: dict) -> str:
    """The `TrigAbility` as a Lean structure instance."""
    return (f'{{ when := {t["when"]}, effect := {t["effect"]}'
            + (", optional := true" if t["optional"] else "")
            + (", once := true" if t["once"] or t.get("each") else "") + (", each := true" if t.get("each") else "")
            + (", canMiss := true" if t["canMiss"] else "")
            + (f', cond := {t["cond"]}' if t.get("cond", ".free") != ".free" else "") + follow_field(t)
            + (f', cost := {t["cost"]}' if t.get("cost") else "") + mat_field(t) + " }")


def mat_field(x: dict) -> str:
    """The `mat` of an ability (`or_mated`)."""
    return f', mat := some {x["mat"]}' if x.get("mat") else ""


def mat_zh(x: dict) -> str:
    """The condition of an ability only a monster with that material has (`or_mated`)."""
    if not x.get("mat"):
        return ""
    name = re.fullmatch(r'\{ name := some "([^"]+)" \}', x["mat"])
    return f"有{f'「{name[1]}」' if name else f' `{x["mat"]}` '}在作为超量素材的场合"


def lean_ign(g: dict) -> str:
    """The `IgnAbility` as a Lean structure instance."""
    return (f'{{ effect := {g["effect"]}' + (f', cost := {g["cost"]}' if g["cost"] != ".none" else "")
            + "".join(f", {k} := true" for k in ("once", "nameOnce", "noAttack", "send") if g.get(k))
            + oath_lean(g["oath"])
            + (f', limit := {g["limit"]}' if g.get("limit") else "") + follow_field(g)
            + (f', ifs := {g["ifs"]}' if g.get("ifs") else "")
            + "".join(f", {k} := true" for k in ("noHand", "risen") if g.get(k)) + mat_field(g) + " }")


def lean_quick(q: dict) -> str:
    """The `QuickAbility` as a Lean structure instance."""
    return (f'{{ trigger := {q["trigger"]}, effect := {q["effect"]}'
            + (f', cost := {q["cost"]}' if q["cost"] != ".none" else "")
            + "".join(f", {k} := true" for k in QUICK_FLAGS if q.get(k))
            + (f', fight := some {q["fight"]}' if q.get("fight") else "") + follow_field(q)
            + (q["ifs"][1].replace(", ifControl", ", ifs", 1) if q.get("ifs") else "") + mat_field(q) + " }")


def once_zh(x: dict) -> str:
    """The once-per-turn column of COVERAGE.md: "是" for once per turn, "按卡名" for once per turn by name."""
    return "按卡名" if x.get("nameOnce") else "是" if x["once"] else ""


IGN_COST_ZH = {".none": "", ".self": "这张卡", ".self true": "把这张卡送去墓地", ".self false true": "把这张卡除外"}


def level_zh(c: dict) -> str:
    """The Level of a monster, or the Rank of an Xyz Monster, the Link Rating of a Link Monster."""
    k = next((x for x in EXTRA if x in c.get("typeLine", [])), None)
    return {"Xyz": f'{c.get("rank")} 阶', "Link": link_rank(c)}.get(k, str(c.get("level")))


def atk_def_zh(c: dict) -> str:
    return f'{c["atk"]}' if "Link" in c.get("typeLine", []) else f'{c["atk"]} / {c["def"]}'


def ign_cost_zh(cost: str, send: object = False) -> str:
    """The cost `cost`; `send`: hand cards are sent to the Graveyard, not discarded."""
    if s := re.fullmatch(r"\.tribute (\d) (.*) true", cost):
        return f"把 {s[1]} 只 `{s[2]}` 送去墓地"
    if cost.startswith(".pick"):
        return pick_zh(cost)
    if s := re.fullmatch(r"\.pair (\{.*\})( true)?", cost):
        return f"{'除外' if s[2] else '解放'}这张卡和 1 只 `{s[1]}`"
    m = re.fullmatch(r"\.tribute (\d) (.*)", cost)
    d = re.fullmatch(r"\.detach (\d)", cost)
    h = re.fullmatch(r"\.discard (\d) (.*)", cost)
    if h:
        f = "" if h[2] == "{ sort := .any }" else f" `{h[2]}`"
        return f"把 {h[1]} 张手卡{f and f + ' '}送去墓地" if send else f"丢弃 {h[1]} 张手卡{f}"
    if lp := re.fullmatch(r"\.payLP (\d+)", cost):
        return f"{lp[1]} 基本分"
    if b := re.fullmatch(r"\.bottom (\d) \{ sort := \.any \}", cost):
        return f"{b[1]} 张手卡放回卡组最下面"
    if b := re.fullmatch(r"\.bottom (\d) (\{.*\}) true", cost):
        return f"手卡的 {b[1]} 张 `{b[2]}` 放回卡组最上面"
    if g := re.fullmatch(r"\.banish (\d) (.*)", cost):
        return f"除外自己墓地 {g[1]} 只怪兽" + ("" if g[2] == "{}" else f" `{g[2]}`")
    return f"解放 {m[1]} 只 `{m[2]}`" if m else f"取除 {d[1]} 个超量素材" if d else IGN_COST_ZH[cost]


def series_field(c: dict) -> str:
    """`, series := [...]` of a `Card`: the archetypes in the data (monsters, Spells and Traps alike)."""
    if not c.get("archetypes"):
        return ""
    return ", series := [" + ", ".join(json.dumps(a, ensure_ascii=False) for a in c["archetypes"]) + "]"


EXTRA_ZH = {"Fusion": "融合怪兽", "Synchro": "同调怪兽", "Xyz": "超量怪兽", "Link": "连接怪兽"}


def extra_of(c: dict) -> str:
    return next(x for x in EXTRA if x in c["typeLine"])


def extra_stats_line(c: dict) -> str:
    """Like `stats_line`, for an Extra Deck monster: its Level, Rank or Link Rating."""
    race, k = c["typeLine"][0], extra_of(c)
    rank = {"Xyz": f'{c.get("rank")} 阶', "Link": link_rank(c)}.get(k, f'{c.get("level")} 星')
    stats = f'攻 {c["atk"]}' if k == "Link" else f'攻 {c["atk"]} / 守 {c["def"]}'
    kinds = EXTRA_ZH[k] + (" · 调整" if "Tuner" in c["typeLine"] else "") + \
        (" · 效果怪兽" if "Effect" in c["typeLine"] else "")
    return (f'{zh_name(c)}（{c["name"]["en"]}）· {ATTRIBUTE_ZH.get(c.get("attribute"), "?")}属性 · '
            f'{RACE_ZH.get(race, race)} · {rank} · {stats} · {kinds} · 密码 {passwords(c)}')


def ability_flags(c: dict, r: tuple) -> str:
    """The `MonsterSpec` fields for the abilities `r` (see `classify_monster`) of the monster `c`."""
    kws, ht, tr, ig, qk = r
    flags = "".join(f", {k}" if " := " in k else f", {k} := true" for k in kws)
    if "Normal" in c["typeLine"]:
        flags += ", normal := true"
    elif "Effect" not in c["typeLine"] and "Gemini" not in c["typeLine"]:
        flags += ", plain := true"
    if "Ritual" in c["typeLine"]:
        flags += ", ritual := true"
    if "Tuner" in c["typeLine"]:
        flags += ", tuner := true"
    if "Spirit" in c["typeLine"]:
        flags += ", spirit := true"
    if "Gemini" in c["typeLine"]:
        flags += ", gemini := true"
    if tr and tr["when"] == ".flip" and "FLIP:" not in c.get("text", {}).get("en", "") and "Flip" not in c["typeLine"]:
        flags += ", notFlip := true"
    if "Pendulum" in c["typeLine"]:
        flags += f", scale := some {c['scale']}"
    if ht:
        flags += f", handTrap := some ({ht[0]}, {paren(ht[1])})"
    if tr:
        flags += f", trigger := some {lean_trig(tr)}"
    if ig:
        flags += f", ignition := some {lean_ign(ig)}"
    if qk:
        flags += f", quick := some {lean_quick(qk)}"
        if qk["noSpecial"]:
            flags += ", noSpecial := true"
    return flags


def ability_doc(c: dict, r: tuple) -> str:
    return (" · 二重怪兽（再度召唤之后才有效果）" if "Gemini" in c["typeLine"] else "") + effect_doc(c, r)


def effect_doc(c: dict, r: tuple) -> str:
    kws, ht, tr, ig, qk = r
    when = "，".join(x for x in (mat_zh(tr), trig_when_zh(tr)) if x) if tr else ""
    if kws:
        # An Extra Deck monster that can only be Special Summoned by the Summon of its kind (`summon_only`).
        e = next((x for x in EXTRA if x in c["typeLine"]), None)
        return " · " + "、".join(f"只能{EXTRA_ZH[e][:2]}召唤" if k == "noSpecial" and e else
                                "只能用召唤规则特殊召唤" if k == "noSpecial" and "nomi" in kws else keyword_zh(k)
                                for k in kws) + \
            (" · 诱发效果（" + when + "）" + (" · 诱发即时效果" if qk else "") if tr else
             effect_doc(c, ([], ht, None, ig, qk)))
    if ht:
        if ht[0] != ".main":
            return " · 手坑" + (f"（{cond_zh(ht[3])}）" if len(ht) > 3 and cond_zh(ht[3]) else "")
        return " · 从手卡发动的起动效果" + ("（1 回合 1 次）" if ht[2] else "") + \
            (effect_doc(c, ([], None, tr, ig, qk)) if tr or ig or qk else "")
    fast = " · 诱发即时效果" if qk else ""
    if tr:
        return " · 诱发效果（" + when + "）" + (" · 起动效果" if ig else "") + fast
    if ig:
        return " · 起动效果" + fast
    if qk:
        return " · 诱发即时效果"
    return ""


def render_lean(header: dict, monsters: list, extras: list, spells: list, traps: list) -> str:
    normal = sum(1 for c, _ in monsters if "Normal" in c["typeLine"])
    outside = [c for c, _ in monsters + extras + spells + traps if left_out(c)]
    outside_only = sum(1 for c, r in monsters + [(c, r) for c, (r, _) in extras] if left_out(c) and not any(r))
    rituals = sum(1 for c, _ in monsters if "Ritual" in c["typeLine"])
    ritual_fx = sum(1 for c, _ in monsters if {"Ritual", "Effect"} <= set(c["typeLine"]))
    keyword = sum(1 for _, (k, h, t, g, q) in monsters if any(not x.startswith(OFF_FIELD_FX) for x in k))
    graves = sum(1 for c, _ in monsters + [(c, r) for c, (r, _) in extras] + spells + traps if grave_row(c))
    rises = sum(1 for _, r in monsters if any(x.startswith("rise := ") for x in r[0]))
    rises_on = sum(1 for _, r in monsters if any(x.startswith("rise := ") and "on := some" in x for x in r[0]))
    all_kws = [r[0] for _, r in monsters + [(c, r) for c, (r, _) in extras]]
    own_watches = sum(1 for k in all_kws if any(x.startswith("watch := ") and "me := true" in x for x in k))
    watches = sum(1 for k in all_kws if any(x.startswith("watch := ") for x in k)) - own_watches
    limits = sum(1 for k in all_kws if any(x.split(" := ")[0] in RESTRICTIONS for x in k))
    leaves = sum(1 for c, r in spells + traps if r.get("leave"))
    fields, field_trigs = (sum(1 for c, r in spells + traps if any(("when" in f) == trig for f in r.get("field") or ()))
                           for _, _, trig in FIELD_KINDS)
    hand = sum(1 for _, (k, h, t, g, q) in monsters if h and h[0] != ".main")
    hand_igns = sum(1 for _, (k, h, t, g, q) in monsters if h and h[0] == ".main")
    trigs = sum(1 for _, (k, h, t, g, q) in monsters if t)
    igns = sum(1 for _, (k, h, t, g, q) in monsters if g)
    quicks = sum(1 for _, (k, h, t, g, q) in monsters if q)
    spirits = sum(1 for c, _ in monsters if "Spirit" in c["typeLine"])
    geminis = sum(1 for c, _ in monsters if "Gemini" in c["typeLine"])
    out = [
        "import YuGiOh.Basic",
        "",
        "/-!",
        "# 游戏王：真实卡牌",
        "",
        "**由 `scripts/import_yugioh.py generate` 从 `data/yugioh/cards.json` 生成，请不要手动修改。**",
        f"数据日期 {header['date']}。卡名和效果文本 © Studio Dice/SHUEISHA, TV TOKYO, KONAMI；"
        "中文译名来自百鸽（ygocdb.com）。",
        "",
        "只收录这一阶段的模型（`Basic.lean`）能**精确**表示的卡：",
        "",
        f"* 通常怪兽（灵摆怪兽只收录没有灵摆效果的）：{normal} 张；",
        f"* 仪式怪兽（`MonsterSpec.ritual`）：{rituals} 张，其中 {ritual_fx} 张有效果（终焉之王 迪米斯……：去掉「可以用……仪式召唤」"
        "这样的提示之后，剩下的部分照下面效果怪兽的条件判断，也算在下面的效果怪兽里），其余的效果文本只有这样的提示；",
        f"* 效果只有贯穿、直接攻击、两次攻击（连击战士：主要阶段 1 有 2 环以上的连锁时；人鱼骑士：「海」在场时）、按张数上升或下降攻击力（`StatPer`，破坏之剑士、机械王、姆卡姆卡、"
         f"秒杀之暗杀者）、给场上的怪兽加减攻击力（`Boost`，总剑司令 加特姆士、超级流星）、"
        f"不会被战斗破坏（`BattleProof`，翻弄敌人的精灵剑士、旋翼机人；`Shield`，亚马逊女王）、"
        f"不能成为效果的对象或者不会被效果破坏（`Ward`，荷鲁斯的仆人、异次元龙）、"
        f"不受……的效果影响（`Exempt`，天下人 紫炎、深海战士）、"
        f"看条件和数量的持续的攻击力·守备力变化（`Flux`，黑魔术少女）、这张卡进行的战斗中不受战斗伤害"
        f"（重型战士）、召唤规则的特殊召唤（`Proc`，电子龙、诡术师、熔岩焚烧者）、可以作为 2 只的数量解放（帝王海马）、"
        f"可以不用解放作召唤（电子鲨）这几种能力的效果怪兽：{keyword} 张，要求英文效果文本的**每一句**都是这几种能力的固定写法之一；",
        f"* 灵魂怪兽（`MonsterSpec.spirit`）：{spirits} 张，已经算在上面和下面的效果怪兽里：「不能特殊召唤」加上「召唤·反转的"
        "回合的结束阶段回到手卡」（在建模的回合之外）去掉之后，剩下的部分照上面和下面的条件判断；",
        f"* 二重怪兽（`MonsterSpec.gemini`）：{geminis} 张，也算在上面和下面的效果怪兽里：开头两句（场上·墓地当作通常怪兽，"
        "可以再度召唤）去掉之后，再度召唤得到的效果照上面和下面的条件判断；",
        f"* 手坑（效果是把这张卡从手卡丢弃或者送去墓地发动的一个诱发即时效果）：{hand} 张；",
        f"* 效果是一个从手卡发动的起动效果（把这张卡从手卡丢弃或者送去墓地，在自己的主要阶段发动；`Trigger.main`）"
        f"的效果怪兽：{hand_igns} 张（守墓的司令官、电虫……）；",
        f"* 效果是一个诱发效果（`TrigAbility`）的效果怪兽：{trigs} 张（反转效果、召唤成功时、反转召唤成功时、"
        "召唤·反转时、被战斗破坏时、从场上送去墓地时、战斗破坏对方怪兽时、给与战斗伤害时、被丢弃去墓地时、"
        "伤害步骤开始时、伤害计算后、伤害步骤结束时）；",
        f"* 效果是一个起动效果（`IgnAbility`）的效果怪兽：{igns} 张（解放怪兽给与伤害、解放自己破坏卡、"
        "从手卡特殊召唤指定的怪兽……；「1 回合 1 次：可以把这张卡变成里侧守备表示」的还可以再有一个反转召唤成功时的"
        "诱发效果，两边都算）；",
        f"* 效果是一个从场上发动的诱发即时效果（`QuickAbility`）的效果怪兽：{quicks} 张（零点守卫士、陷阱处理班 A组、"
        "魔力吸收球体、雷魔神-桑迦、死灵骑士……）；",
        f"* 额外卡组的怪兽（融合、同调、超量、连接怪兽，不含灵摆怪兽）：{len(extras)} 张，要求英文效果文本的第一行"
        "（素材）符合一个模板（`ExtraKind`），其余的部分和上面的怪兽一样（非效果怪兽没有其余的部分）；",
        f"* 效果能用 `Effect`（留在场上的卡还有持续效果 `Aura`）表示的魔法卡：{len(spells)} 张"
        "（通常、速攻、永续、装备、场地、仪式魔法）；",
        f"* 效果能用 `Trigger`、`Effect` 和 `Aura` 表示的陷阱卡：{len(traps)} 张（通常、反击、永续陷阱）；",
        f"* 上面的卡里，最后还有一个在墓地发动的效果（`GraveFx`）的：{graves} 张（银河旋风、马头鬼……）；",
        f"* 上面的怪兽里，还有一个从手卡、墓地把自己特殊召唤的效果（`Rise`）的：{rises} 张（银河战士、僵尸带菌者……；其中 "
        f"{rises_on} 张是诱发效果：电子恐龙、异界的棘紫龙……）；",
        f"* 上面的怪兽里，有表侧表示在场上时看别的卡的诱发效果（`Watch`：别的怪兽召唤、特殊召唤成功，被破坏，对方怪兽攻击宣言……）"
        f"的：{watches} 张（科技属 超图书馆员、斯巴达咒术师……），另外有一个自己召唤·特殊召唤成功时的第二个诱发效果（`Watch.me`）"
        f"的：{own_watches} 张（忍者头领 半藏、神影依·拿非利……）；",
        "* 上面的怪兽里，有句子只起限制作用（不能作为……的素材 `matBans`、……不能攻击 `lockAttack`·`atkNeed`、不能通常召唤 `sumBars`、"
        f"场上只能有 1 张 `sole`）或者换一个卡名（`fieldName`、`callName`）的：{limits} 张（救世龙、筮龟、巨龙、秩序守护者、原始电子龙……）；",
        f"* 上面的永续魔法、场地魔法、永续陷阱里，有表侧表示在场上时发动的效果（`FieldFx`）的：{fields} 张"
        "（神之居城-瓦尔哈拉、水遁封印式……），有表侧表示在场上时诱发的效果（`FieldTrig`）的："
        f"{field_trigs} 张（生还的宝札、银河波动……）；",
        f"* 上面的魔法陷阱卡里，最后还有一个这张卡离场时诱发的效果（`LeaveFx`）的：{leaves} 张（黑项链、风魔手里剑……）；",
        f"* 上面的卡里，有的句子只说抽卡阶段、准备阶段或者结束阶段的事（在建模的回合之外），没有写进来的：{len(outside)} 张"
        f"（其中 {outside_only} 张怪兽没有别的效果）；其余的句子照上面的条件判断。结束阶段给与对方伤害的卡不收录，"
        "因为这个伤害在同一个回合里就能分出胜负。",
        "",
        "手坑、诱发效果、起动效果、诱发即时效果、魔法和陷阱要求英文效果文本**整段**符合一个模板（比如「Draw 2 cards.」）。",
        "每张卡的标识符由英文名转成驼峰式，`name` 字段是中文名。完整的统计见 `data/yugioh/COVERAGE.md`。",
        "-/",
        "",
        "namespace YuGiOh.RealCards",
        "",
    ]
    taken: set[str] = set()
    mon_ids, spell_ids, trap_ids = [], [], []
    out += ["/-! ## 怪兽 -/", ""]
    for c, r in monsters:
        ident = lean_ident(c["name"]["en"], taken, c.get("password"))
        mon_ids.append(ident)
        doc = stats_line(c)
        if "Normal" not in c["typeLine"]:
            doc += ability_doc(c, r) + left_out_doc(c) + "\n\n" \
                + lean_doc(c.get("text", {}).get("zh-CN", "")) + "\n\n" \
                + lean_doc(c["text"]["en"])
        flags = any_stat(c) + ability_flags(c, r)
        # the fields of the effect in the hand, on the card and in `MonsterSpec.handUse`
        # (`Monster.toCard` reads them back)
        use = (", once := true" if r[1] and r[1][2] else "") + (cond_lean(r[1][3]) if r[1] and len(r[1]) > 3 else "")
        out += [
            f"/-- {doc} -/",
            f"def {ident} : Card :=",
            f'  {{ name := {json.dumps(zh_name(c), ensure_ascii=False)}, '
            f'kind := .monster {{ level := {c["level"]}, atk := {lean_stat(c["atk"])}, dfn := {lean_stat(c["def"])}, '
            f'race := .{RACE_LEAN[c["typeLine"][0]]}, attr := .{ATTR_LEAN[c["attribute"]]}{flags}'
            f'{f", handUse := {{ {use[2:]} }}" if use else ""} }}{series_field(c)}{use} }}',
            "",
        ]
    extra_ids = []
    out += ["/-! ## 额外卡组的怪兽 -/", ""]
    for c, (r, kind_lean) in extras:
        ident = lean_ident(c["name"]["en"], taken, c.get("password"))
        extra_ids.append(ident)
        doc = extra_stats_line(c) + ability_doc(c, r) + left_out_doc(c) + "\n\n" \
            + lean_doc(c.get("text", {}).get("zh-CN", "")) \
            + "\n\n" + lean_doc(c["text"]["en"])
        k = extra_of(c)
        level = c["level"] if k in ("Fusion", "Synchro") else 0
        dfn = c["def"] if k != "Link" else 0
        out += [
            f"/-- {doc} -/",
            f"def {ident} : Card :=",
            f'  {{ name := {json.dumps(zh_name(c), ensure_ascii=False)}, '
            f'kind := .monster {{ level := {level}, atk := {lean_stat(c["atk"])}, dfn := {lean_stat(dfn)}, '
            f'race := .{RACE_LEAN[c["typeLine"][0]]}, attr := .{ATTR_LEAN[c["attribute"]]}'
            f'{any_stat(c)}{ability_flags(c, r)}, '
            f'extra := some ({kind_lean}) }}{series_field(c)} }}',
            "",
        ]
    for title, items, ids, render, kind_zh in [
        ("魔法", spells, spell_ids, spell_kind, lambda c: SPELL_ZH[c["property"]]),
        ("陷阱", traps, trap_ids, trap_kind, lambda c: TRAP_ZH[c["property"]]),
    ]:
        out += [f"/-! ## {title} -/", ""]
        for c, r in items:
            ident = lean_ident(c["name"]["en"], taken, c.get("password"))
            ids.append(ident)
            out += [
                f"/-- {card_doc(c, kind_zh(c))} -/",
                f"def {ident} : Card :=",
                f'  {{ name := {json.dumps(zh_name(c), ensure_ascii=False)}, kind := {render(c, r)}{series_field(c)}'
                + (", once := true" if r["once"] else "") + oath_lean(r["oath"])
                + (", usedUp := true" if r["once"] and not r.get("grave") and used_up(c) else "")
                + cond_lean(r["cond"]) + (", staysOnLeave := true" if r.get("staysOnLeave") else "")
                + (", keepsTarget := true" if r.get("keepsTarget") else "")
                + (", hangs := true" if r.get("hangs") else "")
                + (f', need := {r["need"]}' if r.get("need") else "")
                + (f', tie := some {r["tie"]}' if r.get("tie") else "")
                + (f', alt := [{", ".join(r["alt"])}]' if r.get("alt") else "")
                + (", sendCost := true" if r.get("send") else "")
                + (f', graveFx := some {lean_grave(r["grave"])}' if r.get("grave") else "")
                + "".join(f', {k} := [{", ".join(map(show, xs))}]' for k, show, trig in FIELD_KINDS
                          if (xs := [f for f in r.get("field") or () if ("when" in f) == trig]))
                + (f', leaveFx := some {lean_leave(r["leave"])}' if r.get("leave") else "")
                + (f', exileFx := some {lean_burial(r["exile"])}' if r.get("exile") else "")
                + (f', bond := {r["bond"]}' if r.get("bond") else "")
                + (f', limit := {r["limit"]}' if r.get("limit") else "")
                + (", mercy := true" if r.get("mercy") else "")
                + (f", lure := some {r['lure']}" if r.get("lure") else "") + follow_field(r)
                + (f", timing := some {r['timing']}" if r.get("timing") else "") + " }",
                "",
            ]

    def listing(name: str, doc: str, ids: list[str]) -> list[str]:
        return [f"/-- {doc} -/", f"def {name} : List Card := ["] + \
            [f"  {i}," for i in ids[:-1]] + [f"  {ids[-1]}]", ""]
    out += listing("monsters", "这个文件里的全部怪兽（主卡组）", mon_ids)
    out += listing("extraMonsters", "这个文件里的全部额外卡组的怪兽", extra_ids)
    out += listing("spells", "这个文件里的全部魔法卡", spell_ids)
    out += listing("traps", "这个文件里的全部陷阱卡", trap_ids)
    out += ["end YuGiOh.RealCards", ""]
    return "\n".join(out)


def effects_zh(r: dict) -> str:
    """The `Effect` of a spell or trap for COVERAGE.md, with the effects to choose from (`Card.alt`)."""
    return (f"{trigger_zh(r['timing'])}：" if r.get("timing") else "") + \
        "<br>".join(("或 " if i else "") + f"`{e}`" for i, e in enumerate([r["effect"]] + r.get("alt", []))) + \
        (f"（{limit_zh(r['limit'])}）" if r.get("limit") else "") + \
        ("（处理完之后，对方这回合不受伤害）" if r.get("mercy") else "") + \
        ("（攻击对象转移为那只怪兽，马上进行伤害计算）" if r.get("lure") else "") + \
        ("（处理完之后，这张卡自己成为那只怪兽的超量素材）" if r.get("hangs") else "") + \
        (f"（以作为代价离场的那只怪兽为基准 `{r['tie']}`）" if r.get("tie") else "") + follow_zh(r.get("follow"))


def render_coverage(header: dict, cards: list[dict], monsters: list, extras: list, spells: list,
                    traps: list) -> str:
    n = len(cards)
    normal = [c for c, _ in monsters if "Normal" in c["typeLine"]]
    rituals = [c for c, _ in monsters if "Ritual" in c["typeLine"]]
    keyword = [(c, k) for c, (k, h, t, g, q) in monsters if any(not x.startswith(OFF_FIELD_FX) for x in k)]
    hand = [(c, h) for c, (k, h, t, g, q) in monsters if h and h[0] != ".main"]
    hand_igns = [(c, h) for c, (k, h, t, g, q) in monsters if h and h[0] == ".main"]
    trigs = [(c, t) for c, (k, h, t, g, q) in monsters if t]
    igns = [(c, g) for c, (k, h, t, g, q) in monsters if g]
    quicks = [(c, q) for c, (k, h, t, g, q) in monsters if q]
    # The Extra Deck monsters' ignition and quick effects are listed with the Main Deck ones.
    extra_igns = [(c, r[3]) for c, (r, _) in extras if r[3]]
    extra_quicks = [(c, r[4]) for c, (r, _) in extras if r[4]]
    covered = len(monsters) + len(extras) + len(spells) + len(traps)
    n_once = sum(1 for c, _ in spells + traps if c["property"] in ("Normal", "Quick-Play", "Counter"))
    n_ritual = sum(1 for c, _ in spells if c["property"] == "Ritual")
    kinds = Counter(kind(c) for c in cards)
    out = [
        "# 游戏王：Lean 模型覆盖了哪些真实卡牌",
        "",
        "**由 `scripts/import_yugioh.py generate` 生成，请不要手动修改。**",
        "",
        f"数据日期 {header['date']}。`YuGiOh/RealCards.lean` 收录了 {covered} 张卡，"
        f"占全部 {n} 张卡（同一张卡的不同密码算一张）的 {covered / n:.1%}。"
        "只收录模型能**精确**表示的卡：判断标准是英文效果文本，"
        "而不是人工挑选。",
        "",
        "## 收录的卡",
        "",
    ]
    out += table(("种类", "收录", "这一种类共有", "条件"), [
        ("通常怪兽", len(normal), kinds["Normal Monster"],
         "灵摆怪兽只收录没有灵摆效果的（刻度、发动到灵摆区和灵摆召唤建模了，灵摆效果还没有）"),
        ("仪式怪兽", len(rituals), kinds["Ritual Monster"],
         "没有效果的：效果文本只是「可以用……仪式召唤」「只能用仪式魔法卡……仪式召唤」这样的提示；"
         "有效果的：去掉这样的提示之后，剩下的部分照效果怪兽的条件判断"),
        ("效果怪兽", sum(1 for c, _ in monsters if "Effect" in c["typeLine"] and "Ritual" not in c["typeLine"]),
         kinds["Effect Monster (main deck)"],
         "效果文本的每一句都是贯穿 / 直接攻击 / 两次攻击 / 按张数上升或下降攻击力 / 给场上的怪兽加减攻击力 / "
          "不会被战斗破坏 / 不能成为效果的对象 / 不会被效果破坏 / 不受……的效果影响 / "
          "看条件和数量的持续的攻击力·守备力变化 / 不能通常召唤、可以盖放 / 解放的怪兽必须是…… / "
         "不受战斗伤害 / 给与或者受到的战斗伤害变成一半 / 只能直接攻击 / "
         "召唤规则的特殊召唤 / 可以作为 2 只的数量解放 / 可以不用解放作召唤 / "
         "只在伤害步骤内的攻击力变化 / 封锁陷阱卡 / 封锁特殊召唤 / 召唤成功时陷阱卡不能发动 / 攻击之后变成守备表示 / 连击 / "
         "不能选择为攻击对象 / 有条件的直接攻击 / 攻击时对方魔法·陷阱卡不能发动 / 召唤的回合不能攻击 / "
         "控制权不能变更的固定写法"
         "（封锁特殊召唤的前面可以是「这张卡不能特殊召唤」），"
         "或者整段符合一个手坑、从手卡发动的起动效果、诱发效果、起动效果、诱发即时效果的模板"
         "（也可以是贯穿 / 直接攻击 / 不能选择为攻击对象加上一个诱发效果）；开头是从墓地除外卡作为代价的召唤规则"
         "（前面可以是「这张卡不能通常召唤」）的，其余的部分照样判断；最后一句是在墓地发动的效果"
         "（`GraveFx`）的，前面的部分照样判断（可以什么也没有）；有一个从手卡、墓地把自己特殊召唤的效果（`Rise`）的，其余的部分也一样；"
         "灵魂怪兽去掉「不能特殊召唤」和结束阶段回到手卡的句子、二重怪兽去掉当作通常怪兽和再度召唤的句子之后，剩下的部分照样判断"),
        ("额外卡组的怪兽", len(extras), sum(kinds[f"{k} Monster"] for k in EXTRA),
         "不含灵摆怪兽；第一行的素材符合一个模板（融合：卡名、系列、种族、属性、攻击力 / 守备力的上限、通常怪兽；"
         "同调：1 只调整 + n 只（以上）调整以外的怪兽；超量：同样等级的怪兽 n 只（以上）；连接：怪兽 n 只（以上）），"
         "开头可以是「必须融合（同调、超量、连接）召唤」「这张卡的融合召唤不用上记的卡不能进行」这样的召唤条件，"
         "其余的部分和效果怪兽的条件一样"),
        ("魔法卡", len(spells), sum(kinds[f"{k} Spell"] for k in SPELL_ZH),
         "通常、速攻、永续、装备、场地、仪式魔法：效果文本整段符合一个模板（仪式魔法：仪式召唤收录了的仪式怪兽，"
         "或者某个属性的任意仪式怪兽；最后可以再有一个在墓地发动的效果，或者一个这张卡离场时诱发的效果；"
         "永续、场地魔法还可以有在场上发动的效果，`FieldFx`）"),
        ("陷阱卡", len(traps), sum(kinds[f"{k} Trap"] for k in TRAP_ZH),
         "通常、反击、永续陷阱：效果文本整段符合一个模板（最后可以再有一个在墓地发动的效果，"
         "或者一个这张卡离场时诱发的效果；永续陷阱还可以有在场上发动的效果，`FieldFx`）"),
    ])
    out += ["", "### 仪式怪兽", ""]
    out += table(("卡名", "英文名", "等级", "攻 / 守"), [
        (zh_name(c), c["name"]["en"], c["level"], f'{c["atk"]} / {c["def"]}') for c in rituals])
    out += ["", "### 效果怪兽", ""]
    out += table(("卡名", "英文名", "等级", "攻 / 守", "能力"), [
        (zh_name(c), c["name"]["en"], c["level"], f'{c["atk"]} / {c["def"]}',
         "、".join("只能用召唤规则特殊召唤" if x == "noSpecial" and "nomi" in k else keyword_zh(x) for x in k))
        for c, k in keyword])
    out += ["", "### 二重怪兽", "", "也列在效果怪兽和下面别的表里（按再度召唤之后得到的效果）。", ""]
    out += table(("卡名", "英文名", "等级", "攻 / 守"), [
        (zh_name(c), c["name"]["en"], c["level"], f'{c["atk"]} / {c["def"]}')
        for c, _ in monsters if "Gemini" in c["typeLine"]])
    out += ["", "### 手坑", ""]
    out += table(("卡名", "英文名", "等级", "攻 / 守", "时点", "`Effect`"), [
        (zh_name(c), c["name"]["en"], c["level"], f'{c["atk"]} / {c["def"]}',
         "，".join(x for x in (trigger_zh(h[0]), cond_zh(h[3]) if len(h) > 3 else "",
                              "按卡名 1 回合 1 次" if h[2] and len(h) == 3 else "") if x),
         f"`{h[1]}`" + (h[3][2] if len(h) > 3 and h[3][0] == "follow" else ""))
        for c, h in hand])
    out += ["", "### 从手卡发动的起动效果的怪兽", ""]
    out += table(("卡名", "英文名", "等级", "攻 / 守", "条件", "`Effect`", "1 回合 1 次"), [
        (zh_name(c), c["name"]["en"], c["level"], f'{c["atk"]} / {c["def"]}', cond_zh(h[3]) if len(h) > 3 else "",
         f"`{h[1]}`", "按卡名" if h[2] else "") for c, h in hand_igns])
    out += ["", "### 诱发效果怪兽", ""]
    out += table(("卡名", "英文名", "等级", "攻 / 守", "时点", "`TrigEffect`", "代价", "选发", "1 回合 1 次", "会错过时点"), [
        (zh_name(c), c["name"]["en"], c["level"], f'{c["atk"]} / {c["def"]}', trig_when_zh(t),
         f'`{t["effect"]}`' + follow_zh(t.get("follow")), ign_cost_zh(t.get("cost") or ".none"),
         "是" if t["optional"] else "",
         "按卡名" if t["once"] else "是" if t.get("each") else "",
         "是" if t["canMiss"] else "")
        for c, t in trigs])
    out += ["", "### 起动效果怪兽", ""]
    out += table(("卡名", "英文名", "等级", "攻 / 守", "代价", "`IgnEffect`", "1 回合 1 次", "条件、发动的回合"), [
        (zh_name(c), c["name"]["en"], level_zh(c), atk_def_zh(c), ign_cost_zh(g["cost"], g.get("send")),
         f'`{g["effect"]}`' + follow_zh(g.get("follow")),
         once_zh(g), "、".join(x for x in (mat_zh(g), g.get("ifZh", ""), "这张卡不能攻击" if g["noAttack"] else "",
                                                               oath_zh(g["oath"]), limit_zh(g.get("limit", ""))) if x))
        for c, g in igns + extra_igns])
    out += ["", "### 诱发即时效果怪兽", ""]
    out += table(("卡名", "英文名", "等级", "攻 / 守", "时点", "`Effect`", "代价", "1 回合 1 次", "条件"), [
        (zh_name(c), c["name"]["en"], level_zh(c), atk_def_zh(c), trigger_zh(q["trigger"]),
         f'`{q["effect"]}`' + follow_zh(q.get("follow")),
         "解放这张卡" if q["cost"] == ".self" else ign_cost_zh(q["cost"], q.get("send")),
         once_zh(q), "、".join([x for x in [mat_zh(q)] if x]
                             + [x for k, x in QUICK_FLAGS.items() if x and q.get(k)]
                             + [x for x in [FIGHT_ZH.get(q.get("fight"))] if x]
                             + ([cond_zh(q["ifs"])] if q.get("ifs") else [])))
        for c, q in quicks + extra_quicks])
    def code(x) -> str:
        return f"`{x}`" if x else ""
    out += ["", "### 额外卡组的怪兽", ""]
    out += table(("卡名", "英文名", "种类", "等级 / 阶级 / 连接", "攻 / 守", "素材（`ExtraKind`）", "效果"), [
        (zh_name(c), c["name"]["en"], EXTRA_ZH[extra_of(c)],
         {"Xyz": f'{c.get("rank")} 阶', "Link": link_rank(c)}.get(extra_of(c),
                                                                                       f'{c.get("level")} 星'),
         f'{c["atk"]}' if extra_of(c) == "Link" else f'{c["atk"]} / {c["def"]}', code(kl),
         ability_doc(c, r).removeprefix(" · ")) for c, (r, kl) in extras])
    out += ["", "### 魔法卡", ""]
    out += table(("卡名", "英文名", "种类", "`Effect`", "代价", "持续效果", "1 回合 1 张", "发动条件", "发动的回合"), [
        (zh_name(c), c["name"]["en"], SPELL_ZH[c["property"]], effects_zh(r), code(r.get("cost")),
         "<br>".join(code(a) for a in r.get("auras", [])), "是" if r["once"] else "",
         conds_zh(r), oath_zh(r["oath"])) for c, r in spells])
    out += ["", "### 陷阱卡", ""]
    out += table(("卡名", "英文名", "种类", "时点", "`Effect`", "代价", "持续效果", "1 回合 1 张", "发动条件",
                  "发动的回合"), [
        (zh_name(c), c["name"]["en"], TRAP_ZH[c["property"]], trigger_zh(r["trigger"]),
         effects_zh(r), code(r.get("cost")), "<br>".join(code(a) for a in r.get("auras", [])),
         "是" if r["once"] else "", conds_zh(r), oath_zh(r["oath"]))
        for c, r in traps])
    out += ["", "### 墓地发动的效果", ""]
    out += table(("卡名", "英文名", "种类", "时点和条件", "`Effect`", "另外的代价"), [
        (zh_name(c), c["name"]["en"], kind_zh, grave_zh(g),
         ("这张卡加入手卡" if g["effect"].startswith(".recover") else "这张卡回到卡组" if g["effect"].startswith(".graves")
          else f'`{g["effect"]}`') + follow_zh(g.get("follow")) if g.get("me") else
         f'`{g["effect"]}`' + follow_zh(g.get("follow")), code(g["cost"]))
        for kind_zh, items in (("怪兽", monsters + [(c, r) for c, (r, _) in extras]), ("魔法", spells), ("陷阱", traps))
        for c, _ in items if (g := grave_row(c))])
    out += ["", "### 场上的魔法陷阱卡的效果", "",
            "永续魔法、场地魔法、永续陷阱表侧表示在场上时，它们的控制者发动的效果（`FieldFx`、`Action.activateField`）"
            "和诱发的效果（`FieldTrig`、`State.notice`）；发动之后卡留在场上。", ""]
    out += table(("卡名", "英文名", "种类", "时点和条件", "`Effect`", "代价"), [
        (zh_name(c), c["name"]["en"], kind_zh[c["property"]], field_zh(f), f'`{f["effect"]}`',
         code(f.get("cost")) + ("（送去墓地，不是丢弃）" if f.get("send") else ""))
        for kind_zh, items in ((SPELL_ZH, spells), (TRAP_ZH, traps)) for c, r in items for f in r.get("field") or ()])
    out += ["", "### 把自己特殊召唤的效果", "",
            "在手卡或者墓地发动的起动效果（`Rise`、`Action.rise`）；怪兽的其他效果在上面别的表里。", ""]
    risers = [(c, x) for c, r in monsters if any(k.startswith("rise := ") for k in r[0]) for x in [rise_row(c)]]
    assert all(x for _, x in risers), [c["name"]["en"] for c, x in risers if not x]
    out += table(("卡名", "英文名", "在哪里发动", "发动条件", "代价", "另外的效果", "特殊召唤之后", "1 回合 1 次"), [
        (zh_name(c), c["name"]["en"], "、".join(z for k, z in (("hand", "手卡"), ("grave", "墓地")) if x[k]),
         proc_cond_zh(x["cond"]) if x.get("cond") else "", rise_cost_zh(x),
         (("先处理 " if x.get("first") else "") + f"`{x['effect']}`") if x.get("effect") else "", rise_notes_zh(x),
         "按卡名" if x.get("once") else "") for c, x in risers if "on" not in x])
    out += ["", "### 把自己特殊召唤的诱发效果", "",
            "手卡、墓地里的怪兽到了时点把自己特殊召唤的效果（`Rise.on`、`State.riseNotices`），都可以不发动；"
            "怪兽的其他效果在上面别的表里。", ""]
    out += table(("卡名", "英文名", "在哪里诱发", "时点", "代价", "另外的效果", "特殊召唤之后", "1 回合 1 次"), [
        (zh_name(c), c["name"]["en"], "、".join(z for k, z in (("hand", "手卡"), ("grave", "墓地")) if x[k]),
         watch_zh(x["on"]), rise_cost_zh(x), "" if x["on"]["effect"] == ".gainLP 0" else f'`{x["on"]["effect"]}`',
         rise_notes_zh(x), "按卡名" if x.get("once") else "") for c, x in risers if "on" in x])
    out += ["", "### 怪兽看别的卡的诱发效果", "",
            "怪兽表侧表示在场上的时候，别的怪兽召唤、反转召唤、特殊召唤成功，被破坏或者送去墓地，对方怪兽攻击宣言时诱发的效果"
            "（`Watch`、`State.notice`），或者自己召唤、特殊召唤成功时的第二个诱发效果（`Watch.me`）；怪兽的其他效果在上面别的表里。", ""]
    watchers = [(c, watch_row(c) or WATCH_ROWS.get(k)) for c, r in monsters + [(c, r) for c, (r, _) in extras]
                for k in r[0] if k.startswith("watch := ")]
    assert all(x for _, x in watchers), [c["name"]["en"] for c, x in watchers if not x]
    out += table(("卡名", "英文名", "时点和条件", "`TrigEffect`"), [
        (zh_name(c), c["name"]["en"], watch_zh(x), f'`{x["effect"]}`' + follow_zh(x.get("follow")))
        for c, x in watchers])
    out += ["", "### 怪兽被送去墓地时的效果", "",
            "怪兽自己被送去墓地（被破坏、被解放）时诱发的效果里，从手卡、卡组、超量怪兽下面送去的也算的，和别的诱发效果一起有的"
            "（`Burial`、`State.burialNotices`；只从场上送去、只有这一个效果的在上面的诱发效果怪兽里）。", ""]
    out += table(("卡名", "英文名", "时点和条件", "效果"), [
        (zh_name(c), c["name"]["en"], burial_zh(BURY_ROWS[k]), burial_fx_zh(BURY_ROWS[k]))
        for c, r in monsters + [(c, r) for c, (r, _) in extras] for k in r[0] if k.startswith("burial := ")])
    out += ["", "### 被除外时、从场上离开时的效果", "",
            "这张卡被除外（「除外」），从场上离开（「离场」：送去墓地、除外、回到手卡都算，回到卡组、额外卡组的话不诱发）时诱发的效果"
            "（`MonsterSpec.exile`、`Card.exileFx`；`Burial.ban`、`Burial.away`），在它去了的地方发动。"
            "「被除外或者从场上送去墓地的场合」的效果在上面的表里也有一行。", ""]
    out += table(("卡名", "英文名", "时点和条件", "效果"), [
        (zh_name(c), c["name"]["en"], burial_zh(BURY_ROWS[k]), burial_fx_zh(BURY_ROWS[k]))
        for c, r in monsters + [(c, r) for c, (r, _) in extras] for k in r[0] if k.startswith("exile := ")] + [
        (zh_name(c), c["name"]["en"], burial_zh(r["exile"]), burial_fx_zh(r["exile"]))
        for c, r in spells + traps if r.get("exile")])
    out += ["", "### 离场时诱发的效果", ""]
    out += table(("卡名", "英文名", "种类", "时点", "`TrigEffect`", "可以不发动"), [
        (zh_name(c), c["name"]["en"], kind_zh, leave_zh(f), f'`{f["effect"]}`' + follow_zh(f.get("follow")),
         "是" if f["optional"] else "")
        for kind_zh, items in (("魔法", spells), ("陷阱", traps)) for c, _ in items if (f := leave_row(c))])
    out += ["", "### 有没有写进来的句子的卡", "",
            "这些句子只说抽卡阶段、准备阶段或者结束阶段的事，在建模的回合（主要阶段 1 开始到主要阶段 2 结束）之外；"
            "卡的其余部分照上面的条件判断。结束阶段给与对方伤害的卡不收录。「除外，直到结束阶段」「直到下次的准备阶段」这样"
            "只说到什么时候为止的，当作到这回合结束，不列在这里。公开手卡的句子也列在这里：双方的手卡在模型里本来就都看得见。", ""]
    out += table(("卡名", "英文名", "种类", "没有写进来的句子"), [
        (zh_name(c), c["name"]["en"], kind_zh, " ".join(x.replace("|", "\\|") for x in left_out(c)))
        for kind_zh, items in (("怪兽", monsters), ("额外卡组的怪兽", extras), ("魔法", spells), ("陷阱", traps))
        for c, _ in items if left_out(c)])
    out += [
        "",
        "## 还没有覆盖的卡，缺的是什么",
        "",
        "这一阶段建模了回合玩家的一个回合，对手可以用陷阱卡、速攻魔法和手坑响应，双方的怪兽可以有诱发效果、"
        "从场上发动的诱发即时效果，回合玩家的怪兽可以有起动效果，对手可以在回合玩家召唤怪兽之际把召唤无效；"
        "留在场上的魔法陷阱卡的持续效果只建模了攻击力 / 守备力的修正、不能攻击和束缚。"
        "下面这些机制加进模型之后，可以覆盖更多的卡：",
        "",
    ]
    out += table(("缺少的机制", "涉及的卡"), [
        ("其他通常魔法、速攻魔法、通常陷阱、反击陷阱的效果（召唤无效的其他写法、回到手卡、表示形式变更的其他写法、其他代价……）",
         f'{sum(kinds[k] for k in ("Normal Spell", "Quick-Play Spell", "Normal Trap", "Counter Trap")) - n_once} 张'),
        ("留在场上的卡的其他持续效果（永续、装备、场地魔法，永续陷阱）",
         f'{sum(kinds[k] for k in PERSISTENT_KINDS) - (len(spells) + len(traps) - n_once - n_ritual)} 张'),
        ("额外卡组的怪兽的其他素材写法（「卡名不同的怪兽」「包含……的怪兽」「效果怪兽」……）、其他效果"
         "（其他召唤条件、取除超量素材之后的其他效果、看连接标记的效果……）",
         f'{sum(kinds[f"{k} Monster"] for k in EXTRA) - len(extras)} 张'),
        ("其他有效果的仪式怪兽，其他仪式魔法（别的写法、仪式召唤收录不了的怪兽、解放墓地的怪兽……）",
         f'{kinds["Ritual Monster"] + kinds["Ritual Spell"] - len(rituals) - n_ritual} 张'),
        ("灵摆效果（灵摆区的卡的效果；没有灵摆效果的灵摆怪兽已经收录）",
         f'{sum(1 for c in cards if "Pendulum" in c.get("typeLine", [])) - sum(1 for c, _ in monsters if "Pendulum" in c["typeLine"])} 张'),
        ("其他效果怪兽的效果（其他诱发效果、起动效果、诱发即时效果、永续效果……）",
         # A monster with two abilities (a keyword and a trigger effect, an ignition and a Flip Summon trigger) is in
         # two of the tables above but is one card.
         f'{kinds["Effect Monster (main deck)"] - sum(kind(c) == "Effect Monster (main deck)" for c, _ in monsters)}'
         " 张"),
    ])
    return "\n".join(out) + "\n"


def cmd_generate(args) -> None:
    data = json.loads(SNAPSHOT.read_text(encoding="utf-8"))
    # A few cards are listed once per password (Dark Magician has two): keep one per Konami id.
    cards, by_id = [], {}
    for c in data["cards"]:
        k = (("konamiId", c["konamiId"]) if c.get("konamiId") is not None
             else ("password", c["password"]) if "password" in c else ("name", c["name"]["en"]))
        if k in by_id:
            if "password" in c:
                by_id[k]["passwords"].append(c["password"])
            continue
        c = dict(c, passwords=[c["password"]] if "password" in c else [])
        # Some Tuners are listed as [Type, "Tuner"] without "Effect" although their texts are effects (ygopro's card
        # database has `TYPE_EFFECT` for every one of them): they are Tuner Effect Monsters.
        # So are some Spirit monsters, and Synchro Tuners with a text after their materials (Puralis, the Purple
        # Pyrotile).
        tl = c.get("typeLine", [])[1:]
        if c["cardType"] == "Monster" and (tl in (["Tuner"], ["Spirit"], ["Gemini"]) or tl == ["Synchro", "Tuner"]
                                           and "\n" in c.get("text", {}).get("en", "")):
            c["typeLine"] = c["typeLine"] + ["Effect"]
        by_id[k] = c
        cards.append(c)
    ZH_BY_EN.update((c["name"]["en"], zh_name(c)) for c in cards)
    SORT_BY_EN.update((c["name"]["en"], c["cardType"]) for c in cards)
    CARD_BY_EN.update((c["name"]["en"], c) for c in cards)
    SERIES.update(a for c in cards for a in c.get("archetypes") or [])
    TOKENS.update((t["name"]["en"], t) for t in data.get("tokens", []))
    # The Chinese name of a Token: the one 「...衍生物」 in the Chinese text of each card that Summons only that Token.
    zh: dict[str, set[str]] = {}
    for c in cards:
        en = set(re.findall(r'"([^"]+? Token)s?"', c.get("text", {}).get("en", "")))
        cn = set(re.findall(r"「([^」]+衍生物)」", c.get("text", {}).get("zh-CN", "")))
        if len(en) == 1 and len(cn) == 1:
            zh.setdefault(en.pop(), set()).update(cn)
    TOKEN_ZH.update((k, v.pop()) for k, v in zh.items() if len(v) == 1)
    monsters = [(c, set_script(c, k)) for c in cards if (k := classify_monster(c)) is not None]
    # The Ritual Monsters come last (Black Luster Soldier has a Normal Monster namesake, which keeps its identifier)
    monsters.sort(key=lambda x: ("Ritual" in x[0]["typeLine"], bool(x[1][0]), x[1][1] is not None,
                                 x[1][2] is not None, x[1][3] is not None, x[0]["name"]["en"]))
    RITUAL_OK.update(c["name"]["en"] for c, _ in monsters if "Ritual" in c["typeLine"])
    RITUAL_OK_LEVEL.update((c["name"]["en"], c["level"]) for c, _ in monsters if "Ritual" in c["typeLine"])
    spells = [(c, set_script(c, e)) for c in cards if (e := classify_spell(c)) is not None]
    spells.sort(key=lambda x: x[0]["name"]["en"])
    traps = [(c, set_script(c, e)) for c in cards if (e := classify_trap(c)) is not None]
    traps.sort(key=lambda x: x[0]["name"]["en"])
    extras = [(c, set_script(c, k)) for c in cards if (k := classify_extra(c)) is not None]
    extras.sort(key=lambda x: (EXTRA.index(extra_of(x[0])), x[0]["name"]["en"]))
    LEAN_OUT.write_text(render_lean(data, monsters, extras, spells, traps), encoding="utf-8")
    COVERAGE_OUT.write_text(render_coverage(data, cards, monsters, extras, spells, traps), encoding="utf-8")
    print(f"{len(monsters)} monsters, {len(extras)} Extra Deck monsters, {len(spells)} spells, {len(traps)} traps -> "
          f"{LEAN_OUT.relative_to(ROOT)}, {COVERAGE_OUT.relative_to(ROOT)}")


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    f = sub.add_parser("fetch", help="download the sources and write the snapshot")
    f.add_argument("--raw-dir", help="keep the raw downloads in this directory")
    f.set_defaults(func=cmd_fetch)
    s = sub.add_parser("snapshot", help="write the snapshot from raw files downloaded earlier")
    s.add_argument("--raw-dir", required=True)
    s.set_defaults(func=cmd_snapshot)
    g = sub.add_parser("generate", help="write YuGiOh/RealCards.lean and data/yugioh/COVERAGE.md")
    g.set_defaults(func=cmd_generate)
    args = p.parse_args()
    args.func(args)


if __name__ == "__main__":
    sys.exit(main())
