#!/usr/bin/env python3
"""生成 Hearthstone/CardClass.lean：每张收录的卡牌属于哪个职业（或者中立）。

职业取自 data/hearthstone/cards.json，卡牌取自 RealCards.lean 的 byId。
同一个定义的几个版本，职业都一样（不一样时报错）；双职业牌在两个职业里都列出来。

用法：python3 -I scripts/gen_card_class.py > Hearthstone/CardClass.lean
"""
import json
import re
import sys

CLASSES = [("DEATHKNIGHT", "deathKnight", "死亡骑士"), ("DEMONHUNTER", "demonHunter", "恶魔猎手"),
           ("DRUID", "druid", "德鲁伊"), ("HUNTER", "hunter", "猎人"), ("MAGE", "mage", "法师"),
           ("PALADIN", "paladin", "圣骑士"), ("PRIEST", "priest", "牧师"), ("ROGUE", "rogue", "潜行者"),
           ("SHAMAN", "shaman", "萨满祭司"), ("WARLOCK", "warlock", "术士"), ("WARRIOR", "warrior", "战士")]
POWERS = {"demonHunter": "demonClaws", "druid": "shapeshift", "hunter": "steadyShot", "mage": "fireblast",
          "paladin": "reinforce", "priest": "lesserHeal", "rogue": "daggerMastery", "warlock": "lifeTap",
          "warrior": "armorUp"}


def lean_list(names, indent="   "):
    lines, cur = [], indent[:-1] + "["
    for i, n in enumerate(names):
        piece = n + ("," if i + 1 < len(names) else "]")
        if len(cur) + 1 + len(piece) > 110:
            lines.append(cur.rstrip())
            cur = indent
        cur += piece + " "
    lines.append(cur.rstrip())
    return "\n".join(lines)


def main():
    cards = {c["id"]: c for c in json.load(open("data/hearthstone/cards.json"))["cards"]}
    src = open("Hearthstone/RealCards.lean").read()
    pairs = re.findall(r'\("([^"]+)", (\w+)\)', src[src.index("def byId"):])
    order = re.findall(r"\w+", re.search(r"def all : List Card :=\n(.*?)\n\n", src, re.S).group(1))
    cls = {}
    for cid, name in pairs:
        c = cards[cid]
        k = tuple(c.get("classes") or [c["cardClass"]])
        if cls.setdefault(name, k) != k:
            sys.exit(f"{name} 的几个版本职业不一样：{cls[name]}、{k}")
    if set(order) != set(cls):
        sys.exit("RealCards.all 和 byId 里的卡牌不一样")
    known = {c for c, _, _ in CLASSES} | {"NEUTRAL"}
    bad = {x for k in cls.values() for x in k} - known
    if bad:
        sys.exit(f"不认识的职业：{bad}")
    out = ["import Hearthstone.RealCards", "", "/-!", "# 每张卡牌属于哪个职业（自动生成）", "",
           "**这个文件由 `scripts/gen_card_class.py` 生成，请不要手动修改。**", "",
           "职业取自 `data/hearthstone/cards.json`。组牌时只能用自己职业的牌和中立牌（`HeroClass.pool`）。",
           "双职业牌在两个职业里都有。", "-/", "", "namespace Hearthstone", "", "open RealCards", "",
           "/-- 职业 -/", "inductive HeroClass where"]
    out += [f"  /-- {zh} -/\n  | {n}" for _, n, zh in CLASSES]
    out += ["  deriving Repr, DecidableEq", "", "namespace HeroClass", "",
            "/-- 全部职业 -/", "def all : List HeroClass :=", lean_list(["." + n for _, n, _ in CLASSES]), "",
            "/-- 中立牌 -/", "def neutral : List Card :=",
            lean_list([x for x in order if cls[x] == ("NEUTRAL",)]), ""]
    for key, n, zh in CLASSES:
        out += [f"/-- {zh}的职业牌 -/", f"def {n}Cards : List Card :=",
                lean_list([x for x in order if key in cls[x]]), ""]
    out += ["/-- 职业牌 -/", "def cards : HeroClass → List Card"]
    out += [f"  | .{n} => {n}Cards" for _, n, _ in CLASSES]
    out += ["", "/-- 这个职业组牌时能用的牌：职业牌和中立牌 -/", "def pool (c : HeroClass) : List Card := c.cards ++ neutral",
            "", "/-- 基本英雄技能。引擎表示不了的写 `none`：萨满（随机召唤一个图腾）、死亡骑士（召唤的食尸鬼有冲锋，回合结束时死亡）。 -/",
            "def power : HeroClass → Option HeroPower"]
    out += [f"  | .{n} => some HeroPowers.{POWERS[n]}" for _, n, _ in CLASSES if n in POWERS]
    out += ["  | _ => none", "", "end HeroClass", "", "end Hearthstone"]
    print("\n".join(out))


if __name__ == "__main__":
    main()
