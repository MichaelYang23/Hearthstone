"""汇总 `scripts/run_goldfish.sh` 的输出：每个职业、先后手，前两个、前三个回合搜索到的最高伤害。
用法：python3 -I scripts/goldfish_report.py [目录] [lines]（`lines`：再打印每个的打法）"""
import os
import sys

NAMES = {"deathKnight": "死亡骑士", "demonHunter": "恶魔猎手", "druid": "德鲁伊", "hunter": "猎人", "mage": "法师", "paladin": "圣骑士",
         "priest": "牧师", "rogue": "潜行者", "shaman": "萨满", "warlock": "术士", "warrior": "战士"}


def best(path, turns):
    """第 `turns` 回合的结果行：（伤害, 打法）；没跑完就是 None"""
    try:
        rows = [l.rstrip("\n").split("\t") for l in open(path, encoding="utf-8")]
    except FileNotFoundError:
        return None
    rows = [r for r in rows if len(r) >= 5 and r[2] == f"第{turns}回合"]
    return (int(rows[-1][3]), rows[-1][4]) if rows else None


def top(d, c, o, t):
    """全部的牌和只用几张牌细搜（`-2x`）里高的那个"""
    found = [best(os.path.join(d, f"{c}-{o}-{t}{x}.txt"), t) for x in ("", "x")]
    found = [b for b in found if b]
    return max(found, key=lambda b: b[0]) if found else None


def main():
    d = sys.argv[1] if len(sys.argv) > 1 else "data/bench/goldfish"
    print("| 职业 | 前两回合，先手 | 前两回合，后手 | 前三回合，先手 | 前三回合，后手 |\n|---|---|---|---|---|")
    for c, n in NAMES.items():
        cells = []
        for t in (2, 3):
            for o in ("first", "second"):
                b = top(d, c, o, t)
                cells.append("没跑完" if b is None else str(b[0]))
        print(f"| {n} | " + " | ".join(cells) + " |")
    if "lines" in sys.argv:
        for c, n in NAMES.items():
            for t in (2, 3):
                for o in ("first", "second"):
                    b = top(d, c, o, t)
                    if b:
                        print(f"{n} {'先手' if o == 'first' else '后手'} 第 {t} 回合 {b[0]}：{b[1]}")


main()
