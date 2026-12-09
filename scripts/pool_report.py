"""汇总「扩卡池」的预注册实验（`data/bench/PREREG-pool.md`）。

用法：`python3 -I scripts/pool_report.py`（在仓库根目录运行）。
读 `data/bench/pool/K1.txt` 到 `K4.txt` 里 `BENCH` 开头的一行：每组一次 Wilson 区间，p 值用正态近似（双侧），
四组一起做 Holm 校正（α = 0.05）。只作描述的：每套牌的得分率、耗时，以及十六套牌的三组按
「A 的牌组是原来的还是新的 × B 的牌组是原来的还是新的」分开的得分率（读 `parts/` 里的 GAME 行）。
统计的函数和 `scripts/paired_report.py` 一样。
"""

import importlib.util
import math
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
_spec = importlib.util.spec_from_file_location("paired_report", ROOT / "scripts" / "paired_report.py")
pr = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(pr)

CAP = "89"
# 组：A、B、每一格每种先后手的局数、基准种子、是不是十六套牌
GROUPS = {"K1": ("q-look", "pfull-look", "20", "20261217", True),
          "K2": ("t-look", "pfull-look", "20", "20261217", True),
          "K3": ("q-look", "t-look", "20", "20261217", True),
          "K4": ("q-look", "pfull-look", "80", "20261218", False)}
WS = list(GROUPS)
OLD = 8  # 编号 0 到 7 是原来的八套牌


def read(w):
    path = ROOT / "data" / "bench" / "pool" / f"{w}.txt"
    t = path.read_text(encoding="utf-8")
    a_, b_, n_, seed_, p16 = GROUPS[w]
    if p16 != ("牌池：16 套牌" in t):
        raise SystemExit(f"{path}：牌池不对")
    for line in t.splitlines():
        if line.startswith("BENCH\t"):
            f = line.split("\t")
            assert (f[1], f[2], f[3], f[4], f[5]) == (a_, b_, seed_, n_, CAP), (path, f[1:6])
            secs = re.search(r"耗时 (\d+) 秒", t)
            a = dict(re.findall(r"-- A 用(\S+)：([\d.]+)%", t))
            b = dict(re.findall(r"-- B 用(\S+)：A ([\d.]+)%", t))
            decks = {d: (float(a[d]) + float(b[d])) / 2 for d in a if d in b}
            return int(f[6]), int(f[7]), int(f[8]), int(secs.group(1)) if secs else None, decks
    raise SystemExit(f"{path} 里没有 BENCH 一行")


def blocks(w):
    """十六套牌的组：A 的得分率按（A 的牌组新旧，B 的牌组新旧）分开，从分段的 GAME 行读"""
    pts = {}
    for f in sorted((ROOT / "data" / "bench" / "pool" / "parts").glob(f"{w}-*.txt")):
        for line in f.read_text(encoding="utf-8").splitlines():
            x = line.split("\t")
            if x[0] == "GAME":
                key = (int(x[1]), int(x[2]), x[3], int(x[4]))
                assert key not in pts, (w, key)
                pts[key] = int(x[5])
    assert len(pts) == 16 * 16 * 2 * int(GROUPS[w][2]), (w, len(pts))
    out = {}
    for (i, j, _, _), p in pts.items():
        k = ("新" if i >= OLD else "旧", "新" if j >= OLD else "旧")
        s, m = out.get(k, (0, 0))
        out[k] = (s + p, m + 2)
    return out


def main():
    print("| 组 | A | B | 牌池 | A 胜 / 负 / 平 | A 的得分率 | Wilson 95% 区间 | 双侧 p | 耗时 |")
    print("|---|---|---|---|---|---|---|---|---|")
    tests, per = [], {}
    for w in WS:
        a, b, _, _, p16 = GROUPS[w]
        if not (ROOT / "data" / "bench" / "pool" / f"{w}.txt").exists():
            print(f"| {w} | `{a}` | `{b}` | | （还没跑） | | | | |")
            continue
        wi, lo_, d, secs, decks = read(w)
        m = wi + lo_ + d
        p = (wi + d / 2) / m
        lo, hi = pr.wilson(p, m)
        z = (p - 0.5) / math.sqrt(1 / (4 * m))
        pval = math.erfc(abs(z) / math.sqrt(2))
        tests.append((w, pval, lo, hi))
        per[w] = decks
        print(f"| {w} | `{a}` | `{b}` | {16 if p16 else 8} 套 | {wi} / {lo_} / {d} | {100 * p:.1f}% | "
              f"[{100 * lo:.1f}, {100 * hi:.1f}] | {pval:.3g} | {secs} 秒 |")
    print()
    if tests:
        print("### Holm（α = 0.05）\n")
        stop = False
        for r, (name, pval, lo, hi) in enumerate(sorted(tests, key=lambda x: x[1])):
            thr = 0.05 / (len(tests) - r)
            sig = (not stop) and pval < thr
            stop = stop or not sig
            direction = "" if not sig else ("，A 更好" if lo > 0.5 else "，A 更差" if hi < 0.5 else "")
            note = "" if len(tests) == len(WS) else "（还没跑完）"
            print(f"- {name}：p = {pval:.3g}，门槛 {thr:.4f}，{'显著' + direction if sig else '不显著'}{note}")
        print()
    ws16 = [w for w in WS if w in per and GROUPS[w][4]]
    if ws16:
        print("### 十六套牌的组按牌组新旧分开（描述，不下结论）：A 的得分率\n")
        print("| A 的牌组 | B 的牌组 | " + " | ".join(ws16) + " |")
        print("|---|---|" + "---|" * len(ws16))
        bl = {w: blocks(w) for w in ws16}
        for k in [("旧", "旧"), ("旧", "新"), ("新", "旧"), ("新", "新")]:
            cells = []
            for w in ws16:
                s, m = bl[w][k]
                cells.append(f"{100 * s / m:.1f}%（{m // 2} 局）")
            print(f"| {k[0]} | {k[1]} | " + " | ".join(cells) + " |")
        cells = []
        for w in ws16:
            s1, m1 = bl[w][("旧", "新")]
            s2, m2 = bl[w][("新", "旧")]
            cells.append(f"{100 * (s1 + s2) / (m1 + m2):.1f}%（{(m1 + m2) // 2} 局）")
        print("| 一旧一新 | （两个座位合起来） | " + " | ".join(cells) + " |")
        print()
        print("「旧对新」和「新对旧」是同一批牌换了座位：各自的高低主要是新旧牌组本身谁强，"
              "两个座位合起来（最后一行）才是这些对局里 A 比 B 多得多少。\n")
    if per:
        print("### 每套牌（描述，不下结论）：这套牌出现的对局里 A 的得分率\n")
        ws = [w for w in WS if w in per]
        decks = list(per[ws[0]]) if GROUPS[ws[0]][4] else list(per[ws[-1]])
        for w in ws:
            for dk in per[w]:
                if dk not in decks:
                    decks.append(dk)
        print("| 牌组 | " + " | ".join(ws) + " |")
        print("|---|" + "---|" * len(ws))
        for dk in decks:
            print(f"| {dk} | " + " | ".join(f"{per[w][dk]:.1f}" if dk in per[w] else "" for w in ws) + " |")


if __name__ == "__main__":
    sys.exit(main())
