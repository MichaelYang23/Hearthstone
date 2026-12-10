"""汇总「网络和少量推演结合」的预注册实验（`data/bench/PREREG-net-look.md`）。

用法：`python3 -I scripts/net_look_report.py`（在仓库根目录运行）。
读 `data/bench/net-look/C1.txt` 到 `C7.txt` 里 `BENCH` 开头的一行：每组一次 Wilson 区间，p 值用正态近似（双侧），
七组一起做 Holm 校正（α = 0.05）。只作描述的：耗时（每组的，和 `time.txt` 里每种 AI 自己打自己的）、每套牌的得分率、
十六套牌的组按「A 的牌组是原来的还是新的 × B 的牌组是原来的还是新的」分开的得分率，以及 C1 和 C4、C1 和 C5 逐副比
（B 相同、开局相同；读 `parts/` 里的 GAME 行）。从 `scripts/pool_net_report.py` 改来，只换了组、加了耗时。
"""

import importlib.util
import math
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIR = ROOT / "data" / "bench" / "net-look"
_spec = importlib.util.spec_from_file_location("paired_report", ROOT / "scripts" / "paired_report.py")
pr = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(pr)

CAP = "89"
# 组：A、B、每一格每种先后手的局数、基准种子、是不是十六套牌
GROUPS = {"C1": ("p16bppo-q-look:12:8:4", "q-look", "20", "20261227", True),
          "C2": ("p16bppo-q-look:12:8:4", "p16bppo-q-look", "20", "20261227", True),
          "C3": ("p16bppo-q-look:12:8:4", "q-look:12:8", "20", "20261227", True),
          "C4": ("q-look:12:8", "q-look", "20", "20261227", True),
          "C5": ("p16bppo-q-look:12:8:2", "q-look", "20", "20261227", True),
          "C6": ("ppo-pfull-look:12:8:4", "pfull-look", "80", "20261228", False),
          "C7": ("ppo-pfull-look:12:8:4", "ppo-pfull-look", "80", "20261228", False)}
# 逐副比的两组（B 相同、开局相同）：打印「后一组 − 前一组」
PAIRS = [("C4", "C1"), ("C5", "C1")]
WS = list(GROUPS)
OLD = 8  # 编号 0 到 7 是原来的八套牌


def read(w):
    path = DIR / f"{w}.txt"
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


def games(w):
    """一组的每一局：(A 的牌组, B 的牌组, A 先手吗, 局号) → A 的得分（赢 2、平 1、输 0），从分段的 GAME 行读"""
    nd = 16 if GROUPS[w][4] else 8
    pts = {}
    for f in sorted((DIR / "parts").glob(f"{w}-*.txt")):
        for line in f.read_text(encoding="utf-8").splitlines():
            x = line.split("\t")
            if x[0] == "GAME":
                key = (int(x[1]), int(x[2]), x[3], int(x[4]))
                assert key not in pts, (w, key)
                pts[key] = int(x[5])
    assert len(pts) == nd * nd * 2 * int(GROUPS[w][2]), (w, len(pts))
    return pts


def blocks(w):
    """十六套牌的组：A 的得分率按（A 的牌组新旧，B 的牌组新旧）分开"""
    out = {}
    for (i, j, _, _), p in games(w).items():
        k = ("新" if i >= OLD else "旧", "新" if j >= OLD else "旧")
        s, m = out.get(k, (0, 0))
        out[k] = (s + p, m + 2)
    return out


def paired(w1, w2):
    """两组的 B 相同、开局相同（同一个基准种子）：逐副（同一副牌的两个座位）比 A 的得分，标准误差按副算。只作描述。"""
    a, b = games(w1), games(w2)
    assert a.keys() == b.keys()
    deal = {}
    for (i, j, f, k), v in a.items():
        key = (i, j, k) if f == "1" else (j, i, k)
        deal[key] = deal.get(key, 0.0) + (b[(i, j, f, k)] - v) / 4
    xs = list(deal.values())
    n = len(xs)
    m = sum(xs) / n
    se = math.sqrt(sum((x - m) ** 2 for x in xs) / (n - 1) / n)
    same = sum(1 for k in a if a[k] == b[k]) / len(a)
    print(f"### {w2} 和 {w1} 逐副比（描述，不下结论）\n")
    print(f"{w2} − {w1}：{100 * m:+.2f} 个百分点，按副的标准误差 {100 * se:.2f}，"
          f"95% 区间 [{100 * (m - 1.96 * se):+.2f}, {100 * (m + 1.96 * se):+.2f}]；两组结果相同的局 {100 * same:.1f}%（{n} 副）\n")


def timing():
    """每种 AI 自己打自己（正式种子的第 0 段，640 局）的耗时，相对于同一个牌池里 3 个世界的推演。只作描述。"""
    path = DIR / "time.txt"
    if not path.exists():
        return
    rows = [line.split("\t") for line in path.read_text(encoding="utf-8").splitlines() if line.startswith("TIME\t")]
    base = {r[1]: float(r[3]) for r in rows if r[2] in ("q-look", "pfull-look")}
    print("### 耗时（描述，不下结论）：每种 AI 自己打自己 640 局\n")
    print("| 牌池 | AI | 秒 | 相对于 3 个世界的推演 |")
    print("|---|---|---|---|")
    for _, pool, ag, secs in rows:
        rel = f"{float(secs) / base[pool]:.2f}" if pool in base else ""
        print(f"| {pool} 套 | `{ag}` | {float(secs):.1f} | {rel} |")
    print()


def main():
    print("| 组 | A | B | 牌池 | A 胜 / 负 / 平 | A 的得分率 | Wilson 95% 区间 | 双侧 p | 耗时 |")
    print("|---|---|---|---|---|---|---|---|---|")
    tests, per = [], {}
    for w in WS:
        a, b, _, _, p16 = GROUPS[w]
        if not (DIR / f"{w}.txt").exists():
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
    for w1, w2 in PAIRS:
        if w1 in per and w2 in per:
            paired(w1, w2)
    timing()
    if per:
        print("### 每套牌（描述，不下结论）：这套牌出现的对局里 A 的得分率\n")
        ws = [w for w in WS if w in per]
        decks = []
        for w in sorted(ws, key=lambda w: not GROUPS[w][4]):
            for dk in per[w]:
                if dk not in decks:
                    decks.append(dk)
        print("| 牌组 | " + " | ".join(ws) + " |")
        print("|---|" + "---|" * len(ws))
        for dk in decks:
            print(f"| {dk} | " + " | ".join(f"{per[w][dk]:.1f}" if dk in per[w] else "" for w in ws) + " |")


if __name__ == "__main__":
    sys.exit(main())
