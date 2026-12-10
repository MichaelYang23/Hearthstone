"""汇总「搜索当老师（专家迭代）」的预注册实验（`data/bench/PREREG-expert-iter.md`）。

用法：`python3 -I scripts/expert_iter_report.py`（在仓库根目录运行）。
读 `data/bench/expert-iter/G1.txt` 到 `G10.txt` 里 `BENCH` 开头的一行：每组一次 Wilson 区间，p 值用正态近似（双侧），
G1 到 G4 一起做 Holm 校正（α = 0.05），G5 到 G10 只作描述。只作描述的还有：一轮一轮对 `q-look` 的得分率、
每轮训练的记录（`data/nets/eiR/expert-log.txt`）、每套牌的得分率，以及 G3 和 G5、G4 和 G8 逐副比
（B 相同、开局相同；读 `parts/` 里的 GAME 行）。从 `scripts/net_look_report.py` 改来。
"""

import importlib.util
import math
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIR = ROOT / "data" / "bench" / "expert-iter"
_spec = importlib.util.spec_from_file_location("paired_report", ROOT / "scripts" / "paired_report.py")
pr = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(pr)

CAP = "89"
# 组：A、B、每一格每种先后手的局数、基准种子、是不是十六套牌
_S = "20261232"
GROUPS = {"G1": ("ei3-q-look:12:8:4", "p16bppo-q-look:12:8:4", "20", _S, True),
          "G2": ("ei3-q-look", "p16bppo-q-look", "20", _S, True),
          "G3": ("ei3-q-look", "q-look", "20", _S, True),
          "G4": ("ei3-q-look:12:8:4", "q-look", "20", _S, True),
          "G5": ("p16bppo-q-look", "q-look", "20", _S, True),
          "G6": ("ei1-q-look", "q-look", "20", _S, True),
          "G7": ("ei2-q-look", "q-look", "20", _S, True),
          "G8": ("p16bppo-q-look:12:8:4", "q-look", "20", _S, True),
          "G9": ("ei1-q-look:12:8:4", "q-look", "20", _S, True),
          "G10": ("ei2-q-look:12:8:4", "q-look", "20", _S, True)}
# 做检验的组（一起做 Holm 校正）；其他只作描述
TESTED = ["G1", "G2", "G3", "G4"]
# 一轮一轮对 q-look：网络自己、网络加推演（第 0 轮是 p16b-ppo）
TREND = [("网络自己", ["G5", "G6", "G7", "G3"]), ("网络加推演（k = 4）", ["G8", "G9", "G10", "G4"])]
# 逐副比的两组（B 相同、开局相同）：打印「后一组 − 前一组」
PAIRS = [("G5", "G3"), ("G8", "G4")]
WS = list(GROUPS)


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


def main():
    print("| 组 | A | B | 牌池 | A 胜 / 负 / 平 | A 的得分率 | Wilson 95% 区间 | 双侧 p | 耗时 |")
    print("|---|---|---|---|---|---|---|---|---|")
    tests, per, rates = [], {}, {}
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
        if w in TESTED:
            tests.append((w, pval, lo, hi))
        per[w] = decks
        rates[w] = p
        print(f"| {w} | `{a}` | `{b}` | {16 if p16 else 8} 套 | {wi} / {lo_} / {d} | {100 * p:.1f}% | "
              f"[{100 * lo:.1f}, {100 * hi:.1f}] | {pval:.3g} | {secs} 秒 |")
    print()
    if tests:
        print("### Holm（α = 0.05，只算 G1 到 G4）\n")
        stop = False
        for r, (name, pval, lo, hi) in enumerate(sorted(tests, key=lambda x: x[1])):
            thr = 0.05 / (len(tests) - r)
            sig = (not stop) and pval < thr
            stop = stop or not sig
            direction = "" if not sig else ("，A 更好" if lo > 0.5 else "，A 更差" if hi < 0.5 else "")
            note = "" if len(tests) == len(TESTED) else "（还没跑完）"
            print(f"- {name}：p = {pval:.3g}，门槛 {thr:.4f}，{'显著' + direction if sig else '不显著'}{note}")
        print()
    if per:
        print("### 一轮一轮对 `q-look` 的得分率（描述，不下结论；第 0 轮是 p16b-ppo）\n")
        print("| | 第 0 轮 | 第 1 轮 | 第 2 轮 | 第 3 轮 |")
        print("|---|---|---|---|---|")
        for tag, ws in TREND:
            cells = []
            for w in ws:
                if w in rates:
                    cells.append(f"{100 * rates[w]:.1f}%（{w}）")
                else:
                    cells.append(f"（{w} 还没跑）")
            print(f"| {tag} | " + " | ".join(cells) + " |")
        print()
    logs = [(r, ROOT / "data" / "nets" / f"ei{r}" / "expert-log.txt") for r in (1, 2, 3)]
    if any(p.exists() for _, p in logs):
        print("### 每轮的训练（描述）\n")
        for r, p in logs:
            if p.exists():
                lines = p.read_text(encoding="utf-8").splitlines()
                keep = [lines[0]] + [x.strip() for x in lines if x.strip().startswith(("训练前", "留下的网络", "用时"))]
                n_ep = sum(1 for x in lines if x.strip().startswith("第 "))
                print(f"- 第 {r} 轮（训练了 {n_ep} 轮）：" + "；".join(keep))
        print()
    for w1, w2 in PAIRS:
        if w1 in per and w2 in per:
            paired(w1, w2)
    if per:
        print("### 每套牌（描述，不下结论）：这套牌出现的对局里 A 的得分率\n")
        ws = [w for w in WS if w in per and w in TESTED]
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
