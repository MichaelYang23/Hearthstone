"""汇总「推演的评估也跟着学（价值网络）」的预注册实验（`data/bench/PREREG-value-net.md`）。

用法：`python3 -I scripts/value_net_report.py`（在仓库根目录运行）。
读 `data/bench/value-net/H1.txt` 到 `H3.txt`、`D1.txt` 里 `BENCH` 开头的一行：每组一次 Wilson 区间，p 值用正态近似（双侧），
H1 到 H3 一起做 Holm 校正（α = 0.05），D1 只作描述。只作描述的还有：两个价值网络的训练记录
（`data/nets/val-out/value-log.txt`、`data/nets/val-cf/value-log.txt`）、反事实分支上排得对不对（`rank.txt`）、
每套牌的得分率，以及 H1、H2、D1 两两逐副比（B 相同、开局相同；读 `parts/` 里的 GAME 行）。
从 `scripts/expert_iter_report.py` 改来。
"""

import importlib.util
import math
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIR = ROOT / "data" / "bench" / "value-net"
_spec = importlib.util.spec_from_file_location("paired_report", ROOT / "scripts" / "paired_report.py")
pr = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(pr)

CAP = "89"
# 组：A、B、每一格每种先后手的局数、基准种子、是不是十六套牌
_S = "20261234"
GROUPS = {"H1": ("ei3-q-look:12:8:4:vcf", "ei3-q-look:12:8:4", "20", _S, True),
          "H2": ("ei3-q-look:12:8:4:vout", "ei3-q-look:12:8:4", "20", _S, True),
          "H3": ("ei3-q-look:12:8:4:vcf", "ei3-q-look:12:8:4:vout", "20", _S, True),
          "D1": ("ei3-q-look:12:8:4:v0", "ei3-q-look:12:8:4", "20", _S, True)}
# 做检验的组（一起做 Holm 校正）；其他只作描述
TESTED = ["H1", "H2", "H3"]
# 逐副比的组（B 相同、开局相同）：打印「后一组 − 前一组」
PAIRS = [("H2", "H1"), ("D1", "H1"), ("D1", "H2")]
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
        print("### Holm（α = 0.05，只算 H1 到 H3）\n")
        stop = False
        for r, (name, pval, lo, hi) in enumerate(sorted(tests, key=lambda x: x[1])):
            thr = 0.05 / (len(tests) - r)
            sig = (not stop) and pval < thr
            stop = stop or not sig
            direction = "" if not sig else ("，A 更好" if lo > 0.5 else "，A 更差" if hi < 0.5 else "")
            note = "" if len(tests) == len(TESTED) else "（还没跑完）"
            print(f"- {name}：p = {pval:.3g}，门槛 {thr:.4f}，{'显著' + direction if sig else '不显著'}{note}")
        print()
    logs = [("只用输赢（val-out）", ROOT / "data" / "nets" / "val-out" / "value-log.txt"),
            ("反事实分支（val-cf）", ROOT / "data" / "nets" / "val-cf" / "value-log.txt")]
    if any(p.exists() for _, p in logs):
        print("### 两个价值网络的训练（描述）\n")
        for tag, p in logs:
            if p.exists():
                lines = [x.strip() for x in p.read_text(encoding="utf-8").splitlines()]
                keep = [x for x in lines if x.startswith(("局面", "只用原来的胜率模型", "训练前", "留下的网络", "用时"))]
                n_ep = sum(1 for x in lines if x.startswith("第 "))
                print(f"- {tag}（训练了 {n_ep} 遍）：" + "；".join(keep))
        print()
    rank = DIR / "rank.txt"
    if rank.exists():
        print("### 反事实分支上排得对不对（描述）：同一个决策点里两个分支一赢一输时，给赢的那个打分更高的比例\n")
        print(rank.read_text(encoding="utf-8"))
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
