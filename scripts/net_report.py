"""汇总「小网络给候选计划打分」的预注册实验（`data/bench/PREREG-net.md`）。

用法：`python3 -I scripts/net_report.py`（在仓库根目录运行）。
读 `data/bench/net/N1.txt`、`N2.txt`、`N3.txt` 里 `BENCH` 开头的一行：每组一次 Wilson 区间，p 值用正态近似（双侧），
三组一起做 Holm 校正（α = 0.05）；每套牌的得分率和耗时只作描述。统计的函数和 `scripts/paired_report.py` 一样。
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

BENCH_SEED, N, CAP = "20261216", "80", "89"
GROUPS = {"N1": ("dst-pfull-look", "pfull-look"), "N2": ("dst-pfull-look", "pfull-look:12:8"),
          "N3": ("ppo-pfull-look", "dst-pfull-look")}
WS = list(GROUPS)


def read(path):
    t = path.read_text(encoding="utf-8")
    for line in t.splitlines():
        if line.startswith("BENCH\t"):
            f = line.split("\t")
            assert f[3] == BENCH_SEED and f[4] == N and f[5] == CAP, (path, f[3:6])
            secs = re.search(r"耗时 (\d+) 秒", t)
            a = dict(re.findall(r"-- A 用(\S+)：([\d.]+)%", t))
            b = dict(re.findall(r"-- B 用(\S+)：A ([\d.]+)%", t))
            decks = {d: (float(a[d]) + float(b[d])) / 2 for d in a if d in b}
            return f[1], f[2], int(f[6]), int(f[7]), int(f[8]), int(secs.group(1)) if secs else None, decks
    raise SystemExit(f"{path} 里没有 BENCH 一行")


def main():
    print("| 组 | A | B | A 胜 / 负 / 平 | A 的得分率 | Wilson 95% 区间 | 双侧 p | 耗时 |")
    print("|---|---|---|---|---|---|---|---|")
    tests, per = [], {}
    for w in WS:
        path = ROOT / "data" / "bench" / "net" / f"{w}.txt"
        if not path.exists():
            print(f"| {w} | （还没跑） | | | | | | |")
            continue
        a, b, wi, lo_, d, secs, decks = read(path)
        assert (a, b) == GROUPS[w], (a, b)
        m = wi + lo_ + d
        p = (wi + d / 2) / m
        lo, hi = pr.wilson(p, m)
        z = (p - 0.5) / math.sqrt(1 / (4 * m))
        pval = math.erfc(abs(z) / math.sqrt(2))
        tests.append((w, pval, lo, hi))
        per[w] = decks
        print(f"| {w} | `{a}` | `{b}` | {wi} / {lo_} / {d} | {100 * p:.1f}% | [{100 * lo:.1f}, {100 * hi:.1f}] | {pval:.3g} | {secs} 秒 |")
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
    if per:
        print("### 每套牌（描述，不下结论）：这套牌出现的对局里 A 的得分率\n")
        ws = [w for w in WS if w in per]
        decks = list(per[ws[0]])
        print("| 牌组 | " + " | ".join(ws) + " |")
        print("|---|" + "---|" * len(ws))
        for dk in decks:
            print(f"| {dk} | " + " | ".join(f"{per[w][dk]:.1f}" for w in ws) + " |")


if __name__ == "__main__":
    sys.exit(main())
