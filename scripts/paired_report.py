"""汇总「把成对学习做完整」的预注册实验（`data/bench/PREREG-paired.md`）。

用法：`python3 -I scripts/paired_report.py`（在仓库根目录运行）。

读 `data/bench/paired/E<k>-<种子>.txt` 里 `BENCH` 开头的一行，按预注册的规则输出：
每组（E1、E2、E3）每个训练种子的得分率和 Wilson 区间；各种子得分率的平均、标准差、
t 区间（自由度 = 种子数 − 1，包含训练种子之间的差别）和 t 检验的 p 值；三组一起做 Holm 校正。
另外检查种子 5401 重新学出来的每套牌的系数和 `ValueModels.lean` 的 `pairedFull` 是否完全一样。
"""

import math
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BENCH_SEED, N, CAP = "20261209", "40", "89"
FAMILIES = {
    "E1": ("第 1 代（每套牌）对 mvalue-look", [5401, 5402, 5403, 5404, 5405], "greater"),
    "E2": ("按对手分开 对 每套牌（同一个种子）", [5401, 5402, 5403, 5404, 5405], "two-sided"),
    "E3": ("第 2 代 对 第 1 代（同一条线）", [5401, 5402, 5403], "two-sided"),
}


def wilson(p, m, z=1.96):
    c = (p + z * z / (2 * m)) / (1 + z * z / m)
    h = z * math.sqrt(p * (1 - p) / m + z * z / (4 * m * m)) / (1 + z * z / m)
    return c - h, c + h


def betacf(a, b, x):
    """不完全 Beta 函数的连分式（Numerical Recipes 6.4）"""
    qab, qap, qam = a + b, a + 1, a - 1
    c, d = 1.0, 1 - qab * x / qap
    d = 1 / (d if abs(d) > 1e-300 else 1e-300)
    h = d
    for m in range(1, 300):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1 + aa * d
        d = 1 / (d if abs(d) > 1e-300 else 1e-300)
        c = 1 + aa / c
        c = c if abs(c) > 1e-300 else 1e-300
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1 + aa * d
        d = 1 / (d if abs(d) > 1e-300 else 1e-300)
        c = 1 + aa / c
        c = c if abs(c) > 1e-300 else 1e-300
        de = d * c
        h *= de
        if abs(de - 1) < 1e-15:
            break
    return h


def betainc(a, b, x):
    """正则化的不完全 Beta 函数 I_x(a, b)"""
    if x <= 0:
        return 0.0
    if x >= 1:
        return 1.0
    lb = math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b) + a * math.log(x) + b * math.log(1 - x)
    if x < (a + 1) / (a + b + 2):
        return math.exp(lb) * betacf(a, b, x) / a
    return 1 - math.exp(lb) * betacf(b, a, 1 - x) / b


def t_sf2(t, df):
    """双侧 p 值 P(|T| ≥ |t|)"""
    return betainc(df / 2, 0.5, df / (df + t * t))


def t_crit(df, q=0.975):
    lo, hi = 0.0, 100.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if 1 - t_sf2(mid, df) / 2 < q:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def read_bench(path):
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("BENCH\t"):
            f = line.split("\t")
            assert f[3] == BENCH_SEED and f[4] == N and f[5] == CAP, (path, f[3:6])
            w, l, d = int(f[6]), int(f[7]), int(f[8])
            return f[1], f[2], w, l, d
    raise SystemExit(f"{path} 里没有 BENCH 一行")


def models_equal():
    """种子 5401 重新学的每套牌的系数（全部特征）和 `pairedFull` 是否一样"""
    f = ROOT / "data" / "models" / "g1-5401.full.tsv"
    if not f.exists():
        return None
    src = (ROOT / "Hearthstone" / "ValueModels.lean").read_text(encoding="utf-8")
    blk = src[src.index("def pairedFull"):]
    blk = blk[: blk.index("\n\n")]
    want = {d: (e.replace(" ", ""), s.replace(" ", "")) for d, e, s in
            re.findall(r'\("([^"]+)", \{ atEnd := #\[([^\]]*)\], atStart := #\[([^\]]*)\] \}\)', blk)}
    got = {}
    for line in f.read_text(encoding="utf-8").splitlines():
        p = line.split("\t")
        if p[0] == "B":
            got[p[1]] = (p[2], p[3])
    return want == got and len(want) == 8


def main():
    rows, tests = [], []
    for fam, (desc, seeds, alt) in FAMILIES.items():
        ps = []
        print(f"### {fam}：{desc}\n")
        print("| 训练种子 | A | B | A 胜 / 负 / 平 | A 的得分率 | Wilson 95% 区间 |")
        print("|---|---|---|---|---|---|")
        tw = tl = td = 0
        for s in seeds:
            path = ROOT / "data" / "bench" / "paired" / f"{fam}-{s}.txt"
            if not path.exists():
                print(f"| {s} | （还没跑） | | | | |")
                continue
            a, b, w, l, d = read_bench(path)
            m = w + l + d
            p = (w + d / 2) / m
            lo, hi = wilson(p, m)
            ps.append(p)
            tw, tl, td = tw + w, tl + l, td + d
            print(f"| {s} | `{a}` | `{b}` | {w} / {l} / {d} | {100 * p:.1f}% | [{100 * lo:.1f}, {100 * hi:.1f}] |")
        print()
        k = len(ps)
        if k < 2:
            print("种子不到两个，不做汇总。\n")
            continue
        mean = sum(ps) / k
        sd = math.sqrt(sum((x - mean) ** 2 for x in ps) / (k - 1))
        se = sd / math.sqrt(k)
        tc = t_crit(k - 1)
        t = (mean - 0.5) / se if se > 0 else math.inf
        p2 = t_sf2(t, k - 1) if se > 0 else 0.0
        pval = (p2 / 2 if t > 0 else 1 - p2 / 2) if alt == "greater" else p2
        m = tw + tl + td
        pp = (tw + td / 2) / m
        plo, phi = wilson(pp, m)
        print(f"- {k} 个种子的平均 {100 * mean:.2f}%，标准差 {100 * sd:.2f} 个百分点；"
              f"t 区间（自由度 {k - 1}，t = {tc:.3f}）[{100 * (mean - tc * se):.2f}, {100 * (mean + tc * se):.2f}]；"
              f"t = {t:.2f}，{'单侧' if alt == 'greater' else '双侧'} p = {pval:.3g}")
        print(f"- 对照：把 {m} 局合在一起的 Wilson 区间 [{100 * plo:.2f}, {100 * phi:.2f}]（没有算训练种子之间的差别）\n")
        tests.append((fam, pval, mean - tc * se, mean + tc * se, k == len(seeds)))
    if tests:
        print("### Holm（E1、E2、E3，α = 0.05）\n")
        order = sorted(tests, key=lambda x: x[1])
        stop = False
        for r, (fam, pval, lo, hi, full) in enumerate(order):
            thr = 0.05 / (len(order) - r)
            sig = (not stop) and pval < thr
            if not sig:
                stop = True
            note = "" if full else "（种子还没跑完）"
            direction = "" if not sig else ("，A 更好" if lo > 0.5 else "，A 更差" if hi < 0.5 else "")
            print(f"- {fam}：p = {pval:.3g}，门槛 {thr:.4f}，{'显著' + direction if sig else '不显著'}{note}")
        print()
    eq = models_equal()
    if eq is not None:
        print(f"种子 5401 重新学的系数和 `pairedFull` {'完全一样' if eq else '**不一样**'}")


if __name__ == "__main__":
    sys.exit(main())
