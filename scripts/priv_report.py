"""汇总「用特权信息造训练标签」和审计的预注册实验（`data/bench/PREREG-priv.md`）。

用法：`python3 -I scripts/priv_report.py`（在仓库根目录运行）。

1. 读 `data/learn/priv/p-<种子>.txt` 里 `PRIV` 开头的行（测试集上和真实结果比的对数损失、猜对的比例），
   按预注册的规则挑往后看的回合数 `h*`：特权老师的两种 `h` 里，三个种子的对数损失平均更低的那个；
2. 检查每个种子重新学的每套牌的系数（`p-S.full.tsv`）和第 1 代（`g1-S.full.tsv`）完全一样（同一批对局）；
3. 读 `data/bench/priv/` 里 `BENCH` 开头的一行：A1、A2 各一局 Wilson 区间；F1、F2 每个种子的得分率，
   各种子之间的 t 区间（自由度 2），并检查对局用的是 `h*` 的系数；四组一起做 Holm 校正。
统计的函数和 `scripts/paired_report.py` 一样（从那里读进来）。
"""

import importlib.util
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
_spec = importlib.util.spec_from_file_location("paired_report", ROOT / "scripts" / "paired_report.py")
pr = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(pr)

BENCH_SEED, N, CAP = "20261210", "40", "89"
SEEDS = [5401, 5402, 5403]
HS = [2, 4]


def read_bench(path):
    spec = ""
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("系数："):
            spec = line[len("系数："):]
        if line.startswith("BENCH\t"):
            f = line.split("\t")
            assert f[3] == BENCH_SEED and f[4] == N and f[5] == CAP, (path, f[3:6])
            return f[1], f[2], int(f[6]), int(f[7]), int(f[8]), spec
    raise SystemExit(f"{path} 里没有 BENCH 一行")


def read_priv(path):
    """`PRIV 名字 对数损失 猜对 结果的对数损失 结果的猜对` → {名字: (对数损失, 猜对)}，加上 "结果" """
    res = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("PRIV\t"):
            f = line.split("\t")
            res[f[1]] = (float(f[2]), float(f[3]))
            res["结果"] = (float(f[4]), float(f[5]))
    return res


def same_models(s):
    a = ROOT / "data" / "models" / f"p-{s}.full.tsv"
    b = ROOT / "data" / "models" / f"g1-{s}.full.tsv"
    if not a.exists() or not b.exists():
        return None
    return a.read_bytes() == b.read_bytes()


def main():
    # 1. 离线的比较，挑 h*
    print("### 离线：成对的数据的测试集上和真实结果比（对数损失 / 结果不一样的对里猜对的比例）\n")
    names = ["结果"] + [f"{t}{h}" for h in HS for t in ("priv", "obs")]
    print("| 训练种子 | " + " | ".join(names) + " |")
    print("|---|" + "---|" * len(names))
    offline = {}
    for s in SEEDS:
        p = ROOT / "data" / "learn" / "priv" / f"p-{s}.txt"
        if not p.exists():
            print(f"| {s} | （还没跑） |" + " |" * (len(names) - 1))
            continue
        offline[s] = read_priv(p)
        print(f"| {s} | " + " | ".join(f"{offline[s][n][0]:.3f} / {offline[s][n][1]:.3f}" for n in names) + " |")
    print()
    hstar = None
    if len(offline) == len(SEEDS):
        means = {h: sum(offline[s][f"priv{h}"][0] for s in SEEDS) / len(SEEDS) for h in HS}
        hstar = min(HS, key=lambda h: means[h])
        print("特权老师的平均对数损失：" + "，".join(f"h = {h}：{means[h]:.4f}" for h in HS) + f"。按预注册的规则 h* = {hstar}。\n")
    for s in SEEDS:
        eq = same_models(s)
        if eq is not None:
            print(f"- 种子 {s}：重新学的每套牌的系数和第 1 代 {'完全一样' if eq else '**不一样**'}")
    print()
    tests = []
    # 2. 审计：各一局
    for fam, desc in (("A1", "fgreedy 对 greedy（贪心的随机数泄漏）"),
                      ("A2", "value-look:1:1 对 value-search（不偷看 对 偷看）")):
        path = ROOT / "data" / "bench" / "priv" / f"{fam}.txt"
        print(f"### {fam}：{desc}\n")
        if not path.exists():
            print("（还没跑）\n")
            continue
        a, b, w, l, d, _ = read_bench(path)
        m = w + l + d
        p = (w + d / 2) / m
        lo, hi = pr.wilson(p, m)
        z = (p - 0.5) / math.sqrt(0.25 / m)
        pval = math.erfc(abs(z) / math.sqrt(2))
        print(f"`{a}` 对 `{b}`：{w} / {l} / {d}，A 的得分率 {100 * p:.1f}%，Wilson 95% 区间 [{100 * lo:.1f}, {100 * hi:.1f}]，"
              f"z = {z:.2f}，双侧 p = {pval:.3g}\n")
        tests.append((fam, pval, lo, hi, True))
    # 3. 特权标签：各种子
    for fam, desc in (("F1", "特权标签 对 同一个种子的第 1 代"), ("F2", "特权老师 对 公开老师（同一个 h）")):
        print(f"### {fam}：{desc}\n")
        print("| 训练种子 | A | B | 系数 | A 胜 / 负 / 平 | A 的得分率 | Wilson 95% 区间 |")
        print("|---|---|---|---|---|---|---|")
        ps = []
        tw = tl = td = 0
        for s in SEEDS:
            path = ROOT / "data" / "bench" / "priv" / f"{fam}-{s}.txt"
            if not path.exists():
                print(f"| {s} | （还没跑） | | | | | |")
                continue
            a, b, w, l, d, spec = read_bench(path)
            if hstar is not None:
                assert f"p-{s}.priv{hstar}.tsv" in spec, (path, spec, hstar)
            m = w + l + d
            p = (w + d / 2) / m
            lo, hi = pr.wilson(p, m)
            ps.append(p)
            tw, tl, td = tw + w, tl + l, td + d
            print(f"| {s} | `{a}` | `{b}` | `{spec}` | {w} / {l} / {d} | {100 * p:.1f}% | [{100 * lo:.1f}, {100 * hi:.1f}] |")
        print()
        k = len(ps)
        if k < 2:
            print("种子不到两个，不做汇总。\n")
            continue
        mean = sum(ps) / k
        sd = math.sqrt(sum((x - mean) ** 2 for x in ps) / (k - 1))
        se = sd / math.sqrt(k)
        tc = pr.t_crit(k - 1)
        t = (mean - 0.5) / se if se > 0 else math.inf
        pval = pr.t_sf2(t, k - 1) if se > 0 else 0.0
        m = tw + tl + td
        pp = (tw + td / 2) / m
        plo, phi = pr.wilson(pp, m)
        print(f"- {k} 个种子的平均 {100 * mean:.2f}%，标准差 {100 * sd:.2f} 个百分点；"
              f"t 区间（自由度 {k - 1}，t = {tc:.3f}）[{100 * (mean - tc * se):.2f}, {100 * (mean + tc * se):.2f}]；"
              f"t = {t:.2f}，双侧 p = {pval:.3g}")
        print(f"- 对照：把 {m} 局合在一起的 Wilson 区间 [{100 * plo:.2f}, {100 * phi:.2f}]（没有算训练种子之间的差别）\n")
        tests.append((fam, pval, mean - tc * se, mean + tc * se, k == len(SEEDS)))
    if tests:
        print("### Holm（A1、A2、F1、F2，α = 0.05）\n")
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


if __name__ == "__main__":
    sys.exit(main())
