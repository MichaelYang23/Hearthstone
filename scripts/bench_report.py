"""按 data/bench/PREREG.md 的判断规则汇总预注册的基准。

读 data/bench/R<编号>-*.txt 里 `lake exe bench` 输出的 BENCH 行，输出一张 Markdown 表：
每组的得分率、Wilson 95% 区间、单侧 p 值（正态近似，方差取最大的 1/4），
H1–H4 用 Holm 方法（α = 0.05），剥削者用 logit 尺度上的差 L。用法：python3 scripts/bench_report.py
"""
import glob
import math
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALPHA = 0.05


def load():
    runs = {}
    for path in sorted(glob.glob(os.path.join(ROOT, "data", "bench", "R*-*.txt"))):
        tag = os.path.basename(path).split("-")[0]
        for line in open(path, encoding="utf-8"):
            f = line.rstrip("\n").split("\t")
            if f[0] == "BENCH":
                a, b, seed, n, cap, w, l, d = f[1], f[2], f[3], int(f[4]), int(f[5]), int(f[6]), int(f[7]), int(f[8])
                m = w + l + d
                runs[tag] = dict(a=a, b=b, seed=seed, n=n, cap=cap, w=w, l=l, d=d, m=m,
                                 p=(w + d / 2) / m, lo=float(f[10]) / 100, hi=float(f[11]) / 100)
    return runs


def one_sided_p(r):
    z = (r["p"] - 0.5) / math.sqrt(0.25 / r["m"])
    return z, 0.5 * math.erfc(z / math.sqrt(2))


def fmt_p(p):
    return "< 1e-15" if p < 1e-15 else f"{p:.2g}"


def eq_p(p):
    return "p < 1e-15" if p < 1e-15 else f"p = {p:.2g}"


def logit(p):
    return math.log(p / (1 - p))


def main():
    runs = load()
    print("| 编号 | A | B | 局数 | A 胜 / 负 / 平 | A 的得分率 | Wilson 95% 区间 | z | 单侧 p |")
    print("|---|---|---|---|---|---|---|---|---|")
    for tag in sorted(runs, key=lambda t: int(t[1:])):
        r = runs[tag]
        z, p = one_sided_p(r)
        print(f"| {tag} | `{r['a']}` | `{r['b']}` | {r['m']} | {r['w']} / {r['l']} / {r['d']} | "
              f"{100 * r['p']:.1f}% | [{100 * r['lo']:.1f}, {100 * r['hi']:.1f}] | {z:.2f} | {fmt_p(p)} |")
    for r in runs.values():
        assert r["seed"] == "20261208" and r["n"] == 80 and r["cap"] == 89, r

    hs = [t for t in ["R1", "R2", "R3", "R4"] if t in runs]
    if hs:
        print("\nHolm（H1–H4，α = 0.05）：")
        ps = sorted((one_sided_p(runs[t])[1], t) for t in hs)
        k = len(ps)
        going = True
        for i, (p, t) in enumerate(ps):
            thr = ALPHA / (k - i)
            going = going and p <= thr
            print(f"- {t}：{eq_p(p)}，门槛 {thr:.4f}，{'显著' if going else '不显著'}")
        if len(hs) < 4:
            print("（还没跑完四组，Holm 的门槛按已有的组数算，不是最终结果）")

    if all(t in runs for t in ["R1", "R6", "R7"]):
        p1, p6, p7 = runs["R1"]["p"], runs["R6"]["p"], runs["R7"]["p"]
        L = logit(p6) - (logit(p7) - logit(p1))
        se = math.sqrt(sum(1 / (runs[t]["m"] * runs[t]["p"] * (1 - runs[t]["p"])) for t in ["R1", "R6", "R7"]))
        pred = 1 / (1 + math.exp(-(logit(p7) - logit(p1))))
        print("\n剥削者：")
        print(f"- R6 的 Wilson 下界 {100 * runs['R6']['lo']:.1f}%："
              f"{'pfull-look 能被这个剥削者打败' if runs['R6']['lo'] > 0.5 else '没有显著地打败 pfull-look'}")
        print(f"- 按水平可以传递预测的「剥削者对 pfull-look」：{100 * pred:.1f}%，实际 {100 * p6:.1f}%")
        print(f"- L = {L:.3f}，95% 区间 [{L - 1.96 * se:.3f}, {L + 1.96 * se:.3f}]："
              f"{'学到了专门针对 pfull-look 的东西' if L - 1.96 * se > 0 else '没有显著地专门针对 pfull-look'}")


if __name__ == "__main__":
    main()
