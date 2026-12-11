"""反事实分支数据上，几种打分给同一个决策点的计划排得对不对（「推演的评估也跟着学」的描述性检查，
`data/bench/PREREG-value-net.md`）。

用法：`python3 -I scripts/value_net_rank.py 数据前缀… -- 名字=网络.tsv …`（在仓库根目录运行；名字 `lin` 不给文件，
是原来的线性胜率模型，也就是输入的最后一个数）。读 `rl expert … branch=1` 写的 `数据前缀.c.idx`、`.c.bin`。

同一个决策点（同一个文件、同一局、同一个决策点编号）里两个分支一赢一输时，看打分是不是给赢的那个分支的局面（自己的下一个回合开始）更高的分；
一样高算半个。报这个比例和它的标准误差（把每一对当成独立的，偏小），分「验证集的局」（局号模 10 余 9，
价值网络训练时没用过）和全部的局。另外报老师选的计划在这些对里赢的比例。
"""

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import netlearn as nl  # noqa: E402


def main():
    if "--" not in sys.argv:
        raise SystemExit(__doc__)
    i = sys.argv.index("--")
    prefixes, evs = sys.argv[1:i], sys.argv[i + 1:]
    nets = {}
    for e in evs:
        name, _, path = e.partition("=")
        nets[name] = nl.load_tsv(path) if path else None
    cols, scores = [], {name: [] for name in nets}
    fids = []
    for fi, p in enumerate(prefixes):
        lines = Path(p + ".c.idx").read_text(encoding="utf-8").splitlines()
        head = lines[0].split("\t")
        assert head[0] == "inputs", p
        d = int(head[1])
        rows = [ln.split("\t") for ln in lines[1:]]
        # 局号、得分、决策点编号、推演过的计划里的第几个、是不是老师选的
        cols.append(np.array([[int(r[0]), int(r[4]), int(r[7]), int(r[8]), int(r[9])] for r in rows], np.int64).reshape(-1, 5))
        fids.append(np.full(len(rows), fi, np.int64))
        x = np.memmap(p + ".c.bin", dtype="<f4", mode="r", shape=(len(rows), d))
        for name, net in nets.items():
            if net is None:
                scores[name].append(np.asarray(x[:, -1], np.float64))
            else:
                assert net[1] == d, (p, net[1], d)
                scores[name].append(nl.forward_chunks(net[0], x))
        del x
    a = np.concatenate(cols)
    game, pts, dec, plan, chosen = a.T
    # 几份数据（比如两个种子造的）的局号会重复，所以决策点按文件分开
    fid = np.concatenate(fids)
    sc = {name: np.concatenate(v) for name, v in scores.items()}
    sc["老师选的"] = chosen.astype(np.float64)
    order = np.lexsort((plan, dec, game, fid))
    game, pts, dec, fid = game[order], pts[order], dec[order], fid[order]
    sc = {k: v[order] for k, v in sc.items()}
    new = np.r_[True, (fid[1:] != fid[:-1]) | (game[1:] != game[:-1]) | (dec[1:] != dec[:-1])]
    starts = np.flatnonzero(new)
    ends = np.r_[starts[1:], len(game)]
    pi, pj = [], []
    differ = 0
    for s, e in zip(starts, ends):
        if e - s < 2 or pts[s:e].min() == pts[s:e].max():
            continue
        differ += 1
        for u in range(s, e):
            for v in range(s, e):
                if pts[u] > pts[v]:
                    pi.append(u)
                    pj.append(v)
    pi, pj = np.array(pi, np.int64), np.array(pj, np.int64)
    val = game[pi] % 10 == 9
    print(f"分支 {len(game)} 个，有分支的决策点 {len(starts)} 个，其中分支的结果不全一样的 {differ} 个（{100 * differ / len(starts):.1f}%）；"
          f"一赢一输的对 {len(pi)} 个，验证集的局里 {int(val.sum())} 个\n")
    print("| 打分 | 验证集的局 | 全部的局 |")
    print("|---|---|---|")
    for name, z in sc.items():
        def conc(m):
            dz = z[pi[m]] - z[pj[m]]
            c = np.where(dz > 0, 1.0, np.where(dz < 0, 0.0, 0.5))
            return 100 * c.mean(), 100 * c.std() / np.sqrt(len(c))
        cv, sv = conc(val)
        ca, sa = conc(np.ones(len(pi), bool))
        print(f"| {name} | {cv:.2f}%（±{sv:.2f}） | {ca:.2f}%（±{sa:.2f}） |")


if __name__ == "__main__":
    main()
