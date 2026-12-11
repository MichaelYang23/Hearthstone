"""小网络给候选计划打分：蒸馏和 PPO（只用 numpy）。在仓库根目录运行。

* `python3 -I scripts/netlearn.py distill 输出目录 数据前缀…`
  读 `lake exe rl teacher` 的输出，训练策略网络（预测每个候选计划在 8 个世界里的平均胜率）和价值网络
  （从决策前的局面预测这一方最后的得分），挑 `scale`（让 softmax(scale · 分) 最像老师的选择），
  存成 `输出目录/policy.tsv` 和 `输出目录/value.tsv`。
* `python3 -I scripts/netlearn.py ppo 输出目录 蒸馏目录 种子 迭代数 每次的局数 [rl 的参数…]`
  从蒸馏的网络开始做 PPO：每次迭代调 `lake exe rl self` 分 4 个进程打一批对局，再更新网络。
  后面的参数原样传给 `rl self`（比如 `pool=16 base=q-look models=q:文件`，十六套牌）；不给就和以前一样。
  每次迭代存一个检查点（只留最新的 `ckpt.npz`），被打断以后再运行同一个命令就接着跑，结果和一次跑完一样。
* `python3 -I scripts/netlearn.py expert 输出目录 当前网络.tsv 种子 数据前缀…`
  专家迭代的一轮：读 `lake exe rl expert`（网络加推演的老师自我对战）的输出，从当前网络接着训练，
  存成 `输出目录/policy.tsv`（见下面的「专家迭代」）。
* `python3 -I scripts/netlearn.py value 输出目录 起点网络.tsv|- 种子 数据前缀… [data=v|c|v+c]`
  价值网络（第 10 条）：读 `lake exe rl expert` 写的价值数据（`数据前缀.v.bin`、`.v.idx`：每个回合开始时轮到的一方的局面特征
  和这一方最后的得分），预测最后的得分；`-` 是从「只用原来的胜率模型」开始（最后一层是 0、`skip` 是 1），
  否则从给的网络接着训练。存成 `输出目录/value.tsv`（见下面的「价值网络」）；从 `-` 开始时没训练的起点也存成 `value-start.tsv`。
  `data=c` 改用反事实分支的数据（`rl expert … branch=1` 写的 `数据前缀.c.bin`、`.c.idx`：
  推演过的每个计划执行完、到自己下一个回合开始的局面和这个分支打到结束的得分）；`data=v+c` 两种都用。默认是 `v`。
* `python3 -I scripts/netlearn.py valrank 输出目录 种子 数据前缀…`
  价值网络（第 11 条）：只用反事实分支的数据（`数据前缀.c.bin`、`.c.idx`），网络是线性的（原来的胜率模型加一个线性修正，
  没有隐藏层），损失是交叉熵加上「同一个决策点里一赢一输的两个分支，赢的分更高」的成对损失（见下面的「价值网络：学谁高谁低」）。
  存成 `输出目录/value.tsv`。

网络：输入标准化以后，两个 64 个单元的隐藏层（ReLU），输出一个数，再加上 `skip` 乘最后一个输入（`lin`，原来的胜率模型的
对数几率）。最后一层初始是 0、`skip` 初始是 1，所以没训练的网络就是原来的胜率模型，网络学的是修正。系数存成文本：每个数存它的 64 位二进制表示，
Lean 读回来逐位相同（`Hearthstone/Net.lean` 的 `Mlp.load`）。
"""

import math
import os
import subprocess
import sys
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
RL = ROOT / ".lake" / "build" / "bin" / "rl"
HIDDEN = 64
PARTS = 4


# ---------- 数据 ----------

def _read_idx(p):
    """读一个 `.idx`：输入个数、`.bin` 的行数和每个决策点的那几列"""
    lines = Path(str(p) + ".idx").read_text(encoding="utf-8").splitlines()
    head = lines[0].split("\t")
    assert head[0] == "inputs", p
    d = int(head[1])
    n = len(lines) - 1
    m = dict(d=d, k=np.empty(n, np.int64), chosen=np.empty(n, np.int64), game=np.empty(n, np.int64),
             first=np.empty(n, np.int64), points=np.empty(n, np.float64))
    targets = []
    for i, line in enumerate(lines[1:]):
        f = line.split("\t")
        m["game"][i], m["first"][i], m["k"][i], m["chosen"][i] = int(f[0]), int(f[1]), int(f[2]), int(f[3])
        m["points"][i] = int(f[4])
        if f[5] != "-":
            t = np.array([float(x) for x in f[5].split(",")], dtype=np.float64)
            assert len(t) == m["k"][i], (p, i)
            targets.append(t)
    assert len(targets) in (0, n), p
    m["target"] = np.concatenate(targets) if targets else None
    m["rows"] = n + int(m["k"].sum())
    assert os.path.getsize(str(p) + ".bin") == 4 * d * m["rows"], p
    return m


def load(prefixes, val=None):
    """读若干个 `rl` 的输出。返回 dict：
    state (N, D)、cands (总候选数, D)、off (N + 1，第 i 个决策点的候选是 cands[off[i]:off[i+1]])、
    chosen、game、first、points（这一方的得分 0/1/2）、target（每个候选的目标，没有时是 None）、seg（每个候选属于第几个决策点）。
    给了 `val`（从对局编号的数组算出每个决策点是不是验证集的函数），就先按对局分好，返回 (训练集, 验证集) 两个 dict。
    `.bin` 用 `np.memmap` 一个文件一个文件地读，每个决策点只复制一次，内存的峰值约是数据的一倍"""
    metas = [_read_idx(p) for p in prefixes]
    d = metas[0]["d"]
    assert all(m["d"] == d for m in metas), prefixes
    has_t = metas[0]["target"] is not None
    assert all((m["target"] is not None) == has_t for m in metas), prefixes
    cat = {key: np.concatenate([m[key] for m in metas]) for key in ("k", "chosen", "game", "first", "points")}
    groups = [np.ones(len(cat["k"]), bool)] if val is None else [~val(cat["game"]), val(cat["game"])]
    outs = []
    for g in groups:
        idx = np.nonzero(g)[0]
        ks = cat["k"][idx]
        nc = int(ks.sum())
        out = dict(state=np.empty((len(idx), d), np.float32), cands=np.empty((nc, d), np.float32), k=ks,
                   off=np.concatenate([[0], np.cumsum(ks)]), chosen=cat["chosen"][idx], game=cat["game"][idx],
                   first=cat["first"][idx], points=cat["points"][idx], d=d)
        out["seg"] = np.repeat(np.arange(len(ks)), ks)
        out["target"] = np.empty(nc) if has_t else None
        outs.append(out)
    pos = [[0, 0] for _ in groups]
    base = 0
    for p, m in zip(prefixes, metas):
        k = m["k"]
        n = len(k)
        before = np.cumsum(k) - k  # 这个文件里每个决策点前面有几个候选
        mm = np.memmap(str(p) + ".bin", dtype="<f4", mode="r", shape=(m["rows"], d))
        for g, out, ps in zip(groups, outs, pos):
            sel = np.nonzero(g[base:base + n])[0]
            ks = k[sel]
            nc = int(ks.sum())
            # 第 i 个决策点的局面在第 i + before[i] 行，后面接着它的 k[i] 个候选
            out["state"][ps[0]:ps[0] + len(sel)] = mm[sel + before[sel]]
            ti = np.repeat(before[sel] - (np.cumsum(ks) - ks), ks) + np.arange(nc)  # 在这个文件的候选里的位置
            out["cands"][ps[1]:ps[1] + nc] = mm[ti + np.repeat(sel, ks) + 1]
            if has_t:
                out["target"][ps[1]:ps[1] + nc] = m["target"][ti]
            ps[0] += len(sel)
            ps[1] += nc
        del mm
        base += n
    return outs[0] if val is None else tuple(outs)


# ---------- 网络 ----------

class Mlp:
    def __init__(self, d, rng, mean, std):
        sizes = [d, HIDDEN, HIDDEN, 1]
        self.W = [rng.normal(0, math.sqrt(2 / a), (b, a)) for a, b in zip(sizes, sizes[1:])]
        self.W[-1][:] = 0
        self.b = [np.zeros(b) for b in sizes[1:]]
        self.skip = np.ones(1)
        self.mean, self.std = mean, std
        self.scale = 1.0

    def params(self):
        return self.W + self.b + [self.skip]

    def forward(self, x):
        h = (x - self.mean) / self.std
        cache = [h]
        n = len(self.W)
        for i in range(n):
            z = h @ self.W[i].T + self.b[i]
            h = np.maximum(z, 0) if i + 1 < n else z
            cache.append(h)
        lin = x[:, -1].astype(np.float64)
        cache.append(lin)
        return h[:, 0] + self.skip[0] * lin, cache

    def backward(self, cache, dout):
        """`dout` 是损失对输出的导数；返回和 params() 同样顺序的梯度"""
        n = len(self.W)
        gW, gb = [None] * n, [None] * n
        gskip = np.array([float(dout @ cache[-1])])
        g = dout[:, None]
        for i in reversed(range(n)):
            h = cache[i]
            gW[i] = g.T @ h
            gb[i] = g.sum(0)
            if i > 0:
                g = (g @ self.W[i]) * (cache[i] > 0)
        return gW + gb + [gskip]

    def save(self, path, d):
        def bits(a):
            return ",".join(str(int(v)) for v in np.asarray(a, dtype=np.float64).ravel().view(np.uint64))
        lines = [f"inputs\t{d}", f"mean\t{bits(self.mean)}", f"std\t{bits(self.std)}", f"scale\t{bits([self.scale])}",
                 f"skip\t{bits(self.skip)}"]
        for W, b in zip(self.W, self.b):
            lines.append(f"layer\t{W.shape[1]}\t{W.shape[0]}\t{bits(W)}\t{bits(b)}")
        Path(path).write_text("\n".join(lines) + "\n", encoding="utf-8")

    def state_dict(self):
        return {f"W{i}": w for i, w in enumerate(self.W)} | {f"b{i}": b for i, b in enumerate(self.b)} | \
            dict(mean=self.mean, std=self.std, scale=np.array([self.scale]), skip=self.skip)

    def load_state(self, sd):
        self.W = [sd[f"W{i}"] for i in range(len(self.W))]
        self.b = [sd[f"b{i}"] for i in range(len(self.b))]
        self.mean, self.std, self.scale = sd["mean"], sd["std"], float(sd["scale"][0])
        self.skip = np.array(sd["skip"], dtype=np.float64).copy()


class Adam:
    def __init__(self, params, lr):
        self.lr, self.t = lr, 0
        self.m = [np.zeros_like(p) for p in params]
        self.v = [np.zeros_like(p) for p in params]

    def step(self, params, grads, b1=0.9, b2=0.999, eps=1e-8):
        self.t += 1
        for p, g, m, v in zip(params, grads, self.m, self.v):
            m *= b1
            m += (1 - b1) * g
            v *= b2
            v += (1 - b2) * g * g
            p -= self.lr * (m / (1 - b1 ** self.t)) / (np.sqrt(v / (1 - b2 ** self.t)) + eps)


def sigmoid(z):
    return 1 / (1 + np.exp(-np.clip(z, -40, 40)))


def bce(z, t):
    """二元交叉熵（软标签），和它对 z 的导数"""
    p = sigmoid(z)
    loss = -(t * np.log(np.clip(p, 1e-12, 1)) + (1 - t) * np.log(np.clip(1 - p, 1e-12, 1)))
    return loss, p - t


def norm_stats(x, chunk=16384):
    """每一列的平均和标准差（和 `x.mean(0)`、`x.std(0)` 逐位相同：numpy 沿第 0 维是一行一行按顺序加的），
    分块算，不复制整个 `x`"""
    n = len(x)
    acc = np.zeros(x.shape[1], x.dtype)
    for s in range(0, n, chunk):
        acc = np.add.reduce(np.concatenate([acc[None], x[s:s + chunk]]), axis=0)
    mean = acc / n
    acc = np.zeros(x.shape[1], x.dtype)
    for s in range(0, n, chunk):
        c = x[s:s + chunk] - mean
        np.multiply(c, c, out=c)
        acc = np.add.reduce(np.concatenate([acc[None], c]), axis=0)
    std = np.sqrt(acc / n)
    std[std < 1e-6] = 1.0
    return mean, std


def fit_bce(net, x, t, xv, tv, rng, lr=1e-3, batch=2048, epochs=40, patience=4, log=print):
    """小批量训练，验证集上的损失 `patience` 轮不下降就停，留验证集上最好的系数"""
    opt = Adam(net.params(), lr)
    best, best_sd, bad = float("inf"), None, 0
    for ep in range(epochs):
        perm = rng.permutation(len(x))
        for s in range(0, len(x), batch):
            ix = perm[s:s + batch]
            z, cache = net.forward(x[ix])
            _, dz = bce(z, t[ix])
            grads = net.backward(cache, dz / len(ix))
            opt.step(net.params(), grads)
        zv, _ = net.forward(xv)
        lv = bce(zv, tv)[0].mean()
        log(f"  第 {ep + 1} 轮：验证集损失 {lv:.5f}")
        if lv < best - 1e-5:
            best, bad = lv, 0
            best_sd = {k: v.copy() for k, v in net.state_dict().items()}
        else:
            bad += 1
            if bad >= patience:
                break
    net.load_state(best_sd)
    return best


def seg_softmax(z, seg, n):
    """每个决策点内的 softmax"""
    mx = np.full(n, -np.inf)
    np.maximum.at(mx, seg, z)
    e = np.exp(z - mx[seg])
    tot = np.zeros(n)
    np.add.at(tot, seg, e)
    return e / tot[seg]


def seg_argmax_is(z, seg, off, chosen):
    """每个决策点里分最高的（第一个）是不是 `chosen`"""
    out = np.zeros(len(chosen), bool)
    for i in range(len(chosen)):
        out[i] = int(np.argmax(z[off[i]:off[i + 1]])) == chosen[i]
    return out


# ---------- 蒸馏 ----------

BETA, LAMBDA = 20.0, 1.0


def logit(t):
    t = np.clip(t, 1e-6, 1 - 1e-6)
    return np.log(t / (1 - t))


def regret(z, data):
    """每个决策点按 z 选分最高的（第一个），它的目标比这个决策点里最高的目标低多少（平均，百分点）"""
    off, t = data["off"], data["target"]
    r = [t[off[i]:off[i + 1]].max() - t[off[i] + int(np.argmax(z[off[i]:off[i + 1]]))] for i in range(len(off) - 1)]
    return 100 * float(np.mean(r))


def policy_loss(z, data, rows=None):
    """交叉熵（每个候选计划的平均胜率）加上 LAMBDA 乘决策点内的 listwise 交叉熵：
    老师的分布是 softmax(BETA · logit(目标))，网络的是 softmax(BETA · z)。
    第二项只看同一个决策点里的相对高低，最小值在 z = logit(目标) + 每个决策点一个常数。返回损失和对 z 的导数"""
    t = data["target"] if rows is None else data["target"][rows]
    seg = data["seg"] if rows is None else rows[1]
    n = seg.max() + 1 if len(seg) else 0
    lb, db = bce(z, t)
    q = seg_softmax(BETA * logit(t), seg, n)
    pz = seg_softmax(BETA * z, seg, n)
    ce = -(q * np.log(np.clip(pz, 1e-12, 1)))
    tot = np.zeros(n)
    np.add.at(tot, seg, ce)
    loss = lb.mean() + LAMBDA * tot.mean()
    dz = db / len(z) + LAMBDA * BETA * (pz - q) / n
    return loss, dz


def fit_policy(net, tr, va, rng, lr=1e-3, batch=200, epochs=40, patience=4, log=print):
    """按决策点分小批量；验证集上的损失 `patience` 轮不下降就停，留验证集上最好的系数"""
    opt = Adam(net.params(), lr)
    best, best_sd, bad = float("inf"), None, 0
    n = len(tr["k"])
    for ep in range(epochs):
        perm = rng.permutation(n)
        for s in range(0, n, batch):
            ix = np.sort(perm[s:s + batch])
            rows = np.concatenate([np.arange(tr["off"][i], tr["off"][i + 1]) for i in ix])
            lseg = np.repeat(np.arange(len(ix)), tr["k"][ix])
            z, cache = net.forward(tr["cands"][rows])
            _, dz = policy_loss(z, dict(target=tr["target"][rows], seg=lseg))
            opt.step(net.params(), net.backward(cache, dz))
        zv, _ = net.forward(va["cands"])
        lv = policy_loss(zv, va)[0]
        log(f"  第 {ep + 1} 轮：验证集损失 {lv:.5f}，遗憾 {regret(zv, va):.3f} 个百分点")
        if lv < best - 1e-5:
            best, bad = lv, 0
            best_sd = {k: v.copy() for k, v in net.state_dict().items()}
        else:
            bad += 1
            if bad >= patience:
                break
    net.load_state(best_sd)
    return best


def load_tsv(path):
    """读 `Mlp.save` 存的系数（逐位相同），返回 (网络, 输入个数)"""
    def arr(v):
        return np.array([int(x) for x in v.split(",")], dtype=np.uint64).view(np.float64).copy()
    net = Mlp.__new__(Mlp)
    net.W, net.b = [], []
    d = None
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        f = line.split("\t")
        if f[0] == "inputs":
            d = int(f[1])
        elif f[0] in ("mean", "std", "skip"):
            setattr(net, f[0], arr(f[1]))
        elif f[0] == "scale":
            net.scale = float(arr(f[1])[0])
        elif f[0] == "layer":
            net.W.append(arr(f[3]).reshape(int(f[2]), int(f[1])))
            net.b.append(arr(f[4]))
    return net, d


def forward_chunks(net, x, chunk=65536):
    """`net.forward(x)[0]`，分块算，省内存"""
    return np.concatenate([net.forward(x[s:s + chunk])[0] for s in range(0, len(x), chunk)])


def distill(outdir, prefixes):
    log_lines = []

    def log(s):
        print(s, flush=True)
        log_lines.append(s)

    rng = np.random.default_rng(20261213)
    tr, va = load(prefixes, val=lambda game: game % 10 == 9)
    d = tr["d"]
    log(f"决策点：训练 {len(tr['k'])}，验证 {len(va['k'])}；候选计划：训练 {len(tr['cands'])}，验证 {len(va['cands'])}；输入 {d} 个")
    mean, std = norm_stats(tr["cands"])
    pol = Mlp(d, rng, mean, std)
    log(f"策略网络（预测每个候选计划的平均胜率，加上决策点内的 listwise 损失，BETA = {BETA}，LAMBDA = {LAMBDA}）：")
    lp = fit_policy(pol, tr, va, rng, log=log)
    zv, _ = pol.forward(va["cands"])
    lin = va["cands"][:, -1].astype(np.float64)
    log(f"验证集损失：网络 {lp:.5f}，只用原来的胜率模型 {policy_loss(lin, va)[0]:.5f}")
    agree = seg_argmax_is(zv, va["seg"], va["off"], va["chosen"]).mean()
    agree_lin = seg_argmax_is(lin, va["seg"], va["off"], va["chosen"]).mean()
    log(f"验证集上和老师选得一样的比例：网络 {agree:.3f}，只用原来的胜率模型 {agree_lin:.3f}")
    log(f"验证集上的遗憾（选的计划的目标比最好的低多少）：网络 {regret(zv, va):.3f}，只用原来的胜率模型 {regret(lin, va):.3f}，"
        f"随机选 {100 * float(np.mean([va['target'][va['off'][i]:va['off'][i + 1]].max() - va['target'][va['off'][i]:va['off'][i + 1]].mean() for i in range(len(va['k']))])):.3f} 个百分点")
    # scale：让 softmax(scale · 分) 下老师的选择最可能（验证集）
    n = len(va["k"])
    best = None
    for s in np.exp(np.linspace(np.log(1), np.log(300), 80)):
        p = seg_softmax(s * zv, va["seg"], n)
        ll = np.log(np.clip(p[va["off"][:-1] + va["chosen"]], 1e-12, 1)).mean()
        if best is None or ll > best[1]:
            best = (s, ll)
    pol.scale = float(best[0])
    log(f"scale = {pol.scale:.3f}（老师的选择的平均对数概率 {best[1]:.4f}；均匀分布是 {-np.log(va['k']).mean():.4f}）")
    # 价值网络：决策前的局面 → 这一方最后的得分
    smean, sstd = norm_stats(tr["state"])
    val_net = Mlp(d, rng, smean, sstd)
    log("价值网络（预测这一方最后的得分）：")
    lv = fit_bce(val_net, tr["state"], tr["points"] / 2, va["state"], va["points"] / 2, rng, log=log)
    log(f"价值网络的验证集损失 {lv:.5f}")
    out = Path(outdir)
    out.mkdir(parents=True, exist_ok=True)
    pol.save(out / "policy.tsv", d)
    val_net.save(out / "value.tsv", d)
    np.savez(out / "distill.npz", **{"p_" + k: v for k, v in pol.state_dict().items()},
             **{"v_" + k: v for k, v in val_net.state_dict().items()})
    (out / "distill-log.txt").write_text("\n".join(log_lines) + "\n", encoding="utf-8")


# ---------- 专家迭代 ----------
#
# 老师是网络加推演（`Net.lean` 的 `expertPlan`）：网络按 softmax(scale · 分) 不放回地抽 k 个计划，推演它们，选推演的平均最高的。
# 记下的目标只有推演过的计划有（其他是 NaN）。训练的目标是 Gumbel AlphaZero（Danihelka 等 2022）的「补全的 Q」：
#   π'(i) ∝ exp(scale · 分(i) + BETA · logit(Q(i)))，
# 推演过的计划的 Q 是推演的平均胜率；没推演的计划的 Q 是推演过的那几个按网络的概率加权的平均（v_mix，这里没有价值网络）。
# 也就是网络原来的概率乘上推演给的权重 exp(BETA · logit(Q))（BETA 和蒸馏的 listwise 一样是 20）：
# 没推演的计划之间的相对高低保持网络原来的样子，不会因为没被抽到就被压低。
# 损失是 π' 和网络的 softmax(scale · 分) 的交叉熵（每个决策点一个），从当前网络接着训练，scale、输入的均值和标准差不变；
# 按决策点分小批量，验证集（局号模 10 余 9）上的损失 EI_PATIENCE 轮不下降就停，留验证集上最好的系数
# （包括没训练的当前网络：训练没让验证集变好，就原样留着）。

EI_LR, EI_EPOCHS, EI_PATIENCE, EI_BATCH = 3e-4, 20, 3, 200


def expert_target(a, t, seg, n):
    """补全的 Q 给出的目标分布 π'。`a` 是 scale · 当前网络的分，`t` 是推演的平均胜率（没推演的是 NaN）"""
    vis = ~np.isnan(t)
    p = seg_softmax(a, seg, n)
    num, den = np.zeros(n), np.zeros(n)
    np.add.at(num, seg[vis], p[vis] * t[vis])
    np.add.at(den, seg[vis], p[vis])
    assert (den > 0).all()
    q = np.where(vis, t, (num / den)[seg])
    return seg_softmax(a + BETA * logit(q), seg, n)


def expert_loss(z, scale, tgt, seg, n):
    """每个决策点 π' 和 softmax(scale · z) 的交叉熵的平均，和它对 z 的导数"""
    pz = seg_softmax(scale * z, seg, n)
    tot = np.zeros(n)
    np.add.at(tot, seg, -(tgt * np.log(np.clip(pz, 1e-12, 1))))
    return tot.mean(), scale * (pz - tgt) / n


def expert(outdir, cur_path, seed, prefixes):
    log_lines = []

    def log(s):
        print(s, flush=True)
        log_lines.append(s)

    t0 = time.time()
    rng = np.random.default_rng(seed)
    net, d = load_tsv(cur_path)
    tr, va = load(prefixes, val=lambda game: game % 10 == 9)
    assert tr["d"] == d, (tr["d"], d)
    for data in (tr, va):
        n = len(data["k"])
        data["vis"] = np.bincount(data["seg"], weights=~np.isnan(data["target"]), minlength=n)
        data["pi"] = expert_target(net.scale * forward_chunks(net, data["cands"]), data["target"], data["seg"], n)
    log(f"决策点：训练 {len(tr['k'])}，验证 {len(va['k'])}；候选计划：训练 {len(tr['cands'])}，验证 {len(va['cands'])}；"
        f"每个决策点平均 {tr['k'].mean():.2f} 个候选、推演 {tr['vis'].mean():.2f} 个；输入 {d} 个；scale = {net.scale:.3f}")

    def check(tag):
        zv = forward_chunks(net, va["cands"])
        lv = expert_loss(zv, net.scale, va["pi"], va["seg"], len(va["k"]))[0]
        agree = seg_argmax_is(zv, va["seg"], va["off"], va["chosen"]).mean()
        log(f"  {tag}：验证集损失 {lv:.5f}，网络分最高的就是老师选的比例 {agree:.4f}")
        return lv

    best = check("训练前")
    best_sd, bad = {k: v.copy() for k, v in net.state_dict().items()}, 0
    opt = Adam(net.params(), EI_LR)
    n = len(tr["k"])
    for ep in range(EI_EPOCHS):
        perm = rng.permutation(n)
        for s in range(0, n, EI_BATCH):
            ix = np.sort(perm[s:s + EI_BATCH])
            rows = np.concatenate([np.arange(tr["off"][i], tr["off"][i + 1]) for i in ix])
            lseg = np.repeat(np.arange(len(ix)), tr["k"][ix])
            z, cache = net.forward(tr["cands"][rows])
            _, dz = expert_loss(z, net.scale, tr["pi"][rows], lseg, len(ix))
            opt.step(net.params(), net.backward(cache, dz))
        lv = check(f"第 {ep + 1} 轮")
        if lv < best - 1e-5:
            best, bad = lv, 0
            best_sd = {k: v.copy() for k, v in net.state_dict().items()}
        else:
            bad += 1
            if bad >= EI_PATIENCE:
                break
    net.load_state(best_sd)
    check("留下的网络")
    out = Path(outdir)
    out.mkdir(parents=True, exist_ok=True)
    net.save(out / "policy.tsv", d)
    log(f"用时 {time.time() - t0:.0f} 秒")
    (out / "expert-log.txt").write_text("\n".join(log_lines) + "\n", encoding="utf-8")


# ---------- 价值网络（第 10 条） ----------
#
# 推演最后的打分（`Net.lean` 的 `rolloutEval`）从原来的线性胜率模型换成价值网络：输入是「轮到自己、还没动」的局面的特征，
# 输出加上 skip 乘 lin 以后过 sigmoid，是这一方最后赢的概率。训练数据是自我对战里每个回合开始的局面和这一方最后的得分
# （赢 1、平 1/2、输 0），损失是二元交叉熵。超参数和第 4 条蒸馏时的价值网络（`fit_bce`）一样：Adam，学习率 1e-3，
# 每批 2048 个局面，最多 40 遍，验证集（局号模 10 余 9）上的损失 4 遍不下降就停。和专家迭代一样，留验证集上最好的系数，
# 包括没训练的起点：训练没让验证集变好，就原样留着。从 `-` 开始时输入的均值和标准差从训练集算，接着训练时不变。

VAL_LR, VAL_EPOCHS, VAL_PATIENCE, VAL_BATCH = 1e-3, 40, 4, 2048


def value(outdir, start, seed, prefixes, kind="v"):
    log_lines = []

    def log(s):
        print(s, flush=True)
        log_lines.append(s)

    t0 = time.time()
    rng = np.random.default_rng(seed)
    kinds = kind.split("+")
    assert kinds and all(k in ("v", "c") for k in kinds), kind
    log(f"数据：{'、'.join({'v': '回合开始的局面（.v）', 'c': '反事实分支（.c）'}[k] for k in kinds)}")
    tr, va = load([f"{p}.{k}" for p in prefixes for k in kinds], val=lambda game: game % 10 == 9)
    d = tr["d"]
    assert len(tr["cands"]) == 0 and len(va["cands"]) == 0
    if start == "-":
        net = Mlp(d, rng, *norm_stats(tr["state"]))
        log(f"起点：只用原来的胜率模型（输入的均值和标准差从训练集算）")
    else:
        net, d0 = load_tsv(start)
        assert d0 == d, (d0, d)
        log(f"起点：{start}")
    t, tv = tr["points"] / 2, va["points"] / 2
    log(f"局面：训练 {len(t)}（{len(np.unique(tr['game']))} 局），验证 {len(tv)}（{len(np.unique(va['game']))} 局）；"
        f"输入 {d} 个；训练集里这一方最后的平均得分 {t.mean():.4f}")
    log(f"  只用原来的胜率模型：验证集损失 {bce(va['state'][:, -1].astype(np.float64), tv)[0].mean():.5f}")

    def check(tag):
        lv = float(bce(forward_chunks(net, va["state"]), tv)[0].mean())
        log(f"  {tag}：验证集损失 {lv:.5f}")
        return lv

    best = check("训练前")
    out = Path(outdir)
    out.mkdir(parents=True, exist_ok=True)
    if start == "-":
        # 没训练的起点也存一份：推演最后的打分就是原来的线性模型，只是换到自己的回合开始以后打分
        net.save(out / "value-start.tsv", d)
    best_sd, bad = {k: v.copy() for k, v in net.state_dict().items()}, 0
    opt = Adam(net.params(), VAL_LR)
    n = len(t)
    for ep in range(VAL_EPOCHS):
        perm = rng.permutation(n)
        for s in range(0, n, VAL_BATCH):
            ix = np.sort(perm[s:s + VAL_BATCH])
            z, cache = net.forward(tr["state"][ix])
            _, dz = bce(z, t[ix])
            opt.step(net.params(), net.backward(cache, dz / len(ix)))
        lv = check(f"第 {ep + 1} 遍")
        if lv < best - 1e-5:
            best, bad = lv, 0
            best_sd = {k: v.copy() for k, v in net.state_dict().items()}
        else:
            bad += 1
            if bad >= VAL_PATIENCE:
                break
    net.load_state(best_sd)
    check("留下的网络")
    net.save(out / "value.tsv", d)
    log(f"用时 {time.time() - t0:.0f} 秒")
    (out / "value-log.txt").write_text("\n".join(log_lines) + "\n", encoding="utf-8")


# ---------- 价值网络：学谁高谁低（第 11 条） ----------
#
# 第 10 条只用交叉熵训练价值网络：预测得准了，给同一个决策点的几个计划排高低却不比线性模型准。
# 推演只用价值网络比较同一个决策点的几个计划，所以这里直接学这个：同一个决策点（同一个文件、同一局、同一个决策点编号）
# 里两个分支一赢一输（得分不同）时，成对损失是 log(1 + exp(-(z_赢 - z_输)))（Bradley–Terry）。
# 只用成对损失时分数的高低对了，概率却不准（开发时验证集的交叉熵比线性模型还差）；推演里分出胜负的世界用真实的 0 或 1，
# 和网络估的概率放在一起平均，所以再加上交叉熵（权重 1 比 1）。
# 网络是线性的：z = skip · lin + w · (标准化的输入) + b，w 和 b 从 0 开始。开发时两个 64 单元的隐藏层排得不比线性的好、
# 过拟合得多（训练局和验证局差得多）。
# 每一步一批 VR_PAIRS 对加一批 VR_ROWS 个分支（行按一个打乱的顺序轮流取），一遍是所有训练的对各一次；
# 验证集（局号模 10 余 9）上的成对损失加交叉熵 VAL_PATIENCE 遍不下降就停，留最好的系数。

VR_PAIRS, VR_ROWS = 1024, 2048


def _read_c(p):
    """读一个 `.c.idx`、`.c.bin`：输入个数、每个分支的（局号、得分、决策点编号）和特征"""
    lines = Path(str(p) + ".c.idx").read_text(encoding="utf-8").splitlines()
    head = lines[0].split("\t")
    assert head[0] == "inputs", p
    d = int(head[1])
    a = np.array([[int(f[0]), int(f[4]), int(f[7])] for f in (ln.split("\t") for ln in lines[1:])], np.int64).reshape(-1, 3)
    assert os.path.getsize(str(p) + ".c.bin") == 4 * d * len(a), p
    x = np.fromfile(str(p) + ".c.bin", dtype="<f4").reshape(len(a), d)
    return d, a, x


def win_pairs(key, pts):
    """`key` 相同的行里得分不同的有序对 (i, j)，pts[i] > pts[j]；返回 (i, j) 和得分不全一样的组数"""
    order = np.lexsort((np.arange(len(key)), key))
    k = key[order]
    starts = np.flatnonzero(np.r_[True, k[1:] != k[:-1]])
    ends = np.r_[starts[1:], len(k)]
    pi, pj, differ = [], [], 0
    for s, e in zip(starts, ends):
        rows = order[s:e]
        p = pts[rows]
        if len(rows) < 2 or p.min() == p.max():
            continue
        differ += 1
        for u in rows:
            for v in rows:
                if pts[u] > pts[v]:
                    pi.append(u)
                    pj.append(v)
    return np.array(pi, np.int64), np.array(pj, np.int64), differ, len(starts)


def pair_loss(z, pi, pj):
    """成对损失的平均，和它对 z 的导数"""
    dz = z[pi] - z[pj]
    g = -sigmoid(-dz) / len(pi)
    grad = np.zeros(len(z))
    np.add.at(grad, pi, g)
    np.add.at(grad, pj, -g)
    return float(np.logaddexp(0, -dz).mean()), grad


def concordance(z, pi, pj):
    dz = z[pi] - z[pj]
    return float(np.where(dz > 0, 1.0, np.where(dz < 0, 0.0, 0.5)).mean())


def valrank(outdir, seed, prefixes):
    log_lines = []

    def log(s):
        print(s, flush=True)
        log_lines.append(s)

    t0 = time.time()
    rng = np.random.default_rng(seed)
    parts = [_read_c(p) for p in prefixes]
    d = parts[0][0]
    assert all(q[0] == d for q in parts), prefixes
    a = np.concatenate([q[1] for q in parts])
    x = np.concatenate([q[2] for q in parts])
    fid = np.repeat(np.arange(len(prefixes)), [len(q[1]) for q in parts])
    del parts
    game, pts, dec = a.T
    # 决策点：同一个文件、同一局、同一个决策点编号
    key = (fid * 10_000_000 + game) * 10_000 + dec
    pi, pj, differ, ndec = win_pairs(key, pts)
    val = game % 10 == 9
    tr_rows = np.flatnonzero(~val)
    tr_pairs, va_pairs = np.flatnonzero(~val[pi]), np.flatnonzero(val[pi])
    t = pts / 2
    log(f"数据：反事实分支（.c），{len(prefixes)} 个文件")
    log(f"分支：训练 {len(tr_rows)}（{len(np.unique(key[~val] // 10_000))} 局），验证 {int(val.sum())}（{len(np.unique(key[val] // 10_000))} 局）；"
        f"输入 {d} 个；决策点 {ndec} 个，分支的结果不全一样的 {differ} 个；一赢一输的对：训练 {len(tr_pairs)}，验证 {len(va_pairs)}")
    net = Mlp(d, rng, *norm_stats(x[tr_rows]))
    net.W, net.b = [np.zeros((1, d))], [np.zeros(1)]
    vrows = np.flatnonzero(val)
    vpi, vpj = pi[va_pairs], pj[va_pairs]

    def check(tag):
        z = forward_chunks(net, x)
        lb = float(bce(z[vrows], t[vrows])[0].mean())
        lp = pair_loss(z, vpi, vpj)[0]
        log(f"  {tag}：验证集的交叉熵 {lb:.5f}，成对损失 {lp:.5f}，一赢一输时赢的分更高 {100 * concordance(z, vpi, vpj):.2f}%")
        return lb + lp

    best = check("训练前（就是原来的胜率模型）")
    best_sd, bad = {k: v.copy() for k, v in net.state_dict().items()}, 0
    opt = Adam(net.params(), VAL_LR)
    rperm, rpos = rng.permutation(tr_rows), 0
    for ep in range(VAL_EPOCHS):
        pperm = rng.permutation(tr_pairs)
        for s in range(0, len(pperm), VR_PAIRS):
            ix = pperm[s:s + VR_PAIRS]
            if rpos + VR_ROWS > len(rperm):
                rperm, rpos = rng.permutation(tr_rows), 0
            ir = rperm[rpos:rpos + VR_ROWS]
            rpos += VR_ROWS
            # 这一批要算的行：成对的两边和交叉熵的行
            rows, inv = np.unique(np.concatenate([pi[ix], pj[ix], ir]), return_inverse=True)
            z, cache = net.forward(x[rows])
            k = len(ix)
            _, gp = pair_loss(z, inv[:k], inv[k:2 * k])
            _, db = bce(z[inv[2 * k:]], t[ir])
            np.add.at(gp, inv[2 * k:], db / len(ir))
            opt.step(net.params(), net.backward(cache, gp))
        lv = check(f"第 {ep + 1} 遍")
        if lv < best - 1e-6:
            best, bad = lv, 0
            best_sd = {k: v.copy() for k, v in net.state_dict().items()}
        else:
            bad += 1
            if bad >= VAL_PATIENCE:
                break
    net.load_state(best_sd)
    check("留下的网络")
    log(f"  skip {net.skip[0]:.4f}，偏置 {net.b[0][0]:+.4f}，修正的系数（标准化的输入上）的范数 {np.linalg.norm(net.W[0]):.4f}")
    out = Path(outdir)
    out.mkdir(parents=True, exist_ok=True)
    net.save(out / "value.tsv", d)
    log(f"用时 {time.time() - t0:.0f} 秒")
    (out / "value-log.txt").write_text("\n".join(log_lines) + "\n", encoding="utf-8")


# ---------- PPO ----------

CLIP, ENT, LAM, EPOCHS, MINI, LR, VLR = 0.2, 0.01, 0.95, 4, 256, 3e-4, 1e-3


def advantages(data, v):
    """GAE（γ = 1）：同一局同一方的决策点按顺序，最后一个接这一方的得分（0、1/2、1）"""
    n = len(v)
    adv = np.zeros(n)
    keys = data["game"] * 2 + data["first"]
    order = {}
    for i, k in enumerate(keys):
        order.setdefault(k, []).append(i)
    for k, ix in order.items():
        r = data["points"][ix[-1]] / 2
        a = 0.0
        nxt = r
        for i in reversed(ix):
            delta = nxt - v[i]
            a = delta + LAM * a
            adv[i] = a
            nxt = v[i]
    return adv, adv + v


def ppo_update(pol, val_net, popt, vopt, data, rng):
    n = len(data["k"])
    seg, off, chosen = data["seg"], data["off"], data["chosen"]
    z_old, _ = pol.forward(data["cands"])
    p_old = seg_softmax(pol.scale * z_old, seg, n)
    logp_old = np.log(np.clip(p_old[off[:-1] + chosen], 1e-12, 1))
    v, _ = val_net.forward(data["state"])
    adv, ret = advantages(data, sigmoid(v))
    ret = np.clip(ret, 0, 1)
    advn = (adv - adv.mean()) / (adv.std() + 1e-8)
    stats = dict(clip=[], kl=[], ent=[], vloss=[])
    for _ in range(EPOCHS):
        perm = rng.permutation(n)
        for s in range(0, n, MINI):
            ix = np.sort(perm[s:s + MINI])
            rows = np.concatenate([np.arange(off[i], off[i + 1]) for i in ix])
            ks = data["k"][ix]
            lseg = np.repeat(np.arange(len(ix)), ks)
            loff = np.concatenate([[0], np.cumsum(ks)])
            f, cache = pol.forward(data["cands"][rows])
            zz = pol.scale * f
            p = seg_softmax(zz, lseg, len(ix))
            pc = p[loff[:-1] + chosen[ix]]
            logp = np.log(np.clip(pc, 1e-12, 1))
            ratio = np.exp(logp - logp_old[ix])
            a = advn[ix]
            unclipped = (ratio * a <= np.clip(ratio, 1 - CLIP, 1 + CLIP) * a) | ((ratio > 1 - CLIP) & (ratio < 1 + CLIP))
            # 损失 = −mean(min(r A, clip(r) A)) − ENT · mean(H)
            dlogp = np.where(unclipped, -ratio * a, 0.0) / len(ix)
            onehot = np.zeros(len(rows))
            onehot[loff[:-1] + chosen[ix]] = 1
            dz = dlogp[lseg] * (onehot - p)
            logpi = np.log(np.clip(p, 1e-12, 1))
            H = np.zeros(len(ix))
            np.add.at(H, lseg, -p * logpi)
            dz += ENT / len(ix) * p * (logpi + H[lseg])
            grads = pol.backward(cache, dz * pol.scale)
            dscale = float((dz * f).sum())
            popt.step(pol.params(), grads)
            # scale 用对数参数化，学习率同样
            pol.scale = float(np.exp(np.log(pol.scale) - LR * 10 * dscale * pol.scale))
            stats["clip"].append(float((~unclipped).mean()))
            stats["kl"].append(float((logp_old[ix] - logp).mean()))
            stats["ent"].append(float(H.mean()))
            vz, vc = val_net.forward(data["state"][ix])
            vl, dv = bce(vz, ret[ix])
            vopt.step(val_net.params(), val_net.backward(vc, dv / len(ix)))
            stats["vloss"].append(float(vl.mean()))
    return {k: float(np.mean(x)) for k, x in stats.items()}


def ppo(outdir, distdir, seed, iters, games, extra=()):
    out = Path(outdir)
    out.mkdir(parents=True, exist_ok=True)
    tmp = out / "tmp"
    tmp.mkdir(exist_ok=True)
    sd = np.load(Path(distdir) / "distill.npz")
    d = len(sd["p_mean"])
    rng = np.random.default_rng(seed)
    pol = Mlp(d, rng, sd["p_mean"], sd["p_std"])
    pol.load_state({k[2:]: v for k, v in sd.items() if k.startswith("p_")})
    val_net = Mlp(d, rng, sd["v_mean"], sd["v_std"])
    val_net.load_state({k[2:]: v for k, v in sd.items() if k.startswith("v_")})
    popt, vopt = Adam(pol.params(), LR), Adam(val_net.params(), VLR)
    init_path = Path(distdir) / "policy.tsv"
    # 对局按 n² 局一块（n 是牌组数，见 Rl.lean）
    block = 256 if "pool=16" in extra else 64
    start = 0
    log_lines = ["迭代\t决策点\t对init的得分率\tclip\tkl\t熵\t价值损失\tscale\t秒"]
    # 检查点只留最新的一个（ckpt.npz，可以提交进 git）；日志也存在里面，接着跑时从它重写日志文件
    ckpt = out / "ckpt.npz"
    if ckpt.exists():
        ck = np.load(ckpt)
        start = int(ck["it"][0]) + 1
        pol.load_state({k[2:]: v for k, v in ck.items() if k.startswith("p_")})
        val_net.load_state({k[2:]: v for k, v in ck.items() if k.startswith("v_")})
        for opt, pre in ((popt, "pa_"), (vopt, "va_")):
            opt.t = int(ck[pre + "t"][0])
            opt.m = [ck[f"{pre}m{i}"].copy() for i in range(len(opt.m))]
            opt.v = [ck[f"{pre}v{i}"].copy() for i in range(len(opt.v))]
        log_lines = [str(x) for x in ck["log"]]
        print(f"从第 {start} 次迭代接着跑", flush=True)
    logf = out / "ppo-log.tsv"
    logf.write_text("\n".join(log_lines) + "\n", encoding="utf-8")
    for it in range(start, iters):
        t0 = time.time()
        rng = np.random.default_rng([seed, it])
        cur = tmp / "cur.tsv"
        pol.save(cur, d)
        procs = []
        for k in range(PARTS):
            pre = tmp / f"it{it}-p{k}"
            procs.append(subprocess.Popen([str(RL), "self", str(seed * 100000 + it), str(games), f"part={k}/{PARTS}",
                                           f"out={pre}", f"nets=cur:{cur},init:{init_path}", *extra],
                                          stdout=subprocess.DEVNULL))
        for p in procs:
            if p.wait() != 0:
                raise SystemExit(f"rl self 失败（第 {it} 次迭代）")
        prefixes = [tmp / f"it{it}-p{k}" for k in range(PARTS)]
        data = load(prefixes)
        # 对 init 的那些局（第 t / n² 块模 3 不是 0）：cur 的得分率
        odd = (data["game"] // block) % 3 != 0
        per_game = {}
        for g_, pts in zip(data["game"][odd], data["points"][odd]):
            per_game[g_] = pts
        vs_init = np.mean(list(per_game.values())) / 2 if per_game else float("nan")
        st = ppo_update(pol, val_net, popt, vopt, data, rng)
        for p in prefixes:
            for ext in (".bin", ".idx"):
                Path(str(p) + ext).unlink()
        line = (f"{it}\t{len(data['k'])}\t{vs_init:.4f}\t{st['clip']:.3f}\t{st['kl']:.4f}\t{st['ent']:.3f}\t"
                f"{st['vloss']:.4f}\t{pol.scale:.3f}\t{time.time() - t0:.0f}")
        log_lines.append(line)
        ck = {"p_" + k: v for k, v in pol.state_dict().items()} | {"v_" + k: v for k, v in val_net.state_dict().items()}
        for opt, pre in ((popt, "pa_"), (vopt, "va_")):
            ck[pre + "t"] = np.array([opt.t])
            ck |= {f"{pre}m{i}": m for i, m in enumerate(opt.m)} | {f"{pre}v{i}": v for i, v in enumerate(opt.v)}
        ck["it"] = np.array([it])
        ck["log"] = np.array(log_lines)
        np.savez(out / "ckpt.tmp.npz", **ck)
        os.replace(out / "ckpt.tmp.npz", ckpt)
        logf.write_text("\n".join(log_lines) + "\n", encoding="utf-8")
        print(line, flush=True)
    pol.save(out / "policy.tsv", d)
    val_net.save(out / "value.tsv", d)


def main():
    if len(sys.argv) >= 4 and sys.argv[1] == "distill":
        distill(sys.argv[2], sys.argv[3:])
    elif len(sys.argv) >= 6 and sys.argv[1] == "expert":
        expert(sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5:])
    elif len(sys.argv) >= 6 and sys.argv[1] == "value":
        rest = [a for a in sys.argv[5:] if not a.startswith("data=")]
        kind = ([a[5:] for a in sys.argv[5:] if a.startswith("data=")] or ["v"])[-1]
        value(sys.argv[2], sys.argv[3], int(sys.argv[4]), rest, kind)
    elif len(sys.argv) >= 5 and sys.argv[1] == "valrank":
        valrank(sys.argv[2], int(sys.argv[3]), sys.argv[4:])
    elif len(sys.argv) >= 7 and sys.argv[1] == "ppo":
        ppo(sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), sys.argv[7:])
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
