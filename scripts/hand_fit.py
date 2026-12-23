"""对手手牌的推断值多少信息（第 18 条，探索性）。用法：hand_fit.py 数据目录 组（1、2、3）

数据是 `lake exe hands` 写的（scripts/run_hand.sh collect）。每个回合结束时，对手手里的每张牌是一次「猜是哪张」：
均匀猜（按没亮出来的张数）是基准；条件 logit 把「回合初、回合末打得出来却没打、打了能多几分」「加进这一回合打出的牌里、
整回合搜索能多几分」这些证据按留在手里的回合累加；换牌：起手留下的牌费用都不超过 3。
每一格三局，前两局训练，第三局检验；系数没有用到 AI 里。需要 numpy。"""
import sys, glob, numpy as np
D, gset = sys.argv[1], sys.argv[2]
NC = 24; KN = 4
EB = [-10**9, 0, 1, 5, 10, 15, 20, 30, 10**9]; NB = 8
TB = [1, 4, 8, 15, 25, 10**9]; NT = 5
binof = lambda g: np.searchsorted(EB, g, side='right') - 1
iE, iS, iT = 0, KN*NB, 2*KN*NB
iX = iT + KN*NT; NF = iX + 6
names = [f'end k{k} b{b}' for k in range(KN) for b in range(NB)] + [f'startonly k{k} b{b}' for k in range(KN) for b in range(NB)] + [f'turn k{k} b{b}' for k in range(KN) for b in range(NT)] + ['open cost>3','sat end','sat turn','sat start','sat end spell','sat turn spell']
decks = {}
def parse(files):
    games = {}
    for f in files:
        for ln in open(f):
            p = ln.rstrip('\n').split('\t')
            if p[0] == 'DECK':
                i = int(p[1])
                if i not in decks:
                    cs = [x.rsplit(',', 3) for x in p[3].split(';')]
                    decks[i] = (p[2], [c[0] for c in cs], np.array([int(c[1]) for c in cs]), np.array([int(c[2]) for c in cs]))
            elif p[0] == 'H':
                i, j, af, k, t, fm = map(int, p[1:7])
                per = [x.split(',') for x in p[12].split(';')]
                a = np.array([[np.nan if v == 'x' else float(v) for v in x] for x in per])
                hand = [tuple(map(int, x.split(','))) for x in p[13].split(';')] if len(p) > 13 and p[13] else []
                games.setdefault((i, j, af, k, fm), []).append((t, i if af == fm else j, a[:, 0], a[:, 1], a[:, 2], a[:, 3], hand))
    return games
def feats(deck, g0, g1, gt):
    kind = decks[deck][3]; n = len(kind)
    F = np.zeros((n, NF), np.float32); E = np.zeros((n, NF), np.float32)   # F 全部，E 只有回合末的（回合中间才来的牌）
    r = np.where(~np.isnan(g1))[0]; E[r, iE + kind[r]*NB + binof(g1[r])] = 1
    F[:] = E
    r = np.where(np.isnan(g1) & ~np.isnan(g0))[0]; F[r, iS + kind[r]*NB + binof(g0[r])] = 1
    r = np.where(~np.isnan(gt) & (gt >= 1))[0]; F[r, iT + kind[r]*NT + np.searchsorted(TB, gt[r], side='right') - 1] = 1
    return F, E
def build(games):
    X, off, y, meta = [], [], [], []
    for key, rows in games.items():
        rows.sort(key=lambda r: r[0]); deck = rows[0][1]; cost, kind = decks[deck][2], decks[deck][3]; n = len(cost)
        fe = [feats(deck, *r[3:6]) for r in rows]
        C = np.concatenate([np.zeros((1, n, NF), np.float32), np.cumsum([f for f, _ in fe], 0)])
        ts = [r[0] for r in rows]
        for u, r in enumerate(rows):
            hid, hand = r[2], r[6]
            for c, a, m in hand:
                if c == 99: continue
                b = 0
                while b < len(ts) and ts[b] + 1 < a: b += 1
                G = C[u+1] - C[b]
                if m == 3: G = G - fe[b][0] + fe[b][1]
                else: G = G.copy()
                e = G[:, [q for q in range(iE, iS) if (q - iE) % NB >= 2]].sum(1); s = G[:, iS+0:iT].sum(1); t = G[:, iT:iX].sum(1)
                G[:, iX+1] = np.minimum(e, 1); G[:, iX+2] = np.minimum(t, 1); G[:, iX+3] = np.minimum(s, 1)
                G[:, iX+4] = np.minimum(e, 1) * (kind == 1); G[:, iX+5] = np.minimum(t, 1) * (kind == 1)
                x = np.zeros((NC, NF), np.float32); x[:n] = G
                if a == 0: x[:n, iX] = cost > 3
                o = np.full((2, NC), -1e9, np.float32); q = hid > 0
                o[0, :n][q] = np.log(hid[q])
                q2 = q & (cost <= 3) if m == 1 else q
                o[1, :n][q2] = np.log(hid[q2])
                assert o[1, c] > -1e8, (key, r[0], c, m)
                X.append(x); off.append(o); y.append(c); meta.append((r[0], u + 1 - b, m, len(hand), deck, key[3], kind[c], cost[c]))
    return np.array(X), np.array(off), np.array(y), np.array(meta)
def ll(w, X, off, y):
    s = X @ w + off; s -= s.max(1, keepdims=True); p = np.exp(s); p /= p.sum(1, keepdims=True)
    return p, np.log(p[np.arange(len(y)), y])
def fit(X, off, y, use, lam=3.0):
    w = np.zeros(X.shape[2]); n = len(y); idx = np.where(use)[0]
    for q in range(20):
        g = -lam * w[idx]; H = lam * np.eye(len(idx))
        for a in range(0, n, 10000):
            x = X[a:a+10000][:, :, idx].astype(np.float32); p, _ = ll(w[idx], x, off[a:a+10000], y[a:a+10000])
            mu = np.einsum('nc,ncf->nf', p, x); g += (x[np.arange(len(x)), y[a:a+10000]] - mu).sum(0)
            z = (x * np.sqrt(p)[:, :, None]).reshape(-1, len(idx)); H += z.T @ z - mu.T @ mu
        d = np.linalg.solve(H, g); d = np.clip(d, -2, 2); w[idx] += d
        if np.abs(d).max() < 1e-3: break
    return w
def rep(tag, B, o, w):
    p, l = ll(w, B[0], B[1][:, o], B[2])
    print(f'  {tag}: 对数损失 {-l.mean():.4f}，真牌概率 {np.exp(l).mean():.4f}，猜中 {(p.argmax(1)==B[2]).mean():.3f}')
    return p, l
fs = [f for g in gset for f in sorted(glob.glob(f'{D}/{g}-*.txt'))]
games = parse(fs); A = build({k: v for k, v in games.items() if k[3] < 2}); B = build({k: v for k, v in games.items() if k[3] == 2})
print(f'== 组 {gset} 训练 {len(A[2])} 检验 {len(B[2])}')
z = np.zeros(NF)
p0, l0 = rep('均匀', B, 0, z); pm, lm = rep('只加换牌（留下的费用 ≤ 3）', B, 1, z)
base = np.zeros(NF, bool); base[:iT] = True; base[iX] = True
turn = base.copy(); turn[iT:iX] = True; full = np.ones(NF, bool)
W = {}
for tag, o, use in (('回合初末', 0, base), ('回合初末+换牌', 1, base), ('再加整回合搜索', 1, turn), ('再加饱和项', 1, full)):
    W[tag] = w = fit(A[0], A[1][:, o], A[2], use); p1, l1 = rep(tag, B, o, w)
for nm, col, ed in (('回合', 0, [0, 6, 10, 14, 20, 99]), ('持有', 1, [1, 2, 3, 5, 8, 99]), ('来源', 2, [0, 1, 2, 3, 4]), ('手牌数', 3, [1, 2, 3, 5, 8, 11])):
    for a, b in zip(ed[:-1], ed[1:]):
        q = (B[3][:, col] >= a) & (B[3][:, col] < b)
        if q.any(): print(f'  {nm} {a}-{b-1}: {q.sum()} 槽，损失 {-l0[q].mean():.3f} → {-l1[q].mean():.3f}，真牌概率 {np.exp(l0[q]).mean():.3f} → {np.exp(l1[q]).mean():.3f}')
v = B[1][:, 1] > -1e8; q = p1[v]; t = np.zeros_like(p1); t[np.arange(len(B[2])), B[2]] = 1; t = t[v]
for a, b in zip([0, .02, .05, .1, .2, .4, .7], [.02, .05, .1, .2, .4, .7, 1.01]):
    m = (q >= a) & (q < b)
    if m.any(): print(f'  预测 {a:.2f}-{b:.2f}: 平均 {q[m].mean():.3f} 实际 {t[m].mean():.3f}（{m.sum()}）')
print('  ' + '；'.join(f'{n} {x:+.2f}' for x, n in sorted(zip(w, names)) if abs(x) > .3))
