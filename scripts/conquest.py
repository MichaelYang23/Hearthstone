"""征服赛的试算（近似解，没有证明，没有算对阵表的误差）：各带 3 套（八选三），先互相禁 1 套，剩下 2 套各要赢一次。
对阵表是 Hearthstone/MetaSim8.lean 的八套牌。用在 reports/证明能做什么.md。需要 numpy"""
import numpy as np, itertools as it
N=['快攻猎人','控制法师','中速战士','圣盾骑士','奥秘猎人','节奏法师','控制战士','快攻骑士']
T=np.array([[50,65.7,18.4,18.9,56.15,51.1,14.4,15.4],[34.3,50,34.1,25.9,40.2,64.3,10.6,60.3],[81.6,65.9,50,23.9,64.95,91.5,37.1,42.7],[81.1,74.1,76.1,50,81.8,77.0,67.4,61.0],[43.85,59.8,35.05,18.2,50,59.3,16.8,35.3],[48.9,35.7,8.5,23.0,40.7,50,4.0,70.6],[85.6,89.4,62.9,32.6,83.2,96.0,50,65.7],[84.6,39.7,57.3,39.0,64.7,29.4,34.3,50]])/100
def g2(M):
    lo,hi=M.min(1).max(),M.max(0).min()
    if lo>=hi-1e-12: return lo
    (a,b),(c,d)=M; return (a*d-b*c)/(a+d-b-c)
memo={}
def V(A,B):   # 剩下的牌
    if not A: return 1.
    if not B: return 0.
    if (A,B) in memo: return memo[A,B]
    M=np.array([[T[a,b]*V(tuple(x for x in A if x!=a),B)+(1-T[a,b])*V(A,tuple(x for x in B if x!=b)) for b in B] for a in A])
    r=float(M.min()) if len(A)==1 else float(M.max()) if len(B)==1 else g2(M)
    memo[A,B]=r; return r
def solve(M,it_=20000):   # 乐观的遗憾匹配，返回双方平均策略
    m,n=M.shape; R=np.zeros(m); S=np.zeros(n); P=np.zeros(m); Q=np.zeros(n)
    for t in range(1,it_+1):
        p=np.maximum(R,0); p=p/p.sum() if p.sum()>0 else np.ones(m)/m
        q=np.maximum(S,0); q=q/q.sum() if q.sum()>0 else np.ones(n)/n
        u=M@q; v=-(p@M); R=np.maximum(R+u-p@u,0); S=np.maximum(S+v-q@v,0); P+=t*p; Q+=t*q
    return P/P.sum(),Q/Q.sum()
L=list(it.combinations(range(8),3)); K=len(L); W=np.zeros((K,K)); BP={}
for i,A in enumerate(L):
    for j in range(i,K):
        B=L[j]; M=np.array([[V(tuple(x for x in A if x!=a),tuple(x for x in B if x!=b)) for b in B] for a in A]).T  # 行：我禁 b；列：对手禁 a
        p,q=solve(M,1500) if M.min(1).max()<M.max(0).min()-1e-9 else (np.eye(3)[M.min(1).argmax()],np.eye(3)[M.max(0).argmin()])
        W[i,j]=p@M@q; W[j,i]=1-W[i,j]; BP[i,j]=(p,q); BP[j,i]=(q,p)
np.fill_diagonal(W,.5)
p,q=solve(W,40000); e=(p+q)/2
print('可利用度',float((W@e).max()-.5))
for i in np.argsort(-e)[:6]:
    if e[i]>.005: print(f'{e[i]:.3f}',[N[x] for x in L[i]])
use={d:sum(e[i] for i in range(K) if d in L[i]) for d in range(8)}
ban=np.zeros(8)
for i in range(K):
    for j in range(K):
        if e[i]*e[j]>1e-6:
            pi=BP[i,j][0] if i!=j else BP[i,j][0]
            for t,b in enumerate(L[j]): ban[b]+=e[i]*e[j]*pi[t]
for d in range(8): print(N[d],f'带的比例 {use[d]:.3f}，被禁的比例（占全部对局） {ban[d]:.3f}')
i0=max(range(K),key=lambda i:0 if 3 in L[i] else (W@e)[i]); print('不带圣盾骑士最好的一组',[N[x] for x in L[i0]],f'{(W@e)[i0]:.3f}')
best3=[3,6,2]; i=L.index(tuple(sorted(best3))); print('单卡平均最强的三套',[N[x] for x in L[i]],f'对均衡 {(W@e)[i]:.4f}，最差对手 {W[i].min():.3f}')
