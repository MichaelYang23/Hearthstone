"""偷看一部分手牌的得分率（第 18 条，开发种子 143，探索性）：逐副平均；同一批牌，几档之间可以逐副对照。
在仓库根目录运行 python3 -I scripts/hand_dose_report.py"""
import importlib.util, glob, math
from collections import Counter
R='scripts/peek_report.py'
sp=importlib.util.spec_from_file_location('pr',R); pr=importlib.util.module_from_spec(sp); sp.loader.exec_module(pr)
D='data/bench/hand/dose'
def deals(w):
    d,seen={},Counter()
    for f in glob.glob(w+'-*.txt'):
        for ln in open(f):
            x=ln.rstrip('\n').split('\t')
            if x[0]!='GAME': continue
            i,j,k=int(x[1]),int(x[2]),int(x[4]); key=(i,j,k) if x[3]=='1' else (j,i,k)
            d[key]=d.get(key,0)+int(x[5]); seen[key]+=1
    return {k:v/4 for k,v in d.items() if seen[k]==2}
def ci(xs):
    n=len(xs); m=sum(xs)/n; s=math.sqrt(sum((x-m)**2 for x in xs)/(n-1)/n); return m,s
for x,nm in ((0,'网络加推演'),(1,'q-look（3 个世界）')):
    ds={}
    for q,l in ((0,'10%'),(1,'25%'),(2,'50%'),(3,'全看')):
        n=len(glob.glob(f'{D}/{x}-{q}-*.txt')); d=deals(f'{D}/{x}-{q}'); ds[q]=d
        if len(d)<2: print(nm,l,f'{n}/16 段'); continue
        m,s=ci(list(d.values())); w=sum(v>.5 for v in d.values()); b=sum(v<.5 for v in d.values())
        print(f'{nm} {l}（{n}/16 段，{2*len(d)} 局）：{100*m:.2f}% [{100*(m-1.96*s):.2f}, {100*(m+1.96*s):.2f}]，占便宜/吃亏 {w}/{b}，p={pr.signflip_p(list(d.values())):.3g}')
    if len(ds[3])>1:
        for q in (0,1,2):
            c=[ds[3][k]-ds[q][k] for k in ds[q] if k in ds[3]]
            if len(c)>1: m,s=ci(c); print(f'   全看减第 {q} 档：{100*m:+.2f} ± {196*s:.2f}')
