"""防守最多值多少（第 18 条，开发种子 142，探索性）：汇总 data/bench/hand/defence.txt。在仓库根目录运行"""
R=[l.rstrip('\n').split('\t') for l in open('data/bench/hand/defence.txt') if l.startswith('D\t')]
n=len(R); K=[r for r in R if r[6]=='打死']
print('局数',n,'在对手回合被打死的',len(K),'其他结束',n-len(K))
rows=[list(map(int,r[7:13])) for r in K]   # 血 计划 安全 不知道 赢 平
sv=[x for x in rows if x[2]>0]
print('那一回合有打法能活过对手下回合的',len(sv),f'{len(sv)/len(K):.3f}；没有安全的但有不知道的',sum(1 for x in rows if x[2]==0 and x[3]>0))
w=sum(x[4]+x[5]/2 for x in sv)/4
print(f'换成能活的打法以后平均赢 {w/len(sv):.3f}；折算到全部对局 {100*w/n:.2f} 个百分点（两边都这么做时各自少输的上限）')
for a,b in ((0,5),(5,10),(10,15),(15,31),(31,99)):
    q=[x for x in rows if a<=x[0]<b]; s=[x for x in q if x[2]>0]
    if q: print(f'  那时生命加护甲 {a}-{b-1}: {len(q)} 局，能活 {len(s)}，活了以后赢 {sum(x[4]+x[5]/2 for x in s)/4/max(1,len(s)):.3f}')
print('  候选里安全的比例（有安全的时候）平均',sum(x[2]/x[1] for x in sv)/len(sv))
