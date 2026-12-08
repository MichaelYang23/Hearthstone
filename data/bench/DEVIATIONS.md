# 和预注册不一样的地方

按时间顺序记下执行时和 `PREREG.md` 不一样的地方。`PREREG.md` 本身不改。

## 1. 剥削者的训练分四段跑（2026-12-08，跑 R6、R7 之前）

`learn pfull-search 200 8801 1000 paired vs=pfull-look` 一次要跑三个多小时，超过了运行环境里一个后台任务最长两个小时的限制，
跑到一半被停掉了，没有输出。所以给 `Learn.lean` 加了分段跑（`part=K/M dump=文件`、`from=文件,…`），改成：

```
learn pfull-search 200 8801 1000 paired vs=pfull-look part=K/4 dump=part<K>.txt   # K = 0, 1, 2, 3
learn pfull-search 200 8801 1000 paired vs=pfull-look from=part0.txt,part1.txt,part2.txt,part3.txt
```

每个牌组组合的随机数只和种子、两套牌的编号有关，各段的记录按牌组组合的编号排好以后和一次跑完的顺序一样，
浮点数按二进制位存，所以结果应该**完全一样**。验证：每格 1 局（`learn pfull-search 1 8801 1000 paired vs=pfull-look`）时，
一次跑完的输出和分四段（读的时候故意打乱段的顺序）再合起来的输出逐字节相同。
命令的参数（AI、局数、种子、正则化、对手）都没有变。

实际耗时：四段分别 2694、3782、3420、2328 秒，合起来 87 秒（`from=`）；合起来的输出里「分支 a 和这一局对不上 0 次」。

## 2. 剥削者多加了两个名字（2026-12-08，跑 R6、R7 之前）

`PREREG.md` 允许改的只有「贴上剥削者的系数、加上 `xfull-` 前缀」。实际还加了 `xvalue-`、`xbase-` 两个前缀
（同一次训练输出的另外两套系数，和 `pvalue-`、`pbase-` 对应），只是为了以后对照，预注册的七组对局都不用它们。
