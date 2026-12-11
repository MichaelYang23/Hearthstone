#!/bin/bash
# 「推演的评估也跟着学（价值网络）」的预注册实验（data/bench/PREREG-value-net.md）的每一步。
# 在仓库根目录运行，先 lake build rl bench：
#   scripts/run_value_net.sh gen        数据：第 9 条的 ei3 加推演（推演最后用原来的线性胜率模型）自我对战 9600 局
#                                       （十六套牌，网络按自己的概率抽 4 个计划，在 8 个世界里推演），同时写两种价值数据：
#                                       每个回合开始的局面（.v）和反事实分支（.c，branch=1）。分 16 段，同时跑的段数是 JOBS
#                                       （默认 16；只影响快慢，不影响结果），存在 data/nets/ei-data/value/（太大，不进 git）；
#                                       已经跑完的段跳过
#   scripts/run_value_net.sh train      训练两个价值网络，都从「只用原来的胜率模型」开始：
#                                       data/nets/val-out/（只用输赢，.v）和 data/nets/val-cf/（反事实分支，.c）
#   scripts/run_value_net.sh rank       描述性的检查：反事实分支数据上，几种打分给同一个决策点的计划排得对不对，
#                                       写到 data/bench/value-net/rank.txt
#   scripts/run_value_net.sh H1|H2|H3|D1  一组对局，分 16 段跑，每段存在 data/bench/value-net/parts/，被打断以后再运行就接着跑，
#                                       16 段都在时合起来（bench from=…），和一次跑完逐字节相同
# 数据是 Hearthstone/Net.lean 的 expertPlan、branchOut（rl expert … branch=1），训练是 scripts/netlearn.py 的 value。
set -euo pipefail
cd "$(dirname "$0")/.."
BIN=.lake/build/bin
GEN_SEED=20261233
GEN_GAMES=9600
SEED16=20261234
M=16
JOBS=${JOBS:-16}
# numpy 用 OpenBLAS 的线程数固定成 4（和第 7、9 条一样）
export OPENBLAS_NUM_THREADS=4
Q=data/models/q16-5601.full.tsv
BASE=(pool=16 base=q-look "models=q:$Q")
POL=data/nets/ei3/policy.tsv
T=data/nets/ei-data/value
VOUT=data/nets/val-out
VCF=data/nets/val-cf
E16=(pool=16 "models=q:$Q" "nets=ei3:$POL,vout:$VOUT/value.tsv,vcf:$VCF/value.tsv,v0:$VOUT/value-start.tsv")
D=data/bench/value-net
prefixes() { for K in $(seq 0 $((M - 1))); do echo "$T/e$K"; done; }
need_data() { for K in $(seq 0 $((M - 1))); do [ -f "$T/e$K.c.idx" ] || { echo "缺 $T/e$K，先跑 gen" >&2; exit 2; }; done; }
need_nets() { for f in $VOUT/value.tsv $VOUT/value-start.tsv $VCF/value.tsv; do [ -f "$f" ] || { echo "缺 $f，先跑 train" >&2; exit 2; }; done; }

case ${1:-} in
  gen)
    mkdir -p "$T"
    start=$(date +%s)
    for K in $(seq 0 $((M - 1))); do [ -f "$T/e$K.c.idx" ] || echo "$K"; done |
      xargs -r -P "$JOBS" -I{} "$BIN/rl" expert $GEN_SEED $GEN_GAMES "${BASE[@]}" "nets=cur:$POL" k=4 branch=1 \
        "part={}/$M" "out=$T/e{}"
    echo "数据：这次运行 $(( $(date +%s) - start )) 秒"
    ;;
  train)
    need_data
    start=$(date +%s)
    python3 -I scripts/netlearn.py value $VOUT - $GEN_SEED $(prefixes) data=v
    python3 -I scripts/netlearn.py value $VCF - $GEN_SEED $(prefixes) data=c
    echo "训练：$(( $(date +%s) - start )) 秒"
    ;;
  rank)
    need_data; need_nets
    mkdir -p "$D"
    python3 -I scripts/value_net_rank.py $(prefixes) -- lin vout=$VOUT/value.tsv vcf=$VCF/value.tsv > "$D/rank.txt.part"
    mv "$D/rank.txt.part" "$D/rank.txt"; cat "$D/rank.txt"
    ;;
  H1|H2|H3|D1)
    case $1 in
      H1) A=ei3-q-look:12:8:4:vcf; B=ei3-q-look:12:8:4 ;;
      H2) A=ei3-q-look:12:8:4:vout; B=ei3-q-look:12:8:4 ;;
      H3) A=ei3-q-look:12:8:4:vcf; B=ei3-q-look:12:8:4:vout ;;
      D1) A=ei3-q-look:12:8:4:v0; B=ei3-q-look:12:8:4 ;;
    esac
    need_nets
    P=$D/parts; mkdir -p "$P"
    for K in $(seq 0 $((M - 1))); do
      p=$P/$1-$K.txt; [ -f "$p" ] && continue
      start=$(date +%s)
      "$BIN/bench" "$A" "$B" 20 $SEED16 "${E16[@]}" "part=$K/$M" > "$p.part"
      echo "耗时 $(( $(date +%s) - start )) 秒" >> "$p.part"; mv "$p.part" "$p"
      echo "$1 第 $K 段：$(tail -1 "$p")"
    done
    files=$(ls "$P"/$1-*.txt | paste -sd, -); out=$D/$1.txt
    "$BIN/bench" "from=$files" > "$out.part"
    total=$(cat "$P"/$1-*.txt | awk '/^耗时/ { s += $2 } END { print s }')
    echo "耗时 $total 秒（$M 段加起来）" >> "$out.part"; mv "$out.part" "$out"; tail -2 "$out"
    ;;
  *) echo "用法：scripts/run_value_net.sh gen、train、rank、H1|H2|H3|D1" >&2; exit 2 ;;
esac
