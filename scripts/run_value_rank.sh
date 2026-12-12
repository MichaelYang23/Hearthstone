#!/bin/bash
# 「价值网络学谁高谁低，再放进专家迭代」的预注册实验（data/bench/PREREG-value-rank.md）的每一步。在仓库根目录运行：
#   scripts/run_value_rank.sh value      训练价值网络（预注册之前做的，网络和预注册一起提交；不要重新运行，会覆盖提交的网络）：
#                                        线性的修正，交叉熵加成对损失（scripts/netlearn.py 的 valrank），
#                                        数据是第 10 条开发时和正式的两份反事实分支（各 9600 局），输出在 data/nets/val-rank/
#   scripts/run_value_rank.sh rank       描述性检查：两份数据上各种打分排得对不对，输出 data/bench/value-rank/rank.txt
#   scripts/run_value_rank.sh gen R      第 R 轮（R 是 1、2、3）的数据：上一轮的网络加推演（推演最后用 val-rank 打分）的老师
#                                        自我对战 19200 局（十六套牌，Gumbel 抽 4 个计划，8 个世界），分 16 段同时跑；
#                                        第 1 轮从第 9 条的 ei3 开始。输出在 data/nets/ei-data/ev$R/（不进 git）
#   scripts/run_value_rank.sh train R    第 R 轮的训练：从上一轮的网络接着训练（scripts/netlearn.py 的 expert），输出在 data/nets/evR/
#   scripts/run_value_rank.sh H1|…|D6    一组对局，分 16 段跑，每段存在 data/bench/value-rank/parts/，被打断以后再运行就接着跑，
#                                        最后合起来存成 data/bench/value-rank/组名.txt
set -euo pipefail
cd "$(dirname "$0")/.."

BIN=.lake/build/bin
VAL_SEED=20261235
GEN_SEEDS=(20261236 20261237 20261238)
GEN_GAMES=19200
SEED16=20261239
M=16
JOBS=${JOBS:-16}
export OPENBLAS_NUM_THREADS=4
Q=data/models/q16-5601.full.tsv
BASE=(pool=16 base=q-look "models=q:$Q")
VR=data/nets/val-rank/value.tsv
NET0=data/nets/ei3/policy.tsv
DEV=data/nets/ei-data/dev-branch
FORMAL10=data/nets/ei-data/value
net() { if [ "$1" = 0 ]; then echo $NET0; else echo "data/nets/ev$1/policy.tsv"; fi; }
E16=(pool=16 "models=q:$Q" "nets=ei3:$NET0,ev1:$(net 1),ev2:$(net 2),ev3:$(net 3),vr:$VR")
D=data/bench/value-rank
prefixes() { for K in $(seq 0 $((M - 1))); do echo "$DEV/e$K"; done; for K in $(seq 0 $((M - 1))); do echo "$FORMAL10/e$K"; done; }

round() {
  case ${1:-} in 1|2|3) ;; *) echo "轮数要是 1、2、3" >&2; exit 2 ;; esac
}

case ${1:-} in
  value)
    python3 -I scripts/netlearn.py valrank data/nets/val-rank $VAL_SEED $(prefixes)
    ;;
  rank)
    mkdir -p "$D"
    python3 -I scripts/value_net_rank.py $(prefixes) -- lin vcf=data/nets/val-cf/value.tsv vr=$VR > "$D/rank.txt.part"
    mv "$D/rank.txt.part" "$D/rank.txt"; cat "$D/rank.txt"
    ;;
  gen)
    round "${2:-}"; R=$2; T=data/nets/ei-data/ev$R; prev=$(net $((R - 1)))
    [ -f "$prev" ] || { echo "缺上一轮的网络 $prev" >&2; exit 2; }
    mkdir -p "$T"
    start=$(date +%s)
    for K in $(seq 0 $((M - 1))); do [ -f "$T/e$K.idx" ] || echo "$K"; done |
      xargs -r -P "$JOBS" -I{} "$BIN/rl" expert "${GEN_SEEDS[$((R - 1))]}" $GEN_GAMES "${BASE[@]}" "nets=cur:$prev,val:$VR" k=4 \
        "part={}/$M" "out=$T/e{}"
    echo "第 $R 轮的数据：这次运行 $(( $(date +%s) - start )) 秒"
    ;;
  train)
    round "${2:-}"; R=$2; T=data/nets/ei-data/ev$R; prev=$(net $((R - 1)))
    for K in $(seq 0 $((M - 1))); do [ -f "$T/e$K.idx" ] || { echo "缺 $T/e$K" >&2; exit 2; }; done
    start=$(date +%s)
    python3 -I scripts/netlearn.py expert "data/nets/ev$R" "$prev" "${GEN_SEEDS[$((R - 1))]}" \
      $(for K in $(seq 0 $((M - 1))); do echo "$T/e$K"; done)
    echo "第 $R 轮的训练：$(( $(date +%s) - start )) 秒"
    ;;
  H1|H2|H3|H4|D1|D2|D3|D4|D5|D6)
    case $1 in
      H1) A=ei3-q-look:12:8:4:vr; B=ei3-q-look:12:8:4 ;;
      H2) A=ev3-q-look; B=ei3-q-look ;;
      H3) A=ev3-q-look:12:8:4:vr; B=ei3-q-look:12:8:4:vr ;;
      H4) A=ev3-q-look:12:8:4:vr; B=ei3-q-look:12:8:4 ;;
      D1) A=ev1-q-look; B=ei3-q-look ;;
      D2) A=ev2-q-look; B=ei3-q-look ;;
      D3) A=ev1-q-look:12:8:4:vr; B=ei3-q-look:12:8:4:vr ;;
      D4) A=ev2-q-look:12:8:4:vr; B=ei3-q-look:12:8:4:vr ;;
      D5) A=ev3-q-look:12:8:4:vr; B=q-look ;;
      D6) A=ev3-q-look; B=q-look ;;
    esac
    for R in 1 2 3; do [ -f "$(net $R)" ] || { echo "缺 $(net $R)，先跑完三轮" >&2; exit 2; }; done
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
  *) echo "用法：scripts/run_value_rank.sh value、rank、gen 1|2|3、train 1|2|3、H1|…|H4|D1|…|D6" >&2; exit 2 ;;
esac
