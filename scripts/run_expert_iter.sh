#!/bin/bash
# 「搜索当老师（专家迭代）」的预注册实验（data/bench/PREREG-expert-iter.md）的每一步。
# 在仓库根目录运行，先 lake build rl bench：
#   scripts/run_expert_iter.sh gen R      第 R 轮（R 是 1、2、3）的数据：网络加推演的老师自我对战 19200 局（十六套牌，
#                                         上一轮的网络，第 1 轮是 p16b-ppo；网络按自己的概率抽 4 个计划，在 8 个世界里推演），
#                                         分 16 段，同时跑的段数是 JOBS（默认 16；只影响快慢，不影响结果），
#                                         存在 data/nets/ei-data/rR/（太大，不进 git）；已经跑完的段跳过
#   scripts/run_expert_iter.sh train R    第 R 轮的训练：从上一轮的网络接着训练，输出在 data/nets/eiR/
#   scripts/run_expert_iter.sh G1|…|G10   一组对局，分 16 段跑，每段存在 data/bench/expert-iter/parts/，被打断以后再运行就接着跑，
#                                         16 段都在时合起来（bench from=…），和一次跑完逐字节相同
# 老师是 Hearthstone/Net.lean 的 expertPlan（rl expert），训练是 scripts/netlearn.py 的 expert。
set -euo pipefail
cd "$(dirname "$0")/.."
BIN=.lake/build/bin
GEN_SEEDS=(20261229 20261230 20261231)
GEN_GAMES=19200
SEED16=20261232
M=16
JOBS=${JOBS:-16}
# numpy 用 OpenBLAS 的线程数固定成 4（和第 7 条一样）
export OPENBLAS_NUM_THREADS=4
Q=data/models/q16-5601.full.tsv
BASE=(pool=16 base=q-look "models=q:$Q")
NET0=data/nets/p16b-ppo/policy.tsv
net() { if [ "$1" = 0 ]; then echo $NET0; else echo "data/nets/ei$1/policy.tsv"; fi; }
E16=(pool=16 "models=q:$Q" "nets=p16bppo:$NET0,ei1:$(net 1),ei2:$(net 2),ei3:$(net 3)")
D=data/bench/expert-iter

round() {
  case ${1:-} in 1|2|3) ;; *) echo "轮数要是 1、2、3" >&2; exit 2 ;; esac
}

case ${1:-} in
  gen)
    round "${2:-}"; R=$2; T=data/nets/ei-data/r$R; prev=$(net $((R - 1)))
    [ -f "$prev" ] || { echo "缺上一轮的网络 $prev" >&2; exit 2; }
    mkdir -p "$T"
    start=$(date +%s)
    for K in $(seq 0 $((M - 1))); do [ -f "$T/e$K.idx" ] || echo "$K"; done |
      xargs -r -P "$JOBS" -I{} "$BIN/rl" expert "${GEN_SEEDS[$((R - 1))]}" $GEN_GAMES "${BASE[@]}" "nets=cur:$prev" k=4 \
        "part={}/$M" "out=$T/e{}"
    echo "第 $R 轮的数据：这次运行 $(( $(date +%s) - start )) 秒"
    ;;
  train)
    round "${2:-}"; R=$2; T=data/nets/ei-data/r$R; prev=$(net $((R - 1)))
    for K in $(seq 0 $((M - 1))); do [ -f "$T/e$K.idx" ] || { echo "缺 $T/e$K" >&2; exit 2; }; done
    start=$(date +%s)
    python3 -I scripts/netlearn.py expert "data/nets/ei$R" "$prev" "${GEN_SEEDS[$((R - 1))]}" \
      $(for K in $(seq 0 $((M - 1))); do echo "$T/e$K"; done)
    echo "第 $R 轮的训练：$(( $(date +%s) - start )) 秒"
    ;;
  G1|G2|G3|G4|G5|G6|G7|G8|G9|G10)
    case $1 in
      G1) A=ei3-q-look:12:8:4; B=p16bppo-q-look:12:8:4 ;;
      G2) A=ei3-q-look; B=p16bppo-q-look ;;
      G3) A=ei3-q-look; B=q-look ;;
      G4) A=ei3-q-look:12:8:4; B=q-look ;;
      G5) A=p16bppo-q-look; B=q-look ;;
      G6) A=ei1-q-look; B=q-look ;;
      G7) A=ei2-q-look; B=q-look ;;
      G8) A=p16bppo-q-look:12:8:4; B=q-look ;;
      G9) A=ei1-q-look:12:8:4; B=q-look ;;
      G10) A=ei2-q-look:12:8:4; B=q-look ;;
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
  *) echo "用法：scripts/run_expert_iter.sh gen 1|2|3、train 1|2|3、G1|…|G10" >&2; exit 2 ;;
esac
