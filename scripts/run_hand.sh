#!/bin/bash
# 第 18 条（探索性，没有预注册）：对手手牌的推断值多少。在仓库根目录、用 sbatch 提交到 CPU 分区的作业里运行（一段 16 核）：
#   scripts/run_hand.sh collect 组 段     收集手牌的证据（组 1、2、3，段 0 到 15，种子 141），写到 $OUT（默认 data/nets/hand/，不进 git）
#   scripts/run_hand.sh fit 组            拟合和检验（scripts/hand_fit.py），输出在 data/bench/hand/fit-组.txt
#   scripts/run_hand.sh dose AI 档 段     偷看一部分手牌的对局（AI 0 网络加推演、1 q-look；档 0 到 3 是 10%、25%、50%、全看；段 0 到 15；种子 143）
#   scripts/run_hand.sh defence 段        防守最多值多少（段 0 到 31，种子 142）
# 汇总：python3 -I scripts/hand_dose_report.py、scripts/defence_report.py
set -euo pipefail
cd "$(dirname "$0")/.."
BIN=${BIN:-.lake/build/bin}
OUT=${OUT:-data/nets/hand}
E16=(pool=16 "models=q:data/models/q16-5601.full.tsv" "nets=ei3:data/nets/ei3/policy.tsv,ev3:data/nets/ev3/policy.tsv,vr:data/nets/val-rank/value.tsv")
XS=(xp-ev3-q-look:12:8:4:vr xp-ei3-q-look xp-q-look)
case $1 in
  collect) mkdir -p "$OUT"; X=xh-${XS[$(($2 - 1))]}
    "$BIN/hands" "$X" "$X" 3 141 "${E16[@]}" "part=$3/16" > "$OUT/$2-$3.tmp"; mv "$OUT/$2-$3.tmp" "$OUT/$2-$3.txt" ;;
  fit) "${PYTHON:-python3}" -I scripts/hand_fit.py "$OUT" "$2" ;;
  dose) DS=(xp-ev3-q-look:12:8:4:vr xp-q-look); QS=(pm10- pm25- pm50- ph-); X=xh-${DS[$2]}; f=data/bench/hand/dose/$2-$3-$4
    "$BIN/bench" "${QS[$3]}$X" "$X" 20 143 "${E16[@]}" "part=$4/16" > "$f.part"; mv "$f.part" "$f.txt" ;;
  defence) X=xh-${XS[0]}; "$BIN/defence" "$X" "$X" 2 142 "${E16[@]}" "part=$2/32" ;;
  *) echo "用法见文件开头" >&2; exit 1 ;;
esac
