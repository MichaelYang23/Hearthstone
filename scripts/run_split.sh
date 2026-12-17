#!/bin/bash
# 「第 15 条的提升从哪来」的预注册实验（data/bench/PREREG-split.md）的每一步。在仓库根目录运行：
#   scripts/run_split.sh 组名 [段号]   一组对局。组名是 D1 到 D3、L1 到 L3、F1 到 F3：
#                                      字母是 A 加的前缀（D：xhd-，只在补全时用记录；L：xhl-，只在找斩杀时用记录；F：xh-，两处都用），
#                                      数字是哪种 AI（1：xp-ev3-q-look:12:8:4:vr，2：xp-ei3-q-look，3：xp-q-look），B 是同一个 AI 不加前缀。
#                                      只打至少一边用控制法师或奥秘猎人的 60 种组合（decks=1,4），每一格每种先后手 80 局，共 9600 局；
#                                      九组种子一样，开局一样。分 16 段，每段存在 data/bench/split/parts/组名-段号.txt；
#                                      给了段号就只跑这一段，不给就依次跑完 16 段再合起来。已经有的段不重跑（被打断以后再运行就接着跑）
#   scripts/run_split.sh merge 组名    16 段都跑完以后合起来，存成 data/bench/split/组名.txt
#   scripts/run_split.sh all           按 D1 D2 D3 L1 L2 L3 F1 F2 F3 的顺序在这台机器上跑完九组
# 在集群上分段同时跑：sbatch scripts/split_slurm.sh（一段一个作业），跑完以后对每一组运行 merge。
# 汇总：python3 -I scripts/split_report.py
set -euo pipefail
cd "$(dirname "$0")/.."

BIN=.lake/build/bin
SEED16=20261248
M=16
Q=data/models/q16-5601.full.tsv
E16=(pool=16 "models=q:$Q" "nets=ei3:data/nets/ei3/policy.tsv,ev3:data/nets/ev3/policy.tsv,vr:data/nets/val-rank/value.tsv")
D=data/bench/split
P=$D/parts

agents() {
  local G=$1
  case ${G:1} in
    1) X=xp-ev3-q-look:12:8:4:vr ;;
    2) X=xp-ei3-q-look ;;
    3) X=xp-q-look ;;
    *) echo "不认识的组：$G" >&2; exit 2 ;;
  esac
  case ${G:0:1} in
    D) A=xhd-$X ;;
    L) A=xhl-$X ;;
    F) A=xh-$X ;;
    *) echo "不认识的组：$G" >&2; exit 2 ;;
  esac
}

run_part() {
  local G=$1 K=$2 p start
  agents "$G"
  mkdir -p "$P"
  p=$P/$G-$K.txt; [ -f "$p" ] && return 0
  start=$(date +%s)
  "$BIN/bench" "$A" "$X" 80 $SEED16 "${E16[@]}" decks=1,4 "part=$K/$M" > "$p.part"
  echo "耗时 $(( $(date +%s) - start )) 秒" >> "$p.part"; mv "$p.part" "$p"
  echo "$G 第 $K 段：$(tail -1 "$p")"
}

merge() {
  local G=$1 files out total K
  for K in $(seq 0 $((M - 1))); do
    [ -f "$P/$G-$K.txt" ] || { echo "$G 第 $K 段还没跑完" >&2; exit 1; }
  done
  files=$(ls "$P"/$G-*.txt | paste -sd, -); out=$D/$G.txt
  "$BIN/bench" "from=$files" > "$out.part"
  total=$(cat "$P"/$G-*.txt | awk '/^耗时/ { s += $2 } END { print s }')
  echo "耗时 $total 秒（$M 段加起来）" >> "$out.part"; mv "$out.part" "$out"; tail -2 "$out"
}

run_group() {
  local G=$1 K
  for K in $(seq 0 $((M - 1))); do run_part "$G" "$K"; done
  merge "$G"
}

case ${1:-} in
  D1|D2|D3|L1|L2|L3|F1|F2|F3)
    if [ -n "${2:-}" ]; then
      [[ $2 =~ ^[0-9]+$ ]] && [ "$2" -lt $M ] || { echo "段号要在 0 到 $((M - 1)) 之间" >&2; exit 2; }
      run_part "$1" "$2"
    else run_group "$1"; fi ;;
  merge) agents "${2:-}"; merge "$2" ;;
  all) for G in D1 D2 D3 L1 L2 L3 F1 F2 F3; do run_group "$G"; done ;;
  *) echo "用法：scripts/run_split.sh D1|D2|D3|L1|L2|L3|F1|F2|F3 [段号] | merge 组名 | all" >&2; exit 2 ;;
esac
