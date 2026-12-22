#!/bin/bash
# 「偷看对手的手牌值多少」的预注册实验（data/bench/PREREG-peek.md）的每一步。在仓库根目录运行：
#   scripts/run_peek.sh 组名 [段号]   一组对局。组名是 P1 到 P3：A 是 ph-xh-xp-X（补全时对手的手牌用真的，会偷看，只用来测量），
#                                     B 是同一个 AI 不偷看（xh-xp-X）；X 是 1：ev3-q-look:12:8:4:vr，2：ei3-q-look，3：q-look。
#                                     十六套牌的全部组合，每一格每种先后手 20 局，共 10240 局；三组种子一样，开局一样。
#                                     分 16 段，每段存在 data/bench/peek/parts/组名-段号.txt；给了段号就只跑这一段，不给就依次跑完 16 段再合起来。
#                                     已经有的段不重跑（被打断以后再运行就接着跑）
#   scripts/run_peek.sh merge 组名    16 段都跑完以后合起来，存成 data/bench/peek/组名.txt
#   scripts/run_peek.sh all           按 P1 P2 P3 的顺序在这台机器上跑完三组
# 在集群上分段同时跑：scripts/peek_slurm.sh（一段一个作业），跑完以后对每一组运行 merge。
# 汇总：python3 -I scripts/peek_report.py
set -euo pipefail
cd "$(dirname "$0")/.."

BIN=.lake/build/bin
SEED16=20261249
M=16
Q=data/models/q16-5601.full.tsv
E16=(pool=16 "models=q:$Q" "nets=ei3:data/nets/ei3/policy.tsv,ev3:data/nets/ev3/policy.tsv,vr:data/nets/val-rank/value.tsv")
D=data/bench/peek
P=$D/parts

agents() {
  case ${1:-} in
    P1) B=xh-xp-ev3-q-look:12:8:4:vr ;;
    P2) B=xh-xp-ei3-q-look ;;
    P3) B=xh-xp-q-look ;;
    *) echo "不认识的组：${1:-}" >&2; exit 2 ;;
  esac
  A=ph-$B
}

run_part() {
  local G=$1 K=$2 p start
  agents "$G"
  mkdir -p "$P"
  p=$P/$G-$K.txt; [ -f "$p" ] && return 0
  start=$(date +%s)
  "$BIN/bench" "$A" "$B" 20 $SEED16 "${E16[@]}" "part=$K/$M" > "$p.part"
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
  P1|P2|P3)
    if [ -n "${2:-}" ]; then
      [[ $2 =~ ^[0-9]+$ ]] && [ "$2" -lt $M ] || { echo "段号要在 0 到 $((M - 1)) 之间" >&2; exit 2; }
      run_part "$1" "$2"
    else run_group "$1"; fi ;;
  merge) agents "${2:-}"; merge "$2" ;;
  all) for G in P1 P2 P3; do run_group "$G"; done ;;
  *) echo "用法：scripts/run_peek.sh P1|P2|P3 [段号] | merge 组名 | all" >&2; exit 2 ;;
esac
