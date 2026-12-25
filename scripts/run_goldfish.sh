#!/bin/bash
# 对手什么也不做时，前两个、前三个回合最多能打多少伤害（束搜索，第 20 条；没有随机种子，重跑结果一样）
# 用法：scripts/run_goldfish.sh 输出目录 [两回合的宽度] [三回合的宽度]。每个职业、先后手各一个作业。
set -e
cd "$(dirname "$0")/.."
OUT=$(realpath -m "$1"); W2=${2:-1000}; W3=${3:-200}
BIN=${BIN:-$PWD/.lake/build/bin/goldfish}
mkdir -p "$OUT"
for c in deathKnight demonHunter druid hunter mage paladin priest rogue shaman warlock warrior; do
  for o in first second; do
    sbatch --parsable -p "${PART:-cpu-preempt}" --exclude="${EXCLUDE:-g-07-03}" -c 16 --mem=24G -t 2:00:00 -J hs-gold -o "$OUT/$c-$o.slurm" \
      --wrap "LEAN_NUM_THREADS=16 '$BIN' $c $o 2 width=$W2 > '$OUT/$c-$o-2.txt'; LEAN_NUM_THREADS=16 '$BIN' $c $o 3 width=$W3 > '$OUT/$c-$o-3.txt'"
  done
done
