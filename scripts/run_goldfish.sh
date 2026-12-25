#!/bin/bash
# 对手什么也不做时，前两个、前三个回合最多能打多少伤害（束搜索，第 20 条；没有随机种子，重跑结果一样）
# 用法：scripts/run_goldfish.sh 输出目录 [宽度]。每个职业、先后手各一个作业：全部的牌搜两回合（-2）、三回合（-3）；
# 四个职业再只用几张连得起来的牌细搜两回合（-2x）。这些牌是开发时从更宽的搜索里挑出来的。
set -e
cd "$(dirname "$0")/.."
OUT=$(realpath -m "$1"); W=${2:-60}
BIN=${BIN:-$PWD/.lake/build/bin/goldfish}
mkdir -p "$OUT"
declare -A ONLY=(
  [priest]=圣光护卫者,狂野炎术师,治疗之环,再生,绝望祷言,北郡牧师,活动假人,远古图腾
  [rogue]=伪造的幸运币,冷血,火车王里诺艾,影袭,石牙野猪,蓝鳃战士,狼骑兵,魔瘾者,叫嚣的中士,阿彻鲁斯老兵,鬼魅攻击,毒刃,血帆征兵员,银色骑手,尘魔,小个子法师
  [druid]=激活,火车王里诺艾,叫嚣的中士,阿彻鲁斯老兵,持枪侍从,飞扑,月火术,玉莲印记,播种施肥,野性之力,爪击,石牙野猪,狼骑兵,活体根须,鱼人宝宝,暗鳞先知,鱼人领军,团队领袖,血帆征兵员
  [paladin]=英勇狂热者,鱼人宝宝,课桌小鬼,甲虫钥匙链,叫嚣的中士,力量祝福,暗鳞先知,石牙野猪,雪鳍企鹅,小精灵
)
for c in deathKnight demonHunter druid hunter mage paladin priest rogue shaman warlock warrior; do
  for o in first second; do
    CMD="export LEAN_NUM_THREADS=8; '$BIN' $c $o 2 width=$W > '$OUT/$c-$o-2.txt'; '$BIN' $c $o 3 width=$W > '$OUT/$c-$o-3.txt'"
    [ -n "${ONLY[$c]}" ] && CMD="$CMD; '$BIN' $c $o 2 width=1000 only=${ONLY[$c]} > '$OUT/$c-$o-2x.txt'"
    sbatch --parsable -p "${PART:-cpu-preempt}" --exclude="${EXCLUDE:-g-07-03}" -c 8 --mem=16G -t 2:00:00 -J hs-gold -o "$OUT/$c-$o.slurm" --wrap "$CMD"
  done
done
