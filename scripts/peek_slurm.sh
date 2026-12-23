#!/bin/bash
# 在集群上分段同时跑「偷看对手的手牌值多少」的对局（data/bench/PREREG-peek.md）：三组、每组 16 段，一段一个作业（作业数组 0 到 47），
# 第 i 个作业跑第 i / 16 组（P1 P2 P3 的顺序）的第 i % 16 段，同时最多 10 个，每个 16 核。
# 用可以被抢占的 CPU 分区：被抢占时作业重新排队，重新开始时只重跑这一段（scripts/run_peek.sh 不重跑已经有的段）。
# 在仓库根目录运行 scripts/peek_slurm.sh 提交；全部跑完以后对每一组运行 scripts/run_peek.sh merge 组名。
# 每个作业的输出（哪个节点、什么时候开始和结束）在 data/bench/peek/slurm/（不进 git，跑完以后合成 data/bench/peek/run.log）。
#SBATCH --job-name=hs-peek
#SBATCH --partition=cpu-preempt
#SBATCH --requeue
#SBATCH --nodes=1
#SBATCH --ntasks=1
#SBATCH --cpus-per-task=16
#SBATCH --mem=24G
#SBATCH --time=04:00:00
#SBATCH --array=0-47%10
#SBATCH --output=data/bench/peek/slurm/%a.out
#SBATCH --open-mode=append
set -euo pipefail
if [ -z "${SLURM_ARRAY_TASK_ID:-}" ]; then
  cd "$(dirname "$0")/.."
  mkdir -p data/bench/peek/slurm
  exec sbatch scripts/peek_slurm.sh
fi
cd "$SLURM_SUBMIT_DIR"
GS=(P1 P2 P3)
G=${GS[$((SLURM_ARRAY_TASK_ID / 16))]}
K=$((SLURM_ARRAY_TASK_ID % 16))
echo "$G 第 $K 段：节点 $(hostname)，开始 $(date '+%F %T')（第 ${SLURM_RESTART_COUNT:-0} 次重新开始）"
scripts/run_peek.sh "$G" "$K"
echo "$G 第 $K 段：结束 $(date '+%F %T')"
