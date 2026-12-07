import Hearthstone.MetaSim

/-!
# 八套牌的元博弈

第四步给每个职业加了第二种卡组（`Sim.lean` 的 `moreDecks`），一共八套。对阵表来自模拟：
八套牌两两对战，双方用考虑对手的 AI，只知道对手的职业，按亮出来的牌推断对手的卡组（`infer-look`，默认权重），
每一对 1000 局，各先手 500 局（`lake exe simulate infer-look 500 2027 all`，
原始输出在 `data/sim/matchups-infer-look-500-2027-all.txt`）。平局算半局。
那时每局最多 60 个回合（双方合计），中速战士对控制战士有 47 局是回合数用完算的平局。
现在的上限和真实游戏一样是 89 个回合（`Sim.turnCap`），这一格按新的上限重打过
（`lake exe simulate cell infer-look 2 6 500 2027 all`，随机数和整张表里这一格一样，
输出在 `data/sim/cell-infer-look-2-6-500-2027-all.txt`）：371 胜 629 负，没有平局，最长的一局 70 个回合。
其余的格子没有一局打到 60 个回合（另外 4 局平局是双方同时死亡），按新的上限结果完全一样（`cell` 重打过有平局的三格）。

| 编号 | 牌组 | 对快攻猎人 | 对控制法师 | 对中速战士 | 对圣盾骑士 | 对奥秘猎人 | 对节奏法师 | 对控制战士 | 对快攻骑士 |
|---|---|---|---|---|---|---|---|---|---|
| 0 | 快攻猎人 | 50 | 65.7 | 18.4 | 18.9 | 56.15 | 51.1 | 14.4 | 15.4 |
| 1 | 控制法师 | 34.3 | 50 | 34.1 | 25.9 | 40.2 | 64.3 | 10.6 | 60.3 |
| 2 | 中速战士 | 81.6 | 65.9 | 50 | 23.9 | 64.95 | 91.5 | 37.1 | 42.7 |
| 3 | 圣盾骑士 | 81.1 | 74.1 | 76.1 | 50 | 81.8 | 77.0 | 67.4 | 61.0 |
| 4 | 奥秘猎人 | 43.85 | 59.8 | 35.05 | 18.2 | 50 | 59.3 | 16.8 | 35.3 |
| 5 | 节奏法师 | 48.9 | 35.7 | 8.5 | 23.0 | 40.7 | 50 | 4.0 | 70.6 |
| 6 | 控制战士 | 85.6 | 89.4 | 62.9 | 32.6 | 83.2 | 96.0 | 50 | 65.7 |
| 7 | 快攻骑士 | 84.6 | 39.7 | 57.3 | 39.0 | 64.7 | 29.4 | 34.3 | 50 |

* 关于这张表本身（`table8_*`）：圣盾骑士打赢其他七套牌，唯一的均衡是只带圣盾骑士；
  没有圣盾骑士的话，控制战士打赢其他六套牌（`without_paladin_*`）。
  前四套牌的部分和第二步考虑对手的 AI 的表（知道对手的牌表，每一格 5000 局）每一格相差不到 3 个百分点（`table8_close_look`）。
* 稳健的结论（`robust8_*`）：只假设真实的对阵表和这张表每一格相差不超过 1/10。
  圣盾骑士最小的领先是对快攻骑士（61.0%），比 1/2 多出 11 个百分点，大于 1/10。
  每一格是 1000 局独立对局的平均（平局算半局，仍然在 0 到 1 之间），按 Hoeffding 不等式，
  一格的误差超过 1/10 的概率不超过 2·e^(−2·1000·(1/10)²) = 2e⁻²⁰ ≈ 4×10⁻⁹，
  28 格（另外的格由 `W i j + W j i = 1` 决定）同时都在 1/10 以内的概率至少 1 − 1.2×10⁻⁷。这一步没有在 Lean 里证明。
-/

namespace Hearthstone.MetaSim8

open Hearthstone.Meta Hearthstone.MetaSim

/-- 牌组名称 -/
def names8 : List String :=
  ["快攻猎人", "控制法师", "中速战士", "圣盾骑士", "奥秘猎人", "节奏法师", "控制战士", "快攻骑士"]

/-- 八套牌的对阵表（考虑对手的 AI，只知道对手的职业） -/
def table8 : Table :=
  [ [1/2, 657/1000, 23/125, 189/1000, 1123/2000, 511/1000, 18/125, 77/500],
    [343/1000, 1/2, 341/1000, 259/1000, 201/500, 643/1000, 53/500, 603/1000],
    [102/125, 659/1000, 1/2, 239/1000, 1299/2000, 183/200, 371/1000, 427/1000],
    [811/1000, 741/1000, 761/1000, 1/2, 409/500, 77/100, 337/500, 61/100],
    [877/2000, 299/500, 701/2000, 91/500, 1/2, 593/1000, 21/125, 353/1000],
    [489/1000, 357/1000, 17/200, 23/100, 407/1000, 1/2, 1/25, 353/500],
    [107/125, 447/500, 629/1000, 163/500, 104/125, 24/25, 1/2, 657/1000],
    [423/500, 397/1000, 573/1000, 39/100, 647/1000, 147/500, 343/1000, 1/2] ]

theorem table8_size : table8.size = 8 := rfl

theorem table8_table : IsTable table8 := by decide +kernel

/-! ## 关于这张表本身 -/

/-- **圣盾骑士打赢其他七套牌** -/
theorem table8_beats_all : BeatsAll table8 3 := by decide +kernel

/-- 没有别的牌打赢其他每一套牌（控制战士只输给圣盾骑士） -/
theorem table8_only_paladin : ∀ k, k < 8 → k ≠ 3 → ¬ BeatsAll table8 k := by decide +kernel

/-- 求解器给出的均衡：只带圣盾骑士 -/
theorem table8_solve : solve table8 = some (pure 8 3) := by decide +kernel

/-- 任何均衡里，圣盾骑士以外的牌占比都是 0 -/
theorem table8_unique {p : Mix} (hp : IsEquilibrium table8 p) : ∀ i, i < 8 → i ≠ 3 → p.get i = 0 :=
  beatsAll_unique table8_table hp (by decide) table8_beats_all

/-- 去掉圣盾骑士（编号 3）以后的七套牌 -/
def withoutPaladin : Table := (table8.eraseIdx 3).map (·.eraseIdx 3)

theorem withoutPaladin_table : IsTable withoutPaladin := by decide +kernel

/-- **没有圣盾骑士的话，控制战士（去掉圣盾骑士以后编号 5）打赢其他六套牌** -/
theorem without_paladin_beats_all : BeatsAll withoutPaladin 5 := by decide +kernel

theorem without_paladin_solve : solve withoutPaladin = some (pure 7 5) := by decide +kernel

/-- 前四套牌的部分 -/
def first4 : Table := (table8.take 4).map (·.take 4)

/-- **和第二步的表一致**：前四套牌的部分和考虑对手的 AI 的表（知道对手的牌表）每一格相差不到 3 个百分点
（最大的是控制法师打中速战士：34.1% 对 36.64%） -/
theorem table8_close_look : Close 4 (3 / 100) lookTable first4 := by
  unfold Close; decide +kernel

/-! ## 稳健的结论：真实的对阵表和这张表每一格相差不超过 1/10 -/

/-- 允许的误差 -/
def δ8 : Rat := 1 / 10

section
variable {W : Table} (hs : W.size = 8) (hW : IsTable W) (hc : Close table8.size δ8 table8 W)
include hs hc

/-- **圣盾骑士仍然打赢其他七套牌** -/
theorem robust8_beats_all : BeatsAll W 3 :=
  beatsAll_close hs hc (by decide) (by intro i hi; rw [table8_size] at hi; revert i; decide +kernel)

include hW in
/-- **唯一的均衡仍然是只带圣盾骑士**：任何均衡里，其他七套牌的占比都是 0 -/
theorem robust8_unique {p : Mix} (hp : IsEquilibrium W p) : ∀ i, i < 8 → i ≠ 3 → p.get i = 0 :=
  fun i hi => beatsAll_unique hW hp (by omega) (robust8_beats_all hs hc) i (by omega)

include hW in
/-- **只带圣盾骑士，不管对手的环境是什么，期望胜率至少 1/2** -/
theorem robust8_guarantee {q : Mix} (hq : IsMix 8 q) : 1 / 2 ≤ winRate W q 3 :=
  beatsAll_guarantee hW (by omega) (robust8_beats_all hs hc) (hs ▸ hq)

end

end Hearthstone.MetaSim8
