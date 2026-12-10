import Hearthstone.Meta

/-!
# 元博弈：模拟对局生成的对阵表

对阵表来自 `Sim.lean` 的模拟：四套牌两两对战，双方用同一个 AI。没有平局。下面有四张表：

* 贪心 AI，每一对 10000 局，各先手 5000 局
  （`lake exe simulate greedy 5000 2026`，原始输出在 `data/sim/matchups-5000-2026.txt`）；
* 整回合搜索 AI，同样 10000 局（`lake exe simulate search 5000 2026`，原始输出在 `data/sim/matchups-search-5000-2026.txt`）；
* 考虑对手的 AI，每一对 5000 局，各先手 2500 局
  （`lake exe simulate look 2500 2026`，原始输出在 `data/sim/matchups-look-2500-2026.txt`）；
* 考虑对手的 AI，每套牌用自我对战调出来的权重（`tunedPlans`，见 `Tune.lean`），同样 5000 局
  （`lake exe simulate tuned-look 2500 2026`，原始输出在 `data/sim/matchups-tuned-look-2500-2026.txt`）。

贪心 AI 的表：

| 编号 | 牌组 | 对快攻猎人 | 对控制法师 | 对中速战士 | 对圣盾骑士 |
|---|---|---|---|---|---|
| 0 | 快攻猎人 | 50 | 71.43 | 34.30 | 26.49 |
| 1 | 控制法师 | 28.57 | 50 | 29.73 | 15.17 |
| 2 | 中速战士 | 65.70 | 70.27 | 50 | 27.91 |
| 3 | 圣盾骑士 | 73.51 | 84.83 | 72.09 | 50 |

整回合搜索 AI 的表：

| 编号 | 牌组 | 对快攻猎人 | 对控制法师 | 对中速战士 | 对圣盾骑士 |
|---|---|---|---|---|---|
| 0 | 快攻猎人 | 50 | 76.41 | 29.11 | 30.82 |
| 1 | 控制法师 | 23.59 | 50 | 30.67 | 20.94 |
| 2 | 中速战士 | 70.89 | 69.33 | 50 | 27.85 |
| 3 | 圣盾骑士 | 69.18 | 79.06 | 72.15 | 50 |

考虑对手的 AI 的表：

| 编号 | 牌组 | 对快攻猎人 | 对控制法师 | 对中速战士 | 对圣盾骑士 |
|---|---|---|---|---|---|
| 0 | 快攻猎人 | 50 | 67.94 | 17.12 | 16.76 |
| 1 | 控制法师 | 32.06 | 50 | 36.64 | 27.62 |
| 2 | 中速战士 | 82.88 | 63.36 | 50 | 25.54 |
| 3 | 圣盾骑士 | 83.24 | 72.38 | 74.46 | 50 |

考虑对手的 AI、每套牌自己的权重：

| 编号 | 牌组 | 对快攻猎人 | 对控制法师 | 对中速战士 | 对圣盾骑士 |
|---|---|---|---|---|---|
| 0 | 快攻猎人 | 50 | 61.52 | 17.98 | 15.86 |
| 1 | 控制法师 | 38.48 | 50 | 39.62 | 26.76 |
| 2 | 中速战士 | 82.02 | 60.38 | 50 | 20.58 |
| 3 | 圣盾骑士 | 84.14 | 73.24 | 79.42 | 50 |

**这几张表是统计结论，不是证明**：它们是有限次对局的频率，而且是「这个 AI 打这几套牌」的胜率。
下面的定理分三种：
* 关于表本身的结论（`sim_*` 是贪心 AI 的表，`search_*` 是搜索 AI 的表，`look_*` 是考虑对手的 AI 的表，
  `tuned_*` 是每套牌用自己的权重的表）：
  对这张表严格成立；
* 稳健的结论（`robust_*`）：只假设真实的对阵表和贪心 AI 的表每一格相差不超过 1/50，对所有这样的表都成立。
  「每一格相差不超过 1/50」本身是统计上的判断：每一格是 10000 局独立对局的平均，
  按 Hoeffding 不等式，一格的误差超过 1/50 的概率不超过 2·e^(−2·10000·(1/50)²) = 2e⁻⁸ ≈ 0.07%，
  六格（另外六格由 `W i j + W j i = 1` 决定）同时都在 1/50 以内的概率至少 99.5%。
  这一步没有在 Lean 里证明。
* 误差更大时的结论（`wide_*`）：每一格相差不超过 15 个百分点，对四张表都成立。
  考虑对手的 AI 的两张表每一格只有 5000 局，抽样误差按 1/30 算（`look_robust_*`、`tuned_robust_*`），由 `wide_*` 得到。
-/

namespace Hearthstone.MetaSim

open Hearthstone.Meta

/-- 牌组名称 -/
def names : List String := ["快攻猎人", "控制法师", "中速战士", "圣盾骑士"]

/-! ## 贪心 AI 的表 -/

/-- 模拟出来的对阵表（贪心 AI） -/
def simTable : Table :=
  [ [1/2, 7143/10000, 343/1000, 2649/10000],
    [2857/10000, 1/2, 2973/10000, 1517/10000],
    [657/1000, 7027/10000, 1/2, 2791/10000],
    [7351/10000, 8483/10000, 7209/10000, 1/2] ]

/-- 只带圣盾骑士 -/
def paladinOnly : Mix := pure 4 3

/-- 允许的误差 -/
def δ : Rat := 1 / 50

theorem sim_size : simTable.size = 4 := rfl

theorem sim_table : IsTable simTable := by decide +kernel

/-! ## 关于这张表本身 -/

/-- **圣盾骑士全面压制其他三套牌**：对每一套牌，圣盾骑士的胜率都更高 -/
theorem sim_paladin_dominates :
    Dominates simTable 3 0 ∧ Dominates simTable 3 1 ∧ Dominates simTable 3 2 := by decide +kernel

/-- 中速战士没有全面压制快攻猎人：快攻猎人打控制法师比中速战士还好一点（71.43% 对 70.27%） -/
theorem sim_warrior_not_dominates_hunter : ¬ Dominates simTable 2 0 := by decide +kernel

/-- 求解器给出的均衡：只带圣盾骑士 -/
theorem sim_solve : solve simTable = some [0, 0, 0, 1] := by decide +kernel

theorem sim_equilibrium : IsEquilibrium simTable paladinOnly := by decide +kernel

/-- 不带圣盾骑士的话（只看前三套牌），均衡是只带中速战士 -/
theorem sim_solve_without_paladin :
    solve ((simTable.take 3).map (·.take 3)) = some [0, 0, 1] := by decide +kernel

/-! ## 稳健的结论：真实的对阵表和模拟值每一格相差不超过 1/50 -/

section
variable {W : Table} (hs : W.size = 4) (hW : IsTable W) (hc : Close simTable.size δ simTable W)
include hs hc

/-- **圣盾骑士仍然全面压制其他三套牌**（最小的领先是对快攻猎人：73.51% 对 65.70%，远大于 2/50） -/
theorem robust_paladin_dominates : Dominates W 3 0 ∧ Dominates W 3 1 ∧ Dominates W 3 2 := by
  have hs' : W.size = simTable.size := hs
  refine ⟨?_, ?_, ?_⟩ <;>
    exact dominates_close hs' hc (by decide) (by decide) (by intro j hj; rw [sim_size] at hj; revert j; decide +kernel)

include hW in
/-- **唯一的均衡仍然是只带圣盾骑士**：任何均衡里，其他三套牌的占比都是 0 -/
theorem robust_unique {p : Mix} (hp : IsEquilibrium W p) :
    p.get 0 = 0 ∧ p.get 1 = 0 ∧ p.get 2 = 0 ∧ p.get 3 = 1 := by
  obtain ⟨d0, d1, d2⟩ := robust_paladin_dominates hs hc
  have h0 := dominated_unused hW hp (by omega) (by omega) d0
  have h1 := dominated_unused hW hp (by omega) (by omega) d1
  have h2 := dominated_unused hW hp (by omega) (by omega) d2
  have hsum := hp.1.2
  rw [hs] at hsum
  simp only [sumN] at hsum
  refine ⟨h0, h1, h2, ?_⟩
  grind

/-- **只带圣盾骑士，不管对手的环境是什么，期望胜率至少 1/2 − 1/50 = 48%** -/
theorem robust_guarantee {q : Mix} (hq : IsMix 4 q) : 1 / 2 - δ ≤ payoff W paladinOnly q :=
  equilibrium_close sim_table hs hc sim_equilibrium hq

end

/-! ## 整回合搜索 AI 的表 -/

/-- 模拟出来的对阵表（整回合搜索 AI） -/
def searchTable : Table :=
  [ [1/2, 7641/10000, 2911/10000, 1541/5000],
    [2359/10000, 1/2, 3067/10000, 1047/5000],
    [7089/10000, 6933/10000, 1/2, 557/2000],
    [3459/5000, 3953/5000, 1443/2000, 1/2] ]

theorem search_size : searchTable.size = 4 := rfl

theorem search_table : IsTable searchTable := by decide +kernel

/-- **圣盾骑士打赢其他每一套牌**（最小的领先是对快攻猎人：69.18%） -/
theorem search_beats_all : BeatsAll searchTable 3 := by decide +kernel

/-- 但它不再全面压制中速战士：打快攻猎人时，中速战士（70.89%）比圣盾骑士（69.18%）还好 -/
theorem search_not_dominates_warrior : ¬ Dominates searchTable 3 2 := by decide +kernel

/-- 它仍然全面压制快攻猎人和控制法师 -/
theorem search_dominates : Dominates searchTable 3 0 ∧ Dominates searchTable 3 1 := by decide +kernel

/-- 求解器给出的均衡：仍然是只带圣盾骑士 -/
theorem search_solve : solve searchTable = some [0, 0, 0, 1] := by decide +kernel

theorem search_equilibrium : IsEquilibrium searchTable paladinOnly := by decide +kernel

/-- 不带圣盾骑士的话，均衡仍然是只带中速战士 -/
theorem search_solve_without_paladin :
    solve ((searchTable.take 3).map (·.take 3)) = some [0, 0, 1] := by decide +kernel

/-- 换成搜索 AI：快攻猎人打控制法师从 71.43% 涨到 76.41%，控制法师打圣盾骑士从 15.17% 涨到 20.94%，
圣盾骑士打快攻猎人从 73.51% 降到 69.18%。AI 变强，并不是所有牌组都同样受益 -/
theorem search_vs_greedy :
    simTable.get 0 1 < searchTable.get 0 1 ∧ simTable.get 1 3 < searchTable.get 1 3 ∧
    searchTable.get 3 0 < simTable.get 3 0 := by decide +kernel

/-! ## 考虑对手的 AI 的表 -/

/-- 模拟出来的对阵表（考虑对手的 AI） -/
def lookTable : Table :=
  [ [1/2, 3397/5000, 107/625, 419/2500],
    [1603/5000, 1/2, 229/625, 1381/5000],
    [518/625, 396/625, 1/2, 1277/5000],
    [2081/2500, 3619/5000, 3723/5000, 1/2] ]

theorem look_size : lookTable.size = 4 := rfl

theorem look_table : IsTable lookTable := by decide +kernel

/-- **圣盾骑士仍然打赢其他每一套牌**（最小的领先是对控制法师：72.38%） -/
theorem look_beats_all : BeatsAll lookTable 3 := by decide +kernel

/-- 在这张表上圣盾骑士又全面压制其他三套牌了，但对中速战士的压制很薄：
打快攻猎人时圣盾骑士 83.24%，中速战士 82.88%，只差 0.36 个百分点，在抽样误差之内 -/
theorem look_dominates :
    Dominates lookTable 3 0 ∧ Dominates lookTable 3 1 ∧ Dominates lookTable 3 2 := by decide +kernel

/-- 求解器给出的均衡：仍然是只带圣盾骑士 -/
theorem look_solve : solve lookTable = some [0, 0, 0, 1] := by decide +kernel

theorem look_equilibrium : IsEquilibrium lookTable paladinOnly := by decide +kernel

/-- 不带圣盾骑士的话，均衡仍然是只带中速战士 -/
theorem look_solve_without_paladin :
    solve ((lookTable.take 3).map (·.take 3)) = some [0, 0, 1] := by decide +kernel

/-- 换成考虑对手的 AI：快攻猎人打中速战士、圣盾骑士分别掉了 12 和 14 个百分点（29.11% → 17.12%，30.82% → 16.76%），
控制法师打中速战士、圣盾骑士分别涨了 6 和 6.7 个百分点（30.67% → 36.64%，20.94% → 27.62%）。
会为下回合着想的 AI 更会防守，最吃亏的是靠前几回合打脸的快攻牌 -/
theorem look_vs_search :
    lookTable.get 0 2 + 11 / 100 < searchTable.get 0 2 ∧ lookTable.get 0 3 + 14 / 100 < searchTable.get 0 3 ∧
    searchTable.get 1 2 + 59 / 1000 < lookTable.get 1 2 ∧ searchTable.get 1 3 + 59 / 1000 < lookTable.get 1 3 := by
  decide +kernel

/-! ## 每套牌用自己的权重

第三步：每套牌用自我对战调出自己的权重（`Tune.lean`），再用考虑对手的 AI 打一遍。 -/

/-- 模拟出来的对阵表（考虑对手的 AI，每套牌自己的权重） -/
def tunedTable : Table :=
  [ [1/2, 769/1250, 899/5000, 793/5000],
    [481/1250, 1/2, 1981/5000, 669/2500],
    [4101/5000, 3019/5000, 1/2, 1029/5000],
    [4207/5000, 1831/2500, 3971/5000, 1/2] ]

theorem tuned_size : tunedTable.size = 4 := rfl

theorem tuned_table : IsTable tunedTable := by decide +kernel

/-- **圣盾骑士仍然打赢其他每一套牌**（最小的领先是对控制法师：73.24%） -/
theorem tuned_beats_all : BeatsAll tunedTable 3 := by decide +kernel

/-- 圣盾骑士全面压制其他三套牌；对中速战士的压制仍然不厚（打快攻猎人 84.14% 对 82.02%） -/
theorem tuned_dominates :
    Dominates tunedTable 3 0 ∧ Dominates tunedTable 3 1 ∧ Dominates tunedTable 3 2 := by decide +kernel

/-- 均衡仍然是只带圣盾骑士 -/
theorem tuned_solve : solve tunedTable = some [0, 0, 0, 1] := by decide +kernel

/-- 不带圣盾骑士的话，均衡仍然是只带中速战士 -/
theorem tuned_solve_without_paladin :
    solve ((tunedTable.take 3).map (·.take 3)) = some [0, 0, 1] := by decide +kernel

/-- 和所有牌组用同一套权重比：控制法师打快攻猎人从 32.06% 涨到 38.48%、打中速战士从 36.64% 涨到 39.62%
（调权重时控制法师学到了更看重敌方随从的攻击力、不急着打脸），
圣盾骑士打中速战士从 74.46% 涨到 79.42% -/
theorem tuned_vs_look :
    lookTable.get 1 0 + 6 / 100 < tunedTable.get 1 0 ∧ lookTable.get 1 2 + 29 / 1000 < tunedTable.get 1 2 ∧
    lookTable.get 3 2 + 49 / 1000 < tunedTable.get 3 2 := by decide +kernel

/-! ## 误差大到 15 个百分点也成立的结论

四张表上，圣盾骑士对其他每一套牌的胜率都至少 69%，比 1/2 多出 19 个百分点以上。
所以只要真实的对阵表每一格和模拟值相差不超过 15 个百分点（远远超过抽样误差），
「打赢其他每一套牌」就仍然成立（`beatsAll_close`），于是只带圣盾骑士仍然是唯一的均衡，
而且不管环境是什么，圣盾骑士的期望胜率都至少 1/2。
这可以用来回答「换一个水平差不多的 AI，结论会不会变」：只要每一格的变化不超过 15 个百分点，就不会变。
（「不超过 15 个百分点」本身没有保证。贪心换成搜索，每一格的变化不到 6 个百分点；
搜索换成考虑对手，变化最大的一格是 14 个百分点（快攻猎人打圣盾骑士），已经接近这个界限；
再换成每套牌自己的权重，变化最大的一格是 6.4 个百分点（快攻猎人打控制法师）。） -/

/-- 大的误差：15 个百分点 -/
def δwide : Rat := 3 / 20

section
variable {W : Table} (hs : W.size = 4) (hW : IsTable W)
include hs

/-- 四张表中的一张 -/
def Simulated (T : Table) : Prop := T = simTable ∨ T = searchTable ∨ T = lookTable ∨ T = tunedTable

/-- 一张和 `T` 每一格相差不超过 15 个百分点的表，圣盾骑士仍然打赢其他每一套牌（`T` 是四张表中的一张） -/
theorem wide_beats_all {T : Table} (hT : Simulated T) (hc : Close T.size δwide T W) :
    BeatsAll W 3 := by
  rcases hT with rfl | rfl | rfl | rfl
  · exact beatsAll_close hs hc (by decide) (by intro i hi; rw [sim_size] at hi; revert i; decide +kernel)
  · exact beatsAll_close hs hc (by decide) (by intro i hi; rw [search_size] at hi; revert i; decide +kernel)
  · exact beatsAll_close hs hc (by decide) (by intro i hi; rw [look_size] at hi; revert i; decide +kernel)
  · exact beatsAll_close hs hc (by decide) (by intro i hi; rw [tuned_size] at hi; revert i; decide +kernel)

include hW in
/-- **误差 15 个百分点之内，唯一的均衡仍然是只带圣盾骑士** -/
theorem wide_unique {T : Table} (hT : Simulated T) (hc : Close T.size δwide T W)
    {p : Mix} (hp : IsEquilibrium W p) :
    p.get 0 = 0 ∧ p.get 1 = 0 ∧ p.get 2 = 0 ∧ p.get 3 = 1 := by
  have hb := wide_beats_all hs hT hc
  have h := beatsAll_unique hW hp (by omega) hb
  have h0 := h 0 (by omega) (by decide)
  have h1 := h 1 (by omega) (by decide)
  have h2 := h 2 (by omega) (by decide)
  have hsum := hp.1.2
  rw [hs] at hsum
  simp only [sumN] at hsum
  refine ⟨h0, h1, h2, ?_⟩
  grind

include hW in
/-- **误差 15 个百分点之内，圣盾骑士在任何环境里的期望胜率都至少 1/2** -/
theorem wide_guarantee {T : Table} (hT : Simulated T) (hc : Close T.size δwide T W)
    {q : Mix} (hq : IsMix 4 q) : 1 / 2 ≤ winRate W q 3 :=
  beatsAll_guarantee hW (by omega) (wide_beats_all hs hT hc) (hs ▸ hq)

/-! ### 考虑对手的 AI 的表的抽样误差

考虑对手的 AI 的两张表每一格只有 5000 局。按 Hoeffding 不等式，一格的误差超过 1/30 的概率不超过
2·e^(−2·5000·(1/30)²) = 2e^(−11.1) ≈ 0.003%，六格同时都在 1/30 以内的概率至少 99.98%。
1/30 比 15 个百分点小得多，所以上面的结论直接适用。 -/

/-- 考虑对手的 AI 的表允许的误差 -/
def δlook : Rat := 1 / 30

include hW in
/-- **真实的表和考虑对手的 AI 的表每一格相差不超过 1/30 时，唯一的均衡是只带圣盾骑士** -/
theorem look_robust_unique (hc : Close lookTable.size δlook lookTable W) {p : Mix} (hp : IsEquilibrium W p) :
    p.get 0 = 0 ∧ p.get 1 = 0 ∧ p.get 2 = 0 ∧ p.get 3 = 1 :=
  wide_unique hs hW (Or.inr (Or.inr (Or.inl rfl))) (hc.mono (by decide +kernel)) hp

include hW in
/-- 这时只带圣盾骑士在任何环境里的期望胜率都至少 1/2 -/
theorem look_robust_guarantee (hc : Close lookTable.size δlook lookTable W) {q : Mix} (hq : IsMix 4 q) :
    1 / 2 ≤ winRate W q 3 :=
  wide_guarantee hs hW (Or.inr (Or.inr (Or.inl rfl))) (hc.mono (by decide +kernel)) hq

include hW in
/-- 每套牌用自己的权重的表也是每一格 5000 局，误差同样按 1/30 算：唯一的均衡是只带圣盾骑士 -/
theorem tuned_robust_unique (hc : Close tunedTable.size δlook tunedTable W) {p : Mix} (hp : IsEquilibrium W p) :
    p.get 0 = 0 ∧ p.get 1 = 0 ∧ p.get 2 = 0 ∧ p.get 3 = 1 :=
  wide_unique hs hW (Or.inr (Or.inr (Or.inr rfl))) (hc.mono (by decide +kernel)) hp

include hW in
/-- 这时只带圣盾骑士在任何环境里的期望胜率都至少 1/2 -/
theorem tuned_robust_guarantee (hc : Close tunedTable.size δlook tunedTable W) {q : Mix} (hq : IsMix 4 q) :
    1 / 2 ≤ winRate W q 3 :=
  wide_guarantee hs hW (Or.inr (Or.inr (Or.inr rfl))) (hc.mono (by decide +kernel)) hq

end

end Hearthstone.MetaSim
