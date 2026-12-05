import Hearthstone.Deck

/-!
# 组牌问题

用 `Deck.lean` 的模型回答几个组牌时常问的问题。所有概率都是精确的分数，
由 Lean 的内核算出来（`decide +kernel`）。为了让内核算得快，计算时用的是查表版本
`bestProbFast`、`strategyProbFast`，它们和原始定义相等（`bestProbFast_eq`、`strategyProbFast_eq`）。

牌组用「每一类牌的张数」表示，一共 30 张。
-/

namespace Hearthstone.DeckExamples

open Hearthstone Hearthstone.Deck

/-! ## 一、关键牌带一张还是两张？

第 0 类是关键牌（比如一张核心法术），第 1 类是其他牌。目标：第 4 回合（含当回合的抽牌）之前摸到关键牌。

| | 先手，不换牌 | 先手，最优换牌 | 后手，不换牌 | 后手，最优换牌 |
|---|---|---|---|---|
| 带 2 张 | 41.8% | 54.3% | 46.9% | 62.3% |
| 带 1 张 | 23.3% | 31.9% | 26.7% | 37.9% |

最优换牌就是「硬换」：只留关键牌，其他全换掉。
-/

def twoCopies : Counts := [2, 28]
def oneCopy : Counts := [1, 29]

/-- 第 4 回合之前摸到关键牌 -/
def keyByTurn4 : Plan := byTurn 4 (has 0)

/-- 不换牌时，先手到第 4 回合一共看到 7 张牌，就是超几何分布（`hit_prob`）：
`1 - C(28, 7) / C(30, 7) = 182/435` -/
theorem two_seven_cards : planProb (HandDeck.start twoCopies) (byTurn 7 (has 0)) = 182 / 435 := by
  rw [twoCopies, hit_prob 2 28 7 (by decide)]
  decide +kernel

theorem two_first_keep : keepProb twoCopies true keyByTurn4 = 182 / 435 := by
  unfold keepProb; rw [← strategyProbFast_eq]; decide +kernel

theorem two_first_best : bestProb twoCopies true keyByTurn4 = 27619 / 50895 := by
  rw [← bestProbFast_eq]; decide +kernel

/-- 硬换（只留关键牌）达到了最优 -/
theorem two_first_hard : strategyProb twoCopies true keyByTurn4 (keepOnly 0) = 27619 / 50895 := by
  rw [← strategyProbFast_eq]; decide +kernel

theorem two_second_keep : keepProb twoCopies false keyByTurn4 = 68 / 145 := by
  unfold keepProb; rw [← strategyProbFast_eq]; decide +kernel

theorem two_second_best : bestProb twoCopies false keyByTurn4 = 29338 / 47125 := by
  rw [← bestProbFast_eq]; decide +kernel

theorem two_second_hard : strategyProb twoCopies false keyByTurn4 (keepOnly 0) = 29338 / 47125 := by
  rw [← strategyProbFast_eq]; decide +kernel

theorem one_first_keep : keepProb oneCopy true keyByTurn4 = 7 / 30 := by
  unfold keepProb; rw [← strategyProbFast_eq]; decide +kernel

theorem one_first_best : bestProb oneCopy true keyByTurn4 = 43 / 135 := by
  rw [← bestProbFast_eq]; decide +kernel

theorem one_second_keep : keepProb oneCopy false keyByTurn4 = 4 / 15 := by
  unfold keepProb; rw [← strategyProbFast_eq]; decide +kernel

theorem one_second_best : bestProb oneCopy false keyByTurn4 = 74 / 195 := by
  rw [← bestProbFast_eq]; decide +kernel

/-! ## 二、完美曲线与换牌

牌组 A：4 张 1 费、6 张 2 费、4 张 3 费、16 张其他。先手。
目标：第 1、2、3 回合分别有 1、2、3 费的牌可以打出（`curve`）。

* 不换牌：15.1%；
* 留下所有 1～3 费的牌、换掉其他牌：28.5%；
* 每种费用**只留一张**，多余的同费用牌也换掉：30.2%。这正是最优换牌。

曲线每种费用只需要一张，第二张同费用的牌占了一个位置，却不提高成功率。
-/

def deckA : Counts := [4, 6, 4, 16]

theorem deckA_keep : keepProb deckA true curve = 269428 / 1781325 := by
  unfold keepProb; rw [← strategyProbFast_eq]; decide +kernel

/-- 留下所有 1～3 费的牌，只换掉其他牌 -/
theorem deckA_keepCurveCards :
    strategyProb deckA true curve (fun h => [0, 0, 0, h.num 3]) = 23548444 / 82704375 := by
  rw [← strategyProbFast_eq]; decide +kernel

/-- 每种费用只留一张 -/
theorem deckA_keepOneEach :
    strategyProb deckA true curve (keepOneEach 3) = 4726526566 / 15631126875 := by
  rw [← strategyProbFast_eq]; decide +kernel

/-- 最优换牌的成功率，和「每种费用只留一张」一样：这个策略就是最优的 -/
theorem deckA_best : bestProb deckA true curve = 4726526566 / 15631126875 := by
  rw [← bestProbFast_eq]; decide +kernel

/-! ## 三、多带两张 2 费随从

牌组 B：把牌组 A 里的两张其他牌换成 2 费随从：4 张 1 费、8 张 2 费、4 张 3 费、14 张其他。

* 牌组 B 只用「每种费用只留一张」，成功率就有 33.8%，已经超过牌组 A 的最优（30.2%）。
  再由「最优换牌不劣于任何策略」（`strategyProb_le_bestProb`），**不用算牌组 B 的最优值**，
  就证明了牌组 B 在最优换牌下更好；
* 但在牌组 B 里，「每种费用只留一张」不再是最优的：起手是「一张 2 费 + 两张其他」时，
  应该把 2 费也换掉，三张全换去找 1 费（2 费有 8 张，之后很容易再摸到）。
  同样的起手在牌组 A 里（只有 6 张 2 费），留下 2 费才是对的。
-/

def deckB : Counts := [4, 8, 4, 14]

theorem deckB_keepOneEach :
    strategyProb deckB true curve (keepOneEach 3) = 8806619008 / 26051878125 := by
  rw [← strategyProbFast_eq]; decide +kernel

/-- **牌组 B 比牌组 A 好**（双方都用最优换牌） -/
theorem deckB_better : bestProb deckA true curve < bestProb deckB true curve := by
  have h1 := strategyProb_le_bestProb deckB true curve _ (keepOneEach_valid 3)
  have h2 : bestProb deckA true curve < strategyProb deckB true curve (keepOneEach 3) := by
    rw [deckA_best, deckB_keepOneEach]; decide +kernel
  grind

/-- 牌组 B 起手「一张 2 费 + 两张其他」之后的局面 -/
def handB : HandDeck := ⟨[0, 1, 0, 2], [4, 7, 4, 12]⟩
/-- 牌组 A 同样的起手 -/
def handA : HandDeck := ⟨[0, 1, 0, 2], [4, 5, 4, 14]⟩

/-- 牌组 B：三张全换（20.1%）比留下 2 费（19.3%）好 -/
theorem handB_toss_all : tossProb curve handB [0, 0, 0, 2] < tossProb curve handB [0, 1, 0, 2] := by
  decide +kernel

/-- 牌组 A：反过来，留下 2 费（19.3%）比三张全换（16.3%）好 -/
theorem handA_keep_two : tossProb curve handA [0, 1, 0, 2] < tossProb curve handA [0, 0, 0, 2] := by
  decide +kernel

/-- 牌组 B 的改进换牌：起手是「一张 2 费 + 两张其他」时三张全换，其余和「每种费用只留一张」相同 -/
def improvedB (h : Counts) : Counts := if h = [0, 1, 0, 2] then [0, 1, 0, 2] else keepOneEach 3 h

theorem improvedB_valid (h : Counts) : validToss (improvedB h) h = true := by
  unfold improvedB
  split
  · rename_i hh; subst hh; rfl
  · exact keepOneEach_valid 3 h

/-- 所以在牌组 B 里，「每种费用只留一张」不是最优换牌 -/
theorem deckB_keepOneEach_not_best :
    strategyProb deckB true curve (keepOneEach 3) < bestProb deckB true curve := by
  have h1 := strategyProb_le_bestProb deckB true curve _ improvedB_valid
  have h2 : strategyProb deckB true curve (keepOneEach 3) < strategyProb deckB true curve improvedB := by
    rw [deckB_keepOneEach, ← strategyProbFast_eq]; decide +kernel
  grind

end Hearthstone.DeckExamples
