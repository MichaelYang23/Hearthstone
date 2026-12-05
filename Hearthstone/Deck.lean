import Hearthstone.Random

/-!
# 组牌概率

残局问题问的是「这回合怎么打」；组牌问题问的是「这套牌**多大概率**能摸到想要的牌」。

这里把一套牌抽象成「每一类牌有几张」（`Counts`）。一类牌可以是一张具体的牌（比如「火球」），
也可以是一个类别（比如「所有 2 费随从」）。

**概率的定义**：牌库是均匀洗好的，所以连抽 `n` 张时，`N` 张牌的每一种抽牌顺序都等可能，
一共有 `N (N-1) ⋯ (N-n+1)` 种（`falling N n`）。一个事件的概率就是
「满足它的抽牌顺序数 / 全部抽牌顺序数」。
这里所有的计数都是自然数，最后才做一次除法；这样 Lean 的内核算起来也快得多。

* `drawN n`：连抽 `n` 张之后，每一种（手牌，牌库）各对应多少种抽牌顺序；
* `Plan`：要检查的目标，比如「第 4 回合前摸到火球」，或者「第 1、2、3 回合分别有 1、2、3 费的牌」；
* 换牌（mulligan）：看到起手牌之后，选择换掉其中一部分。最优换牌就是对所有换法取最大值
  （和 `Random.lean` 里的 expectimax 一样）。

规则（和真实游戏一致）：先手起手 3 张，后手起手 4 张；换牌时先从牌库补抽，再把换掉的牌洗回牌库
（所以不会换回刚换掉的牌）；之后每回合开始抽一张。后手的幸运币不影响抽牌，这里不考虑。

主要结论：

* `hit_prob`（超几何分布）：`k` 张关键牌、`o` 张其他牌，抽 `n` 张至少摸到一张关键牌的概率是
  `1 - falling o n / falling (k + o) n`；
* `hit_prob_mono`：把一张其他牌换成关键牌，摸到关键牌的概率不会降低；
* `strategyProb_le_bestProb`：最优换牌不劣于任何换牌策略（`keepProb_le_bestProb`：不劣于不换牌）；
* `bestProbFast_eq`、`strategyProbFast_eq`：查表的快速算法和定义给出同样的结果。

具体牌组的计算见 `DeckExamples.lean`。
-/

namespace Hearthstone.Deck

open Hearthstone

/-! ## 按种类计数 -/

/-- 第 `i` 项是第 `i` 类牌的张数 -/
abbrev Counts := List Nat

def Counts.num (c : Counts) (i : Nat) : Nat := c.getD i 0
def Counts.inc (c : Counts) (i : Nat) : Counts := updateAt (· + 1) c i
def Counts.dec (c : Counts) (i : Nat) : Counts := updateAt (· - 1) c i
def Counts.add (a b : Counts) : Counts := List.zipWith (· + ·) a b
def Counts.sub (a b : Counts) : Counts := List.zipWith (· - ·) a b

/-- 手里至少有一张第 `i` 类牌 -/
def has (i : Nat) (hand : Counts) : Bool := decide (1 ≤ hand.num i)

/-- 手牌和牌库 -/
structure HandDeck where
  hand : Counts
  deck : Counts
  deriving Repr, DecidableEq

/-- 一局开始：手牌为空，牌库是整套牌 -/
def HandDeck.start (deck : Counts) : HandDeck := { hand := deck.map (fun _ => 0), deck }

/-- 下降阶乘 `n (n-1) ⋯ (n-k+1)`：从 `n` 张牌里按顺序抽 `k` 张的方法数 -/
def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => n * falling (n - 1) k

/-! ## 计数表

`Tally α` 是一列「（方法数，结果）」。 -/

abbrev Tally (α : Type) := List (Nat × α)

namespace Tally

variable {α : Type}

/-- 按 `f` 加权求和：`∑ 方法数 × f(结果)` -/
def sumBy (t : Tally α) (f : α → Nat) : Nat := (t.map fun p => p.1 * f p.2).sum

variable [DecidableEq α]

/-- 把一个结果加进计数表；已经有这个结果的话，方法数相加 -/
def insert (p : Nat × α) : Tally α → Tally α
  | [] => [p]
  | q :: t => if p.2 = q.2 then (p.1 + q.1, q.2) :: t else q :: insert p t

/-- 合并相同的结果：很多抽牌顺序会得到同样的手牌，合并后计算量小得多 -/
def merge (t : Tally α) : Tally α := t.foldr insert []

end Tally

/-! ## 抽牌 -/

/-- 抽一张：抽到第 `i` 类牌的方法数是第 `i` 类牌剩下的张数 -/
def drawOne (x : HandDeck) : Tally HandDeck :=
  ((List.range x.deck.length).filter (fun i => 0 < x.deck.num i)).map fun i =>
    (x.deck.num i, { hand := x.hand.inc i, deck := x.deck.dec i })

/-- 连抽 `n` 张：每一种结果各对应多少种抽牌顺序（每抽一张就合并一次相同的结果） -/
def drawN : Nat → HandDeck → Tally HandDeck
  | 0, x => [(1, x)]
  | n + 1, x => Tally.merge ((drawN n x).flatMap fun p => (drawOne p.2).map fun q => (p.1 * q.1, q.2))

/-! ## 目标 -/

/-- 一个目标：依次是「再抽几张，这时手牌要满足什么」。 -/
abbrev Plan := List (Nat × (Counts → Bool))

/-- 目标一共要抽几张 -/
def Plan.draws (plan : Plan) : Nat := (plan.map Prod.fst).sum

/-- 从 `x` 出发，按顺序完成 `plan` 中每一项检查的抽牌顺序数 -/
def planCount (x : HandDeck) : Plan → Nat
  | [] => 1
  | (k, goal) :: rest => (drawN k x).sumBy fun y => if goal y.hand then planCount y rest else 0

/-- 从 `x` 出发完成 `plan` 的概率 -/
def planProb (x : HandDeck) (plan : Plan) : Rat :=
  (planCount x plan : Rat) / (falling x.deck.sum plan.draws : Rat)

/-- 第 `t` 回合（含这回合开始时的抽牌）之前，手牌满足 `goal` -/
def byTurn (t : Nat) (goal : Counts → Bool) : Plan := [(t, goal)]

/-- 完美曲线：第 1、2、3 回合分别有第 0、1、2 类牌（1、2、3 费）可以打出 -/
def curve : Plan := [(1, has 0), (1, has 1), (1, has 2)]

/-! ## 起手与换牌 -/

/-- 起手张数：先手 3 张，后手 4 张 -/
def openingSize (first : Bool) : Nat := if first then 3 else 4

/-- 起手：每一种起手牌各对应多少种抽牌顺序 -/
def opening (deck : Counts) (first : Bool) : Tally HandDeck :=
  drawN (openingSize first) (HandDeck.start deck)

/-- 所有换牌选择：每类牌换掉 0 张到（手里这类牌的张数）张 -/
def tossChoices : Counts → List Counts
  | [] => [[]]
  | c :: cs => (List.range (c + 1)).flatMap fun k => (tossChoices cs).map (k :: ·)

/-- 换掉 `toss`：先把它们放在一边，从牌库补抽同样多张，再把换掉的牌洗回牌库 -/
def mulligan (toss : Counts) (x : HandDeck) : Tally HandDeck :=
  (drawN toss.sum { hand := x.hand.sub toss, deck := x.deck }).map fun p =>
    (p.1, { p.2 with deck := p.2.deck.add toss })

/-- 起手为 `x` 时，换掉 `toss` 之后完成目标的概率。
抽牌顺序 = 补抽的顺序 × 之后抽牌的顺序（换掉的牌洗回去了，牌库张数不变）。 -/
def tossProb (plan : Plan) (x : HandDeck) (toss : Counts) : Rat :=
  ((mulligan toss x).sumBy (planCount · plan) : Rat) /
    ((falling x.deck.sum toss.sum * falling x.deck.sum plan.draws : Nat) : Rat)

/-- 按策略换牌：`strat` 看着起手牌决定换掉哪些 -/
def strategyProb (deck : Counts) (first : Bool) (plan : Plan) (strat : Counts → Counts) : Rat :=
  ((opening deck first).map fun p => (p.1 : Rat) * tossProb plan p.2 (strat p.2.hand)).sum /
    (falling deck.sum (openingSize first) : Rat)

/-- 不换牌 -/
def keepProb (deck : Counts) (first : Bool) (plan : Plan) : Rat :=
  strategyProb deck first plan (fun hand => hand.map fun _ => 0)

/-- 最优换牌：看到起手牌之后，选择让成功概率最大的换法 -/
def bestProb (deck : Counts) (first : Bool) (plan : Plan) : Rat :=
  ((opening deck first).map fun p =>
      (p.1 : Rat) * maxList ((tossChoices p.2.hand).map (tossProb plan p.2))).sum /
    (falling deck.sum (openingSize first) : Rat)

/-! ## 更快的算法：查表

换牌之后的局面，和某个起手局面是一样的（手牌张数相同，牌库 = 整套牌 − 手牌）。
所以先把每个起手局面完成目标的方法数算好放进表里，换牌之后直接查表，不再重复计算。
表里查不到时就直接计算，所以查表**永远不会改变结果**（`lookupOr_eq`），
`bestProbFast`、`strategyProbFast` 和上面的定义相等（`bestProbFast_eq`、`strategyProbFast_eq`）。 -/

/-- 查表用的键：把手牌编码成一个数（各类牌的张数作为 64 进制的各位） -/
def handKey (h : Counts) : Nat := h.foldr (fun a acc => a + 64 * acc) 0

/-- 查表：先按键找，找到之后再确认局面完全相同才用表里的值；否则用 `f` 直接算 -/
def lookupOr (table : List (Nat × HandDeck × Nat)) (f : HandDeck → Nat) (y : HandDeck) : Nat :=
  match table.find? (fun e => e.1 == handKey y.hand) with
  | some e => if e.2.1 = y then e.2.2 else f y
  | none => f y

/-- 只要表里的每一项都是 `(键, z, f z)`，查表就等于直接计算 -/
theorem lookupOr_eq (l : List HandDeck) (f : HandDeck → Nat) (y : HandDeck) :
    lookupOr (l.map fun z => (handKey z.hand, z, f z)) f y = f y := by
  unfold lookupOr
  cases h : (l.map fun z => (handKey z.hand, z, f z)).find? (fun e => e.1 == handKey y.hand) with
  | none => rfl
  | some e =>
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    simp only
    split
    · rename_i hz; rw [hz]
    · rfl

/-- 每个起手局面完成目标的方法数 -/
def planTable (deck : Counts) (first : Bool) (plan : Plan) : List (Nat × HandDeck × Nat) :=
  (opening deck first).map fun p => (handKey p.2.hand, p.2, planCount p.2 plan)

/-- `tossProb`，但完成目标的方法数由 `count` 给出 -/
def tossProbWith (count : HandDeck → Nat) (plan : Plan) (x : HandDeck) (toss : Counts) : Rat :=
  ((mulligan toss x).sumBy count : Rat) /
    ((falling x.deck.sum toss.sum * falling x.deck.sum plan.draws : Nat) : Rat)

def strategyProbFast (deck : Counts) (first : Bool) (plan : Plan) (strat : Counts → Counts) : Rat :=
  let count := lookupOr (planTable deck first plan) (planCount · plan)
  ((opening deck first).map fun p => (p.1 : Rat) * tossProbWith count plan p.2 (strat p.2.hand)).sum /
    (falling deck.sum (openingSize first) : Rat)

def bestProbFast (deck : Counts) (first : Bool) (plan : Plan) : Rat :=
  let count := lookupOr (planTable deck first plan) (planCount · plan)
  ((opening deck first).map fun p =>
      (p.1 : Rat) * maxList ((tossChoices p.2.hand).map (tossProbWith count plan p.2))).sum /
    (falling deck.sum (openingSize first) : Rat)

theorem count_eq (deck : Counts) (first : Bool) (plan : Plan) :
    lookupOr (planTable deck first plan) (planCount · plan) = (planCount · plan) := by
  funext y
  have h := lookupOr_eq ((opening deck first).map Prod.snd) (planCount · plan) y
  rw [List.map_map] at h
  exact h

theorem strategyProbFast_eq (deck : Counts) (first : Bool) (plan : Plan) (strat : Counts → Counts) :
    strategyProbFast deck first plan strat = strategyProb deck first plan strat := by
  simp only [strategyProbFast, count_eq]
  rfl

theorem bestProbFast_eq (deck : Counts) (first : Bool) (plan : Plan) :
    bestProbFast deck first plan = bestProb deck first plan := by
  simp only [bestProbFast, count_eq]
  rfl

/-! ## 计数表的引理 -/

namespace Tally

variable {α : Type}

@[simp] theorem sumBy_nil (f : α → Nat) : sumBy [] f = 0 := rfl

@[simp] theorem sumBy_cons (p : Nat × α) (t : Tally α) (f : α → Nat) :
    sumBy (p :: t) f = p.1 * f p.2 + sumBy t f := by
  simp [sumBy]

theorem sumBy_congr {t : Tally α} {f g : α → Nat} (h : ∀ p ∈ t, f p.2 = g p.2) :
    sumBy t f = sumBy t g := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    simp only [sumBy_cons]
    rw [h p (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem sumBy_add (t : Tally α) (f g : α → Nat) :
    sumBy t f + sumBy t g = sumBy t (fun y => f y + g y) := by
  induction t with
  | nil => rfl
  | cons p t ih => simp only [sumBy_cons, Nat.mul_add]; omega

theorem sumBy_scale (c : Nat) (t : Tally α) (f : α → Nat) :
    sumBy (t.map fun q => (c * q.1, q.2)) f = c * sumBy t f := by
  induction t with
  | nil => simp
  | cons q t ih => simp only [List.map_cons, sumBy_cons, ih, Nat.mul_add, Nat.mul_assoc]

theorem sumBy_bind (t : Tally α) (g : α → Tally α) (f : α → Nat) :
    sumBy (t.flatMap fun p => (g p.2).map fun q => (p.1 * q.1, q.2)) f =
      sumBy t (fun y => sumBy (g y) f) := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    have h := sumBy_scale p.1 (g p.2) f
    simp only [sumBy] at h ih ⊢
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      h, ih]

variable [DecidableEq α]

theorem sumBy_insert (p : Nat × α) (t : Tally α) (f : α → Nat) :
    sumBy (insert p t) f = p.1 * f p.2 + sumBy t f := by
  induction t with
  | nil => simp [insert]
  | cons q t ih =>
    unfold insert
    split
    · rename_i h
      simp only [sumBy_cons, h, Nat.add_mul]
      omega
    · simp only [sumBy_cons, ih]
      omega

/-- 合并相同的结果不改变任何加权和 -/
theorem sumBy_merge (t : Tally α) (f : α → Nat) : sumBy (merge t) f = sumBy t f := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    show sumBy (insert p (merge t)) f = _
    rw [sumBy_insert, ih, sumBy_cons]

end Tally

/-! ## 连抽的两种拆法 -/

/-- 先抽 `n` 张，再抽一张 -/
theorem drawN_succ_sumBy (n : Nat) (x : HandDeck) (f : HandDeck → Nat) :
    (drawN (n + 1) x).sumBy f = (drawN n x).sumBy (fun y => (drawOne y).sumBy f) := by
  simp only [drawN, Tally.sumBy_merge, Tally.sumBy_bind]

/-- 先抽一张，再抽 `n` 张 -/
theorem drawN_succ_sumBy' (n : Nat) :
    ∀ (x : HandDeck) (f : HandDeck → Nat),
      (drawN (n + 1) x).sumBy f = (drawOne x).sumBy (fun y => (drawN n y).sumBy f) := by
  induction n with
  | zero =>
    intro x f
    rw [drawN_succ_sumBy]
    simp [drawN]
  | succ n ih =>
    intro x f
    rw [drawN_succ_sumBy, ih]
    apply Tally.sumBy_congr
    intro p _
    rw [drawN_succ_sumBy]

/-! ## 超几何分布：只有「关键牌」和「其他牌」两类的牌库 -/

/-- 两类牌的牌库，抽一张：`k` 种方法抽到关键牌，`o` 种方法抽到其他牌 -/
theorem drawOne_two (a b k o : Nat) (f : HandDeck → Nat) :
    (drawOne ⟨[a, b], [k, o]⟩).sumBy f =
      k * f ⟨[a + 1, b], [k - 1, o]⟩ + o * f ⟨[a, b + 1], [k, o - 1]⟩ := by
  cases k <;> cases o <;>
    simp [drawOne, Counts.num, Counts.inc, Counts.dec, updateAt, List.range_succ, List.filter]

theorem falling_succ' (n k : Nat) : falling n (k + 1) = n * falling (n - 1) k := rfl

/-- 抽牌顺序的总数是 `falling (k + o) n` -/
theorem total_two (n : Nat) :
    ∀ a b k o : Nat, (drawN n ⟨[a, b], [k, o]⟩).sumBy (fun _ => 1) = falling (k + o) n := by
  induction n with
  | zero => intro a b k o; simp [drawN, falling]
  | succ n ih =>
    intro a b k o
    rw [drawN_succ_sumBy', drawOne_two, ih, ih, falling_succ']
    rcases k with _ | k <;> rcases o with _ | o
    · simp
    · simp
    · simp
    · rw [show k + 1 - 1 + (o + 1) = k + 1 + (o + 1) - 1 by omega,
        show k + 1 + (o + 1 - 1) = k + 1 + (o + 1) - 1 by omega, ← Nat.add_mul]

/-- `n` 张里一张关键牌都没有的抽牌顺序数：`falling o n`（手里本来就有关键牌的话是 0） -/
theorem miss_two (n : Nat) :
    ∀ a b k o : Nat, (drawN n ⟨[a, b], [k, o]⟩).sumBy (fun y => if has 0 y.hand then 0 else 1) =
      if 1 ≤ a then 0 else falling o n := by
  induction n with
  | zero =>
    intro a b k o
    by_cases ha : 1 ≤ a <;> simp [drawN, falling, has, Counts.num, ha]
  | succ n ih =>
    intro a b k o
    rw [drawN_succ_sumBy', drawOne_two, ih, ih, falling_succ']
    by_cases ha : 1 ≤ a <;> simp [ha]

theorem falling_mono (n : Nat) : ∀ {a b : Nat}, a ≤ b → falling a n ≤ falling b n := by
  induction n with
  | zero => intro a b _; exact Nat.le_refl _
  | succ n ih =>
    intro a b h
    exact Nat.mul_le_mul h (ih (by omega))

theorem falling_pos (n : Nat) : ∀ {m : Nat}, n ≤ m → 0 < falling m n := by
  induction n with
  | zero => intro m _; exact Nat.one_pos
  | succ n ih =>
    intro m h
    exact Nat.mul_pos (by omega) (ih (by omega))

/-- **超几何分布**：牌库里 `k` 张关键牌、`o` 张其他牌，抽 `n` 张至少摸到一张关键牌的概率是
`1 - falling o n / falling (k + o) n`，也就是 `1 - C(o, n) / C(k + o, n)`。 -/
theorem hit_prob (k o n : Nat) (h : n ≤ k + o) :
    planProb (HandDeck.start [k, o]) (byTurn n (has 0)) =
      1 - (falling o n : Rat) / (falling (k + o) n : Rat) := by
  have htot := total_two n 0 0 k o
  have hmiss := miss_two n 0 0 k o
  have hadd := Tally.sumBy_add (drawN n ⟨[0, 0], [k, o]⟩)
    (fun y => if has 0 y.hand then 1 else 0) (fun y => if has 0 y.hand then 0 else 1)
  have hsplit : (fun y : HandDeck => (if has 0 y.hand then 1 else 0) + (if has 0 y.hand then 0 else 1))
      = (fun _ => 1) := by
    funext y; split <;> rfl
  rw [hsplit, htot, hmiss] at hadd
  have h10 : ¬ (1 ≤ 0) := by decide
  simp only [h10, ↓reduceIte] at hadd
  have hcount : planCount (HandDeck.start [k, o]) (byTurn n (has 0)) =
      (drawN n ⟨[0, 0], [k, o]⟩).sumBy (fun y => if has 0 y.hand then 1 else 0) := by
    simp only [planCount, byTurn, HandDeck.start, List.map]
  have hpos : (0 : Rat) < (falling (k + o) n : Rat) := Rat.natCast_pos.mpr (falling_pos n h)
  have hcast : ((planCount (HandDeck.start [k, o]) (byTurn n (has 0)) : Nat) : Rat) +
      (falling o n : Rat) = (falling (k + o) n : Rat) := by
    rw [hcount, ← Rat.natCast_add, hadd]
  unfold planProb
  simp only [HandDeck.start, List.map, List.sum_cons, List.sum_nil, Nat.add_zero, byTurn,
    Plan.draws, List.map_cons] at hcast ⊢
  grind

/-- **多带一张关键牌不会更差**：把一张其他牌换成关键牌，`n` 张以内摸到关键牌的概率不会降低 -/
theorem hit_prob_mono (k o n : Nat) (h : n ≤ k + o + 1) :
    planProb (HandDeck.start [k, o + 1]) (byTurn n (has 0)) ≤
      planProb (HandDeck.start [k + 1, o]) (byTurn n (has 0)) := by
  rw [hit_prob k (o + 1) n (by omega), hit_prob (k + 1) o n (by omega),
    show k + 1 + o = k + (o + 1) by omega]
  have hm : (falling o n : Rat) ≤ (falling (o + 1) n : Rat) :=
    Rat.natCast_le_natCast.mpr (falling_mono n (Nat.le_succ o))
  have hpos : (0 : Rat) < (falling (k + (o + 1)) n : Rat) := Rat.natCast_pos.mpr (falling_pos n (by omega))
  have hinv : 0 ≤ (falling (k + (o + 1)) n : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hpos)
  have := Rat.mul_le_mul_of_nonneg_right hm hinv
  simp only [Rat.div_def]
  grind

/-! ## 最优换牌不劣于任何换牌策略 -/

/-- `toss` 是手牌 `hand` 的一种合法换法：类数相同，每类换掉的张数不超过手里的张数 -/
def validToss : Counts → Counts → Bool
  | [], [] => true
  | t :: ts, c :: cs => decide (t ≤ c) && validToss ts cs
  | _, _ => false

theorem mem_tossChoices : ∀ (toss hand : Counts), validToss toss hand = true →
    toss ∈ tossChoices hand
  | [], [], _ => List.mem_singleton_self _
  | t :: ts, c :: cs, h => by
    simp only [validToss, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (Nat.lt_succ_of_le h.1),
      List.mem_map.mpr ⟨ts, mem_tossChoices ts cs h.2, rfl⟩⟩
  | [], _ :: _, h => by simp [validToss] at h
  | _ :: _, [], h => by simp [validToss] at h

theorem sum_map_le {β : Type} (l : List β) (f g : β → Rat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Rat.le_refl
  | cons x l ih =>
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons]
    grind

theorem div_le_div_of_le {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := by
  have hinv : 0 ≤ c⁻¹ := by
    rcases Rat.le_iff_lt_or_eq.mp hc with hc | hc
    · exact Rat.le_of_lt (Rat.inv_pos.mpr hc)
    · rw [← hc, Rat.inv_zero]; exact Rat.le_refl
  simp only [Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right h hinv

/-- **最优换牌不劣于任何换牌策略**（只要策略每类牌换掉的张数不超过手里的张数） -/
theorem strategyProb_le_bestProb (deck : Counts) (first : Bool) (plan : Plan)
    (strat : Counts → Counts) (hstrat : ∀ hand, validToss (strat hand) hand = true) :
    strategyProb deck first plan strat ≤ bestProb deck first plan := by
  unfold strategyProb bestProb
  apply div_le_div_of_le _ (Rat.natCast_nonneg)
  apply sum_map_le
  intro p _
  have hle : tossProb plan p.2 (strat p.2.hand) ≤
      maxList ((tossChoices p.2.hand).map (tossProb plan p.2)) :=
    le_maxList (List.mem_map_of_mem (mem_tossChoices _ _ (hstrat p.2.hand)))
  exact Rat.mul_le_mul_of_nonneg_left hle Rat.natCast_nonneg

/-! ## 两种常用的换牌策略 -/

/-- 硬换：只留第 `i` 类牌，其他全部换掉 -/
def keepOnly : Nat → Counts → Counts
  | _, [] => []
  | 0, _ :: cs => 0 :: cs
  | i + 1, c :: cs => c :: keepOnly i cs

/-- 前 `k` 类牌各留一张（多余的换掉），其余各类全部换掉 -/
def keepOneEach : Nat → Counts → Counts
  | _, [] => []
  | 0, c :: cs => c :: keepOneEach 0 cs
  | k + 1, c :: cs => (c - 1) :: keepOneEach k cs

theorem validToss_self : ∀ hand : Counts, validToss hand hand = true
  | [] => rfl
  | c :: cs => by simp [validToss, validToss_self cs]

theorem keepOnly_valid : ∀ (i : Nat) (hand : Counts), validToss (keepOnly i hand) hand = true
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, c :: cs => by simp [keepOnly, validToss, validToss_self cs]
  | i + 1, c :: cs => by simp [keepOnly, validToss, keepOnly_valid i cs]

theorem keepOneEach_valid : ∀ (k : Nat) (hand : Counts), validToss (keepOneEach k hand) hand = true
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, c :: cs => by simp [keepOneEach, validToss, keepOneEach_valid 0 cs]
  | k + 1, c :: cs => by simp [keepOneEach, validToss, keepOneEach_valid k cs]

/-- 特别地，最优换牌不劣于不换牌 -/
theorem keepProb_le_bestProb (deck : Counts) (first : Bool) (plan : Plan) :
    keepProb deck first plan ≤ bestProb deck first plan := by
  apply strategyProb_le_bestProb
  intro hand
  induction hand with
  | nil => rfl
  | cons c cs ih => simpa [validToss] using ih

end Hearthstone.Deck
