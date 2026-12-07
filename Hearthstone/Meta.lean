/-!
# 元博弈：给定对阵胜率表，该带哪套牌

天梯上的**环境**是各套牌的占比。知道了每两套牌之间的胜率（**对阵表**），就能回答：

* 某套牌在当前环境里的期望胜率是多少（`winRate`）；
* 当前环境里带哪套牌最好（`IsBest`），以及「混着带」会不会更好（`best_optimal`：不会）；
* 有没有一种「谁也针对不了」的选牌方式。

最后一个问题的答案是**均衡**（`IsEquilibrium`）：一种环境，其中没有任何一套牌的期望胜率超过 50%。
它同时是一种选牌方式：按均衡的比例随机选牌，不管对手的环境是什么，期望胜率都至少 50%
（`equilibrium_guarantee`）。这就是博弈论里对称零和博弈的纳什均衡。

对阵表只要求**常和**（`IsTable`）：第 `i` 套对第 `j` 套的胜率加上第 `j` 套对第 `i` 套的胜率等于 1
（不算平局；同一套牌内战是 50%）。对阵表从哪里来不重要：可以是 HSReplay 这样的统计数据，
也可以是模拟器跑出来的结果。所以这里的定理都是「如果对阵表是这样，那么……」。

主要结论：

* `payoff_swap`：按比例 `q` 选牌对环境 `p` 的期望胜率，加上按 `p` 选牌对环境 `q` 的期望胜率，等于 1；
* `best_optimal`：当前环境里最好的那套牌，不比任何「混着带」的方式差；
* `equilibrium_guarantee`：按均衡比例选牌，对任何环境的期望胜率都至少 1/2；
* `equilibrium_support`：均衡里出现的牌，在均衡环境里的胜率都恰好是 1/2；
* `equilibrium_cross`：`p`、`q` 都是均衡时，在 `p` 环境里胜率不到 1/2 的牌，在 `q` 里的占比是 0
  （用来证明均衡唯一）；
* `dominated_unused`：被另一套牌**全面压制**（对每一套牌的胜率都更低）的牌，在任何均衡里的占比都是 0；
* `solve_sound`：求解器 `solve` 给出的一定是均衡；
* `Table.symmetrize_table`：统计数据不完全常和时，取两个方向的平均之后一定常和。

具体的例子见 `MetaExamples.lean`。
-/

namespace Hearthstone.Meta

/-! ## 对阵表、环境、期望胜率 -/

/-- 对阵表：第 `i` 行第 `j` 列是第 `i` 套牌对第 `j` 套牌的胜率 -/
abbrev Table := List (List Rat)

/-- 环境（各套牌的占比），也可以看成选牌的比例 -/
abbrev Mix := List Rat

/-- 一共几套牌 -/
def Table.size (W : Table) : Nat := W.length

/-- 第 `i` 套牌对第 `j` 套牌的胜率 -/
def Table.get (W : Table) (i j : Nat) : Rat := (W.getD i []).getD j 0

/-- 第 `i` 套牌的占比 -/
def Mix.get (p : Mix) (i : Nat) : Rat := p.getD i 0

/-- `sumN n f = f 0 + f 1 + ⋯ + f (n-1)` -/
def sumN : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

/-- 第 `i` 套牌在环境 `p` 里的期望胜率：`Σⱼ W i j · p j` -/
def winRate (W : Table) (p : Mix) (i : Nat) : Rat :=
  sumN W.size fun j => W.get i j * p.get j

/-- 按比例 `q` 随机选牌，在环境 `p` 里的期望胜率：`Σᵢ q i · winRate p i` -/
def payoff (W : Table) (q p : Mix) : Rat :=
  sumN W.size fun i => q.get i * winRate W p i

/-- 对阵表常和：`W i j + W j i = 1`（特别地，内战胜率是 1/2） -/
def IsTable (W : Table) : Prop :=
  ∀ i, i < W.size → ∀ j, j < W.size → W.get i j + W.get j i = 1

/-- `n` 套牌的一个环境：占比都不是负数，加起来是 1 -/
def IsMix (n : Nat) (p : Mix) : Prop :=
  (∀ i, i < n → 0 ≤ p.get i) ∧ sumN n p.get = 1

/-- 在环境 `p` 里，第 `k` 套牌的期望胜率最高 -/
def IsBest (W : Table) (p : Mix) (k : Nat) : Prop :=
  k < W.size ∧ ∀ i, i < W.size → winRate W p i ≤ winRate W p k

/-- **均衡**：环境 `p` 里没有任何一套牌的期望胜率超过 1/2 -/
def IsEquilibrium (W : Table) (p : Mix) : Prop :=
  IsMix W.size p ∧ ∀ i, i < W.size → winRate W p i ≤ 1 / 2

/-- 第 `b` 套牌**全面压制**第 `a` 套牌：对每一套牌，`b` 的胜率都比 `a` 高 -/
def Dominates (W : Table) (b a : Nat) : Prop :=
  ∀ j, j < W.size → W.get a j < W.get b j

instance (W : Table) : Decidable (IsTable W) := by unfold IsTable; infer_instance
instance (n : Nat) (p : Mix) : Decidable (IsMix n p) := by unfold IsMix; infer_instance
instance (W : Table) (p : Mix) (k : Nat) : Decidable (IsBest W p k) := by
  unfold IsBest; infer_instance
instance (W : Table) (p : Mix) : Decidable (IsEquilibrium W p) := by
  unfold IsEquilibrium; infer_instance
instance (W : Table) (b a : Nat) : Decidable (Dominates W b a) := by
  unfold Dominates; infer_instance

/-- 只带第 `k` 套牌（`n` 套牌里） -/
def pure (n k : Nat) : Mix := (List.range n).map fun j => if j = k then 1 else 0

/-- 两个环境按 `1 - t : t` 混合：比如原来的天梯里，有比例 `t` 的玩家换成了另一套牌 -/
def blend (n : Nat) (t : Rat) (p q : Mix) : Mix :=
  (List.range n).map fun j => (1 - t) * p.get j + t * q.get j

/-! ## 求和的引理 -/

theorem sumN_congr {n : Nat} {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumN_add (n : Nat) (f g : Nat → Rat) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => simp only [sumN]; grind
  | succ n ih => simp only [sumN]; rw [ih]; grind

theorem sumN_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => simp only [sumN]; grind
  | succ n ih => simp only [sumN]; rw [ih]; grind

theorem sumN_mul_right (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumN n (fun i => f i * c) = sumN n f * c := by
  induction n with
  | zero => simp only [sumN]; grind
  | succ n ih => simp only [sumN]; rw [ih]; grind

theorem sumN_le {n : Nat} {f g : Nat → Rat} (h : ∀ i, i < n → f i ≤ g i) :
    sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    simp only [sumN]; grind

theorem sumN_nonneg {n : Nat} {f : Nat → Rat} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumN n f := by
  have := sumN_le (f := fun _ => 0) (g := f) h
  have h0 : sumN n (fun _ => 0) = 0 := by
    have := sumN_mul_left n 0 (fun _ => 0); simp only [Rat.zero_mul] at this; exact this
  grind

/-- 都不是负数、其中一项是正数，和就是正数 -/
theorem sumN_pos {n : Nat} {f : Nat → Rat} (h : ∀ i, i < n → 0 ≤ f i) {k : Nat} (hk : k < n)
    (hpos : 0 < f k) : 0 < sumN n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumN]
    by_cases hkn : k = n
    · subst hkn
      have := sumN_nonneg (fun i (hi : i < k) => h i (by omega)); grind
    · have := ih (fun i hi => h i (by omega)) (by omega); have := h n (by omega); grind

/-- 都不是负数、和是 0，每一项就都是 0 -/
theorem sumN_eq_zero {n : Nat} {f : Nat → Rat} (h : ∀ i, i < n → 0 ≤ f i) (hs : sumN n f = 0) :
    ∀ i, i < n → f i = 0 := by
  intro i hi
  rcases Rat.le_iff_lt_or_eq.mp (h i hi) with hlt | heq
  · have := sumN_pos h hi hlt; grind
  · exact heq.symm

/-- 交换两重求和的次序 -/
theorem sumN_comm (n m : Nat) (f : Nat → Nat → Rat) :
    sumN n (fun i => sumN m (fun j => f i j)) = sumN m (fun j => sumN n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumN]
    have := sumN_mul_left m 0 (fun _ => 0); simp only [Rat.zero_mul] at this; exact this.symm
  | succ n ih =>
    simp only [sumN]; rw [ih, ← sumN_add]

theorem map_range_getD {α : Type} {n : Nat} {f : Nat → α} {d : α} {i : Nat} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem map_range_get {n : Nat} {f : Nat → Rat} {i : Nat} (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i :=
  map_range_getD hi

/-- 从「前 `n` 项的列表」读出某一项 -/
theorem get_of_map_range {n : Nat} {f : Nat → Rat} {L : List Rat}
    (h : (List.range n).map f = L) {i : Nat} (hi : i < n) : f i = L.getD i 0 := by
  rw [← h, map_range_get hi]

/-! ## 期望胜率的基本性质 -/

section
variable {W : Table} {p q : Mix}

/-- 每一套牌的胜率都不超过 `v`，那么怎么混着带，期望胜率也不超过 `v` -/
theorem payoff_le {v : Rat} (hq : IsMix W.size q) (h : ∀ i, i < W.size → winRate W p i ≤ v) :
    payoff W q p ≤ v := by
  unfold payoff
  have h1 : sumN W.size (fun i => q.get i * winRate W p i) ≤ sumN W.size (fun i => q.get i * v) :=
    sumN_le fun i hi => Rat.mul_le_mul_of_nonneg_left (h i hi) (hq.1 i hi)
  rw [sumN_mul_right, hq.2] at h1
  grind

/-- **当前环境里最好的那套牌，不比任何「混着带」的方式差** -/
theorem best_optimal {k : Nat} (hk : IsBest W p k) (hq : IsMix W.size q) :
    payoff W q p ≤ winRate W p k :=
  payoff_le hq hk.2

/-- 期望胜率展开成两重求和 -/
theorem payoff_double (W : Table) (q p : Mix) :
    payoff W q p = sumN W.size fun i => sumN W.size fun j => q.get i * (W.get i j * p.get j) := by
  unfold payoff winRate
  exact sumN_congr fun i _ => (sumN_mul_left _ _ _).symm

/-- **按 `q` 选牌对环境 `p` 的期望胜率 + 按 `p` 选牌对环境 `q` 的期望胜率 = 1** -/
theorem payoff_swap (hW : IsTable W) (hp : sumN W.size p.get = 1) (hq : sumN W.size q.get = 1) :
    payoff W q p + payoff W p q = 1 := by
  have e : payoff W p q =
      sumN W.size fun i => sumN W.size fun j => p.get j * (W.get j i * q.get i) := by
    rw [payoff_double, sumN_comm]
  rw [payoff_double W q p, e, ← sumN_add]
  have h : ∀ i, i < W.size →
      (sumN W.size fun j => q.get i * (W.get i j * p.get j)) +
        (sumN W.size fun j => p.get j * (W.get j i * q.get i)) = q.get i := by
    intro i hi
    rw [← sumN_add]
    have : ∀ j, j < W.size →
        q.get i * (W.get i j * p.get j) + p.get j * (W.get j i * q.get i) = p.get j * q.get i := by
      intro j hj; have := hW i hi j hj; grind
    rw [sumN_congr this, sumN_mul_right, hp]; grind
  rw [sumN_congr h, hq]

/-- 均衡环境里，按均衡比例选牌的期望胜率是 1/2 -/
theorem equilibrium_self (hW : IsTable W) (hp : IsEquilibrium W p) : payoff W p p = 1 / 2 := by
  have := payoff_swap hW hp.1.2 hp.1.2; grind

/-- **按均衡比例选牌，不管对手的环境是什么，期望胜率都至少 1/2** -/
theorem equilibrium_guarantee (hW : IsTable W) (hp : IsEquilibrium W p) (hq : IsMix W.size q) :
    1 / 2 ≤ payoff W p q := by
  have h1 := payoff_le hq hp.2
  have h2 := payoff_swap hW hp.1.2 hq.2
  grind

/-- `p`、`q` 都是均衡时，按 `q` 选牌对环境 `p` 的期望胜率恰好是 1/2 -/
theorem equilibrium_pair (hW : IsTable W) (hp : IsEquilibrium W p) (hq : IsEquilibrium W q) :
    payoff W q p = 1 / 2 := by
  have h1 := payoff_le hq.1 hp.2
  have h2 := equilibrium_guarantee hW hq hp.1
  exact Rat.le_antisymm h1 h2

/-- **`p`、`q` 都是均衡：在 `p` 环境里胜率不到 1/2 的牌，在 `q` 里的占比是 0** -/
theorem equilibrium_cross (hW : IsTable W) (hp : IsEquilibrium W p) (hq : IsEquilibrium W q)
    {i : Nat} (hi : i < W.size) (hlt : winRate W p i < 1 / 2) : q.get i = 0 := by
  -- `Σᵢ q i · (1/2 - winRate p i) = 1/2 - payoff q p = 0`，每一项都不是负数
  have hsplit : sumN W.size (fun k => q.get k * (1 / 2)) =
      sumN W.size (fun k => q.get k * (1 / 2 - winRate W p k)) + payoff W q p := by
    unfold payoff; rw [← sumN_add]
    exact sumN_congr fun k _ => by grind
  rw [sumN_mul_right, hq.1.2, equilibrium_pair hW hp hq] at hsplit
  have hnn : ∀ k, k < W.size → 0 ≤ q.get k * (1 / 2 - winRate W p k) := fun k hk =>
    Rat.mul_nonneg (hq.1.1 k hk) (by have := hp.2 k hk; grind)
  have hzero := sumN_eq_zero hnn (by grind) i hi
  rcases Rat.mul_eq_zero.mp hzero with h | h
  · exact h
  · grind

/-- `p`、`q` 都是均衡：在 `p` 里出现的牌，在 `q` 环境里的胜率恰好是 1/2 -/
theorem equilibrium_cross_support (hW : IsTable W) (hp : IsEquilibrium W p)
    (hq : IsEquilibrium W q) {i : Nat} (hi : i < W.size) (hpos : 0 < p.get i) :
    winRate W q i = 1 / 2 := by
  rcases Rat.le_iff_lt_or_eq.mp (hq.2 i hi) with hlt | heq
  · have := equilibrium_cross hW hq hp hi hlt; grind
  · exact heq

/-- **均衡里出现的牌，在均衡环境里的胜率都恰好是 1/2** -/
theorem equilibrium_support (hW : IsTable W) (hp : IsEquilibrium W p) {i : Nat} (hi : i < W.size)
    (hpos : 0 < p.get i) : winRate W p i = 1 / 2 :=
  equilibrium_cross_support hW hp hp hi hpos

/-- **被另一套牌全面压制的牌，在任何均衡里的占比都是 0** -/
theorem dominated_unused (hW : IsTable W) (hp : IsEquilibrium W p) {a b : Nat}
    (ha : a < W.size) (hb : b < W.size) (hdom : Dominates W b a) : p.get a = 0 := by
  rcases Rat.le_iff_lt_or_eq.mp (hp.1.1 a ha) with hpos | heq
  · have h1 := equilibrium_support hW hp ha hpos
    -- `winRate p b - winRate p a = Σⱼ (W b j - W a j) · p j > 0`
    have hdiff : 0 < sumN W.size (fun j => (W.get b j - W.get a j) * p.get j) :=
      sumN_pos (fun j hj => Rat.mul_nonneg (by have := hdom j hj; grind) (hp.1.1 j hj)) ha
        (Rat.mul_pos (by have := hdom a ha; grind) hpos)
    have hsplit : winRate W p b =
        sumN W.size (fun j => (W.get b j - W.get a j) * p.get j) + winRate W p a := by
      unfold winRate; rw [← sumN_add]; exact sumN_congr fun j _ => by grind
    have hb' := hp.2 b hb
    rw [hsplit, h1] at hb'
    generalize sumN W.size (fun j => (W.get b j - W.get a j) * p.get j) = S at hdiff hb'
    grind
  · exact heq.symm

end

/-! ## 混合环境 -/

theorem blend_get {n : Nat} {t : Rat} {p q : Mix} {j : Nat} (hj : j < n) :
    (blend n t p q).get j = (1 - t) * p.get j + t * q.get j := by
  unfold blend Mix.get; exact map_range_get hj

/-- 混合环境里的胜率，是两个环境里胜率的加权平均 -/
theorem winRate_blend (W : Table) (t : Rat) (p q : Mix) (i : Nat) :
    winRate W (blend W.size t p q) i = (1 - t) * winRate W p i + t * winRate W q i := by
  unfold winRate
  rw [← sumN_mul_left, ← sumN_mul_left, ← sumN_add]
  exact sumN_congr fun j hj => by rw [blend_get hj]; grind

/-- 两个环境的混合（`0 ≤ t ≤ 1`）还是环境 -/
theorem blend_mix {n : Nat} {t : Rat} {p q : Mix} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : IsMix n p) (hq : IsMix n q) : IsMix n (blend n t p q) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [blend_get hi]
    have := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) (hp.1 i hi)
    have := Rat.mul_nonneg ht0 (hq.1 i hi)
    grind
  · rw [sumN_congr fun i hi => blend_get (t := t) (p := p) (q := q) hi, sumN_add,
      sumN_mul_left, sumN_mul_left, hp.2, hq.2]
    grind

/-! ## 修正统计数据

统计出来的对阵表，`W i j + W j i` 不一定正好是 1：两个方向的对局记录来自不同的玩家样本。
`symmetrize` 取两个方向的平均，`W' i j = (W i j + (1 - W j i)) / 2`，修正之后一定常和。 -/

/-- 让对阵表常和 -/
def Table.symmetrize (W : Table) : Table :=
  (List.range W.size).map fun i => (List.range W.size).map fun j => (W.get i j + (1 - W.get j i)) / 2

theorem Table.symmetrize_size (W : Table) : W.symmetrize.size = W.size := by
  simp [Table.symmetrize, Table.size]

theorem Table.symmetrize_get (W : Table) {i j : Nat} (hi : i < W.size) (hj : j < W.size) :
    W.symmetrize.get i j = (W.get i j + (1 - W.get j i)) / 2 := by
  unfold Table.symmetrize
  conv => lhs; unfold Table.get
  rw [map_range_getD hi, map_range_getD hj]; rfl

/-- **修正之后的对阵表是常和的** -/
theorem Table.symmetrize_table (W : Table) : IsTable W.symmetrize := by
  intro i hi j hj
  rw [Table.symmetrize_size] at hi hj
  rw [W.symmetrize_get hi hj, W.symmetrize_get hj hi]
  grind

/-- 本来就常和的对阵表，修正之后不变（在前 `n` 行 `n` 列上） -/
theorem Table.symmetrize_of_table {W : Table} (hW : IsTable W) {i j : Nat} (hi : i < W.size)
    (hj : j < W.size) : W.symmetrize.get i j = W.get i j := by
  rw [W.symmetrize_get hi hj]; have := hW i hi j hj; grind

/-! ## 求解器

**支撑枚举**：均衡里出现的牌（支撑集）记作 `S`。对 `S` 里的每一套牌，胜率都是 1/2
（`equilibrium_support`），再加上占比之和为 1，就是一个线性方程组。依次试每一个 `S`
（从小到大），解出方程组，再检查结果是不是均衡；第一个通过检查的就是答案。

求解器只负责**找**，对不对由最后的检查保证（`solve_sound`）。所以消元法本身不需要证明。
它可能找不到（比如方程组的解不唯一），这时返回 `none`；对一般的对阵表，均衡是唯一的，
而且一定能找到。牌组多的时候（几十套），支撑集太多，可以用别的程序（比如线性规划）求出均衡，
再在 Lean 里用 `decide` 检查 `IsEquilibrium`——检查只需要算 `n` 个胜率。
-/

/-- 用第 `c` 列的主元行 `piv` 消去 `r` 的第 `c` 列 -/
def elimRow (c : Nat) (piv r : List Rat) : List Rat :=
  let f := r.getD c 0 / piv.getD c 0
  List.zipWith (fun a b => a - f * b) r piv

/-- 高斯—若尔当消元。每一行是 `[a₀, …, a_{m-1}, b]`，表示 `Σ aⱼ xⱼ = b` -/
def gaussAux : List Nat → List (List Rat) → List (Nat × List Rat) → Option (List (Nat × List Rat))
  | [], rest, done => if rest.all (fun r => r.all (· == 0)) then some done else none
  | c :: cs, rest, done =>
    match rest.find? (fun r => r.getD c 0 != 0) with
    | none => none
    | some piv =>
      gaussAux cs ((rest.erase piv).map (elimRow c piv))
        (done.map (fun d => (d.1, elimRow c piv d.2)) ++ [(c, piv)])

/-- 解 `m` 个未知数的线性方程组；解唯一时返回解 -/
def gauss (m : Nat) (rows : List (List Rat)) : Option (List Rat) :=
  (gaussAux (List.range m) rows []).map fun done =>
    done.map fun d => d.2.getD m 0 / d.2.getD d.1 0

/-- 一个列表的所有子集 -/
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => subsets xs ++ (subsets xs).map (x :: ·)

/-- 所有可能的支撑集，从小到大 -/
def supports (n : Nat) : List (List Nat) :=
  (List.range (n + 1)).flatMap fun k => (subsets (List.range n)).filter (·.length == k)

/-- 假设支撑集是 `S`，解出各套牌的占比 -/
def candidate (W : Table) (S : List Nat) : Option Mix :=
  let rows := S.map (fun i => S.map (fun j => W.get i j) ++ [1 / 2]) ++ [S.map (fun _ => 1) ++ [1]]
  (gauss S.length rows).map fun x =>
    (List.range W.size).map fun j => match S.idxOf? j with
      | some k => x.getD k 0
      | none => 0

/-- **求均衡** -/
def solve (W : Table) : Option Mix :=
  (supports W.size).findSome? fun S =>
    match candidate W S with
    | some p => if IsEquilibrium W p then some p else none
    | none => none

/-- **求解器给出的一定是均衡** -/
theorem solve_sound {W : Table} {p : Mix} (h : solve W = some p) : IsEquilibrium W p := by
  obtain ⟨S, _, hS⟩ := List.exists_of_findSome?_eq_some h
  revert hS
  cases candidate W S with
  | none => intro h; cases h
  | some r =>
    dsimp only
    split
    · intro h; cases h; assumption
    · intro h; cases h

/-! ## 对阵表有误差的时候

统计出来的胜率（比如模拟对局的频率）和真实胜率有误差。下面的结论只假设
「真实的对阵表 `W'` 和算出来的 `W` 每一格相差不超过 `δ`」，不需要知道 `W'` 具体是多少。 -/

/-- 两张 `n` 套牌的对阵表每一格相差不超过 `δ` -/
def Close (n : Nat) (δ : Rat) (W W' : Table) : Prop :=
  ∀ i, i < n → ∀ j, j < n → W.get i j - δ ≤ W'.get i j ∧ W'.get i j ≤ W.get i j + δ

/-- 相差不超过 `δ`，当然也相差不超过更大的 `δ'` -/
theorem Close.mono {n : Nat} {δ δ' : Rat} {W W' : Table} (hc : Close n δ W W') (h : δ ≤ δ') :
    Close n δ' W W' := by
  intro i hi j hj
  have := hc i hi j hj
  constructor <;> grind

section
variable {W W' : Table} {p q : Mix} {δ : Rat}

/-- 每一格相差不超过 `δ`，期望胜率也相差不超过 `δ` -/
theorem winRate_close (hs : W'.size = W.size) (hc : Close W.size δ W W') (hp : IsMix W.size p)
    {i : Nat} (hi : i < W.size) :
    winRate W p i - δ ≤ winRate W' p i ∧ winRate W' p i ≤ winRate W p i + δ := by
  unfold winRate
  rw [hs]
  have hsum : sumN W.size (fun j => (W.get i j - δ) * p.get j) = sumN W.size (fun j => W.get i j * p.get j) - δ ∧
      sumN W.size (fun j => (W.get i j + δ) * p.get j) = sumN W.size (fun j => W.get i j * p.get j) + δ := by
    have e1 : ∀ c : Rat, sumN W.size (fun j => (W.get i j + c) * p.get j) =
        sumN W.size (fun j => W.get i j * p.get j) + c := by
      intro c
      have := sumN_add W.size (fun j => W.get i j * p.get j) (fun j => c * p.get j)
      rw [sumN_mul_left, hp.2] at this
      rw [← Rat.mul_one c, ← this]
      apply sumN_congr; intro j _; grind
    constructor
    · have := e1 (-δ); rw [show (fun j => (W.get i j - δ) * p.get j) = fun j => (W.get i j + -δ) * p.get j by
        funext j; grind]; grind
    · exact e1 δ
  constructor
  · have := sumN_le (n := W.size) (f := fun j => (W.get i j - δ) * p.get j) (g := fun j => W'.get i j * p.get j)
      fun j hj => Rat.mul_le_mul_of_nonneg_right (hc i hi j hj).1 (hp.1 j hj)
    grind
  · have := sumN_le (n := W.size) (f := fun j => W'.get i j * p.get j) (g := fun j => (W.get i j + δ) * p.get j)
      fun j hj => Rat.mul_le_mul_of_nonneg_right (hc i hi j hj).2 (hp.1 j hj)
    grind

/-- **领先 `2δ` 以上的最佳选择，在误差 `δ` 之内仍然是最佳选择** -/
theorem best_close (hs : W'.size = W.size) (hc : Close W.size δ W W') (hp : IsMix W.size p)
    {k : Nat} (hk : k < W.size) (hmargin : ∀ i, i < W.size → winRate W p i + 2 * δ ≤ winRate W p k) :
    IsBest W' p k := by
  refine ⟨hs ▸ hk, fun i hi => ?_⟩
  rw [hs] at hi
  have h1 := winRate_close hs hc hp hi
  have h2 := winRate_close hs hc hp hk
  have h3 := hmargin i hi
  grind

/-- **每一列都领先 `2δ` 以上的全面压制，在误差 `δ` 之内仍然是全面压制** -/
theorem dominates_close (hs : W'.size = W.size) (hc : Close W.size δ W W') {a b : Nat}
    (ha : a < W.size) (hb : b < W.size) (hmargin : ∀ j, j < W.size → W.get a j + 2 * δ < W.get b j) :
    Dominates W' b a := by
  intro j hj
  rw [hs] at hj
  have h1 := hc a ha j hj
  have h2 := hc b hb j hj
  have h3 := hmargin j hj
  grind

/-- **均衡的保底在误差 `δ` 之内只少 `δ`**：按 `W` 的均衡比例选牌，
不管对手的环境是什么，在真实的对阵表 `W'` 下期望胜率至少 `1/2 - δ` -/
theorem equilibrium_close (hW : IsTable W) (hs : W'.size = W.size) (hc : Close W.size δ W W')
    (hp : IsEquilibrium W p) (hq : IsMix W.size q) : 1 / 2 - δ ≤ payoff W' p q := by
  -- 换成对手的视角：对手每一套牌 `j` 在 `p` 里的胜率不超过 1/2，在 `W'` 里不超过 1/2 + δ
  have hg := equilibrium_guarantee hW hp hq
  unfold payoff at hg ⊢
  rw [hs]
  -- `payoff W' p q = Σᵢ pᵢ Σⱼ W'ᵢⱼ qⱼ ≥ Σᵢ pᵢ (Σⱼ Wᵢⱼ qⱼ - δ)`
  have h1 : sumN W.size (fun i => p.get i * (winRate W q i - δ)) ≤ sumN W.size (fun i => p.get i * winRate W' q i) :=
    sumN_le fun i hi => Rat.mul_le_mul_of_nonneg_left (winRate_close hs hc hq hi).1 (hp.1.1 i hi)
  have h2 : sumN W.size (fun i => p.get i * (winRate W q i - δ)) =
      sumN W.size (fun i => p.get i * winRate W q i) - δ := by
    have := sumN_add W.size (fun i => p.get i * winRate W q i) (fun i => (-δ) * p.get i)
    rw [sumN_mul_left, hp.1.2] at this
    rw [show (fun i => p.get i * (winRate W q i - δ)) = fun i => p.get i * winRate W q i + (-δ) * p.get i by
      funext i; grind, this]
    grind
  grind

end

/-! ## 打赢其他每一套牌的牌

「全面压制」要求一套牌对**每一套对手**都比另一套牌打得好，条件很强。
更常见的情况是：某一套牌对其他每一套牌的胜率都超过 1/2。这时它就是唯一的均衡，
而且这个结论对误差很不敏感：只要误差小于它最小的领先（胜率减去 1/2）就行。 -/

/-- 第 `k` 套牌**打赢其他每一套牌**：对别的每一套牌，胜率都超过 1/2 -/
def BeatsAll (W : Table) (k : Nat) : Prop :=
  ∀ i, i < W.size → i ≠ k → 1 / 2 < W.get k i

instance (W : Table) (k : Nat) : Decidable (BeatsAll W k) := by unfold BeatsAll; infer_instance

section
variable {W W' : Table} {p q : Mix} {δ : Rat}

/-- 打赢其他每一套牌的牌，对每一套牌的胜率都至少 1/2（对自己是 1/2） -/
theorem beatsAll_ge (hW : IsTable W) {k : Nat} (hk : k < W.size) (hb : BeatsAll W k)
    {j : Nat} (hj : j < W.size) : 1 / 2 ≤ W.get k j := by
  by_cases h : j = k
  · subst h; have := hW j hj j hj; grind
  · have := hb j hj h; grind

/-- **打赢其他每一套牌的牌，不管环境是什么，期望胜率都至少 1/2** -/
theorem beatsAll_guarantee (hW : IsTable W) {k : Nat} (hk : k < W.size) (hb : BeatsAll W k)
    (hq : IsMix W.size q) : 1 / 2 ≤ winRate W q k := by
  have h1 : sumN W.size (fun j => (1 / 2) * q.get j) ≤ winRate W q k :=
    sumN_le fun j hj => Rat.mul_le_mul_of_nonneg_right (beatsAll_ge hW hk hb hj) (hq.1 j hj)
  rw [sumN_mul_left, hq.2] at h1
  grind

/-- **打赢其他每一套牌的牌是唯一的均衡**：任何均衡里，其他牌的占比都是 0 -/
theorem beatsAll_unique (hW : IsTable W) (hp : IsEquilibrium W p) {k : Nat} (hk : k < W.size)
    (hb : BeatsAll W k) : ∀ i, i < W.size → i ≠ k → p.get i = 0 := by
  -- `winRate p k - 1/2 = Σⱼ (W k j - 1/2) · p j`：每一项都不是负数，加起来不超过 0
  have hnn : ∀ j, j < W.size → 0 ≤ (W.get k j - 1 / 2) * p.get j := fun j hj =>
    Rat.mul_nonneg (by have := beatsAll_ge hW hk hb hj; grind) (hp.1.1 j hj)
  have hsplit : winRate W p k = sumN W.size (fun j => (W.get k j - 1 / 2) * p.get j) + 1 / 2 := by
    have := sumN_add W.size (fun j => (W.get k j - 1 / 2) * p.get j) (fun j => (1 / 2) * p.get j)
    rw [sumN_mul_left, hp.1.2] at this
    unfold winRate
    rw [Rat.mul_one] at this
    rw [← this]
    exact sumN_congr fun j _ => by grind
  have hle := hp.2 k hk
  have hzero : sumN W.size (fun j => (W.get k j - 1 / 2) * p.get j) = 0 := by
    have := sumN_nonneg hnn; grind
  intro i hi hik
  rcases Rat.mul_eq_zero.mp (sumN_eq_zero hnn hzero i hi) with h | h
  · have := hb i hi hik; grind
  · exact h

/-- **领先超过 `δ` 的「打赢其他每一套牌」，在误差 `δ` 之内仍然成立** -/
theorem beatsAll_close (hs : W'.size = W.size) (hc : Close W.size δ W W') {k : Nat} (hk : k < W.size)
    (hmargin : ∀ i, i < W.size → i ≠ k → 1 / 2 + δ < W.get k i) : BeatsAll W' k := by
  intro i hi hik
  rw [hs] at hi
  have h1 := hc k hk i hi
  have h2 := hmargin i hi hik
  grind

end

end Hearthstone.Meta
