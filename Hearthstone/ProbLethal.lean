import Hearthstone.RobustLethal

/-!
# 斩杀成功的概率最大的打法：带记忆的判定

第 13 条（`RobustLethal.lean`）只在「不管对手是哪个奥秘都能斩杀」（万全之策）时才走找斩杀的捷径；
没有万全之策时就不赌，照常搜索。可有时候赌一把是对的：第 13 条的对局里有 10 副牌，`xl-` 赌对了，`xs-` 没赌、错过了斩杀。
赌不赌要看两件事：赌成的概率有多大，赌输了局面会差多少。后一件交给局面评估（网络或者推演）；
这里做前一件：**每个可能的世界有一个权重**（对手的奥秘是这一组的可能性），找一个策略
（和 `Hidden.lean` 一样，每做一个动作看到结果再决定下一步），让它斩杀的世界的权重之和最大。

* 万全之策就是这个最大值等于全部权重的情形；
* 补全的局面上的一串斩杀（`xl-` 打的）是一个不看结果的策略，它的权重之和不会超过这个最大值。

**判定**（`probExact`）：和 `robustExact` 一样，每做一个动作，就按看到的东西（`view`）把世界分组，每组分别往下找，
一个动作的值是各组的最大值之和；一组世界的最大值是「现在就结束回合」（已经赢了的世界的权重）和每个动作的值里最大的那个。
算完的一组世界记下它的最大值和打法，再走到时直接用。剪枝：做完动作还剩的世界的权重之和不超过已经找到的，就不往下算；
已经找到的等于全部权重，就不再试别的动作。最多试 `cap` 次动作，试满了还没有结论就说「不知道」。

证明了（本文件最后）：

* **找到的打法拿得到这个值**（`probExact_found`）：有一个策略，它斩杀的世界的权重之和正好是返回的值，
  它在第一个世界（补全的局面）里走的就是返回的那一串；
* **没有更好的**（同一个定理）：任何策略斩杀的世界的权重之和都不超过返回的值；
* 返回的值等于全部权重，就是万全之策（`probExact_robust`）。

这里的权重是任意的自然数；对局里用的权重（对手的奥秘是哪一组的可能性）在 `Sim.lean` 里算。
-/

namespace Hearthstone.Hidden

open Hearthstone

/-! ## 带权重的世界 -/

/-- 带权重的世界：局面和它的权重 -/
abbrev WWorld := State × Nat

/-- 权重之和 -/
def totalW (ws : List WWorld) : Nat := (ws.map (·.2)).sum

/-- 已经赢了的世界的权重之和：现在就结束回合能拿到的 -/
def wonW (ws : List WWorld) : Nat := (ws.map fun x => if x.1.wins then x.2 else 0).sum

/-- 策略斩杀的世界的权重之和 -/
def Strategy.winW (σ : Strategy View) (ws : List WWorld) : Nat :=
  (ws.map fun x => if σ.winsB view x.1 then x.2 else 0).sum

/-- 每个世界做动作 `a`；做不了的世界去掉（策略在那里斩杀不了） -/
def stepW (a : Action) (ws : List WWorld) : List WWorld :=
  ws.filterMap fun x => (x.1.step a).map (·, x.2)

/-- 记忆的键：一组带权重的世界 -/
structure PKey where
  ws : List WWorld
  deriving DecidableEq

instance : Hashable PKey :=
  ⟨fun k => k.ws.foldl (fun h x => mixHash (mixHash h (hash (LKey.mk x.1))) (hash x.2)) 13⟩

/-- 算完的一组组世界：最大值和打法（在第一个世界里走的那一串） -/
abbrev PMemo := Std.HashMap PKey (Nat × List Action)

/-! ## 带记忆的判定 -/

/-- 先做 `a`、做完以后第一组走 `l` 时，第一个世界里走的那一串（第一个世界做不了 `a` 时就是 `[a]`） -/
def actLine (ws : List WWorld) (a : Action) (l : List Action) : List Action :=
  match ws with
  | x :: _ => if (x.1.step a).isSome then a :: l else [a]
  | [] => [a]

mutual
/-- 一组世界的最大值和打法，最多 `f` 步；`n` 是还能试几次动作（每组世界做一个动作算一次）。
返回 `none` 只表示「不知道」（`n` 用完了）。 -/
def memoProb : Nat → List WWorld → PMemo → Nat → Option (Nat × List Action) × PMemo × Nat
  | 0, ws, memo, n => (some (wonW ws, []), memo, n)
  | f + 1, ws, memo, n =>
    if wonW ws == totalW ws then (some (wonW ws, []), memo, n)
    else
      match memo[(⟨ws⟩ : PKey)]? with
      | some r => (some r, memo, n)
      | none =>
        match ws with
        | [] => (some (0, []), memo, n)
        | x :: rest =>
          match probEach f (x :: rest) x.1.candidates (wonW (x :: rest), []) memo n with
          | (some r, memo', n') => (some r, memo'.insert ⟨x :: rest⟩ r, n')
          | (none, memo', n') => (none, memo', n')
  termination_by f _ _ _ => (f, 0, 0)

/-- 依次试 `as` 里的每个动作，`best` 是已经找到的最大值和打法 -/
def probEach : Nat → List WWorld → List Action → Nat × List Action → PMemo → Nat →
    Option (Nat × List Action) × PMemo × Nat
  | _, _, [], best, memo, n => (some best, memo, n)
  | f, ws, a :: rest, best, memo, n =>
    if best.1 == totalW ws then (some best, memo, n)
    else if n == 0 then (none, memo, 0)
    else
      if totalW (stepW a ws) ≤ best.1 then probEach f ws rest best memo n
      else
        match probGroups f (stepW a ws) memo (n - 1) with
        | (none, memo', n') => (none, memo', n')
        | (some (v, l), memo', n') =>
          probEach f ws rest (if best.1 < v then (v, actLine ws a l) else best) memo' n'
  termination_by f _ as _ _ _ => (f, 2, as.length)

/-- 按看到的东西分组，每组的最大值加起来；返回第一组（第一个世界所在的组）的打法 -/
def probGroups : Nat → List WWorld → PMemo → Nat → Option (Nat × List Action) × PMemo × Nat
  | _, [], memo, n => (some (0, []), memo, n)
  | f, x :: rest, memo, n =>
    match memoProb f ((x :: rest).filter fun y => view y.1 == view x.1) memo n with
    | (none, memo', n') => (none, memo', n')
    | (some (v, l), memo', n') =>
      match probGroups f (rest.filter fun y => view y.1 != view x.1) memo' n' with
      | (none, m, k) => (none, m, k)
      | (some (u, _), m, k) => (some (v + u, l), m, k)
  termination_by f ws _ _ => (f, 1, ws.length)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right
         have := List.length_filter_le (fun y : WWorld => view y.1 != view x.1) rest
         omega)
end

/-- 在 `ws` 里斩杀的世界的权重之和最大的策略：返回最大值和它在第一个世界里走的那一串，`none` 是不知道（试满 `cap` 次动作）；
也返回试了几次 -/
def probExact (cap : Nat) (ws : List WWorld) : Option (Nat × List Action) × Nat :=
  match memoProb (maxBudget (ws.map (·.1))) ws {} cap with
  | (r, _, n) => (r, cap - n)


/-! ## 证明：找到的打法拿得到这个值，而且没有更好的

不变量：记下的每一组世界，记的值就是它的最大值，记的打法拿得到这个值（`MemoOk`）。
一组世界的最大值不小于「现在就结束回合」，也不小于每个动作的值；反过来，任何策略要么现在就结束回合，
要么先做一个动作 `a`，之后在看到不同东西的各组世界里各用一个策略，所以它的值不超过 `a` 的值（各组最大值之和）。
同一组世界里每个世界看到的东西一样，候选动作也一样（`candidates_eq_of_view`），所以只试第一个世界的候选动作不会漏掉。 -/

/-! ### 求和 -/

theorem sum_map_le {g h : WWorld → Nat} : ∀ {ws : List WWorld}, (∀ x ∈ ws, g x ≤ h x) →
    (ws.map g).sum ≤ (ws.map h).sum
  | [], _ => by simp
  | x :: xs, hx => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := hx x (List.mem_cons_self ..)
    have h2 := sum_map_le (ws := xs) fun y hy => hx y (List.mem_cons_of_mem _ hy)
    omega

theorem sum_map_congr {g h : WWorld → Nat} {ws : List WWorld} (hx : ∀ x ∈ ws, g x = h x) :
    (ws.map g).sum = (ws.map h).sum := by
  rw [List.map_congr_left hx]

/-- 分成两部分求和 -/
theorem sum_map_filter (g : WWorld → Nat) (r : WWorld → Bool) : ∀ ws : List WWorld,
    (ws.map g).sum = ((ws.filter r).map g).sum + ((ws.filter fun x => !r x).map g).sum
  | [] => by simp
  | x :: xs => by
    have := sum_map_filter g r xs
    cases hr : r x <;> simp [hr] <;> omega

/-- 每一项都不超过、加起来相等，就每一项都相等 -/
theorem eq_of_sum_map_eq {g h : WWorld → Nat} : ∀ {ws : List WWorld}, (∀ x ∈ ws, g x ≤ h x) →
    (ws.map g).sum = (ws.map h).sum → ∀ x ∈ ws, g x = h x
  | [], _, _ => by simp
  | x :: xs, hx, he => by
    simp only [List.map_cons, List.sum_cons] at he
    have h1 := hx x (List.mem_cons_self ..)
    have h2 := sum_map_le (ws := xs) fun y hy => hx y (List.mem_cons_of_mem _ hy)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · exact eq_of_sum_map_eq (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (by omega) y hy

/-! ### 策略的值 -/

theorem winW_le_total (σ : Strategy View) (ws : List WWorld) : σ.winW ws ≤ totalW ws := by
  unfold Strategy.winW totalW
  apply sum_map_le
  intro x _
  split <;> omega

theorem winW_stop (ws : List WWorld) : Strategy.stop.winW ws = wonW ws := by
  unfold Strategy.winW wonW
  rfl

theorem winW_nil (σ : Strategy View) : σ.winW [] = 0 := by
  simp [Strategy.winW]

/-- 每组按看到的东西用各自的策略：`next (view x)` 在 `x` 里斩杀的权重之和 -/
def groupW (next : View → Strategy View) (ws : List WWorld) : Nat :=
  (ws.map fun x => if (next (view x.1)).winsB view x.1 then x.2 else 0).sum

/-- 先做 `a`、再看结果的策略的值，是做完 `a` 以后各世界按看到的东西用各自的策略的值 -/
theorem winW_act (a : Action) (next : View → Strategy View) : ∀ ws : List WWorld,
    (Strategy.act a next).winW ws = groupW next (stepW a ws)
  | [] => by simp [Strategy.winW, groupW, stepW]
  | x :: xs => by
    have ih := winW_act a next xs
    have e1 : (Strategy.act a next).winW (x :: xs) =
        (if (Strategy.act a next).winsB view x.1 then x.2 else 0) + (Strategy.act a next).winW xs := by
      simp [Strategy.winW]
    rw [e1, ih]
    cases hs : x.1.step a with
    | none =>
      have : stepW a (x :: xs) = stepW a xs := by simp [stepW, hs]
      rw [this]
      simp [Strategy.winsB, hs]
    | some x' =>
      have : stepW a (x :: xs) = (x', x.2) :: stepW a xs := by simp [stepW, hs]
      rw [this]
      simp [groupW, Strategy.winsB, hs]

theorem groupW_le_total (next : View → Strategy View) (ws : List WWorld) : groupW next ws ≤ totalW ws := by
  unfold groupW totalW
  apply sum_map_le
  intro x _
  split <;> omega

/-- 预算都是 0 时，任何策略都只能拿到已经赢了的世界 -/
theorem winW_le_won_of_budget_zero (σ : Strategy View) {ws : List WWorld} (hb : ∀ x ∈ ws, x.1.budget ≤ 0) :
    σ.winW ws ≤ wonW ws := by
  unfold Strategy.winW wonW
  apply sum_map_le
  intro x hx
  cases hw : x.1.wins with
  | true => simp only [ite_true]; split <;> omega
  | false =>
    cases hσ : σ.winsB view x.1 with
    | false => simp
    | true =>
      obtain ⟨as, has⟩ := Strategy.lethal_of_wins view σ x.1 ((Strategy.winsB_iff view σ x.1).mp hσ)
      rw [noLethal_of_budget_zero (hb x hx) hw as] at has
      exact absurd has (by simp)

/-! ### 看到的一样，候选动作就一样 -/

/-- 一组世界里每个世界看到的东西都一样 -/
def SameView (ws : List WWorld) : Prop := ∀ x ∈ ws, ∀ y ∈ ws, view x.1 = view y.1

/-- 候选动作只用到我方看得到的东西 -/
theorem candidates_view (s : State) : (view s).shown.candidates = s.candidates := rfl

theorem candidates_eq_of_view {s t : State} (h : view s = view t) : s.candidates = t.candidates := by
  rw [← candidates_view s, ← candidates_view t, h]

/-- 第一个世界的候选动作里没有 `a`，就哪个世界都做不了 `a` -/
theorem stepW_eq_nil {x : WWorld} {rest : List WWorld} {a : Action} (hs : SameView (x :: rest))
    (ha : a ∉ x.1.candidates) : stepW a (x :: rest) = [] := by
  unfold stepW
  apply List.filterMap_eq_nil_iff.mpr
  intro y hy
  cases hy' : y.1.step a with
  | none => rfl
  | some y' =>
    have hm := State.mem_candidates hy'
    rw [candidates_eq_of_view (hs y hy x (List.mem_cons_self ..))] at hm
    exact absurd hm ha


/-! ### 不变量 -/

/-- 拿得到 `v`：有一个策略斩杀的世界的权重之和是 `v`，它在第一个世界里走的是 `l` -/
def Reach (ws : List WWorld) (v : Nat) (l : List Action) : Prop :=
  ∃ σ : Strategy View, σ.winW ws = v ∧ ∀ x₀ ∈ ws.head?, σ.line view x₀.1 = l

/-- `v` 是最大值，`l` 是拿到它的一个策略在第一个世界里走的那一串 -/
def Opt (ws : List WWorld) (v : Nat) (l : List Action) : Prop :=
  Reach ws v l ∧ ∀ σ : Strategy View, σ.winW ws ≤ v

theorem reach_stop (ws : List WWorld) : Reach ws (wonW ws) [] :=
  ⟨.stop, winW_stop ws, fun _ _ => rfl⟩

/-- 记下的每一组世界（看到的东西都一样时），记的就是最大值和拿到它的打法 -/
def MemoOk (memo : PMemo) : Prop :=
  ∀ (k : PKey) (r : Nat × List Action), memo[k]? = some r → SameView k.ws → Opt k.ws r.1 r.2

theorem MemoOk.empty : MemoOk ({} : PMemo) := by
  intro k r hk
  simp at hk

theorem MemoOk.insert {memo : PMemo} {ws : List WWorld} {r : Nat × List Action} (h : MemoOk memo)
    (hr : SameView ws → Opt ws r.1 r.2) : MemoOk (memo.insert ⟨ws⟩ r) := by
  intro k r' hk hs
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i heq
    have : (⟨ws⟩ : PKey) = k := by simpa using heq
    subst this
    cases hk
    exact hr hs
  · exact h k r' hk hs

/-- `memoProb f ws memo n` 的性质：返回的是最大值和拿到它的打法；剩下的 `n` 不会变多；记下的仍然对 -/
def PSearchOk (f : Nat) (ws : List WWorld) (memo : PMemo) (n : Nat) : Prop :=
  MemoOk memo → SameView ws → (∀ x ∈ ws, x.1.budget ≤ f) →
    ∀ r m n', memoProb f ws memo n = (r, m, n') → (∀ v l, r = some (v, l) → Opt ws v l) ∧ n' ≤ n ∧ MemoOk m

/-- `probGroups f ws memo n` 的性质：返回的是每组各用最好的策略的值之和，和第一组的打法 -/
def PGroupsOk (f : Nat) (ws : List WWorld) (memo : PMemo) (n : Nat) : Prop :=
  MemoOk memo → (∀ x ∈ ws, x.1.budget ≤ f) →
    ∀ r m n', probGroups f ws memo n = (r, m, n') →
      (∀ v l, r = some (v, l) →
        (∃ next, groupW next ws = v ∧ ∀ x₀ ∈ ws.head?, (next (view x₀.1)).line view x₀.1 = l) ∧
        ∀ next, groupW next ws ≤ v) ∧ n' ≤ n ∧ MemoOk m

/-- `probEach f ws as best memo n` 的性质：返回的拿得到，不比 `best` 小，也不比 `as` 里任何一个动作开头的策略小 -/
def PEachOk (f : Nat) (ws : List WWorld) (as : List Action) (best : Nat × List Action) (memo : PMemo) (n : Nat) :
    Prop :=
  MemoOk memo → (∀ x ∈ ws, ∀ a w', x.1.step a = some w' → w'.budget ≤ f) → Reach ws best.1 best.2 →
    ∀ r m n', probEach f ws as best memo n = (r, m, n') →
      (∀ v l, r = some (v, l) → Reach ws v l ∧ best.1 ≤ v ∧ ∀ a ∈ as, ∀ next, (Strategy.act a next).winW ws ≤ v) ∧
      n' ≤ n ∧ MemoOk m

theorem psearchOk_zero (ws : List WWorld) (memo : PMemo) (n : Nat) : PSearchOk 0 ws memo n := by
  intro hm _ hb r m n' h
  rw [memoProb] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨fun v l hv => ?_, Nat.le_refl _, hm⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl⟩ := hv
  exact ⟨reach_stop ws, fun σ => winW_le_won_of_budget_zero σ hb⟩

/-- 一组：看到的和第一个世界一样的那些 -/
theorem sameView_group (x : WWorld) (rest : List WWorld) :
    SameView ((x :: rest).filter fun y => view y.1 == view x.1) := by
  intro y hy z hz
  simp only [List.mem_filter, beq_iff_eq] at hy hz
  rw [hy.2, hz.2]

theorem pgroupsOk_of_search (f : Nat) (hs : ∀ ws memo n, PSearchOk f ws memo n) :
    ∀ ws memo n, PGroupsOk f ws memo n := by
  suffices ∀ k ws, ws.length ≤ k → ∀ memo n, PGroupsOk f ws memo n from fun ws => this ws.length ws (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro ws hl memo n hm _ r m n' h
    cases ws with
    | cons _ _ => simp at hl
    | nil =>
      rw [probGroups] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨fun v l hv => ?_, Nat.le_refl _, hm⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact ⟨⟨fun _ => .stop, by simp [groupW], by simp⟩, fun _ => by simp [groupW]⟩
  | succ k ih =>
    intro ws hl memo n hm hb r m n' h
    cases ws with
    | nil =>
      rw [probGroups] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨fun v l hv => ?_, Nat.le_refl _, hm⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact ⟨⟨fun _ => .stop, by simp [groupW], by simp⟩, fun _ => by simp [groupW]⟩
    | cons x rest =>
      rw [probGroups] at h
      -- 第一组和其余的
      let same := (x :: rest).filter fun y => view y.1 == view x.1
      let other := rest.filter fun y => view y.1 != view x.1
      have hbs : ∀ y ∈ same, y.1.budget ≤ f := fun y hy => hb y (List.mem_filter.mp hy).1
      have hbo : ∀ y ∈ other, y.1.budget ≤ f := fun y hy => hb y (List.mem_cons_of_mem _ (List.mem_filter.mp hy).1)
      have hlo : other.length ≤ k := by
        have := List.length_filter_le (fun y : WWorld => view y.1 != view x.1) rest
        simp only [List.length_cons] at hl
        show (rest.filter fun y => view y.1 != view x.1).length ≤ k
        omega
      rcases h1 : memoProb f same memo n with ⟨o1, m1, n1⟩
      obtain ⟨k1, k2, k3⟩ := hs same memo n hm (sameView_group x rest) hbs o1 m1 n1 h1
      rw [h1] at h
      cases o1 with
      | none =>
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨by simp, k2, k3⟩
      | some p1 =>
        obtain ⟨v1, l1⟩ := p1
        simp only at h
        rcases h2 : probGroups f other m1 n1 with ⟨o2, m2, n2⟩
        obtain ⟨j1, j2, j3⟩ := ih other hlo m1 n1 k3 hbo o2 m2 n2 h2
        rw [h2] at h
        cases o2 with
        | none =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨by simp, by omega, j3⟩
        | some p2 =>
          obtain ⟨u, lu⟩ := p2
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨fun v l hv => ?_, by omega, j3⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          obtain ⟨⟨σ1, hσ1, hl1⟩, hup1⟩ := k1 v1 l1 rfl
          obtain ⟨⟨nxo, hnxo, -⟩, hupo⟩ := j1 u lu rfl
          -- 分成两部分
          have hsplit : ∀ nx : View → Strategy View, groupW nx (x :: rest) = groupW nx same + groupW nx other := by
            intro nx
            unfold groupW
            rw [sum_map_filter _ (fun y => view y.1 == view x.1) (x :: rest)]
            congr 2
            simp [bne, other]
          -- 第一组里每个世界看到的都是 `view x`
          have hsame : ∀ nx : View → Strategy View, groupW nx same = (nx (view x.1)).winW same := by
            intro nx
            unfold groupW Strategy.winW
            apply sum_map_congr
            intro y hy
            simp only [same, List.mem_filter, beq_iff_eq] at hy
            rw [hy.2]
          have hhead : same.head? = some x := by simp [same]
          refine ⟨⟨fun w => if w = view x.1 then σ1 else nxo w, ?_, ?_⟩, fun nx => ?_⟩
          · rw [hsplit, hsame, ite_eq_left rfl, hσ1]
            have : groupW (fun w => if w = view x.1 then σ1 else nxo w) other = groupW nxo other := by
              unfold groupW
              apply sum_map_congr
              intro y hy
              simp only [other, List.mem_filter, bne_iff_ne, ne_eq] at hy
              simp [hy.2]
            rw [this, hnxo]
          · intro x₀ hx₀
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx₀
            subst hx₀
            show Strategy.line view (if view x.1 = view x.1 then σ1 else nxo (view x.1)) x.1 = l1
            rw [ite_eq_left rfl]
            exact hl1 x (by rw [hhead]; rfl)
          · rw [hsplit, hsame]
            have := hup1 (nx (view x.1))
            have := hupo nx
            omega


/-- 做完 `a` 以后各组用 `next`，拿得到；第一个世界走的是 `a` 再接第一组的那一串（第一个世界做不了 `a` 时就是 `[a]`） -/
theorem reach_act {ws : List WWorld} {a : Action} {v : Nat} {l : List Action} {next : View → Strategy View}
    (hv : groupW next (stepW a ws) = v)
    (hl : ∀ x₀ ∈ (stepW a ws).head?, (next (view x₀.1)).line view x₀.1 = l) :
    Reach ws v (actLine ws a l) := by
  refine ⟨.act a next, by rw [winW_act, hv], ?_⟩
  cases ws with
  | nil => simp
  | cons x rest =>
    intro x₀ hx₀
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx₀
    subst hx₀
    cases hs : x.1.step a with
    | none => simp [Strategy.line, actLine, hs]
    | some x' =>
      have hh : (stepW a (x :: rest)).head? = some (x', x.2) := by simp [stepW, hs]
      have := hl (x', x.2) (by rw [hh]; rfl)
      simp [Strategy.line, actLine, hs, this]

theorem peachOk_of_groups (f : Nat) (hg : ∀ ws memo n, PGroupsOk f ws memo n) :
    ∀ ws as best memo n, PEachOk f ws as best memo n := by
  intro ws as
  induction as with
  | nil =>
    intro best memo n hm _ hr r m n' h
    rw [probEach] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨fun v l hv => ?_, Nat.le_refl _, hm⟩
    simp only [Option.some.injEq] at hv
    subst hv
    exact ⟨hr, Nat.le_refl _, by simp⟩
  | cons a rest ih =>
    intro best memo n hm hb hr r m n' h
    rw [probEach] at h
    by_cases ht : best.1 = totalW ws
    · -- 已经拿到全部权重
      have ht' : (best.1 == totalW ws) = true := by simpa using ht
      simp only [ht', ↓reduceIte, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨fun v l hv => ?_, Nat.le_refl _, hm⟩
      simp only [Option.some.injEq] at hv
      subst hv
      refine ⟨hr, Nat.le_refl _, fun b _ nx => ?_⟩
      have h1 := winW_le_total (Strategy.act b nx) ws
      have h2 : v = totalW ws := ht
      omega
    · have ht' : (best.1 == totalW ws) = false := by simpa using ht
      simp only [ht', Bool.false_eq_true, ↓reduceIte] at h
      by_cases hn : n = 0
      · subst hn
        simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨by simp, Nat.le_refl _, hm⟩
      · have hn' : (n == 0) = false := by simpa using hn
        simp only [hn', Bool.false_eq_true, ↓reduceIte] at h
        have hbw : ∀ y ∈ stepW a ws, y.1.budget ≤ f := by
          intro y hy
          simp only [stepW, List.mem_filterMap, Option.map_eq_some_iff] at hy
          obtain ⟨x, hx, y', hy', rfl⟩ := hy
          exact hb x hx a y' hy'
        by_cases hskip : totalW (stepW a ws) ≤ best.1
        · -- 做完 `a` 还剩的权重不超过已经找到的：不用算
          simp only [hskip, ↓reduceIte] at h
          obtain ⟨k1, k2, k3⟩ := ih best memo n hm hb hr r m n' h
          refine ⟨fun v l hv => ?_, k2, k3⟩
          obtain ⟨j1, j2, j3⟩ := k1 v l hv
          refine ⟨j1, j2, fun b hb' nx => ?_⟩
          rcases List.mem_cons.mp hb' with rfl | hb'
          · rw [winW_act]
            have := groupW_le_total nx (stepW b ws)
            omega
          · exact j3 b hb' nx
        · simp only [hskip, ↓reduceIte] at h
          rcases h1 : probGroups f (stepW a ws) memo (n - 1) with ⟨o1, m1, n1⟩
          obtain ⟨k1, k2, k3⟩ := hg (stepW a ws) memo (n - 1) hm hbw o1 m1 n1 h1
          rw [h1] at h
          cases o1 with
          | none =>
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨by simp, by omega, k3⟩
          | some p1 =>
            obtain ⟨va, la⟩ := p1
            simp only at h
            obtain ⟨⟨nxa, hva, hla⟩, hupa⟩ := k1 va la rfl
            have hra := reach_act hva hla
            -- 新的 `best`
            have hnb : Reach ws (if best.1 < va then (va, actLine ws a la) else best).1
                (if best.1 < va then (va, actLine ws a la) else best).2 ∧
                best.1 ≤ (if best.1 < va then (va, actLine ws a la) else best).1 ∧
                va ≤ (if best.1 < va then (va, actLine ws a la) else best).1 := by
              by_cases hlt : best.1 < va
              · rw [ite_eq_left hlt]; exact ⟨hra, Nat.le_of_lt hlt, Nat.le_refl _⟩
              · rw [ite_eq_right hlt]; exact ⟨hr, Nat.le_refl _, by omega⟩
            obtain ⟨hrb, hle, hle2⟩ := hnb
            obtain ⟨j1, j2, j3⟩ := ih _ m1 n1 k3 hb hrb r m n' h
            refine ⟨fun v l hv => ?_, by omega, j3⟩
            obtain ⟨i1, i2, i3⟩ := j1 v l hv
            refine ⟨i1, by omega, fun b hb' nx => ?_⟩
            rcases List.mem_cons.mp hb' with rfl | hb'
            · rw [winW_act]
              have := hupa nx
              omega
            · exact i3 b hb' nx

theorem psearchOk_succ (f : Nat) (he : ∀ ws as best memo n, PEachOk f ws as best memo n) :
    ∀ ws memo n, PSearchOk (f + 1) ws memo n := by
  intro ws memo n hm hsv hb r m n' h
  cases ws with
  | nil =>
    rw [memoProb] at h
    simp only [wonW, totalW, List.map_nil, List.sum_nil, BEq.rfl, ↓reduceIte, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨fun v l hv => ?_, Nat.le_refl _, hm⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact ⟨⟨.stop, by simp [winW_nil], by simp⟩, fun σ => by simp [winW_nil]⟩
  | cons x rest =>
    rw [memoProb] at h
    by_cases hwt : wonW (x :: rest) = totalW (x :: rest)
    · -- 已经赢了的就是全部
      have hwt' : (wonW (x :: rest) == totalW (x :: rest)) = true := by simpa using hwt
      simp only [hwt', ↓reduceIte, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨fun v l hv => ?_, Nat.le_refl _, hm⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact ⟨reach_stop _, fun σ => hwt ▸ winW_le_total σ _⟩
    · have hwt' : (wonW (x :: rest) == totalW (x :: rest)) = false := by simpa using hwt
      simp only [hwt', Bool.false_eq_true, ↓reduceIte] at h
      cases hk : memo[(⟨x :: rest⟩ : PKey)]? with
      | some r0 =>
        -- 记下过
        simp only [hk, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨fun v l hv => ?_, Nat.le_refl _, hm⟩
        simp only [Option.some.injEq] at hv
        subst hv
        exact hm ⟨x :: rest⟩ (v, l) hk hsv
      | none =>
        simp only [hk] at h
        have hb' : ∀ y ∈ x :: rest, ∀ a w', y.1.step a = some w' → w'.budget ≤ f := fun y hy a w' hs' => by
          have := State.step_budget hs'
          have := hb y hy
          omega
        rcases h1 : probEach f (x :: rest) x.1.candidates (wonW (x :: rest), []) memo n with ⟨o1, m1, n1⟩
        obtain ⟨k1, k2, k3⟩ := he (x :: rest) x.1.candidates (wonW (x :: rest), []) memo n hm hb'
          (reach_stop _) o1 m1 n1 h1
        rw [h1] at h
        cases o1 with
        | none =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨by simp, k2, k3⟩
        | some p1 =>
          obtain ⟨v1, l1⟩ := p1
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨i1, i2, i3⟩ := k1 v1 l1 rfl
          -- 没有更好的
          have hopt : Opt (x :: rest) v1 l1 := by
            refine ⟨i1, fun σ => ?_⟩
            cases σ with
            | stop => rw [winW_stop]; exact i2
            | act a nx =>
              by_cases ha : a ∈ x.1.candidates
              · exact i3 a ha nx
              · rw [winW_act, stepW_eq_nil hsv ha]
                simp [groupW]
          refine ⟨fun v l hv => ?_, k2, k3.insert fun _ => hopt⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          exact hopt

theorem pmemo_ok (f : Nat) :
    (∀ ws memo n, PSearchOk f ws memo n) ∧ (∀ ws memo n, PGroupsOk f ws memo n) ∧
      (∀ ws as best memo n, PEachOk f ws as best memo n) := by
  induction f with
  | zero =>
    have hg := pgroupsOk_of_search 0 psearchOk_zero
    exact ⟨psearchOk_zero, hg, peachOk_of_groups 0 hg⟩
  | succ f ih =>
    have hs := psearchOk_succ f ih.2.2
    have hg := pgroupsOk_of_search (f + 1) hs
    exact ⟨hs, hg, peachOk_of_groups (f + 1) hg⟩

/-! ### 结论 -/

/-- **找到的打法拿得到这个值，而且没有更好的**：一组看到的东西都一样的世界（比如 `secretWorldsOf` 的世界），
`probExact` 返回 `v` 和 `l` 时，有一个策略（每一步看到结果再决定下一步）斩杀的世界的权重之和正好是 `v`，
它在第一个世界里走的是 `l`；任何策略斩杀的世界的权重之和都不超过 `v`。 -/
theorem probExact_found {cap : Nat} {ws : List WWorld} {v : Nat} {l : List Action} {k : Nat}
    (hs : SameView ws) (h : probExact cap ws = (some (v, l), k)) :
    (∃ σ : Strategy View, σ.winW ws = v ∧ ∀ x₀ ∈ ws.head?, σ.line view x₀.1 = l) ∧
      ∀ σ : Strategy View, σ.winW ws ≤ v := by
  unfold probExact at h
  rcases hr : memoProb (maxBudget (ws.map (·.1))) ws {} cap with ⟨o, m, n⟩
  have hb : ∀ x ∈ ws, x.1.budget ≤ maxBudget (ws.map (·.1)) := fun x hx =>
    le_maxBudget x.1 (List.mem_map_of_mem hx)
  obtain ⟨k1, -, -⟩ := (pmemo_ok _).1 ws {} cap MemoOk.empty hs hb o m n hr
  rw [hr] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact k1 v l rfl

/-- 带权重的可能的世界在我方看来一模一样（`secretWorldsOf` 配上任何权重） -/
theorem sameView_secretWorldsOf (s : State) (cs : List Nat) : SameView ((secretWorldsOf s).zip cs) := by
  intro x hx y hy
  rw [view_secretWorldsOf s x.1 (List.of_mem_zip hx).1, view_secretWorldsOf s y.1 (List.of_mem_zip hy).1]

/-- 每个世界的权重都是正的时，返回的值等于全部权重，就是万全之策：拿到它的策略在每个世界都斩杀 -/
theorem probExact_robust {cap : Nat} {ws : List WWorld} {l : List Action} {k : Nat}
    (hs : SameView ws) (hpos : ∀ x ∈ ws, 0 < x.2) (h : probExact cap ws = (some (totalW ws, l), k)) :
    ∃ σ : Strategy View, (∀ x ∈ ws, σ.Wins view x.1) ∧ ∀ x₀ ∈ ws.head?, σ.line view x₀.1 = l := by
  obtain ⟨⟨σ, hσ, hl⟩, -⟩ := probExact_found hs h
  refine ⟨σ, fun x hx => ?_, hl⟩
  have he := eq_of_sum_map_eq (g := fun x => if σ.winsB view x.1 then x.2 else 0) (h := (·.2))
    (fun y _ => by split <;> omega) hσ x hx
  have := hpos x hx
  cases hw : σ.winsB view x.1 with
  | true => exact (Strategy.winsB_iff view σ x.1).mp hw
  | false => simp [hw] at he; omega

/-- 反过来，有万全之策时，返回的值就是全部权重 -/
theorem probExact_total_of_robust {cap : Nat} {ws : List WWorld} {v : Nat} {l : List Action} {k : Nat}
    (hs : SameView ws) (h : probExact cap ws = (some (v, l), k))
    (hr : ∃ σ : Strategy View, ∀ x ∈ ws, σ.Wins view x.1) : v = totalW ws := by
  obtain ⟨⟨σ0, hσ0, -⟩, hup⟩ := probExact_found hs h
  obtain ⟨σ, hσ⟩ := hr
  have h1 : σ.winW ws = totalW ws := by
    unfold Strategy.winW totalW
    apply sum_map_congr
    intro x hx
    simp [(Strategy.winsB_iff view σ x.1).mpr (hσ x hx)]
  have := hup σ
  have := winW_le_total σ0 ws
  omega

/-- 不看结果的策略：一串固定的动作 -/
def Strategy.ofListV : List Action → Strategy View
  | [] => .stop
  | a :: as => .act a fun _ => Strategy.ofListV as

theorem Strategy.winsB_ofListV : ∀ (as : List Action) (s : State), (Strategy.ofListV as).winsB view s = s.isLethal as
  | [], s => by simp [Strategy.ofListV, Strategy.winsB, State.isLethal_nil]
  | a :: as, s => by
    cases hs : s.step a with
    | none => simp [Strategy.ofListV, Strategy.winsB, hs, State.isLethal_cons_none hs]
    | some s' => simp [Strategy.ofListV, Strategy.winsB, hs, State.isLethal_cons hs, Strategy.winsB_ofListV as s']

/-- 补全的局面上的一串斩杀（`xl-` 打的那种，不看结果）斩杀的世界的权重之和，不超过返回的值 -/
theorem probExact_ge_line {cap : Nat} {ws : List WWorld} {v : Nat} {l : List Action} {k : Nat}
    (hs : SameView ws) (h : probExact cap ws = (some (v, l), k)) (as : List Action) :
    (ws.map fun x => if x.1.isLethal as then x.2 else 0).sum ≤ v := by
  obtain ⟨-, hup⟩ := probExact_found hs h
  have := hup (Strategy.ofListV as)
  unfold Strategy.winW at this
  simpa [Strategy.winsB_ofListV] using this

end Hearthstone.Hidden
