import Hearthstone.ExactLethal
import Hearthstone.Hidden

/-!
# 不管对手是哪个奥秘都能斩杀：带记忆的判定

第 12 条把证明过完备的斩杀判定（`ExactLethal.lean` 的 `exactLethal`）接进了对局。但它在**补全的局面**上找，
对手的奥秘是 AI 猜的。猜错了，找到的斩杀在真实的对局里可能不成立，比如对手的奥秘其实是爆炸陷阱。

`Hidden.lean` 已经把「不管对手是哪个世界都能斩杀」写成了定义：存在一个策略（每一步之后看到结果再决定下一步），
在每一个可能的世界里都斩杀（`Strategy.Wins`）。它还给了判定程序 `robustLethal`，并证明了可靠、完备。
但那个判定不记忆，在对局的局面上太慢。这里做两件事：

1. **可能的世界**（`secretWorldsOf`）：把补全的局面里对手的奥秘换成任何一组可能的奥秘，其他都不变。
   可能的奥秘是对手还没亮出来的牌里的奥秘牌；挑的个数和现在一样，不能同名，每种顺序都算。
   这些世界在我方看来一模一样（`view_secretWorldsOf`）。
2. **带记忆的判定**（`robustExact`）：和 `Hidden.robust` 一样，每做一个动作，就按看到的东西（`view`）把世界分组，
   每组分别往下找。搜完、确定没有万全之策的一组世界记下来，再走到时跳过。
   最多试 `cap` 次动作，试满了还没有结论就说「不知道」。

证明了（本文件最后）：

* **可靠**（`robustExact_found`）：说找到了，就有一个策略在每个世界都斩杀。
  返回的动作序列就是这个策略在第一个世界（补全的局面）里走的那一串（`Strategy.line`），在这个世界里是斩杀
  （`robustExact_found_lethal`）；
* **完备**（`robustExact_none`）：说没有，就不存在在每个世界都斩杀的策略；
* 结论和 `Hidden.robustLethal` 一样（`robustExact_found_robustLethal`、`robustExact_none_robustLethal`）。
  只有试满 `cap` 次动作时才会说「不知道」。
-/

namespace Hearthstone.Hidden

open Hearthstone

/-! ## 可能的世界：对手的奥秘可能是哪几张 -/

/-- 牌对应的奥秘（不是奥秘牌就是 `none`） -/
def cardSecret (c : Card) : Option Secret :=
  match c.kind with
  | .secret x => some x
  | _ => none

/-- 按名字去掉重复，留第一个 -/
def uniqByName (l : List Secret) : List Secret :=
  l.foldl (fun acc x => if acc.any (·.name == x.name) then acc else acc ++ [x]) []

/-- 从 `xs` 里按顺序挑 `k` 个不同名的奥秘：所有的排列 -/
def arrangements : Nat → List Secret → List (List Secret)
  | 0, _ => [[]]
  | k + 1, xs => xs.flatMap fun x => (arrangements k (xs.filter (·.name != x.name))).map (x :: ·)

theorem length_of_mem_arrangements : ∀ {k : Nat} {xs ys : List Secret}, ys ∈ arrangements k xs → ys.length = k
  | 0, _, ys, h => by
    simp only [arrangements, List.mem_singleton] at h
    subst h
    rfl
  | k + 1, _, ys, h => by
    simp only [arrangements, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, -, zs, hz, rfl⟩ := h
    simp [length_of_mem_arrangements hz]

/-- 对手可能有的奥秘：他现在的奥秘，加上他的手牌和牌库里的奥秘牌，按名字去掉重复。
在补全的局面里，对手的手牌、牌库和奥秘合起来正好是他还没亮出来的牌 -/
def possibleSecrets (s : State) : List Secret :=
  uniqByName (s.opp.secrets ++ (s.opp.hand ++ s.opp.deck).filterMap cardSecret)

/-- 可能的世界。第一个是 `s` 本身；后面的把对手的奥秘换成别的一组可能的奥秘（个数一样、不同名、每种顺序都算），
其他都不变（对手的手牌和牌库用 `s` 的） -/
def secretWorldsOf (s : State) : List State :=
  s :: ((arrangements s.opp.secrets.length (possibleSecrets s)).filter (· != s.opp.secrets)).map
    fun xs => { s with opp := { s.opp with secrets := xs } }

/-- 可能的世界在我方看来一模一样 -/
theorem view_secretWorldsOf (s : State) : ∀ w ∈ secretWorldsOf s, view w = view s := by
  intro w hw
  simp only [secretWorldsOf, List.mem_cons, List.mem_map, List.mem_filter] at hw
  rcases hw with rfl | ⟨xs, ⟨hxs, -⟩, rfl⟩
  · rfl
  · simp [view, length_of_mem_arrangements hxs]

/-! ## 带记忆的判定 -/

/-- 有一个策略在 `ws` 的每个世界里都斩杀（每一步之后看到 `view`） -/
def Robust (ws : List State) : Prop := ∃ σ : Strategy View, ∀ w ∈ ws, σ.Wins view w

/-- 策略在世界 `s` 里走出的动作序列（走到不合法的动作为止） -/
def Strategy.line {V : Type} (obs : State → V) : Strategy V → State → List Action
  | .stop, _ => []
  | .act a next, s =>
    match s.step a with
    | some s' => a :: Strategy.line obs (next (obs s')) s'
    | none => [a]

/-- 策略在一个世界里赢，它在这个世界里走出的就是一个斩杀序列 -/
theorem Strategy.isLethal_line {V : Type} (obs : State → V) :
    ∀ (σ : Strategy V) (s : State), σ.Wins obs s → s.isLethal (σ.line obs s) = true
  | .stop, s, h => by
    simp only [Strategy.line, State.isLethal_nil]
    exact h
  | .act a next, s, h => by
    unfold Strategy.Wins at h
    unfold Strategy.line
    cases hs : s.step a with
    | none => rw [hs] at h; exact h.elim
    | some s' =>
      rw [hs] at h
      simp only
      rw [State.isLethal_cons hs]
      exact Strategy.isLethal_line obs _ s' h

/-- 记忆的键：一组世界 -/
structure WKey where
  ws : List State
  deriving DecidableEq

instance : Hashable WKey := ⟨fun k => k.ws.foldl (fun h s => mixHash h (hash (LKey.mk s))) 11⟩

/-- 已经搜完、确定没有万全之策的一组组世界 -/
abbrev WDead := Std.HashSet WKey

/-- 一组世界看到的东西，去掉重复；第一个世界看到的排在最前面 -/
def views (ws : List State) : List View :=
  match ws.map view with
  | [] => []
  | v :: vs => v :: (dedup vs).erase v

theorem mem_views {ws : List State} {v : View} : v ∈ views ws ↔ v ∈ ws.map view := by
  unfold views
  split
  · rename_i h
    rw [h]
  · rename_i u us h
    rw [h]
    by_cases hv : v = u
    · subst hv
      simp
    · simp [List.mem_erase_of_ne hv, mem_dedup, hv]

mutual
/-- 带记忆的搜索，最多 `f` 步：`dead` 里的一组世界直接跳过；`n` 是还能试几次动作（每组世界做一个动作算一次）。
返回找到的策略在第一个世界里走的那一串动作、新的 `dead`、剩下的 `n`。
`n` 用完以后不再往下试，这时返回 `none` 只表示「不知道」。 -/
def memoRobust : Nat → List State → WDead → Nat → Option (List Action) × WDead × Nat
  | 0, ws, dead, n => (if ws.all State.wins then some [] else none, dead, n)
  | f + 1, ws, dead, n =>
    if ws.all State.wins then (some [], dead, n)
    else if dead.contains ⟨ws⟩ then (none, dead, n)
    else
      match ws with
      | [] => (some [], dead, n)
      | w :: rest =>
        match robustEach f (w :: rest) w.candidates dead n with
        | (some l, dead', n') => (some l, dead', n')
        | (none, dead', n') => (none, if n' == 0 then dead' else dead'.insert ⟨w :: rest⟩, n')
  termination_by f _ _ _ => (f, 0, 0)

/-- 依次试 `as` 里的每个动作：每个世界都做这个动作，按看到的东西分组，每组都要找到 -/
def robustEach : Nat → List State → List Action → WDead → Nat → Option (List Action) × WDead × Nat
  | _, _, [], dead, n => (none, dead, n)
  | f, ws, a :: rest, dead, n =>
    if n == 0 then (none, dead, 0)
    else
      match stepAll a ws with
      | none => robustEach f ws rest dead n
      | some ws' =>
        match robustGroups f ws' (views ws') dead (n - 1) with
        | (some l, dead', n') => (some (a :: l), dead', n')
        | (none, dead', n') => robustEach f ws rest dead' n'
  termination_by f _ as _ _ => (f, 2, as.length)

/-- 看到 `vs` 里每一种东西的那组世界都要找到；返回第一组的那一串 -/
def robustGroups : Nat → List State → List View → WDead → Nat → Option (List Action) × WDead × Nat
  | _, _, [], dead, n => (some [], dead, n)
  | f, ws, v :: vs, dead, n =>
    match memoRobust f (seeing view ws v) dead n with
    | (none, dead', n') => (none, dead', n')
    | (some l, dead', n') =>
      match robustGroups f ws vs dead' n' with
      | (some _, dead'', n'') => (some l, dead'', n'')
      | (none, dead'', n'') => (none, dead'', n'')
  termination_by f _ vs _ _ => (f, 1, vs.length)
end

/-- 在 `ws` 的每个世界里都能斩杀的策略有没有，最多试 `cap` 次动作；也返回试了几次。
找到了就返回这个策略在第一个世界里走的那一串动作 -/
def robustExact (cap : Nat) (ws : List State) : LethalAnswer × Nat :=
  match memoRobust (maxBudget ws) ws {} cap with
  | (some l, _, n) => (.found l, cap - n)
  | (none, _, n) => (if n == 0 then .unknown else .none, cap - n)


/-! ## 证明：带记忆的判定和 `robustLethal` 一样可靠、完备

不变量：`dead` 里的每一组世界都没有万全之策（`WDeadOk`）。一组世界只有在所有动作都试过、`n` 没用完、还没找到时才记进去。
这时每个动作之后，总有看到某种东西的一组世界没有万全之策（归纳），所以这组世界也没有（`not_robust_of_children`）。
搜索的深度从所有世界的预算的最大值开始，每走一步每个世界的预算至少少 1，所以深度不会截掉斩杀。 -/

/-- `dead` 里的每一组世界都没有万全之策 -/
def WDeadOk (dead : WDead) : Prop := ∀ k : WKey, dead.contains k = true → ¬ Robust k.ws

theorem WDeadOk.empty : WDeadOk ({} : WDead) := by
  intro k hk
  simp at hk

theorem WDeadOk.insert {dead : WDead} {ws : List State} (h : WDeadOk dead) (hs : ¬ Robust ws) :
    WDeadOk (dead.insert ⟨ws⟩) := by
  intro k hk
  simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hk
  rcases hk with hk | hk
  · subst hk; exact hs
  · exact h k hk

/-- 找到了：有一个策略在 `ws` 的每个世界都斩杀，`l` 是它在第一个世界里走的那一串 -/
def RobustLine (ws : List State) (l : List Action) : Prop :=
  ∃ σ : Strategy View, (∀ w ∈ ws, σ.Wins view w) ∧ ∀ w₀ ∈ ws.head?, σ.line view w₀ = l

theorem robustLine_nil (l : List Action) : RobustLine [] l :=
  ⟨.stop, by simp, by simp⟩

theorem robustLine_stop {ws : List State} (hw : ws.all State.wins = true) : RobustLine ws [] := by
  refine ⟨.stop, fun w hw' => ?_, fun _ _ => rfl⟩
  have := List.all_eq_true.mp hw w hw'
  simpa [Strategy.Wins] using this

/-- 每个世界都不赢、预算都是 0，就没有万全之策 -/
theorem not_robust_of_budget_zero {ws : List State} (hw : ws.all State.wins = false)
    (hb : ∀ w ∈ ws, w.budget ≤ 0) : ¬ Robust ws := by
  rintro ⟨σ, hσ⟩
  have : ws.all State.wins = true := by
    refine List.all_eq_true.mpr fun w hw' => ?_
    cases hww : w.wins with
    | true => rfl
    | false =>
      obtain ⟨as, has⟩ := Strategy.lethal_of_wins view σ w (hσ w hw')
      rw [noLethal_of_budget_zero (hb w hw') hww as] at has
      exact absurd has (by simp)
  rw [hw] at this
  exact absurd this (by simp)

/-- 策略第一步做 `a`，在每个世界都赢：做完 `a` 以后，看到 `v` 的那组世界里，`next v` 都赢 -/
theorem robust_group {a : Action} {next : View → Strategy View} {ws ws' : List State}
    (h : ∀ w ∈ ws, (Strategy.act a next).Wins view w) (hs : stepAll a ws = some ws') (v : View) :
    ∀ x ∈ seeing view ws' v, (next v).Wins view x := by
  intro x hx
  simp only [seeing, List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨w, hw, hsw⟩ := stepAll_right hs x hx.1
  have := h w hw
  unfold Strategy.Wins at this
  rw [hsw] at this
  rw [← hx.2]
  exact this

/-- 不是每个世界都赢，而且每个动作做完以后，总有一组世界没有万全之策：那么这组世界也没有 -/
theorem not_robust_of_children {w₀ : State} {rest : List State}
    (hw : (w₀ :: rest).all State.wins = false)
    (hc : ∀ a ∈ w₀.candidates, ∀ ws', stepAll a (w₀ :: rest) = some ws' →
      ∃ v ∈ views ws', ¬ Robust (seeing view ws' v)) :
    ¬ Robust (w₀ :: rest) := by
  rintro ⟨σ, hσ⟩
  cases σ with
  | stop =>
    have : (w₀ :: rest).all State.wins = true := by
      refine List.all_eq_true.mpr fun w hw' => ?_
      have := hσ w hw'
      simpa [Strategy.Wins] using this
    rw [hw] at this
    exact absurd this (by simp)
  | act a next =>
    have hstep : ∀ w ∈ w₀ :: rest, ∃ w', w.step a = some w' := by
      intro w hw'
      have := hσ w hw'
      unfold Strategy.Wins at this
      cases hs : w.step a with
      | none => rw [hs] at this; exact this.elim
      | some w' => exact ⟨w', rfl⟩
    obtain ⟨w₀', h₀⟩ := hstep w₀ (List.mem_cons_self ..)
    obtain ⟨ws', hws'⟩ := stepAll_of_all hstep
    obtain ⟨v, -, hv⟩ := hc a (State.mem_candidates h₀) ws' hws'
    exact hv ⟨next v, robust_group hσ hws' v⟩

/-- 每个世界做 `a`，看到每种东西的那组世界都有万全之策，第一组走的是 `l`：
那么先做 `a` 再看结果的策略在每个世界都斩杀，在第一个世界里走的是 `a :: l` -/
theorem robustLine_cons {a : Action} {w₀ : State} {rest ws' : List State} {l : List Action}
    (hs : stepAll a (w₀ :: rest) = some ws')
    (hall : ∀ v ∈ views ws', Robust (seeing view ws' v))
    (hhead : ∀ v₀ ∈ (views ws').head?, RobustLine (seeing view ws' v₀) l) :
    RobustLine (w₀ :: rest) (a :: l) := by
  have hshape : ∃ w₀' rest', w₀.step a = some w₀' ∧ ws' = w₀' :: rest' := by
    unfold stepAll at hs
    cases h0 : w₀.step a with
    | none => simp [h0] at hs
    | some w₀' =>
      cases hr : stepAll a rest with
      | none => simp [h0, hr] at hs
      | some rest' =>
        simp only [h0, hr, Option.some.injEq] at hs
        exact ⟨w₀', rest', rfl, hs.symm⟩
  obtain ⟨w₀', rest', h0, rfl⟩ := hshape
  have hv0 : (views (w₀' :: rest')).head? = some (view w₀') := by simp [views]
  obtain ⟨σ₀, hσ₀, hl₀⟩ := hhead (view w₀') (by simp [hv0])
  classical
  let next : View → Strategy View := fun v =>
    if v = view w₀' then σ₀
    else if h : Robust (seeing view (w₀' :: rest') v) then Classical.choose h else .stop
  refine ⟨.act a next, ?_, ?_⟩
  · intro w hw
    obtain ⟨w', hw', hsw⟩ := stepAll_left hs w hw
    unfold Strategy.Wins
    rw [hsw]
    show (next (view w')).Wins view w'
    have hmem : w' ∈ seeing view (w₀' :: rest') (view w') := by simp [seeing, hw']
    by_cases he : view w' = view w₀'
    · simp only [next, he, ite_true]
      apply hσ₀
      rw [← he]
      exact hmem
    · have hr : Robust (seeing view (w₀' :: rest') (view w')) :=
        hall _ (mem_views.mpr (List.mem_map_of_mem hw'))
      simp only [next, he, ite_false, hr, dite_eq_left]
      exact Classical.choose_spec hr w' hmem
  · intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    simp only [Strategy.line, h0, next, ite_true]
    have hh : (seeing view (w₀' :: rest') (view w₀')).head? = some w₀' := by simp [seeing]
    rw [hl₀ w₀' (by simp [hh])]

/-- `memoRobust f ws dead n` 的性质：找到的是万全之策在第一个世界里走的那一串；剩下的 `n` 不会变多；
`dead` 里仍然都是没有万全之策的；返回 `none` 而且 `n` 没用完，就是没有万全之策 -/
def SearchOk (f : Nat) (ws : List State) (dead : WDead) (n : Nat) : Prop :=
  WDeadOk dead → (∀ w ∈ ws, w.budget ≤ f) →
    ∀ r d n', memoRobust f ws dead n = (r, d, n') →
      (∀ l, r = some l → RobustLine ws l) ∧ n' ≤ n ∧ WDeadOk d ∧ (r = none → 0 < n' → ¬ Robust ws)

/-- `robustGroups f ws vs dead n` 的性质：找到了就是看到 `vs` 里每种东西的那组世界都有万全之策，第一组走的是返回的那一串；
返回 `none` 而且 `n` 没用完，就是有一组没有 -/
def GroupsOk (f : Nat) (ws : List State) (vs : List View) (dead : WDead) (n : Nat) : Prop :=
  WDeadOk dead → (∀ w ∈ ws, w.budget ≤ f) →
    ∀ r d n', robustGroups f ws vs dead n = (r, d, n') →
      (∀ l, r = some l → (∀ v ∈ vs, Robust (seeing view ws v)) ∧ ∀ v₀ ∈ vs.head?, RobustLine (seeing view ws v₀) l) ∧
      n' ≤ n ∧ WDeadOk d ∧ (r = none → 0 < n' → ∃ v ∈ vs, ¬ Robust (seeing view ws v))

/-- `robustEach f ws as dead n` 的性质：返回 `none` 而且 `n` 没用完时，`as` 里每个动作做完以后，总有一组世界没有万全之策 -/
def EachOk (f : Nat) (ws : List State) (as : List Action) (dead : WDead) (n : Nat) : Prop :=
  WDeadOk dead → (∀ w ∈ ws, ∀ a w', w.step a = some w' → w'.budget ≤ f) →
    ∀ r d n', robustEach f ws as dead n = (r, d, n') →
      (∀ l, r = some l → RobustLine ws l) ∧ n' ≤ n ∧ WDeadOk d ∧
      (r = none → 0 < n' → ∀ a ∈ as, ∀ ws', stepAll a ws = some ws' → ∃ v ∈ views ws', ¬ Robust (seeing view ws' v))

theorem searchOk_zero (ws : List State) (dead : WDead) (n : Nat) : SearchOk 0 ws dead n := by
  intro hd hb r d n' h
  rw [memoRobust] at h
  cases hw : ws.all State.wins with
  | true =>
    simp only [hw, ↓reduceIte, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨?_, Nat.le_refl _, hd, by simp⟩
    intro l hl
    cases hl
    exact robustLine_stop hw
  | false =>
    simp only [hw, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp, Nat.le_refl _, hd, fun _ _ => not_robust_of_budget_zero hw hb⟩

theorem groupsOk_of_search (f : Nat) (hs : ∀ ws dead n, SearchOk f ws dead n) :
    ∀ ws vs dead n, GroupsOk f ws vs dead n := by
  intro ws vs
  induction vs with
  | nil =>
    intro dead n hd _ r d n' h
    rw [robustGroups] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun _ _ => ⟨by simp, by simp⟩, Nat.le_refl _, hd, by simp⟩
  | cons v vs ih =>
    intro dead n hd hb r d n' h
    rw [robustGroups] at h
    have hbv : ∀ w ∈ seeing view ws v, w.budget ≤ f := fun w hw => hb w (List.mem_filter.mp hw).1
    rcases h1 : memoRobust f (seeing view ws v) dead n with ⟨o1, d1, n1⟩
    obtain ⟨k1, k2, k3, k4⟩ := hs (seeing view ws v) dead n hd hbv o1 d1 n1 h1
    rw [h1] at h
    cases o1 with
    | none =>
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by simp, k2, k3, fun _ hp => ⟨v, List.mem_cons_self .., k4 rfl hp⟩⟩
    | some l1 =>
      simp only at h
      rcases h2 : robustGroups f ws vs d1 n1 with ⟨o2, d2, n2⟩
      obtain ⟨j1, j2, j3, j4⟩ := ih d1 n1 k3 hb o2 d2 n2 h2
      rw [h2] at h
      cases o2 with
      | none =>
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨by simp, by omega, j3, fun _ hp => ?_⟩
        obtain ⟨u, hu, hnu⟩ := j4 rfl hp
        exact ⟨u, List.mem_cons_of_mem _ hu, hnu⟩
      | some l2 =>
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨fun l hl => ?_, by omega, j3, by simp⟩
        cases hl
        obtain ⟨ja, -⟩ := j1 l2 rfl
        have hl1 := k1 l1 rfl
        refine ⟨fun u hu => ?_, fun v₀ hv₀ => ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hu
          · obtain ⟨σ, hσ, -⟩ := hl1
            exact ⟨σ, hσ⟩
          · exact ja u hu
        · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv₀
          subst hv₀
          exact hl1

theorem eachOk_of_groups (f : Nat) (hg : ∀ ws vs dead n, GroupsOk f ws vs dead n) :
    ∀ ws as dead n, EachOk f ws as dead n := by
  intro ws as
  induction as with
  | nil =>
    intro dead n hd _ r d n' h
    rw [robustEach] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp, Nat.le_refl _, hd, by simp⟩
  | cons a rest ih =>
    intro dead n hd hb r d n' h
    rw [robustEach] at h
    by_cases hn : n = 0
    · subst hn
      simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by simp, Nat.le_refl _, hd, by simp⟩
    · have hn' : (n == 0) = false := by simpa using hn
      simp only [hn', Bool.false_eq_true, ↓reduceIte] at h
      cases hstep : stepAll a ws with
      | none =>
        rw [hstep] at h
        obtain ⟨h1, h2, h3, h4⟩ := ih dead n hd hb r d n' h
        refine ⟨h1, h2, h3, fun hr hp b hb' ws' hs' => ?_⟩
        rcases List.mem_cons.mp hb' with rfl | hb'
        · rw [hstep] at hs'; cases hs'
        · exact h4 hr hp b hb' ws' hs'
      | some ws' =>
        rw [hstep] at h
        simp only at h
        have hbw : ∀ x ∈ ws', x.budget ≤ f := fun x hx => by
          obtain ⟨w, hw, hsw⟩ := stepAll_right hstep x hx
          exact hb w hw a x hsw
        rcases hr1 : robustGroups f ws' (views ws') dead (n - 1) with ⟨o1, d1, n1⟩
        obtain ⟨k1, k2, k3, k4⟩ := hg ws' (views ws') dead (n - 1) hd hbw o1 d1 n1 hr1
        rw [hr1] at h
        cases o1 with
        | some l =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨?_, by omega, k3, by simp⟩
          intro l' hl'
          cases hl'
          obtain ⟨ka, kb⟩ := k1 l rfl
          cases ws with
          | nil => exact robustLine_nil _
          | cons w₀ rest' => exact robustLine_cons hstep ka kb
        | none =>
          simp only at h
          obtain ⟨j1, j2, j3, j4⟩ := ih d1 n1 k3 hb r d n' h
          refine ⟨j1, by omega, j3, fun hr hp b hb' ws'' hs'' => ?_⟩
          rcases List.mem_cons.mp hb' with rfl | hb'
          · rw [hstep] at hs''
            cases hs''
            exact k4 rfl (by omega)
          · exact j4 hr hp b hb' ws'' hs''

theorem searchOk_succ (f : Nat) (he : ∀ ws as dead n, EachOk f ws as dead n) :
    ∀ ws dead n, SearchOk (f + 1) ws dead n := by
  intro ws dead n hd hb r d n' h
  cases ws with
  | nil =>
    rw [memoRobust] at h
    simp only [List.all_nil, ↓reduceIte, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun l _ => robustLine_nil l, Nat.le_refl _, hd, by simp⟩
  | cons w₀ rest =>
    rw [memoRobust] at h
    cases hw : (w₀ :: rest).all State.wins with
    | true =>
      simp only [hw, ↓reduceIte, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨fun l hl => by cases hl; exact robustLine_stop hw, Nat.le_refl _, hd, by simp⟩
    | false =>
      simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      cases hc : dead.contains ⟨w₀ :: rest⟩ with
      | true =>
        simp only [hc, ↓reduceIte, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨by simp, Nat.le_refl _, hd, fun _ _ => hd ⟨w₀ :: rest⟩ hc⟩
      | false =>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        have hb' : ∀ w ∈ w₀ :: rest, ∀ a w', w.step a = some w' → w'.budget ≤ f := fun w hw' a w' hs' => by
          have := State.step_budget hs'
          have := hb w hw'
          omega
        rcases hr1 : robustEach f (w₀ :: rest) w₀.candidates dead n with ⟨o1, d1, n1⟩
        obtain ⟨k1, k2, k3, k4⟩ := he (w₀ :: rest) w₀.candidates dead n hd hb' o1 d1 n1 hr1
        rw [hr1] at h
        cases o1 with
        | some l =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨k1, k2, k3, by simp⟩
        | none =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hnl : 0 < n1 → ¬ Robust (w₀ :: rest) := fun hp =>
            not_robust_of_children hw fun a ha ws' hs' => k4 rfl hp a ha ws' hs'
          refine ⟨by simp, k2, ?_, fun _ hp => hnl hp⟩
          by_cases hz : n1 = 0
          · subst hz
            simpa using k3
          · have : (n1 == 0) = false := by simpa using hz
            simp only [this, Bool.false_eq_true, ↓reduceIte]
            exact k3.insert (hnl (by omega))

theorem memo_ok (f : Nat) :
    (∀ ws dead n, SearchOk f ws dead n) ∧ (∀ ws vs dead n, GroupsOk f ws vs dead n) ∧
      (∀ ws as dead n, EachOk f ws as dead n) := by
  induction f with
  | zero =>
    have hg := groupsOk_of_search 0 searchOk_zero
    exact ⟨searchOk_zero, hg, eachOk_of_groups 0 hg⟩
  | succ f ih =>
    have hs := searchOk_succ f ih.2.2
    have hg := groupsOk_of_search (f + 1) hs
    exact ⟨hs, hg, eachOk_of_groups (f + 1) hg⟩

/-- **可靠**：说找到了，就有一个策略在每个世界都斩杀；返回的那一串是它在第一个世界里走的 -/
theorem robustExact_found {cap : Nat} {ws : List State} {l : List Action} {k : Nat}
    (h : robustExact cap ws = (.found l, k)) :
    ∃ σ : Strategy View, (∀ w ∈ ws, σ.Wins view w) ∧ ∀ w₀ ∈ ws.head?, σ.line view w₀ = l := by
  unfold robustExact at h
  rcases hr : memoRobust (maxBudget ws) ws {} cap with ⟨o, d, n⟩
  obtain ⟨k1, -, -, -⟩ :=
    (memo_ok (maxBudget ws)).1 ws {} cap WDeadOk.empty (fun w hw => le_maxBudget w hw) o d n hr
  rw [hr] at h
  cases o with
  | some l' =>
    simp only [Prod.mk.injEq, LethalAnswer.found.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact k1 l' rfl
  | none =>
    simp only [Prod.mk.injEq] at h
    split at h <;> simp at h

/-- **完备**：说没有，就不存在在每个世界都斩杀的策略 -/
theorem robustExact_none {cap : Nat} {ws : List State} {k : Nat}
    (h : robustExact cap ws = (.none, k)) : ¬ ∃ σ : Strategy View, ∀ w ∈ ws, σ.Wins view w := by
  unfold robustExact at h
  rcases hr : memoRobust (maxBudget ws) ws {} cap with ⟨o, d, n⟩
  obtain ⟨-, -, -, k4⟩ :=
    (memo_ok (maxBudget ws)).1 ws {} cap WDeadOk.empty (fun w hw => le_maxBudget w hw) o d n hr
  rw [hr] at h
  cases o with
  | some l => simp at h
  | none =>
    simp only [Prod.mk.injEq] at h
    by_cases hz : n = 0
    · subst hz
      simp at h
    · exact k4 rfl (by omega)

/-- 找到的那一串在第一个世界里是斩杀 -/
theorem robustExact_found_lethal {cap : Nat} {ws : List State} {l : List Action} {k : Nat}
    (h : robustExact cap ws = (.found l, k)) : ∀ w₀ ∈ ws.head?, w₀.isLethal l = true := by
  intro w₀ hw₀
  obtain ⟨σ, hσ, hl⟩ := robustExact_found h
  have hmem : w₀ ∈ ws := by
    cases ws with
    | nil => simp at hw₀
    | cons x xs =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw₀
      subst hw₀
      exact List.mem_cons_self ..
  rw [← hl w₀ hw₀]
  exact Strategy.isLethal_line view σ w₀ (hσ w₀ hmem)

/-- 和 `robustLethal`（`Hidden.lean`，不记忆）对得上：找到了，它也说有 -/
theorem robustExact_found_robustLethal {cap : Nat} {ws : List State} {l : List Action} {k : Nat}
    (h : robustExact cap ws = (.found l, k)) : robustLethal view ws = true := by
  obtain ⟨σ, hσ, -⟩ := robustExact_found h
  exact (robustLethal_iff view ws).mpr ⟨σ, hσ⟩

/-- 说没有，`robustLethal` 也说没有 -/
theorem robustExact_none_robustLethal {cap : Nat} {ws : List State} {k : Nat}
    (h : robustExact cap ws = (.none, k)) : robustLethal view ws = false := by
  cases hl : robustLethal view ws with
  | false => rfl
  | true => exact absurd ((robustLethal_iff view ws).mp hl) (robustExact_none h)

end Hearthstone.Hidden
