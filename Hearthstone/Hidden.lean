import Hearthstone.TurnBound

/-!
# 隐藏信息：不管对手手里是什么，这样打都对

真实对局里，对手的手牌、牌库和奥秘是看不到的。这里把「看不到的东西」表示成**一组可能的世界**
（`List State`）：每个世界是一个完整的局面，它们在我方看得到的部分上一致，
只在对手的手牌、牌库、奥秘上不同。

**策略**（`Strategy`）：选一个动作，看到结果之后再决定下一步。看到什么由观察函数 `obs` 决定：
* `view`：看得到整个局面，只是对手的手牌、牌库和奥秘只看得到张数。比如打出一个法术之后，
  看得到它有没有被反制（奥秘少了一个，法术没有效果）；
* `blind`：什么也不看。这时策略就是一个固定的动作序列（`Strategy.toList`）。

「这样打都对」就是：**存在一个策略，在每一个可能的世界里都能斩杀**（`Strategy.Wins`）。

主要结论：
* `robust_sound`、`robust_complete`：搜索 `robust` 找到策略，当且仅当这样的策略存在
  （`robustLethal_iff`）；搜索深度取回合内动作数的上界，所以不限步数；
* `blind_iff`：不看结果的策略恰好就是固定的动作序列；
* `no_strategy_of_world`：只要有一个可能的世界本身就没有斩杀，就不存在万全之策；
* `safeAfter_spec`：打完一串动作、结束回合之后，不管对手是哪个世界，他在他的回合都杀不死我。
  对手的回合用确定性引擎搜索（所以对手的手牌里不能有随机牌和发现牌）。
-/

namespace Hearthstone.Hidden

open Hearthstone

/-! ## 看得到什么 -/

/-- 我方看得到的局面：对手的手牌、牌库和奥秘只看得到张数 -/
structure View where
  shown : State
  oppHand : Nat
  oppDeck : Nat
  oppSecrets : Nat
  oppDormant : Nat
  deriving DecidableEq

/-- 我方看到的东西。对手的奥秘（包括还没生效的）只看得到个数；其他都看得到。 -/
def view (s : State) : View :=
  { shown := { s with opp := { s.opp with hand := [], deck := [], secrets := [], dormant := [] } }
    oppHand := s.opp.hand.length, oppDeck := s.opp.deck.length,
    oppSecrets := s.opp.secrets.length, oppDormant := s.opp.dormant.length }

/-- 什么也不看 -/
def blind (_ : State) : Unit := ()

/-! ## 策略 -/

/-- 策略：结束（`stop`），或者做一个动作，再根据看到的东西（类型 `V`）决定接下来怎么打 -/
inductive Strategy (V : Type) where
  | stop
  | act (a : Action) (next : V → Strategy V)

/-- 在世界 `s` 里按策略打（每一步之后看到 `obs`），最后斩杀了对手 -/
def Strategy.Wins {V : Type} (obs : State → V) : Strategy V → State → Prop
  | .stop, s => s.wins = true
  | .act a next, s =>
    match s.step a with
    | some s' => Strategy.Wins obs (next (obs s')) s'
    | none => False

/-- `Strategy.Wins` 的计算版本，用来检查一个写出来的策略 -/
def Strategy.winsB {V : Type} (obs : State → V) : Strategy V → State → Bool
  | .stop, s => s.wins
  | .act a next, s =>
    match s.step a with
    | some s' => Strategy.winsB obs (next (obs s')) s'
    | none => false

theorem Strategy.winsB_iff {V : Type} (obs : State → V) :
    ∀ (σ : Strategy V) (s : State), σ.winsB obs s = true ↔ σ.Wins obs s
  | .stop, s => by simp [Strategy.winsB, Strategy.Wins]
  | .act a next, s => by
    unfold Strategy.winsB Strategy.Wins
    cases s.step a with
    | none => simp
    | some s' => exact Strategy.winsB_iff obs (next (obs s')) s'

/-- 在一个世界里，赢的策略走出的就是一个斩杀序列 -/
theorem Strategy.lethal_of_wins {V : Type} (obs : State → V) :
    ∀ (σ : Strategy V) (s : State), σ.Wins obs s → ∃ as, s.isLethal as = true
  | .stop, s, h => ⟨[], by rw [State.isLethal_nil]; exact h⟩
  | .act a next, s, h => by
    unfold Strategy.Wins at h
    cases hs : s.step a with
    | none => rw [hs] at h; exact h.elim
    | some s' =>
      rw [hs] at h
      obtain ⟨as, has⟩ := Strategy.lethal_of_wins obs (next (obs s')) s' h
      exact ⟨a :: as, by rw [State.isLethal_cons hs]; exact has⟩

/-! ## 固定的动作序列 -/

/-- 固定的动作序列，看成一个不看结果的策略 -/
def Strategy.ofList : List Action → Strategy Unit
  | [] => .stop
  | a :: as => .act a fun _ => Strategy.ofList as

/-- 不看结果的策略走出的动作序列 -/
def Strategy.toList : Strategy Unit → List Action
  | .stop => []
  | .act a next => a :: (next ()).toList

theorem Strategy.wins_blind : ∀ (σ : Strategy Unit) (s : State),
    σ.Wins blind s ↔ s.isLethal σ.toList = true
  | .stop, s => by simp [Strategy.Wins, Strategy.toList, State.isLethal_nil]
  | .act a next, s => by
    unfold Strategy.Wins
    cases hs : s.step a with
    | none => simp [Strategy.toList, State.isLethal, State.run, hs]
    | some s' =>
      simp only [Strategy.toList, State.isLethal_cons hs]
      exact Strategy.wins_blind (next ()) s'

theorem Strategy.toList_ofList : ∀ as : List Action, (Strategy.ofList as).toList = as
  | [] => rfl
  | a :: as => by simp [Strategy.ofList, Strategy.toList, Strategy.toList_ofList as]

/-- 不看结果的策略恰好就是固定的动作序列 -/
theorem blind_iff (ws : List State) :
    (∃ σ : Strategy Unit, ∀ w ∈ ws, σ.Wins blind w) ↔ ∃ as, ∀ w ∈ ws, w.isLethal as = true := by
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨σ.toList, fun w hw => (Strategy.wins_blind σ w).mp (h w hw)⟩
  · rintro ⟨as, h⟩
    refine ⟨Strategy.ofList as, fun w hw => ?_⟩
    rw [Strategy.wins_blind, Strategy.toList_ofList]
    exact h w hw

/-! ## 搜索 -/

section Search

variable {V : Type} [DecidableEq V]

/-- 去掉重复 -/
def dedup : List V → List V
  | [] => []
  | v :: vs => if v ∈ dedup vs then dedup vs else v :: dedup vs

theorem mem_dedup : ∀ {v : V} {l : List V}, v ∈ dedup l ↔ v ∈ l
  | _, [] => by simp [dedup]
  | v, u :: us => by
    unfold dedup
    have ih := @mem_dedup v us
    split
    · rename_i h
      constructor
      · intro hv; exact List.mem_cons_of_mem _ (ih.mp hv)
      · intro hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h
        · exact ih.mpr hv
    · simp [ih]

/-- 每个世界都做动作 `a`；有一个世界里不合法就是 `none` -/
def stepAll (a : Action) : List State → Option (List State)
  | [] => some []
  | w :: ws =>
    match w.step a, stepAll a ws with
    | some w', some ws' => some (w' :: ws')
    | _, _ => none

theorem stepAll_left {a : Action} : ∀ {ws ws' : List State}, stepAll a ws = some ws' →
    ∀ w ∈ ws, ∃ w' ∈ ws', w.step a = some w'
  | [], _, _, w, hw => by simp at hw
  | x :: xs, ws', h, w, hw => by
    unfold stepAll at h
    cases hx : x.step a with
    | none => simp [hx] at h
    | some x' =>
      cases hxs : stepAll a xs with
      | none => simp [hx, hxs] at h
      | some xs' =>
        simp only [hx, hxs, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨x', List.mem_cons_self .., hx⟩
        · obtain ⟨w', hw', hs⟩ := stepAll_left hxs w hw
          exact ⟨w', List.mem_cons_of_mem _ hw', hs⟩

theorem stepAll_right {a : Action} : ∀ {ws ws' : List State}, stepAll a ws = some ws' →
    ∀ w' ∈ ws', ∃ w ∈ ws, w.step a = some w'
  | [], ws', h, w', hw' => by simp [stepAll] at h; subst h; simp at hw'
  | x :: xs, ws', h, w', hw' => by
    unfold stepAll at h
    cases hx : x.step a with
    | none => simp [hx] at h
    | some x' =>
      cases hxs : stepAll a xs with
      | none => simp [hx, hxs] at h
      | some xs' =>
        simp only [hx, hxs, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact ⟨x, List.mem_cons_self .., hx⟩
        · obtain ⟨w, hw, hs⟩ := stepAll_right hxs w' hw'
          exact ⟨w, List.mem_cons_of_mem _ hw, hs⟩

theorem stepAll_of_all {a : Action} : ∀ {ws : List State},
    (∀ w ∈ ws, ∃ w', w.step a = some w') → ∃ ws', stepAll a ws = some ws'
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
    obtain ⟨x', hx⟩ := h x (List.mem_cons_self ..)
    obtain ⟨xs', hxs⟩ := stepAll_of_all (fun w hw => h w (List.mem_cons_of_mem _ hw))
    exact ⟨x' :: xs', by simp [stepAll, hx, hxs]⟩

/-- 看到 `v` 的那些世界 -/
def seeing (obs : State → V) (ws : List State) (v : V) : List State :=
  ws.filter fun w => decide (obs w = v)

/-- 在一组看起来一样的世界里，`n` 步之内有没有一个在每个世界都能斩杀的策略。
每做一个动作，就按看到的东西把世界分组，每组分别往下找。 -/
def robust (obs : State → V) : Nat → List State → Bool
  | 0, ws => ws.all State.wins
  | n + 1, ws =>
    ws.all State.wins ||
      match ws with
      | [] => true
      | w :: _ => w.candidates.any fun a =>
          match stepAll a ws with
          | some ws' => (dedup (ws'.map obs)).all fun v => robust obs n (seeing obs ws' v)
          | none => false

/-- 可靠性：搜索说有，就真有这样的策略 -/
theorem robust_sound (obs : State → V) : ∀ (n : Nat) (ws : List State), robust obs n ws = true →
    ∃ σ : Strategy V, ∀ w ∈ ws, σ.Wins obs w := by
  intro n
  induction n with
  | zero =>
    intro ws h
    refine ⟨.stop, fun w hw => ?_⟩
    simp only [robust, List.all_eq_true] at h
    exact h w hw
  | succ n ih =>
    intro ws h
    simp only [robust, Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨.stop, fun w hw => ?_⟩
      simp only [List.all_eq_true] at h
      exact h w hw
    · cases ws with
      | nil => exact ⟨.stop, fun w hw => by simp at hw⟩
      | cons w₀ rest =>
        simp only [List.any_eq_true] at h
        obtain ⟨a, -, ha⟩ := h
        cases hs : stepAll a (w₀ :: rest) with
        | none => simp [hs] at ha
        | some ws' =>
          simp only [hs, List.all_eq_true] at ha
          classical
          let next : V → Strategy V := fun v =>
            if hv : robust obs n (seeing obs ws' v) = true then Classical.choose (ih _ hv) else .stop
          refine ⟨.act a next, fun w hw => ?_⟩
          obtain ⟨w', hw', hstep⟩ := stepAll_left hs w hw
          unfold Strategy.Wins
          rw [hstep]
          have hv : robust obs n (seeing obs ws' (obs w')) = true :=
            ha _ (mem_dedup.mpr (List.mem_map_of_mem hw'))
          have hmem : w' ∈ seeing obs ws' (obs w') := by
            simp [seeing, hw']
          show (next (obs w')).Wins obs w'
          simp only [next, hv, dite_true]
          exact Classical.choose_spec (ih _ hv) w' hmem

/-- 完备性：只要有这样的策略，深度不小于每个世界的预算时，搜索一定能找到 -/
theorem robust_complete (obs : State → V) : ∀ (σ : Strategy V) (n : Nat) (ws : List State),
    (∀ w ∈ ws, w.budget ≤ n) → (∀ w ∈ ws, σ.Wins obs w) → robust obs n ws = true := by
  intro σ
  induction σ with
  | stop =>
    intro n ws _ h
    have hall : ws.all State.wins = true := List.all_eq_true.mpr fun w hw => h w hw
    cases n with
    | zero => simpa [robust] using hall
    | succ n => simp [robust, hall]
  | act a next ih =>
    intro n ws hb h
    cases ws with
    | nil => cases n <;> simp [robust]
    | cons w₀ rest =>
      -- 每个世界里 `a` 都合法
      have hstep : ∀ w ∈ w₀ :: rest, ∃ w', w.step a = some w' ∧ (next (obs w')).Wins obs w' := by
        intro w hw
        have := h w hw
        unfold Strategy.Wins at this
        cases hs : w.step a with
        | none => rw [hs] at this; exact this.elim
        | some w' => rw [hs] at this; exact ⟨w', rfl, this⟩
      obtain ⟨w₀', hs₀, -⟩ := hstep w₀ (List.mem_cons_self ..)
      have hlt := State.step_budget hs₀
      have hb₀ := hb w₀ (List.mem_cons_self ..)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨ws', hws'⟩ := stepAll_of_all fun w hw => (hstep w hw).imp fun _ h => h.1
      have hany : (w₀.candidates.any fun a =>
          match stepAll a (w₀ :: rest) with
          | some ws' => (dedup (ws'.map obs)).all fun v => robust obs m (seeing obs ws' v)
          | none => false) = true := by
        rw [List.any_eq_true]
        refine ⟨a, State.mem_candidates hs₀, ?_⟩
        simp only [hws', List.all_eq_true]
        intro v _
        apply ih v m
        · intro x hx
          simp only [seeing, List.mem_filter] at hx
          obtain ⟨w, hw, hsw⟩ := stepAll_right hws' x hx.1
          have := State.step_budget hsw
          have := hb w hw
          omega
        · intro x hx
          simp only [seeing, List.mem_filter, decide_eq_true_eq] at hx
          obtain ⟨w, hw, hsw⟩ := stepAll_right hws' x hx.1
          obtain ⟨w', hs', hwin⟩ := hstep w hw
          rw [hsw] at hs'
          cases hs'
          rw [← hx.2]
          exact hwin
      simp only [robust, Bool.or_eq_true]
      exact Or.inr hany

/-- 所有世界的预算的最大值 -/
def maxBudget (ws : List State) : Nat := (ws.map State.budget).foldr max 0

theorem le_maxBudget : ∀ {ws : List State}, ∀ w ∈ ws, w.budget ≤ maxBudget ws
  | [], w, hw => by simp at hw
  | x :: xs, w, hw => by
    simp only [maxBudget, List.map_cons, List.foldr_cons] at *
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxBudget w hw) (Nat.le_max_right _ _)

/-- 存在在每个可能的世界里都能斩杀的策略（判定程序） -/
def robustLethal (obs : State → V) (ws : List State) : Bool := robust obs (maxBudget ws) ws

theorem robustLethal_iff (obs : State → V) (ws : List State) :
    robustLethal obs ws = true ↔ ∃ σ : Strategy V, ∀ w ∈ ws, σ.Wins obs w :=
  ⟨robust_sound obs _ ws, fun ⟨σ, h⟩ => robust_complete obs σ _ ws (fun w hw => le_maxBudget w hw) h⟩

omit [DecidableEq V] in
/-- 只要有一个可能的世界本身就没有斩杀，就不存在万全之策 -/
theorem no_strategy_of_world (obs : State → V) {ws : List State} {w : State} (hw : w ∈ ws)
    (h : w.hasLethal = false) : ¬ ∃ σ : Strategy V, ∀ x ∈ ws, σ.Wins obs x := by
  rintro ⟨σ, hσ⟩
  obtain ⟨as, has⟩ := Strategy.lethal_of_wins obs σ w (hσ w hw)
  have := (State.hasLethal_iff w).mpr ⟨as, has⟩
  rw [h] at this
  contradiction

end Search

/-- 不看结果时：`robustLethal blind` 恰好判定「存在一个在每个世界都能斩杀的固定动作序列」 -/
theorem robustLethal_blind_iff (ws : List State) :
    robustLethal blind ws = true ↔ ∃ as, ∀ w ∈ ws, w.isLethal as = true := by
  rw [robustLethal_iff, blind_iff]

/-! ## 对手的回合：不管他手里是什么，都杀不死我 -/

/-- 结束回合之后，对手在他的回合有没有斩杀（从对手的视角搜索） -/
def oppThreat (s : State) : Bool := s.endTurn.hasLethal

/-- 打完 `as` 再结束回合，不管对手是哪个世界，他都杀不死我 -/
def safeAfter (ws : List State) (as : List Action) : Bool :=
  ws.all fun w =>
    match w.run as with
    | some s => !oppThreat s
    | none => false

theorem safeAfter_spec {ws : List State} {as : List Action} (h : safeAfter ws as = true) :
    ∀ w ∈ ws, ∃ s, w.run as = some s ∧ ∀ bs, s.endTurn.isLethal bs = false := by
  intro w hw
  simp only [safeAfter, List.all_eq_true] at h
  have hw' := h w hw
  cases hr : w.run as with
  | none => simp [hr] at hw'
  | some s =>
    refine ⟨s, rfl, fun bs => ?_⟩
    simp only [hr, oppThreat, Bool.not_eq_true'] at hw'
    exact State.no_lethal hw' bs

/-- 对手有斩杀：存在一串对手的动作把我打死 -/
theorem threat_spec {s : State} (h : oppThreat s = true) :
    ∃ bs, s.endTurn.isLethal bs = true :=
  (State.hasLethal_iff _).mp h

end Hearthstone.Hidden
