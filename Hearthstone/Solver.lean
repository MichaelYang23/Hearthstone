import Hearthstone.Rules

/-!
# 斩杀搜索器，以及它的正确性证明

`findLethal n s` 在局面 `s` 下做深度优先搜索，寻找一个长度不超过 `n` 的斩杀序列。
它本身只是一个普通的程序；这里证明了它的两个性质：

* **可靠性**（`findLethal_sound`）：它返回的序列一定真的是斩杀；
* **完备性**（`findLethal_complete`）：只要存在长度 ≤ `n` 的斩杀，它就一定能找到。

由完备性得到 `noLethalAfter_spec`：搜索器说「没有斩杀」，就是数学意义上的「没有斩杀」。
这样，「无论怎么打都斩杀不了」这类结论也能被严格证明，而不只是「我试了很多种打法都不行」。
-/

namespace Hearthstone

/-! ## 关于 `run` 和 `isLethal` 的引理 -/

theorem State.run_append (s : State) (pre as : List Action) :
    s.run (pre ++ as) = (s.run pre).bind (fun s' => s'.run as) := by
  induction pre generalizing s with
  | nil => simp [State.run]
  | cons a pre ih =>
    simp only [List.cons_append, State.run]
    cases s.step a <;> simp [ih]

theorem State.isLethal_nil (s : State) : s.isLethal [] = s.wins := by
  simp [State.isLethal, State.run]

theorem State.isLethal_cons {s s' : State} {a : Action} {as : List Action}
    (h : s.step a = some s') : s.isLethal (a :: as) = s'.isLethal as := by
  simp [State.isLethal, State.run, h]

theorem State.isLethal_cons_none {s : State} {a : Action} {as : List Action}
    (h : s.step a = none) : s.isLethal (a :: as) = false := by
  simp [State.isLethal, State.run, h]

/-! ## 候选动作 -/

/-- 第 `i` 张手牌可以做的选择：抉择牌两种都可以选，其他牌只能不选（`false`） -/
def State.choicesAt (s : State) (i : Nat) : List Bool :=
  match s.me.hand[i]? with
  | some c => if c.kind.isChoose then [false, true] else [false]
  | none => [false]

/-- 第 `i` 张手牌按选择 `ch` 打出时可以选的站位：按随从打出时，最右边（`none`）或者任何一个随从的左边；
否则只有 `none` -/
def State.slotsAt (s : State) (i : Nat) (ch : Bool) : List (Option Nat) :=
  match s.me.hand[i]? with
  | some c => if (s.kindOf c ch).placesMinion then none :: (List.range s.me.board.length).map some else [none]
  | none => [none]

/-- 所有「形式良好」的动作：每张手牌 × 每种选择 × 每个可能的目标 × 每个可能的站位，每个随从 × 每个可能的目标；
英雄能攻击时，英雄 × 每个可能的目标；英雄技能还能用时，英雄技能 × 每个可能的目标 -/
def State.candidates (s : State) : List Action :=
  (List.range s.me.hand.length).flatMap
      (fun i => (s.choicesAt i).flatMap fun ch =>
        (none :: s.allTargets.map some).flatMap fun t => (s.slotsAt i ch).map fun sl => Action.play i t ch sl)
    ++ (List.range s.me.board.length).flatMap
      (fun i => s.allTargets.map (Action.attack i))
    ++ (if s.me.heroCanAttack then s.allTargets.map Action.heroAttack else [])
    ++ (if s.me.heroPower.isSome && !s.me.heroPowerUsed then
          (none :: s.allTargets.map some).map Action.heroPower else [])

theorem State.wellFormed_of_step {s s' : State} {a : Action} (h : s.step a = some s') :
    s.wellFormed a = true := by
  cases hw : s.wellFormed a
  · simp [State.step, hw] at h
  · rfl

theorem State.stepCore_of_step {s s' : State} {a : Action} (h : s.step a = some s') :
    ∃ x, s.stepCore a = some x := by
  unfold State.step at h
  split at h
  · contradiction
  · cases hc : s.stepCore a with
    | none => simp [hc] at h
    | some x => exact ⟨x, rfl⟩

/-- 英雄攻击成功，英雄一定能攻击 -/
theorem State.heroAttack_can {s x : State} {d : Target} (h : s.heroAttack d = some x) :
    s.me.heroCanAttack = true := by
  unfold State.heroAttack at h
  split at h
  · rename_i hok
    unfold State.heroAttackOk State.targetOk at hok
    split at hok
    · simp only [Bool.and_eq_true] at hok
      exact hok.1.1
    · split at hok
      · contradiction
      · simp only [Bool.and_eq_true] at hok
        exact hok.1.1.1
    · contradiction
  · contradiction

/-- 使用英雄技能成功，一定有英雄技能、本回合还没用过 -/
theorem State.heroPower_can {s x : State} {t : Option Target} (h : s.heroPower t = some x) :
    (s.me.heroPower.isSome && !s.me.heroPowerUsed) = true := by
  unfold State.heroPower at h
  cases hh : s.me.heroPower with
  | none => simp [hh] at h
  | some hp =>
    cases hok : s.heroPowerOk hp t with
    | false => simp [hh, hok] at h
    | true =>
      simp only [State.heroPowerOk, Bool.and_eq_true] at hok
      simp [hok.1.1]

theorem Target.mem_allTargets {s : State} {t : Target} (h : t.valid s = true) :
    t ∈ s.allTargets := by
  cases t with
  | hero side => cases side <;> simp [State.allTargets]
  | minion side i =>
    have hi : i < (s.player side).board.length := of_decide_eq_true h
    cases side <;> simpa [State.allTargets, State.player] using hi

theorem Target.mem_optTargets {s : State} (t : Option Target)
    (h : (match t with
      | none => true
      | some t => t.valid s) = true) : t ∈ none :: s.allTargets.map some := by
  cases t with
  | none => simp
  | some t => simp [Target.mem_allTargets h]

/-- 打出一张牌成功，所做的选择一定在 `choicesAt` 里：只有抉择牌能选第二种 -/
theorem State.play_choice {s x : State} {i : Nat} {t : Option Target} {ch : Bool} {sl : Option Nat}
    (h : s.play i t ch sl = some x) : ch ∈ s.choicesAt i := by
  unfold State.play at h
  unfold State.choicesAt
  cases hc : s.me.hand[i]? with
  | none => simp [hc] at h
  | some c =>
    rw [hc] at h
    simp only at h
    split at h
    · rename_i hp
      simp only [State.canPlay, State.canPlayAs, Bool.and_eq_true] at hp
      have h2 := hp.1.2.1.2
      cases ch <;> cases hk : c.kind.isChoose <;> simp_all
    · contradiction

/-- 站位合法，就在 `slotsAt` 里 -/
theorem State.mem_slotsAt {s : State} {i : Nat} {c : Card} {ch : Bool} {sl : Option Nat}
    (hc : s.me.hand[i]? = some c) (h : s.slotOk (s.kindOf c ch) sl = true) : sl ∈ s.slotsAt i ch := by
  unfold State.slotsAt
  rw [hc]
  cases sl with
  | none => by_cases hk : (s.kindOf c ch).placesMinion <;> simp [hk]
  | some j =>
    simp only [State.slotOk, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [h.1, h.2]

/-- 打出一张牌成功，所选的站位一定在 `slotsAt` 里 -/
theorem State.play_slot {s x : State} {i : Nat} {t : Option Target} {ch : Bool} {sl : Option Nat}
    (h : s.play i t ch sl = some x) : sl ∈ s.slotsAt i ch := by
  unfold State.play at h
  cases hc : s.me.hand[i]? with
  | none => simp [hc] at h
  | some c =>
    rw [hc] at h
    simp only at h
    split at h
    · rename_i hp
      simp only [Bool.and_eq_true] at hp
      exact State.mem_slotsAt hc hp.2
    · contradiction

/-- 任何能合法执行的动作都在候选列表里（枚举没有遗漏） -/
theorem State.mem_candidates {s s' : State} {a : Action} (h : s.step a = some s') :
    a ∈ s.candidates := by
  have hw := State.wellFormed_of_step h
  obtain ⟨x, hx⟩ := State.stepCore_of_step h
  unfold State.candidates
  simp only [List.mem_append]
  cases a with
  | play i t ch sl =>
    simp only [State.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨hi, ht⟩ := hw
    left; left; left
    exact List.mem_flatMap.mpr
      ⟨i, List.mem_range.mpr hi, List.mem_flatMap.mpr ⟨ch, State.play_choice hx,
        List.mem_flatMap.mpr ⟨t, Target.mem_optTargets t ht, List.mem_map.mpr ⟨sl, State.play_slot hx, rfl⟩⟩⟩⟩
  | attack i d =>
    simp only [State.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨hi, hd⟩ := hw
    left; left; right
    exact List.mem_flatMap.mpr
      ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨d, Target.mem_allTargets hd, rfl⟩⟩
  | heroAttack d =>
    have hc := State.heroAttack_can hx
    left; right
    simp only [hc, ↓reduceIte]
    exact List.mem_map.mpr ⟨d, Target.mem_allTargets hw, rfl⟩
  | heroPower t =>
    have hc := State.heroPower_can hx
    right
    simp only [hc, ↓reduceIte]
    exact List.mem_map.mpr ⟨t, Target.mem_optTargets t hw, rfl⟩

/-! ## 搜索 -/

/-- 依次尝试列表中的每个动作，对执行后的局面调用 `search`，返回第一个成功的结果 -/
def tryEach (s : State) (search : State → Option (List Action)) :
    List Action → Option (List Action)
  | [] => none
  | a :: rest =>
    match s.step a with
    | none => tryEach s search rest
    | some s' =>
      (match search s' with
       | some sol => some (a :: sol)
       | none => tryEach s search rest)

/-- 寻找长度不超过 `n` 的斩杀序列 -/
def findLethal : Nat → State → Option (List Action)
  | 0, s => if s.wins then some [] else none
  | n + 1, s => if s.wins then some [] else tryEach s (findLethal n) s.candidates

/-! ## 可靠性 -/

theorem tryEach_sound (s : State) (search : State → Option (List Action))
    (hs : ∀ s' sol, search s' = some sol → s'.isLethal sol = true) :
    ∀ (l sol : List Action), tryEach s search l = some sol → s.isLethal sol = true := by
  intro l
  induction l with
  | nil => intro sol h; simp [tryEach] at h
  | cons a rest ih =>
    intro sol h
    cases hstep : s.step a with
    | none =>
      simp only [tryEach, hstep] at h
      exact ih sol h
    | some s' =>
      cases hsearch : search s' with
      | none =>
        simp only [tryEach, hstep, hsearch] at h
        exact ih sol h
      | some sol' =>
        simp only [tryEach, hstep, hsearch, Option.some.injEq] at h
        subst h
        rw [State.isLethal_cons hstep]
        exact hs s' sol' hsearch

/-- **可靠性**：`findLethal` 找到的序列一定是斩杀 -/
theorem findLethal_sound : ∀ (n : Nat) (s : State) (sol : List Action),
    findLethal n s = some sol → s.isLethal sol = true := by
  intro n
  induction n with
  | zero =>
    intro s sol h
    simp only [findLethal] at h
    split at h
    · next hw =>
      simp only [Option.some.injEq] at h
      subst h
      rw [State.isLethal_nil]
      exact hw
    · contradiction
  | succ n ih =>
    intro s sol h
    simp only [findLethal] at h
    split at h
    · next hw =>
      simp only [Option.some.injEq] at h
      subst h
      rw [State.isLethal_nil]
      exact hw
    · exact tryEach_sound s (findLethal n) (fun s' sol' h' => ih s' sol' h') _ sol h

/-! ## 完备性 -/

theorem tryEach_complete (s : State) (search : State → Option (List Action))
    {a : Action} {s' : State} (hstep : s.step a = some s') (hsearch : search s' ≠ none) :
    ∀ l : List Action, a ∈ l → tryEach s search l ≠ none := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons b rest ih =>
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · cases hs : search s' with
      | none => exact absurd hs hsearch
      | some sol => simp [tryEach, hstep, hs]
    · cases hb : s.step b with
      | none =>
        simp only [tryEach, hb]
        exact ih hmem'
      | some t =>
        cases ht : search t with
        | none =>
          simp only [tryEach, hb, ht]
          exact ih hmem'
        | some sol => simp [tryEach, hb, ht]

/-- **完备性**：只要存在长度不超过 `n` 的斩杀，`findLethal n` 就一定能找到一个 -/
theorem findLethal_complete : ∀ (n : Nat) (s : State) (as : List Action),
    as.length ≤ n → s.isLethal as = true → findLethal n s ≠ none := by
  intro n
  induction n with
  | zero =>
    intro s as hlen hl
    have has : as = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst has
    rw [State.isLethal_nil] at hl
    simp [findLethal, hl]
  | succ n ih =>
    intro s as hlen hl
    by_cases hw : s.wins = true
    · simp [findLethal, hw]
    · simp only [findLethal, hw, Bool.false_eq_true, ↓reduceIte]
      cases as with
      | nil =>
        rw [State.isLethal_nil] at hl
        exact absurd hl hw
      | cons a as' =>
        cases hstep : s.step a with
        | none =>
          rw [State.isLethal_cons_none hstep] at hl
          contradiction
        | some s' =>
          rw [State.isLethal_cons hstep] at hl
          have hlen' : as'.length ≤ n := by
            simp only [List.length_cons] at hlen
            omega
          exact tryEach_complete s (findLethal n) hstep (ih s' as' hlen' hl) _
            (State.mem_candidates hstep)

/-! ## 「一定斩杀不了」的可计算检查 -/

/-- 先执行前缀 `pre`，之后 `n` 步之内是否一定无法斩杀 -/
def noLethalAfter (s : State) (pre : List Action) (n : Nat) : Bool :=
  match s.run pre with
  | none => true
  | some s' => (findLethal n s').isNone

/-- `noLethalAfter` 算出 `true`，就证明了：先打 `pre`，之后无论怎么打（不超过 `n` 步）都无法斩杀 -/
theorem noLethalAfter_spec {s : State} {pre : List Action} {n : Nat}
    (h : noLethalAfter s pre n = true) :
    ∀ as : List Action, as.length ≤ n → s.isLethal (pre ++ as) = false := by
  intro as hlen
  unfold noLethalAfter at h
  cases hr : s.run pre with
  | none => simp [State.isLethal, State.run_append, hr]
  | some s' =>
    have hnone : findLethal n s' = none := by simpa [hr] using h
    have heq : s.isLethal (pre ++ as) = s'.isLethal as := by
      simp [State.isLethal, State.run_append, hr]
    rw [heq]
    cases hl : s'.isLethal as
    · rfl
    · exact absurd hnone (findLethal_complete n s' as hlen hl)

end Hearthstone
