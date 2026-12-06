import YuGiOh.Rules

/-!
# 游戏王：斩杀搜索器，以及它的正确性证明

和炉石那边（`Hearthstone/Solver.lean`）一样：`findLethal n s` 是一个普通的深度优先搜索，
寻找长度不超过 `n` 的斩杀序列。证明了

* **可靠性**（`findLethal_sound`）：它找到的序列一定真的是斩杀；
* **完备性**（`findLethal_complete`）：只要存在长度不超过 `n` 的斩杀，它就一定能找到。

完备性的关键是 `State.mem_candidates`：每个合法的动作都在候选列表里。
通常召唤的解放有很多种选法，候选列表只列出编号从小到大的选法（规则也只接受这种写法），
这样同一种解放不会被重复搜索。
-/

namespace YuGiOh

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

/-- 解放的选法：不解放，解放 1 只，或者解放 2 只（编号从小到大），编号都小于 `n` -/
def tributeChoices (n : Nat) : List (List Nat) :=
  [] :: ((List.range n).map fun a => [a]) ++
    (List.range n).flatMap fun a => ((List.range n).filter (a < ·)).map fun b => [a, b]

/-- 所有可能的对象：双方的每只怪兽、双方墓地的每张卡 -/
def State.allTargets (s : State) : List Target :=
  (List.range s.me.monsters.length).map (Target.monster .mine) ++
    (List.range s.opp.monsters.length).map (Target.monster .opp) ++
    (List.range s.me.grave.length).map (Target.grave .mine) ++
    (List.range s.opp.grave.length).map (Target.grave .opp)

/-- 所有「形式良好」的动作 -/
def State.candidates (s : State) : List Action :=
  (List.range s.me.monsters.length).flatMap
      (fun i => (none :: (List.range s.opp.monsters.length).map some).map (Action.attack i))
    ++ (List.range s.me.hand.length).flatMap
      (fun i => (none :: s.allTargets.map some).map (Action.activate i) ++
        (tributeChoices s.me.monsters.length).flatMap fun ts => [Action.summon i ts, Action.set i ts])
    ++ (List.range s.me.monsters.length).map Action.changePosition
    ++ [Action.toBattle, Action.toMain2]

theorem lt_length_of_getElem? {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    i < l.length := by
  by_cases hi : i < l.length
  · exact hi
  · rw [List.getElem?_eq_none (by omega)] at h
    contradiction

theorem mem_tributeChoices {ts : List Nat} {n : Nat} (hinc : strictlyIncreasing ts = true)
    (hall : ts.all (· < n) = true) (hlen : ts.length ≤ 2) : ts ∈ tributeChoices n := by
  match ts, hinc, hall, hlen with
  | [], _, _, _ => simp [tributeChoices]
  | [a], _, hall, _ =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at hall
    simp [tributeChoices, hall]
  | [a, b], hinc, hall, _ =>
    simp only [strictlyIncreasing, Bool.and_true, decide_eq_true_eq] at hinc
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq] at hall
    simp only [tributeChoices, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    right
    exact ⟨a, hall.1, b, ⟨hall.2, hinc⟩, rfl⟩
  | _ :: _ :: _ :: _, _, _, hlen => simp at hlen

theorem tributesFor_le (lv : Nat) : tributesFor lv ≤ 2 := by
  unfold tributesFor
  split
  · omega
  · split <;> omega

theorem State.normalSummon_shape {s x : State} {i : Nat} {ts : List Nat} {pos : Position}
    (h : s.normalSummon i ts pos = some x) :
    i < s.me.hand.length ∧ ts ∈ tributeChoices s.me.monsters.length := by
  unfold State.normalSummon at h
  split at h
  · cases hc : s.me.hand[i]? with
    | none => simp [hc] at h
    | some c =>
      rw [hc] at h
      cases hk : c.kind with
      | spell _ _ => simp [hk] at h
      | monster spec =>
        simp only [hk] at h
        split at h
        · rename_i hok
          simp only [State.tributeOk, Bool.and_eq_true, beq_iff_eq] at hok
          refine ⟨lt_length_of_getElem? hc, mem_tributeChoices hok.1.1.1 hok.1.1.2 ?_⟩
          rw [hok.1.2]
          exact tributesFor_le _
        · contradiction
  · contradiction

theorem State.mem_allTargets_monster {s : State} {side : Side} {j : Nat}
    (h : j < (s.player side).monsters.length) : Target.monster side j ∈ s.allTargets := by
  cases side <;> simp_all [State.allTargets, State.player]

theorem State.mem_allTargets_grave {s : State} {side : Side} {j : Nat}
    (h : j < (s.player side).grave.length) : Target.grave side j ∈ s.allTargets := by
  cases side <;> simp_all [State.allTargets, State.player]

theorem State.faceUpAt_lt {s : State} {side : Side} {j : Nat} (h : s.faceUpAt side j = true) :
    j < (s.player side).monsters.length := by
  unfold State.faceUpAt at h
  cases hm : (s.player side).monsters[j]? with
  | none => simp [hm] at h
  | some m => exact lt_length_of_getElem? hm

/-- 能发动的效果，它的对象一定在 `allTargets` 里 -/
theorem State.targetOk_mem {s : State} {e : Effect} {x : Target}
    (h : s.targetOk e (some x) = true) : x ∈ s.allTargets := by
  cases e with
  | draw n => simp [State.targetOk] at h
  | gainLP n => simp [State.targetOk] at h
  | damage a b => simp [State.targetOk] at h
  | destroyMonsters a b => simp [State.targetOk] at h
  | pump n =>
    cases x with
    | monster side j => exact State.mem_allTargets_monster (State.faceUpAt_lt h)
    | grave side j => simp [State.targetOk] at h
  | toFaceDown =>
    cases x with
    | monster side j => exact State.mem_allTargets_monster (State.faceUpAt_lt h)
    | grave side j => simp [State.targetOk] at h
  | toAttack =>
    cases x with
    | monster side j =>
      cases side with
      | mine => simp [State.targetOk] at h
      | opp =>
        apply State.mem_allTargets_monster
        simp only [State.targetOk] at h
        cases hm : s.opp.monsters[j]? with
        | none => simp [hm] at h
        | some m => exact lt_length_of_getElem? hm
    | grave side j => simp [State.targetOk] at h
  | reborn =>
    cases x with
    | monster side j => simp [State.targetOk] at h
    | grave side j =>
      apply State.mem_allTargets_grave
      simp only [State.targetOk, Bool.and_eq_true] at h
      cases hm : (s.player side).grave[j]? with
      | none => simp [hm] at h
      | some m => exact lt_length_of_getElem? hm

theorem State.activate_shape {s x : State} {i : Nat} {t : Option Target}
    (h : s.activate i t = some x) :
    i < s.me.hand.length ∧ t ∈ none :: s.allTargets.map some := by
  unfold State.activate at h
  cases hc : s.me.hand[i]? with
  | none => simp [hc] at h
  | some c =>
    rw [hc] at h
    cases hk : c.kind with
    | monster _ => simp [hk] at h
    | spell quick e =>
      simp only [hk] at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        refine ⟨lt_length_of_getElem? hc, ?_⟩
        cases t with
        | none => simp
        | some x => simp [State.targetOk_mem hok.2]
      · contradiction

theorem State.changePosition_shape {s x : State} {i : Nat} (h : s.changePosition i = some x) :
    i < s.me.monsters.length := by
  unfold State.changePosition at h
  cases hm : s.me.monsters[i]? with
  | none => simp [hm] at h
  | some m => exact lt_length_of_getElem? hm

theorem State.attack_shape {s x : State} {i : Nat} {t : Option Nat} (h : s.attack i t = some x) :
    i < s.me.monsters.length ∧ t ∈ none :: (List.range s.opp.monsters.length).map some := by
  unfold State.attack at h
  split at h
  · cases hm : s.me.monsters[i]? with
    | none => simp [hm] at h
    | some a =>
      rw [hm] at h
      simp only at h
      split at h
      · refine ⟨lt_length_of_getElem? hm, ?_⟩
        cases t with
        | none => simp
        | some j =>
          simp only [State.modifyPlayer] at h
          cases hd : s.opp.monsters[j]? with
          | none => simp [hd] at h
          | some d => simp [lt_length_of_getElem? hd]
      · contradiction
  · contradiction

/-- 任何能合法执行的动作都在候选列表里（枚举没有遗漏） -/
theorem State.mem_candidates {s s' : State} {a : Action} (h : s.step a = some s') :
    a ∈ s.candidates := by
  have hc : s.stepCore a = some s' := by
    unfold State.step at h
    split at h
    · contradiction
    · exact h
  unfold State.candidates
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  cases a with
  | summon i ts =>
    obtain ⟨hi, hts⟩ := State.normalSummon_shape hc
    left; left; right
    exact ⟨i, hi, Or.inr ⟨ts, hts, Or.inl rfl⟩⟩
  | set i ts =>
    obtain ⟨hi, hts⟩ := State.normalSummon_shape hc
    left; left; right
    exact ⟨i, hi, Or.inr ⟨ts, hts, Or.inr rfl⟩⟩
  | activate i t =>
    obtain ⟨hi, ht⟩ := State.activate_shape hc
    left; left; right
    refine ⟨i, hi, Or.inl ⟨t, ?_, rfl⟩⟩
    simpa using ht
  | changePosition i =>
    left; right
    exact ⟨i, State.changePosition_shape hc, rfl⟩
  | toBattle => right; left; rfl
  | toMain2 => right; right; rfl
  | attack i t =>
    obtain ⟨hi, ht⟩ := State.attack_shape hc
    left; left; left
    refine ⟨i, hi, t, ?_, rfl⟩
    simpa using ht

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

end YuGiOh
