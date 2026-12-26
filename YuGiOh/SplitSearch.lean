import YuGiOh.TurnBound
import Lean.Elab.Tactic

/-!
# 游戏王：证明残局能赢、赢不了的策略（`win_search`、`no_win_search`）

`decide +kernel` 让内核把整棵搜索树搜一遍，搜过的局面都缓存着，一直到检查完：搜索树有一万个局面的残局要十几 GB 内存。
这里的两个策略先在编译时搜一遍（解释执行，比内核快得多），再让内核只检查必要的部分。编译时的搜索只决定检查什么、
怎么分；结论由内核检查，不需要相信那次搜索，也不增加公理。

* `no_win_search`（`¬ s.Wins`）：数出每个局面下面的搜索树有多大（`State.plan`），把太大的局面按下一步分开，直到每一块
  不超过上限（默认 `300` 个局面）。每一块是一条单独的引理，内核检查完缓存就扔掉，峰值内存只是最大的那一块。
  局面用「从开头起每一步是第几个候选动作」（`State.goto`）表示，每一块都从开头重新打到那个局面。
* `win_search`（`s.Wins`）：找出回合玩家每一步该打什么（`State.guide`），内核只沿着这些选择走一遍
  （`State.follow`），对手的每一种应对都检查，回合玩家不对的走法不用再搜。
-/

namespace YuGiOh

/-- 从 `s` 开始，每一步打第几个候选动作（`State.candidates`）；没有这个候选、或者它不合法的话是 `none` -/
def State.goto (s : State) : List Nat → Option State
  | [] => some s
  | k :: ks =>
    match s.candidates[k]? with
    | none => none
    | some a =>
      match s.step a with
      | none => none
      | some t => t.goto ks

theorem State.goto_append (s : State) (p q : List Nat) :
    s.goto (p ++ q) = (s.goto p).bind (fun t => t.goto q) := by
  induction p generalizing s with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.cons_append, State.goto]
    cases s.candidates[k]? with
    | none => rfl
    | some a =>
      cases h : s.step a with
      | none => simp [h]
      | some t => simp [h, ih]

/-- 按 `p` 打到的局面（打得到的话），回合玩家赢不了 -/
def State.Lost (s : State) (p : List Nat) : Prop := ∀ t, s.goto p = some t → ¬ t.Wins

/-- 按 `p` 打到的局面的第 `lo` 到第 `hi - 1` 个候选动作，打下去之后回合玩家都赢不了 -/
def State.LostRange (s : State) (p : List Nat) (lo hi : Nat) : Prop :=
  ∀ k, lo ≤ k → k < hi → s.Lost (p ++ [k])

/-- 一块：第 `lo` 个候选动作开始的 `n` 个都直接搜索 -/
def State.rangeOk (s : State) (p : List Nat) (lo n : Nat) : Bool :=
  match s.goto p with
  | none => true
  | some t => ((t.candidates.drop lo).take n).all (fun a => match t.step a with | none => true | some u => !u.hasWin)

/-- 按 `p` 打到的局面回合玩家先动、还没赢，候选动作不超过 `n` 个 -/
def State.mineOk (s : State) (p : List Nat) (n : Nat) : Bool :=
  match s.goto p with
  | none => true
  | some t => !t.wins && t.actor == .mine && decide (t.candidates.length ≤ n)

/-- 按 `p` 打到的局面对手先动、回合玩家还没赢，第 `k` 个候选动作合法 -/
def State.oppOk (s : State) (p : List Nat) (k : Nat) : Bool :=
  match s.goto p with
  | none => true
  | some t => !t.wins && t.actor == .opp && (t.goto [k]).isSome

/-- 整个局面是一块 -/
def State.leafOk (s : State) (p : List Nat) : Bool :=
  match s.goto p with
  | none => true
  | some t => !t.hasWin

theorem State.lost_leaf {s : State} {p : List Nat} (h : s.leafOk p = true) : s.Lost p := by
  intro t ht
  unfold State.leafOk at h
  rw [ht] at h
  exact State.no_win (by simpa using h)

theorem State.goto_one {t u : State} {k : Nat} {a : Action} (hk : t.candidates[k]? = some a) (hs : t.step a = some u) :
    t.goto [k] = some u := by
  simp [State.goto, hk, hs]

/-- 回合玩家先动的局面：所有的候选动作都赢不了的话，这个局面就赢不了 -/
theorem State.lost_mine {s : State} {p : List Nat} (n : Nat) (h : s.mineOk p n = true)
    (hs : s.LostRange p 0 n) : s.Lost p := by
  intro t ht hW
  unfold State.mineOk at h
  rw [ht] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hw, hm⟩, hn⟩ := h
  cases hW with
  | win h' => rw [hw] at h'; contradiction
  | @mine _ t' a _ hs' hw' =>
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (State.mem_candidates hs')
    have hlt : k < t.candidates.length := (List.getElem?_eq_some_iff.mp hk).1
    refine hs k (Nat.zero_le _) (by omega) t' ?_ hw'
    rw [State.goto_append, ht]
    exact State.goto_one hk hs'
  | opp hp _ _ _ => rw [hm] at hp; contradiction

/-- 对手先动的局面：对手打第 `k` 个候选动作之后回合玩家赢不了的话，这个局面就赢不了 -/
theorem State.lost_opp {s : State} {p : List Nat} (k : Nat) (h : s.oppOk p k = true) (hk : s.Lost (p ++ [k])) :
    s.Lost p := by
  intro t ht hW
  unfold State.oppOk at h
  rw [ht] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨hw, hm⟩, hsome⟩ := h
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
  have hgo : s.goto (p ++ [k]) = some u := by rw [State.goto_append, ht]; exact hu
  cases hW with
  | win h' => rw [hw] at h'; contradiction
  | mine hp _ _ => rw [hm] at hp; contradiction
  | opp _ _ _ hall =>
    unfold State.goto at hu
    split at hu
    · contradiction
    · rename_i a _
      split at hu
      · contradiction
      · rename_i t' hs'
        obtain rfl : t' = u := by simpa [State.goto] using hu
        exact hk t' hgo (hall a t' hs')

theorem State.lostRange_nil (s : State) (p : List Nat) (hi : Nat) : s.LostRange p hi hi := by
  intro k h1 h2
  omega

theorem State.lostRange_append {s : State} {p : List Nat} (lo mid hi : Nat) (h1 : s.LostRange p lo mid)
    (h2 : s.LostRange p mid hi) : s.LostRange p lo hi := by
  intro k hlo hhi
  by_cases h : k < mid
  · exact h1 k hlo h
  · exact h2 k (by omega) hhi

theorem State.lostRange_one {s : State} {p : List Nat} (k : Nat) (h : s.Lost (p ++ [k])) :
    s.LostRange p k (k + 1) := by
  intro j h1 h2
  obtain rfl : j = k := by omega
  exact h

theorem State.lostRange_leaf {s : State} {p : List Nat} (lo n : Nat) (h : s.rangeOk p lo n = true) :
    s.LostRange p lo (lo + n) := by
  intro k h1 h2 u hu
  rw [State.goto_append] at hu
  cases ht : s.goto p with
  | none => rw [ht] at hu; contradiction
  | some t =>
    rw [ht] at hu
    unfold State.rangeOk at h
    rw [ht] at h
    simp only [Option.bind_some, State.goto] at hu
    split at hu
    · contradiction
    · rename_i a hk
      split at hu
      · contradiction
      · rename_i t' hs'
        obtain rfl : t' = u := by simpa using hu
        have hmem : a ∈ (t.candidates.drop lo).take n := by
          refine List.mem_iff_getElem?.mpr ⟨k - lo, ?_⟩
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
          rw [show lo + (k - lo) = k by omega]
          exact hk
        have := List.all_eq_true.mp h a hmem
        rw [hs'] at this
        exact State.no_win (by simpa using this)

theorem State.no_win_of_lost {s : State} (h : s.Lost []) : ¬ s.Wins := h s rfl

/-! ## 照着选择走一遍 -/

/-- 照着 `ks`（回合玩家每一步打第几个候选动作，按对手的应对依次排好）走，深度不超过 `n`：都赢的话返回没有用完的选择 -/
def State.follow : Nat → List Nat → State → Option (List Nat)
  | 0, ks, s => if s.wins then some ks else none
  | n + 1, ks, s =>
    if s.wins then some ks
    else if s.gameOver then none
    else match s.actor with
      | .mine =>
        match ks with
        | [] => none
        | k :: ks =>
          match s.candidates[k]? with
          | none => none
          | some a =>
            match s.step a with
            | none => none
            | some t => State.follow n ks t
      | .opp =>
        if s.window.isNone then none
        else s.candidates.foldlM (fun ks a => match s.step a with
          | none => some ks
          | some t => State.follow n ks t) ks

theorem foldlM_some_mem {α β : Type} {f : β → α → Option β} : ∀ {l : List α} {b c : β},
    l.foldlM f b = some c → ∀ a ∈ l, ∃ x y, f x a = some y := by
  intro l
  induction l with
  | nil => intro b c _ a ha; cases ha
  | cons a l ih =>
    intro b c h a' ha'
    rw [List.foldlM_cons] at h
    cases hb : f b a with
    | none => simp [hb] at h
    | some d =>
      rcases List.mem_cons.mp ha' with rfl | ha'
      · exact ⟨b, d, hb⟩
      · exact ih (by simpa [hb] using h) a' ha'

/-- 照着选择走，对手怎么应对都赢的话，回合玩家就能赢 -/
theorem State.follow_sound : ∀ (n : Nat) (ks rest : List Nat) (s : State), s.follow n ks = some rest → s.Wins := by
  intro n
  induction n with
  | zero =>
    intro ks rest s h
    unfold State.follow at h
    split at h
    · rename_i hw; exact .win hw
    · contradiction
  | succ n ih =>
    intro ks rest s h
    unfold State.follow at h
    split at h
    · rename_i hw; exact .win hw
    split at h
    · contradiction
    rename_i hg
    split at h
    · rename_i hm
      split at h
      · contradiction
      split at h
      · contradiction
      split at h
      · contradiction
      · rename_i t hs
        exact .mine hm hs (ih _ _ _ h)
    · rename_i hm
      split at h
      · contradiction
      · rename_i hwin
        refine .opp hm (by cases hx : s.window <;> simp_all) (by simpa using hg) ?_
        intro a t hs
        obtain ⟨x, y, hxy⟩ := foldlM_some_mem h a (State.mem_candidates hs)
        simp only [hs] at hxy
        exact ih _ _ _ hxy

theorem State.wins_of_follow {s : State} (n : Nat) (ks : List Nat) (h : (s.follow n ks).isSome = true) : s.Wins := by
  obtain ⟨rest, hr⟩ := Option.isSome_iff_exists.mp h
  exact State.follow_sound n ks rest s hr

/-- 能赢的话，给出回合玩家每一步的选择（`State.follow` 的 `ks`）和用到的深度 -/
def State.guide : Nat → State → Option (List Nat × Nat)
  | 0, s => if s.wins then some ([], 0) else none
  | n + 1, s => Id.run do
    if s.wins then return some ([], 0)
    if s.gameOver then return none
    let mut k := 0
    match s.actor with
    | .mine =>
      for a in s.candidates do
        if let some t := s.step a then
          if let some (ks, d) := State.guide n t then return some (k :: ks, d + 1)
        k := k + 1
      return none
    | .opp =>
      if s.window.isNone then return none
      let mut acc : List Nat := []
      let mut depth := 0
      for a in s.candidates do
        if let some t := s.step a then
          match State.guide n t with
          | none => return none
          | some (ks, d) =>
            acc := acc ++ ks
            depth := max depth d
      return some (acc, depth + 1)

/-! ## 怎么分 -/

/-- 分块的办法 -/
inductive Plan where
  /-- 整个局面是一块 -/
  | leaf
  /-- 对手打第 `k` 个候选动作，之后再分 -/
  | opp (k : Nat) (p : Plan)
  /-- 回合玩家的 `n` 个候选动作分成几段：`(lo, len, none)` 是一块，`(lo, 1, some p)` 是一个太大、要再分的动作 -/
  | mine (n : Nat) (parts : List (Nat × Nat × Option Plan))
  deriving Inhabited

/-- 搜索 `s`（和 `State.solve` 一样的次序，深度是 `n`），返回搜过的局面数、回合玩家能不能赢、怎么分成不超过 `cap`
个局面的块（只有赢不了的时候有意义） -/
def State.plan (cap : Nat) : Nat → State → Nat × Bool × Plan
  | 0, s => (1, s.wins, .leaf)
  | n + 1, s => Id.run do
    if s.wins then return (1, true, .leaf)
    if s.gameOver then return (1, false, .leaf)
    let cs := s.candidates
    let mut total := 1
    let mut k := 0
    match s.actor with
    | .mine =>
      let mut parts : Array (Nat × Nat × Option Plan) := #[]
      let mut size := 0     -- 最后一段（`none`）里的局面数
      for a in cs do
        let (c, w, p) : Nat × Bool × Plan := match s.step a with
          | none => (0, false, .leaf)
          | some t => State.plan cap n t
        if w then return (total + c, true, .leaf)
        total := total + c
        if c > cap then
          parts := parts.push (k, 1, some p)
          size := cap + 1
        else
          match parts.back? with
          | some (lo, len, none) =>
            if size + c ≤ cap then
              parts := parts.pop.push (lo, len + 1, none)
              size := size + c
            else
              parts := parts.push (k, 1, none)
              size := c
          | _ =>
            parts := parts.push (k, 1, none)
            size := c
        k := k + 1
      return (total, false, if total ≤ cap then .leaf else .mine k parts.toList)
    | .opp =>
      if s.window.isNone then return (1, false, .leaf)
      for a in cs do
        match s.step a with
        | none => pure ()
        | some t =>
          let (c, w, p) := State.plan cap n t
          total := total + c
          if !w then return (total, false, if total ≤ cap then .leaf else .opp k p)
        k := k + 1
      return (total, true, .leaf)

/-! ## 策略 -/

open Lean Meta Elab Tactic

/-- 一块：`e = true`（`e` 是没有变量的 `Bool`），放在单独的引理里，内核检查完缓存就扔掉 -/
private def checkPiece (e : Expr) : MetaM Expr := do
  let type ← mkEq e (mkConst ``true)
  return mkConst (← mkAuxLemma [] type (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)))

private partial def Plan.proof (s : Expr) (path : List Nat) : Plan → MetaM Expr
  | .leaf => do mkAppM ``State.lost_leaf #[← checkPiece (mkApp2 (mkConst ``State.leafOk) s (toExpr path))]
  | .opp k p => do
    let h ← checkPiece (mkApp3 (mkConst ``State.oppOk) s (toExpr path) (toExpr k))
    return mkApp5 (mkConst ``State.lost_opp) s (toExpr path) (toExpr k) h (← p.proof s (path ++ [k]))
  | .mine n parts => do
    let ps := toExpr path
    let h ← checkPiece (mkApp3 (mkConst ``State.mineOk) s ps (toExpr n))
    let mut acc := mkApp3 (mkConst ``State.lostRange_nil) s ps (toExpr 0)
    for (lo, len, p) in parts do
      let part ← match p with
        | none =>
          let hp ← checkPiece (mkApp4 (mkConst ``State.rangeOk) s ps (toExpr lo) (toExpr len))
          pure (mkApp5 (mkConst ``State.lostRange_leaf) s ps (toExpr lo) (toExpr len) hp)
        | some p => pure (mkApp4 (mkConst ``State.lostRange_one) s ps (toExpr lo) (← p.proof s (path ++ [lo])))
      acc := mkAppN (mkConst ``State.lostRange_append)
        #[s, ps, toExpr 0, toExpr lo, toExpr (lo + len), acc, part]
    return mkApp5 (mkConst ``State.lost_mine) s ps (toExpr n) h acc

/-- 在编译时算出 `e`（类型是 `α`）。另开一个线程执行：心跳数（`maxHeartbeats`）是按线程算的，搜索不占证明的份额 -/
private unsafe def evalUnsafe (α : Type) [Inhabited α] (e : Expr) : MetaM α := do
  let f := mkLambda `x .default (mkConst ``Unit) e
  let f ← evalExpr (Unit → α) (← inferType f) f
  return (Task.spawn f).get

@[implemented_by evalUnsafe]
private opaque evalNow (α : Type) [Inhabited α] (e : Expr) : MetaM α

/-- 目标里的局面：`neg` 为真时目标是 `¬ s.Wins`，否则是 `s.Wins` -/
private def goalState (name : String) (neg : Bool) (target : Expr) : MetaM Expr := do
  let target ← instantiateMVars target
  let bad := throwError "{name}：目标要写成 `{if neg then "¬ " else ""}s.Wins`"
  let w ← if neg then (match target.not? with | some w => pure w | none => bad) else pure target
  let (``State.Wins, #[s]) := w.getAppFnArgs | bad
  if s.hasFVar || s.hasMVar then throwError "{name}：局面里不能有变量"
  return s

/-- `no_win_search`：证明 `¬ s.Wins`（`s` 是没有变量的局面），把搜索分成每块不超过 `300` 个局面的检查；
`no_win_search n` 换一个上限 -/
elab "no_win_search" cap:(num)? : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let s ← goalState "no_win_search" true (← goal.getType)
    let cap := (cap.map (·.getNat)).getD 300
    let budget := mkApp (mkConst ``State.budget) s
    let (_, win, plan) ← evalNow (Nat × Bool × Plan) (mkApp3 (mkConst ``State.plan) (toExpr cap) budget s)
    if win then throwError "no_win_search：回合玩家能赢"
    goal.assign (mkApp2 (mkConst ``State.no_win_of_lost) s (← plan.proof s []))
    replaceMainGoal []

/-- `win_search`：证明 `s.Wins`（`s` 是没有变量的局面），先找出回合玩家每一步该打什么，内核只检查照着打、对手怎么应对都赢 -/
elab "win_search" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let s ← goalState "win_search" false (← goal.getType)
    let e := mkApp2 (mkConst ``State.guide) (mkApp (mkConst ``State.budget) s) s
    let some (ks, depth) ← evalNow (Option (List Nat × Nat)) e | throwError "win_search：回合玩家赢不了"
    let run := mkApp3 (mkConst ``State.follow) (toExpr depth) (toExpr ks) s
    let h ← checkPiece (← mkAppM ``Option.isSome #[run])
    goal.assign (mkApp4 (mkConst ``State.wins_of_follow) s (toExpr depth) (toExpr ks) h)
    replaceMainGoal []

end YuGiOh
