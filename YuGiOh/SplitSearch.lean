import YuGiOh.TurnBound
import Lean.Elab.Tactic
import Std.Data.HashMap

/-!
# 游戏王：证明残局能赢、赢不了的策略（`win_search`、`no_win_search`）

`decide +kernel` 让内核把整棵搜索树搜一遍。先召唤哪一只、先发动哪一张，次序不同的走法常常打到同一个局面，内核却要一遍一遍地搜；
搜过的局面还都缓存着，搜索树有一万个局面的残局要十几 GB 内存。
这里的两个策略先在编译时搜一遍（解释执行，比内核快得多；同一个局面只搜一次），再让内核照着搜的结果检查：

* 编译时的搜索给出一份证书（`Cert`）：做选择的一方每一步打什么，另一方的每一个候选动作打下去怎么检查。
  证明 `s.Wins` 时回合玩家做选择，证明 `¬ s.Wins` 时对手做选择（回合玩家的每一个候选动作都要检查）。
* 证书分成很多块，每一块是一条单独的引理，说的是一个写成具体的值的局面（单独的定义）能赢（赢不了）；内核检查完一块，缓存就扔掉。
  搜索图里走到好几次的局面、太大的局面单独成一块（`Graph.cuts`），别的块打到这个局面时就用它的引理，不再往下搜。

编译时的搜索只决定检查什么、怎么分；结论由内核检查，不需要相信那次搜索，也不增加公理。
-/

namespace YuGiOh

/-! ## 可能合法的候选动作

`State.candidates` 里绝大多数动作不合法（把手卡的怪兽当魔法卡发动，对每个对象各试一次；额外卡组的每只怪兽、每一组素材、
每一个位置……）。`State.moves` 先看只和一组动作有关的条件，条件不成立的一组都不用看；合法的动作一个也不会少（`State.mem_moves`）。 -/

/-- 条件 `b` 成立时是 `l`，不成立时不用看 `l` -/
def onlyIf {α : Type} (b : Bool) (l : List α) : List α := if b then l else []

theorem mem_onlyIf {α : Type} {b : Bool} {l : List α} {x : α} (hb : b = true) (h : x ∈ l) : x ∈ onlyIf b l := by
  simpa only [onlyIf, hb, ↓reduceIte] using h

/-- 有优先权的一方现在能发动卡 `c` 吗：`State.canActivate` 里和代价、对象没有关系的条件 -/
def State.mayActivate (s : State) (fromHand : Bool) (c : Card) : Bool :=
  (s.window.isSome || s.priority == .mine) && s.timingOk s.priority fromHand c.kind c.time &&
    decide (s.topSpeed ≤ c.kind.speed) && s.oathOk s.priority c.oath && s.condOk s.priority c

/-- `State.activationsOf`，效果不取对象的话不试对象 -/
def State.activationMoves (s : State) (fromHand : Bool) (i : Nat) (c : Card) : List (List Nat × Option Target) :=
  onlyIf (s.mayActivate fromHand c) <|
    (c.discards (s.player s.priority).hand.length (s.player s.priority).monsters.length
        ((s.player s.priority).leave fromHand i c).grave.length
        ((s.player s.priority).leave fromHand i c).spellTraps.length ++
      c.kind.cost.picks ((s.player s.priority).leave fromHand i c)).flatMap fun d =>
      if c.alt.isEmpty && !(c.kind.effect?.any fun e => (s.cardEval fromHand i c d e).targeted) then [(d, none)]
      else
        let ts := s.targetState fromHand i c d
        let g := s.cardEval fromHand i c d
        (ts.targetChoices ++ (c.kind.effect?.map fun e => ts.multiChoices (g e)).getD [] ++ ts.altChoices c g).map
          fun t => (d, t)

/-- `State.graveActs`，效果不取对象的话不试对象 -/
def State.graveMoves (s : State) : List Action :=
  let p := s.player s.priority
  (List.range p.grave.length).flatMap fun i =>
    match p.grave[i]? with
    | some c =>
      match c.graveAbility with
      | some g =>
        (g.cost.graveChoices p.hand.length p.grave.length ++ g.cost.picks (p.fromGrave i c g)).flatMap fun d =>
          (if g.me && !g.effect.raises || !g.effect.targeted then [none]
            else (s.gravePaid i c g d).targetChoices ++ (s.gravePaid i c g d).multiChoices g.effect).map fun t =>
            Action.activateGrave i t d
      | none => []
    | none => []

/-- `State.fieldActs`，效果不取对象的话不试对象 -/
def State.fieldMoves (s : State) : List Action :=
  let p := s.player s.priority
  (List.range p.spellTraps.length).flatMap fun i =>
    match p.spellTraps[i]? with
    | some c =>
      (List.range c.card.fieldAll.length).flatMap fun k =>
        match c.card.fieldAll[k]? with
        | some f =>
          (f.cost.fieldChoices p.hand.length p.monsters.length p.grave.length ++ f.cost.picks p).flatMap fun d =>
            (if f.effect.targeted then
                (s.fieldPaid i k f d).targetChoices ++ (s.fieldPaid i k f d).multiChoices f.effect
              else [none]).map fun t => Action.activateField i k t d
        | none => []
    | none => []

/-- `State.riseActs`，效果不取对象的话不试对象 -/
def State.riseMoves (s : State) (g : Bool) : List Action :=
  (List.range (if g then s.me.grave else s.me.hand).length).flatMap fun i =>
    match s.me.riserCard g i with
    | some c =>
      match c.kind with
      | .monster spec =>
        match spec.rise with
        | some r =>
          (r.cost.ways (s.me.without g i)).flatMap fun d =>
            let s1 := s.risePaid g i c r d
            (if r.effect.targeted then s1.targetChoices ++ s1.multiChoices r.effect else [none]).map fun t =>
              Action.rise g i t d
        | none => []
      | _ => []
    | none => []

/-- 发动卡、怪兽的诱发即时效果、墓地的效果、场上的魔法陷阱卡自己的效果 -/
def State.chainMoves (s : State) : List Action :=
  let p := s.player s.priority
  ((List.range p.hand.length).flatMap fun i =>
      ((p.hand[i]?.map fun c => (s.handNow i).activationMoves true i c).getD []).map fun dt =>
        Action.activate i dt.2 dt.1) ++
    ((List.range p.spellTraps.length).flatMap fun i =>
      ((p.spellTraps[i]?.map fun c => onlyIf (!c.faceUp) (s.activationMoves false i c.card)).getD []).map fun dt =>
        Action.activateSet i dt.2 dt.1) ++
    s.quicks ++ s.graveMoves ++ s.fieldMoves

/-- `State.extraSummons` 里素材对、放得下的 -/
def State.extraMoves (s : State) : List Action :=
  (List.range s.me.extra.length).flatMap fun i =>
    match s.me.extra[i]? with
    | some c =>
      match c.kind with
      | .monster spec =>
        match spec.extra with
        | some k => (subsets s.me.monsters.length).flatMap fun ts =>
          let mats := pickIdxs ts s.me.monsters
          onlyIf ((k.matsOk spec mats && mats.all (·.lends k c mats)) &&
              (s.maySpecial .mine c k.spHow && s.overOk c spec mats)) <|
            (allZones.filter (placeOk .mine (dropIdxs ts s.me.monsters) s.opp.monsters spec.isLink true)).flatMap
              fun z => [Action.extraSummon i ts false z, Action.extraSummon i ts true z]
        | none => []
      | _ => []
    | none => []

/-- 通常召唤、盖放怪兽 -/
def State.normalMoves (s : State) : List Action :=
  onlyIf (!s.me.normalSummoned && !s.me.noNormal) <|
    (List.range s.me.hand.length).flatMap fun i =>
      onlyIf (s.me.hand[i]?.any (·.isMonster)) <|
        (tributeChoices s.me.monsters.length).flatMap fun ts => [Action.summon i ts, Action.set i ts]

/-- 回合玩家在主要阶段开放状态下的动作 -/
def State.mainMoves (s : State) : List Action :=
  s.normalMoves ++ (List.range s.me.monsters.length).map Action.changePosition ++ s.extraMoves ++ s.pendulums ++
    (List.range s.me.hand.length).flatMap (fun i => onlyIf (s.me.hand[i]?.any (·.isPendulum)) [Action.scale i]) ++
    (List.range s.me.monsters.length).flatMap
      (fun i => onlyIf (s.me.monsters[i]?.any (·.asleep)) [Action.again i])

/-- 回合玩家在开放状态下的动作 -/
def State.turnMoves (s : State) : List Action :=
  onlyIf (s.phase == .battle && !s.me.cannotAttack) s.attacks ++ [Action.toBattle, Action.toMain2] ++
    onlyIf s.isMain s.mainMoves ++ s.ignitions ++ s.procs ++ (s.riseMoves false ++ s.riseMoves true)

/-- 现在行动的一方可能合法的动作：`State.candidates` 里合法的都在（`State.mem_moves`） -/
def State.moves (s : State) : List Action :=
  if s.resolving.isSome || !s.pending.isEmpty then s.candidates
  else .pass :: (s.chainMoves ++
    (if s.window == some .replay then s.attacks
     else if s.isOpen && s.priority == .mine then s.turnMoves else []))

theorem State.activateFrom_moves {s x : State} {fromHand : Bool} {i : Nat} {t : Option Target} {d : List Nat}
    (h : s.activateFrom fromHand i t d = some x) : ∃ c srcId, s.source fromHand i = some (c, srcId) ∧
      (d, t) ∈ s.activationMoves fromHand i c := by
  unfold State.activateFrom at h
  split at h
  · contradiction
  · rename_i c srcId hsrc
    refine ⟨c, srcId, hsrc, ?_⟩
    have hd := Card.mem_discards (State.activateCard_cost h) (Player.leave_hand_le _ _ _ _)
      (Nat.le_of_eq (Player.leave_monsters _ _ _ _)) (Nat.le_refl _) rfl
    have ht := State.activateCard_target h
    unfold State.activateCard at h
    split at h
    · contradiction
    · rename_i e t' hp
      split at h
      · rename_i hok
        simp only [State.canActivate, Bool.and_eq_true] at hok
        cases hrf : (s.targetState fromHand i c d).refFor s.priority e t' with
        | none => simp [hrf] at h
        | some r =>
          refine mem_onlyIf (by simp only [State.mayActivate, Bool.and_eq_true]; simp_all)
            (List.mem_flatMap.2 ⟨d, List.mem_append.2 hd, ?_⟩)
          split
          · rename_i hc
            simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hc
            obtain ⟨e0, hpick, rfl⟩ := State.pickEval_some hp
            have hn (k : Nat) : c.altEffect k = none := by simp only [Card.altEffect, hc.1]; split <;> simp
            have hu : (s.cardEval fromHand i c d e0).targeted = false ∧ t = t' := by
              unfold Card.pick at hpick
              split at hpick
              · simp [hn] at hpick
              · simp [hn] at hpick
              · cases he : c.kind.effect? with
                | none => simp [he] at hpick
                | some e1 =>
                  simp only [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpick
                  obtain ⟨rfl, rfl⟩ := hpick
                  exact ⟨by simpa [he] using hc.2, rfl⟩
            rw [hu.2, Effect.refFor_untargeted hu.1 hrf]
            exact List.mem_singleton.2 rfl
          · exact List.mem_map.2 ⟨t, ht, rfl⟩
      · contradiction

theorem State.activateGrave_moves {s x : State} {i : Nat} {t : Option Target} {d : List Nat}
    (h : s.activateGrave i t d = some x) : Action.activateGrave i t d ∈ s.graveMoves := by
  unfold State.activateGrave at h
  cases hc : (s.player s.priority).grave[i]? with
  | none => simp [hc] at h
  | some c =>
    simp only [hc] at h
    cases hg : c.graveAbility with
    | none => simp [hg] at h
    | some g =>
      simp only [hg] at h
      split at h
      · rename_i hok
        simp only [State.graveOk, Bool.and_eq_true] at hok
        cases hr : (s.gravePaid i c g d).graveRef s.priority c g t with
        | none => simp [hr] at h
        | some r =>
          simp only [hr] at h
          split at h
          · rename_i hrange
            replace hrange := (Bool.and_eq_true _ _ ▸ hrange).1
            unfold State.graveMoves
            refine List.mem_flatMap.2 ⟨i, List.mem_range.2 (lt_length_of_getElem? hc), ?_⟩
            simp only [hc, hg]
            refine List.mem_flatMap.2 ⟨d, List.mem_append.2 (Cost.mem_graveChoices
              (p := (s.player s.priority).fromGrave i c g) hok.1.2 hok.2 (Nat.le_refl _) (List.length_eraseIdx_le _ _)),
              List.mem_map.2 ⟨t, ?_, rfl⟩⟩
            split
            · rename_i hn
              unfold State.graveRef at hr
              split at hr
              · split at hr
                · rename_i hra
                  split at hr
                  · exact List.mem_singleton.2 (Effect.refFor_untargeted (by simpa [hra] using hn) hr)
                  · contradiction
                · split at hr
                  · rename_i hnone
                    exact List.mem_singleton.2 (Option.isNone_iff_eq_none.1 hnone)
                  · contradiction
              · rename_i hme
                exact List.mem_singleton.2 (Effect.refFor_untargeted (by simpa [hme] using hn) hr)
            · exact State.graveRef_mem_choices hrange hr
          · contradiction
      · contradiction

theorem State.activateField_moves {s x : State} {i k : Nat} {t : Option Target} {d : List Nat}
    (h : s.activateField i k t d = some x) : Action.activateField i k t d ∈ s.fieldMoves := by
  unfold State.activateField at h
  cases hc : (s.player s.priority).spellTraps[i]? with
  | none => simp [hc] at h
  | some c =>
    simp only [hc] at h
    cases hf : c.card.fieldAll[k]? with
    | none => simp [hf] at h
    | some f =>
      simp only [hf] at h
      split at h
      · rename_i hok
        simp only [State.fieldOk, Bool.and_eq_true] at hok
        cases hr : (s.fieldPaid i k f d).refFor s.priority f.effect t with
        | none => simp [hr] at h
        | some r =>
          simp only [hr] at h
          split at h
          · rename_i hrange
            replace hrange := (Bool.and_eq_true _ _ ▸ hrange).1
            unfold State.fieldMoves
            refine List.mem_flatMap.2 ⟨i, List.mem_range.2 (lt_length_of_getElem? hc), ?_⟩
            simp only [hc]
            refine List.mem_flatMap.2 ⟨k, List.mem_range.2 (lt_length_of_getElem? hf), ?_⟩
            simp only [hf]
            refine List.mem_flatMap.2 ⟨d, List.mem_append.2 (Cost.mem_fieldChoices hok.1.2 hok.2),
              List.mem_map.2 ⟨t, ?_, rfl⟩⟩
            split
            · exact State.target_mem_choices hrange hr
            · rename_i hn
              exact List.mem_singleton.2 (Effect.refFor_untargeted (by simpa using hn) hr)
          · contradiction
      · contradiction

theorem State.rise_moves {s x : State} {g : Bool} {i : Nat} {t : Option Target} {d : List Nat}
    (h : s.rise g i t d = some x) : Action.rise g i t d ∈ s.riseMoves g := by
  unfold State.rise at h
  cases hc : s.me.riserCard g i with
  | none => simp [hc] at h
  | some c =>
    simp only [hc] at h
    split at h
    · rename_i spec hk
      cases hr : spec.rise with
      | none => simp [hr] at h
      | some r =>
        simp only [hr] at h
        split at h
        · rename_i hok
          simp only [State.riseOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
          cases hx : (s.risePaid g i c r d).refFor .mine r.effect t with
          | none => simp [hx] at h
          | some y =>
            simp only [hx] at h
            split at h
            · rename_i hrange
              simp only [Bool.and_eq_true] at hrange
              unfold State.riseMoves
              have hi : i < (if g then s.me.grave else s.me.hand).length := by
                cases g <;> exact lt_length_of_getElem? hc
              refine List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, ?_⟩
              simp only [hc, hk, hr]
              refine List.mem_flatMap.2 ⟨d, Cost.mem_ways hok.2, List.mem_map.2 ⟨t, ?_, rfl⟩⟩
              split
              · exact State.target_mem_choices hrange.1.1 hx
              · rename_i hn
                exact List.mem_singleton.2 (Effect.refFor_untargeted (by simpa using hn) hx)
            · contradiction
        · contradiction
    · contradiction

theorem State.extraSummon_moves {s x : State} {i : Nat} {ts : List Nat} {d : Bool} {z : Zone}
    (h : s.extraSummon i ts d z = some x) : s.isMain = true ∧ Action.extraSummon i ts d z ∈ s.extraMoves := by
  obtain ⟨hi, hinc, hall, hz⟩ := State.extraSummon_shape h
  unfold State.extraSummon at h
  split at h
  · rename_i hm
    refine ⟨hm, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, ?_⟩⟩
    split at h
    · rename_i c hc
      split at h
      · rename_i spec hk
        split at h
        · rename_i k he
          dsimp only at h
          split at h
          · rename_i hok
            simp only [Bool.and_eq_true] at hok
            simp only [hc, hk, he]
            refine List.mem_flatMap.2 ⟨ts, mem_subsets hinc hall, mem_onlyIf ?_ (List.mem_flatMap.2 ⟨z, ?_, ?_⟩)⟩
            · simp only [Bool.and_eq_true]
              exact ⟨hok.1.1.1.2, hok.2⟩
            · exact List.mem_filter.2 ⟨hz, hok.1.2⟩
            · cases d <;> simp
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

theorem State.normalSummon_moves {s x : State} {i : Nat} {ts : List Nat} {pos : Position}
    (h : s.normalSummon i ts pos = some x) :
    s.isMain = true ∧ Action.summon i ts ∈ s.normalMoves ∧ Action.set i ts ∈ s.normalMoves := by
  obtain ⟨hi, hts⟩ := State.normalSummon_shape h
  unfold State.normalSummon at h
  split at h
  · rename_i hm
    simp only [Bool.and_eq_true] at hm
    have hc : s.me.hand[i]?.any (·.isMonster) = true := by
      split at h
      · rename_i c hc
        split at h
        · rename_i spec hk
          simp [hc, Card.isMonster, hk]
        · contradiction
      · contradiction
    have hg : (!s.me.normalSummoned && !s.me.noNormal) = true := by
      simp only [Bool.and_eq_true]
      exact ⟨hm.1.1.2, hm.1.2⟩
    exact ⟨hm.1.1.1,
      mem_onlyIf hg (List.mem_flatMap.2
        ⟨i, List.mem_range.2 hi, mem_onlyIf hc (List.mem_flatMap.2 ⟨ts, hts, by simp⟩)⟩),
      mem_onlyIf hg (List.mem_flatMap.2
        ⟨i, List.mem_range.2 hi, mem_onlyIf hc (List.mem_flatMap.2 ⟨ts, hts, by simp⟩)⟩)⟩
  · contradiction

theorem State.turnAction_moves {s x : State} {a : Action} (h : s.turnAction a = some x) : a ∈ s.turnMoves := by
  have main (hm : s.isMain = true) (ha : a ∈ s.mainMoves) : a ∈ s.turnMoves := by
    unfold State.turnMoves
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inr (mem_onlyIf hm ha))))
  cases a with
  | summon i ts =>
    obtain ⟨hm, h1, -⟩ := State.normalSummon_moves h
    exact main hm (by unfold State.mainMoves; simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl h1)))))
  | set i ts =>
    obtain ⟨hm, -, h1⟩ := State.normalSummon_moves h
    exact main hm (by unfold State.mainMoves; simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl h1)))))
  | changePosition i =>
    have hi := State.changePosition_shape h
    have hm : s.isMain = true := by
      simp only [State.turnAction, State.changePosition] at h
      split at h
      · split at h
        · rename_i hok
          simp only [Bool.and_eq_true] at hok
          exact hok.1.1.1.1.1.1
        · contradiction
      · contradiction
    refine main hm ?_
    unfold State.mainMoves
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl (.inr (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))))
  | again i =>
    have hi := State.again_shape h
    simp only [State.turnAction, State.again] at h
    split at h
    · rename_i m hg
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        refine main hok.1.1.1.1.1 ?_
        unfold State.mainMoves
        simp only [List.mem_append]
        exact .inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, mem_onlyIf (by simp [hg, hok.1.2]) (by simp)⟩)
      · contradiction
    · contradiction
  | toBattle => simp [State.turnMoves]
  | toMain2 => simp [State.turnMoves]
  | attack i t =>
    have hi := State.mem_attacks (State.attack_shape h)
    have hb : (s.phase == .battle && !s.me.cannotAttack) = true := by
      simp only [State.turnAction, State.attack] at h
      split at h
      · assumption
      · contradiction
    unfold State.turnMoves
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (mem_onlyIf hb hi)))))
  | ignite i ts t =>
    unfold State.turnMoves
    simp only [List.mem_append]
    exact .inl (.inl (.inr (State.ignite_mem h)))
  | extraSummon i ts d z =>
    obtain ⟨hm, h1⟩ := State.extraSummon_moves h
    exact main hm (by unfold State.mainMoves; simp only [List.mem_append]; exact .inl (.inl (.inl (.inr h1))))
  | pendulum hs up =>
    have hp : Action.pendulum hs up ∈ s.pendulums := by
      obtain ⟨hr, hp, hinc, hall, hup⟩ := State.pendulum_shape h
      unfold State.pendulums
      simp only [hr, hp, Bool.not_false, Bool.and_self, ↓reduceIte]
      refine List.mem_flatMap.2 ⟨_, mem_subsets hinc hall, List.mem_flatMap.2 ⟨hs, mem_posChoices hs, ?_⟩⟩
      refine List.mem_map.2 ⟨up, ?_, rfl⟩
      rcases hup with rfl | ⟨j, d, z, rfl, hj, hz⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
          List.mem_flatMap.2 ⟨z, hz, by cases d <;> simp⟩⟩)
    have hm : s.isMain = true := by
      simp only [State.turnAction, State.pendulum] at h
      split at h
      · contradiction
      · split at h
        · contradiction
        · split at h
          · rename_i hok
            simp only [Bool.and_eq_true] at hok
            exact hok.1.1.1.1.1.1
          · contradiction
    exact main hm (by unfold State.mainMoves; simp only [List.mem_append]; exact .inl (.inl (.inr hp)))
  | scale i =>
    simp only [State.turnAction, State.activateScale] at h
    split at h
    · rename_i c hc
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true] at hok
        refine main hok.1.1.1 ?_
        unfold State.mainMoves
        simp only [List.mem_append]
        exact .inl (.inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 (lt_length_of_getElem? hc),
          mem_onlyIf (by simp [hc, hok.1.1.2]) (by simp)⟩))
      · contradiction
    · contradiction
  | proc i d cs o =>
    unfold State.turnMoves
    simp only [List.mem_append]
    exact .inl (.inr (State.procFrom_mem h))
  | rise g i t d =>
    have hm := State.rise_moves (show s.rise g i t d = some x from h)
    unfold State.turnMoves
    simp only [List.mem_append]
    cases g
    · exact .inr (.inl hm)
    · exact .inr (.inr hm)
  | activate i t d => simp [State.turnAction] at h
  | activateSet i t d => simp [State.turnAction] at h
  | pass => simp [State.turnAction] at h
  | trigger k t => simp [State.turnAction] at h
  | choose t => simp [State.turnAction] at h
  | quick i t ds => simp [State.turnAction] at h
  | activateGrave i t d => simp [State.turnAction] at h
  | activateField i k t d => simp [State.turnAction] at h

/-- 合法的动作都在 `State.moves` 里 -/
theorem State.mem_moves {s x : State} {a : Action} (h : s.step a = some x) : a ∈ s.moves := by
  unfold State.moves
  split
  · exact State.mem_candidates h
  · rename_i hn
    simp only [Bool.or_eq_true, Option.isSome_iff_ne_none, Bool.not_eq_true', not_or, Decidable.not_not,
      Bool.not_eq_false, List.isEmpty_iff] at hn
    obtain ⟨x, hc, -⟩ := State.step_core h
    replace hc := State.stepCore_main hn.1 hn.2 hc
    have chain (ha : a ∈ s.chainMoves) : a ∈ Action.pass :: (s.chainMoves ++
        (if s.window == some .replay then s.attacks
         else if s.isOpen && s.priority == .mine then s.turnMoves else [])) :=
      List.mem_cons_of_mem _ (List.mem_append_left _ ha)
    cases a with
    | pass => exact List.mem_cons_self
    | activate i t d =>
      obtain ⟨c, srcId, hsrc, hm⟩ :=
        State.activateFrom_moves (show (s.handNow i).activateFrom true i t d = some x from hc)
      obtain ⟨hp, hh, -⟩ := s.mainEnd_player ((s.player s.priority).hand[i]?.any (·.inMain)) s.priority
      simp only [State.source, ↓reduceIte] at hsrc
      rw [show (s.handNow i).priority = s.priority from hp,
        show ((s.handNow i).player s.priority).hand = (s.player s.priority).hand from hh] at hsrc
      cases hg : (s.player s.priority).hand[i]? with
      | none => simp [hg] at hsrc
      | some c' =>
        simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsrc
        obtain ⟨rfl, -⟩ := hsrc
        refine chain ?_
        unfold State.chainMoves
        simp only [List.mem_append]
        exact .inl (.inl (.inl (.inl (List.mem_flatMap.2 ⟨i, List.mem_range.2 (lt_length_of_getElem? hg),
          List.mem_map.2 ⟨(d, t), by simpa [hg] using hm, rfl⟩⟩))))
    | activateSet i t d =>
      obtain ⟨c, srcId, hsrc, hm⟩ := State.activateFrom_moves (show s.activateFrom false i t d = some x from hc)
      simp only [State.source, Bool.false_eq_true, ↓reduceIte] at hsrc
      cases hg : (s.player s.priority).spellTraps[i]? with
      | none => simp [hg] at hsrc
      | some c' =>
        cases hf : c'.faceUp <;> simp [hg, Option.filter, hf] at hsrc
        obtain ⟨rfl, -⟩ := hsrc
        refine chain ?_
        unfold State.chainMoves
        simp only [List.mem_append]
        exact .inl (.inl (.inl (.inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 (lt_length_of_getElem? hg),
          List.mem_map.2 ⟨(d, t), by simpa [hg, hf, onlyIf] using hm, rfl⟩⟩))))
    | quick i t ds =>
      have hi := State.quickEffect_mem (show (s.quickNow i).quickEffect i t ds = some x from hc)
      obtain ⟨hp, -, hm⟩ := s.mainEnd_player
        ((s.player s.priority).monsters[i]?.any fun m => m.spec.quick.any (·.inMain)) s.priority
      rw [show (s.quickNow i).priority = s.priority from hp,
        show ((s.quickNow i).player s.priority).monsters = (s.player s.priority).monsters from hm] at hi
      refine chain ?_
      unfold State.chainMoves
      simp only [List.mem_append]
      exact .inl (.inl (.inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi.1, hi.2⟩)))
    | activateGrave i t d =>
      refine chain ?_
      unfold State.chainMoves
      simp only [List.mem_append]
      exact .inl (.inr (State.activateGrave_moves (show s.activateGrave i t d = some x from hc)))
    | activateField i k t d =>
      refine chain ?_
      unfold State.chainMoves
      simp only [List.mem_append]
      exact .inr (State.activateField_moves (show s.activateField i k t d = some x from hc))
    | trigger k t => simp [State.stepMain] at hc
    | choose t => simp [State.stepMain] at hc
    | attack i t =>
      refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
      simp only [State.stepMain] at hc
      split at hc
      · rename_i hw
        simp only [hw, ↓reduceIte]
        exact State.mem_attacks (State.reattack_shape hc)
      · rename_i hw
        split at hc
        · rename_i hopen
          simp only [hw, hopen, ↓reduceIte, Bool.false_eq_true]
          exact State.turnAction_moves (a := .attack i t) hc
        · contradiction
    | _ =>
      simp only [State.stepMain] at hc
      split at hc
      · rename_i hopen
        refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
        have hw : (s.window == some Event.replay) = false := by
          have := (Bool.and_eq_true _ _ ▸ hopen : _ ∧ _).1
          cases hx : s.window <;> simp_all [State.isOpen]
        simp only [hw, hopen, ↓reduceIte, Bool.false_eq_true]
        exact State.turnAction_moves hc
      · contradiction

/-! ## 证书 -/

mutual

/-- 一个局面怎么检查（证明能赢时是 `State.winning`，证明赢不了时是 `State.losing`） -/
inductive Cert where
  /-- 到这里已经有结果了 -/
  | done
  /-- 这个局面另外有一条引理 -/
  | cut
  /-- 做选择的一方打 `a`，之后的局面照 `c` 检查 -/
  | one (a : Action) (c : Cert)
  /-- 另一方先动：合法的候选动作（`State.moves`）打下去的局面依次照 `cs` 检查 -/
  | all (cs : Certs)

/-- 几个局面依次怎么检查 -/
inductive Certs where
  | nil
  | cons (c : Cert) (cs : Certs)

end

/-- `as` 里第一个合法的动作打下去的局面，和排在它后面的动作；都不合法的话是 `none` -/
def State.firstStep (s : State) : List Action → Option (State × List Action)
  | [] => none
  | a :: as =>
    match s.step a with
    | some t => some (t, as)
    | none => s.firstStep as

theorem State.firstStep_none {s : State} : ∀ {as : List Action}, s.firstStep as = none →
    ∀ a ∈ as, s.step a = none
  | [], _, _, ha => by cases ha
  | b :: as, h, a, ha => by
    unfold State.firstStep at h
    split at h
    · contradiction
    · rename_i hb
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hb
      · exact State.firstStep_none h a ha

theorem State.firstStep_some {s t : State} {rest : List Action} : ∀ {as : List Action},
    s.firstStep as = some (t, rest) → ∀ a ∈ as, ∀ u, s.step a = some u → u = t ∨ a ∈ rest
  | [], h, _, _, _, _ => by simp [State.firstStep] at h
  | b :: as, h, a, ha, u, hu => by
    unfold State.firstStep at h
    split at h
    · rename_i t' hb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hb] at hu; exact .inl (by simpa using hu.symm)
      · exact .inr ha
    · rename_i hb
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hb] at hu; contradiction
      · exact State.firstStep_some h a ha u hu

mutual

/-- 照证书检查 `s` 回合玩家赢不了：不对的话是 `none`，对的话是 `Cert.cut` 的那些局面（都赢不了的话 `s` 就赢不了） -/
def Cert.losing : Cert → State → Option (List State)
  | .done, s => if !s.wins && (s.gameOver || (s.actor == .opp && s.window.isNone)) then some [] else none
  | .cut, s => some [s]
  | .one a c, s =>
    if !s.wins && s.actor == .opp then
      match s.step a with
      | none => none
      | some t => c.losing t
    else none
  | .all cs, s => if !s.wins && s.actor == .mine then cs.losing s s.moves else none

/-- `Cert.losing` 对回合玩家的候选动作 `as` 里合法的那些依次检查 -/
def Certs.losing : Certs → State → List Action → Option (List State)
  | .nil, s, as => if (s.firstStep as).isNone then some [] else none
  | .cons c cs, s, as =>
    match s.firstStep as with
    | none => none
    | some (t, rest) =>
      match c.losing t with
      | none => none
      | some l => (cs.losing s rest).map (l ++ ·)

end

mutual

/-- 照证书检查 `s` 回合玩家能赢：不对的话是 `none`，对的话是 `Cert.cut` 的那些局面（都能赢的话 `s` 就能赢） -/
def Cert.winning : Cert → State → Option (List State)
  | .done, s => if s.wins then some [] else none
  | .cut, s => some [s]
  | .one a c, s =>
    if s.actor == .mine then
      match s.step a with
      | none => none
      | some t => c.winning t
    else none
  | .all cs, s =>
    if s.actor == .opp && s.window.isSome && !s.gameOver then cs.winning s s.moves else none

/-- `Cert.winning` 对对手的候选动作 `as` 里合法的那些依次检查 -/
def Certs.winning : Certs → State → List Action → Option (List State)
  | .nil, s, as => if (s.firstStep as).isNone then some [] else none
  | .cons c cs, s, as =>
    match s.firstStep as with
    | none => none
    | some (t, rest) =>
      match c.winning t with
      | none => none
      | some l => (cs.winning s rest).map (l ++ ·)

end

/-- `l` 里的局面回合玩家都赢不了 -/
def State.NoneWin (l : List State) : Prop := ∀ t ∈ l, ¬ t.Wins

/-- `l` 里的局面回合玩家都能赢 -/
def State.AllWin (l : List State) : Prop := ∀ t ∈ l, t.Wins

theorem State.noneWin_nil : State.NoneWin [] := by intro t ht; cases ht

theorem State.noneWin_cons {t : State} {l : List State} (h : ¬ t.Wins) (hl : State.NoneWin l) :
    State.NoneWin (t :: l) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h
  · exact hl u hu

theorem State.allWin_nil : State.AllWin [] := by intro t ht; cases ht

theorem State.allWin_cons {t : State} {l : List State} (h : t.Wins) (hl : State.AllWin l) :
    State.AllWin (t :: l) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h
  · exact hl u hu

mutual

theorem Cert.losing_sound : ∀ (c : Cert) (s : State) (l : List State), c.losing s = some l → State.NoneWin l → ¬ s.Wins
  | .done, s, l, h, _ => by
    unfold Cert.losing at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none] at hc
      intro hW
      cases hW with
      | win h' => rw [hc.1] at h'; contradiction
      | mine hp hs _ =>
        rcases hc.2 with hg | ⟨ho, _⟩
        · rw [State.step_gameOver hs] at hg; contradiction
        · rw [ho] at hp; contradiction
      | opp _ hw hg _ =>
        rcases hc.2 with hg' | ⟨_, hw'⟩
        · rw [hg] at hg'; contradiction
        · rw [hw'] at hw; contradiction
    · contradiction
  | .cut, s, l, h, hl => by
    unfold Cert.losing at h
    obtain rfl : [s] = l := by simpa using h
    exact hl s List.mem_cons_self
  | .one a c, s, l, h, hl => by
    unfold Cert.losing at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      split at h
      · contradiction
      · rename_i t hs
        intro hW
        cases hW with
        | win h' => rw [hc.1] at h'; contradiction
        | mine hp _ _ => rw [hc.2] at hp; contradiction
        | opp _ _ _ hall => exact Cert.losing_sound c t l h hl (hall a t hs)
    · contradiction
  | .all cs, s, l, h, hl => by
    unfold Cert.losing at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      intro hW
      cases hW with
      | win h' => rw [hc.1] at h'; contradiction
      | mine _ hs hw => exact Certs.losing_sound cs s _ l h hl _ (State.mem_moves hs) _ hs hw
      | opp hp _ _ _ => rw [hc.2] at hp; contradiction
    · contradiction

theorem Certs.losing_sound : ∀ (cs : Certs) (s : State) (as : List Action) (l : List State),
    cs.losing s as = some l → State.NoneWin l → ∀ a ∈ as, ∀ t, s.step a = some t → ¬ t.Wins
  | .nil, s, as, l, h, _, a, ha, t, ht => by
    unfold Certs.losing at h
    split at h
    · rename_i hn
      rw [State.firstStep_none (by simpa using hn) a ha] at ht
      contradiction
    · contradiction
  | .cons c cs, s, as, l, h, hl, a, ha, t, ht => by
    unfold Certs.losing at h
    split at h
    · contradiction
    · rename_i u rest hf
      split at h
      · contradiction
      · rename_i l1 h1
        obtain ⟨l2, h2, rfl⟩ := Option.map_eq_some_iff.mp h
        rcases State.firstStep_some hf a ha t ht with rfl | ha'
        · exact Cert.losing_sound c _ l1 h1 fun v hv => hl v (List.mem_append_left _ hv)
        · exact Certs.losing_sound cs s rest l2 h2 (fun v hv => hl v (List.mem_append_right _ hv)) a ha' t ht

end

mutual

theorem Cert.winning_sound : ∀ (c : Cert) (s : State) (l : List State), c.winning s = some l → State.AllWin l → s.Wins
  | .done, s, l, h, _ => by
    unfold Cert.winning at h
    split at h
    · rename_i hw; exact .win hw
    · contradiction
  | .cut, s, l, h, hl => by
    unfold Cert.winning at h
    obtain rfl : [s] = l := by simpa using h
    exact hl s List.mem_cons_self
  | .one a c, s, l, h, hl => by
    unfold Cert.winning at h
    split at h
    · rename_i hm
      split at h
      · contradiction
      · rename_i t hs
        exact .mine (by simpa using hm) hs (Cert.winning_sound c t l h hl)
    · contradiction
  | .all cs, s, l, h, hl => by
    unfold Cert.winning at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      exact .opp hc.1.1 hc.1.2 hc.2 fun a t hs =>
        Certs.winning_sound cs s _ l h hl a (State.mem_moves hs) t hs
    · contradiction

theorem Certs.winning_sound : ∀ (cs : Certs) (s : State) (as : List Action) (l : List State),
    cs.winning s as = some l → State.AllWin l → ∀ a ∈ as, ∀ t, s.step a = some t → t.Wins
  | .nil, s, as, l, h, _, a, ha, t, ht => by
    unfold Certs.winning at h
    split at h
    · rename_i hn
      rw [State.firstStep_none (by simpa using hn) a ha] at ht
      contradiction
    · contradiction
  | .cons c cs, s, as, l, h, hl, a, ha, t, ht => by
    unfold Certs.winning at h
    split at h
    · contradiction
    · rename_i u rest hf
      split at h
      · contradiction
      · rename_i l1 h1
        obtain ⟨l2, h2, rfl⟩ := Option.map_eq_some_iff.mp h
        rcases State.firstStep_some hf a ha t ht with rfl | ha'
        · exact Cert.winning_sound c _ l1 h1 fun v hv => hl v (List.mem_append_left _ hv)
        · exact Certs.winning_sound cs s rest l2 h2 (fun v hv => hl v (List.mem_append_right _ hv)) a ha' t ht

end

theorem State.not_wins_of_cert {s : State} (c : Cert) {l : List State} (h : c.losing s = some l)
    (hl : State.NoneWin l) : ¬ s.Wins := Cert.losing_sound c s l h hl

theorem State.wins_of_cert {s : State} (c : Cert) {l : List State} (h : c.winning s = some l)
    (hl : State.AllWin l) : s.Wins := Cert.winning_sound c s l h hl

/-! ## 编译时的搜索 -/

/-- 找搜过的局面用的散列值：只看常常不同的部分（相等还是比较整个局面） -/
def State.key (s : State) : UInt64 :=
  let list (l : List UInt64) : UInt64 := l.foldl mixHash 7
  let mon (m : Monster) : UInt64 := list
    [hash m.name, hash m.id, hash m.atkBonus, hash m.atkLoss, hash m.attacks, hash (m.pos == .attack), hash m.onceUsed,
      hash m.quickUsed, hash m.posChanged, hash m.battled, hash m.lvs.length, hash m.xyzMats.length]
  let set (c : SetCard) : UInt64 := list
    [hash c.card.name, hash c.id, hash c.faceUp, hash c.attached, hash c.jammed, hash c.spent]
  let names (l : List Card) : UInt64 := list (l.map fun c => hash c.name)
  let player (p : Player) : UInt64 := list
    [hash p.lp, names p.hand, hash p.deck.length, list (p.monsters.map mon), list (p.spellTraps.map set), names p.grave,
      names p.banished, hash p.extra.length, hash p.normalSummoned, hash p.effectsLeft, hash p.locked,
      hash p.specials.length]
  list [player s.me, player s.opp, hash (s.phase == .main1), hash (s.phase == .battle), hash s.nextId,
    hash (s.battle.map fun b => (b.attacker, b.target, b.moved)), hash s.window.isSome, hash s.chain.length,
    hash (s.priority == .mine), hash s.passes, hash s.pending.length, hash s.used.length, hash s.resolving,
    hash s.lastAttacker, hash s.lastTarget]

instance : Hashable State := ⟨State.key⟩

/-- 搜索图里的一个局面 -/
structure Node where
  state : State
  /-- 回合玩家能赢 -/
  win : Bool
  /-- 候选动作的个数（大致的检查时间） -/
  size : Nat
  /-- 结果由做选择的一方的这个动作得到；`none` 是另一方的每个合法的候选动作（`kids`）都是这个结果（没有的话已经有结果了） -/
  act : Option Action := none
  /-- 打下去的局面（在 `Graph.nodes` 里的编号） -/
  kids : List Nat := []
  /-- `kids` 是另一方的候选动作（可能一个合法的也没有） -/
  all : Bool := false

/-- 搜索图：排在后面的局面打下去是排在前面的局面 -/
structure Graph where
  index : Std.HashMap State Nat := {}
  nodes : Array Node := #[]

/-- 搜索 `s`，返回它在搜索图里的编号（和 `State.solve` 一样的次序，同一个局面只搜一次；深度是 `n`） -/
def State.graph : Nat → State → StateM Graph Nat
  | 0, _ => return 0
  | n + 1, s => do
    if let some i := (← get).index[s]? then return i
    let add (x : Node) : StateM Graph Nat := do
      let g ← get
      set { index := g.index.insert s g.nodes.size, nodes := g.nodes.push x : Graph }
      return g.nodes.size
    if s.wins then return ← add { state := s, win := true, size := 1 }
    if s.gameOver || (s.actor == .opp && s.window.isNone) then return ← add { state := s, win := false, size := 1 }
    let cs := s.moves
    let mine := s.actor == .mine
    let mut kids := []
    for a in cs do
      if let some t := s.step a then
        let k ← State.graph n t
        if (((← get).nodes[k]?).map (·.win)).getD false == mine then
          return ← add { state := s, win := mine, size := 5, act := some a, kids := [k] }
        kids := k :: kids
    add { state := s, win := !mine, size := cs.length, kids := kids.reverse, all := true }

/-- 哪些局面单独成一块：走到好几次、重复检查要花的时间不少的，和让一块超过 `cap` 的 -/
def Graph.cuts (g : Graph) (root cap : Nat) : Array Bool := Id.run do
  let n := g.nodes.size
  let mut used := (Array.replicate n 0).setIfInBounds root 1
  for d in [0:n] do
    let i := n - 1 - d
    if used[i]?.getD 0 > 0 then
      for k in ((g.nodes[i]?).map (·.kids)).getD [] do
        used := used.modify k (· + 1)
  let mut size := Array.replicate n 0
  let mut cut := Array.replicate n false
  for i in [0:n] do
    let u := used[i]?.getD 0
    if u > 0 then
      if let some x := g.nodes[i]? then
        let mut c := x.size + 10
        let mut big := #[]
        for k in x.kids do
          if cut[k]?.getD false then c := c + 30
          else
            let w := size[k]?.getD 0
            c := c + w
            big := big.push (w, k)
        for (w, k) in big.qsort (fun a b => a.1 > b.1) do
          if c > cap && w > 100 && !(cut[k]?.getD false) then
            cut := cut.setIfInBounds k true
            c := c + 30 - w
        size := size.setIfInBounds i c
        if u ≥ 2 && c * (u - 1) ≥ 100 then cut := cut.setIfInBounds i true
  return cut.setIfInBounds root false

/-! ## 策略 -/

open Lean Meta Elab Tactic

/-- 对每个类型分开写 `deriving instance ToExpr`（写在一起的话要求它们互相递归）：局面、动作要写成式子 -/
local elab "to_expr_for " ts:ident* : command => do
  for t in ts do
    Command.elabCommand (← `(deriving instance ToExpr for $t))

to_expr_for
  Side Race Attribute MonType Birth Came AtkGap MonsterFilter Position PosMap FxKind Source Immune
  TollHow TollOn Toll Ward NoHurt Relief WardFor SpellType TrapType CardSort SpHow SpecCond CardFilter Oath NegAlt SumWhen
  Aimed Place Harm Deed Cue Chaining Brawl Trigger FoeStat Gag ChainLimit AtkLimit Control GraveCond
  MatSrc MatTo Stock Melt Rite RankUp Call TakeIf TakeHow Take SummonFrom Deal Swarm FieldFilter Home Sweep
  TokenSpec FoeDo HideWho Hide Until Pump Fate Tally Grow ThanStat Than Send Raise SetVal LvOp LvVal
  Gain Fight SetWho SetStat Redirect Lure GraveTo Negation Smite Reward Top LPFx Pile Toss Whose
  Under Stack Strip WayTo Way GroupCall SetHow Lay Load Graves Half Kick Seat Duo Touch More Strikes
  Effect MatFor BattleTime TrigWhen Did Pass FollowOn LvTie Tie Gauge Meter Kin BurnBy Next Follow
  TrigEffect TrigCond Among PickHow PickCost IgnCost TrigAbility IgnEffect IgnAbility QuickAbility Cost
  Arrow ExtraKind StatSum StatPer ProcCond ProcCost ProcVal ProcMade OneTribute Proc Far Boost FluxWhen
  Flux Exempt BattleProof Shield Screen DirectCond NoDirect BattleWhen BattleMod LeaveFx Bond Hold
  Gone Origin BuryHow SumWatch LossHow LossWatch SentWatch WornWhen FieldWhen Watch GraveFx RiseFee RiseMade
  Rise Burial Need Hush MatBan Over AtkLock AtkNeed Sole HandUse MonsterSpec Clash GagFor Aura
  CardKind LPCond FieldTime FieldFx FieldTrig Card Special Zone OwnStat Fix Ebb Monster SetCard Player
  Phase AttackStep Mods Attack Base RiseAt Ability Riser Pend SumKind Lost Event Marks Ref Body
  Link Voided Loss Made Cause Fell State Spot Aims Target Action

/-- 怪兽卡的数据（别的卡随便给一个） -/
def Card.monsterSpec (c : Card) : MonsterSpec :=
  match c.kind with
  | .monster s => s
  | _ => { level := 0, atk := 0, dfn := 0, race := .warrior, attr := .earth }

/-- 证书的式子（里面 `Cert.cut` 的局面依次加到最后面） -/
private partial def Graph.cert (g : Graph) (cut : Array Bool) (i : Nat) (top : Bool) (refs : Array Nat) :
    Expr × Array Nat := Id.run do
  if !top && cut[i]?.getD false then return (mkConst ``Cert.cut, refs.push i)
  let some x := g.nodes[i]? | return (mkConst ``Cert.done, refs)
  if let some a := x.act then
    let (c, refs) := g.cert cut (x.kids.head?.getD 0) false refs
    return (mkApp2 (mkConst ``Cert.one) (toExpr a) c, refs)
  if !x.all then return (mkConst ``Cert.done, refs)
  let mut cs := #[]
  let mut refs := refs
  for k in x.kids do
    let (c, r) := g.cert cut k false refs
    cs := cs.push c
    refs := r
  return (mkApp (mkConst ``Cert.all)
    (cs.foldr (fun c e => mkApp2 (mkConst ``Certs.cons) c e) (mkConst ``Certs.nil)), refs)

/-- 一块：局面、证书的式子，用到的别的块（在搜索图里的编号） -/
private structure Piece where
  node : Nat
  state : Expr
  cert : Expr
  refs : Array Nat
  deriving Inhabited

/-- 搜索 `s`，返回回合玩家能不能赢和所有的块（用到的排在前面，最后一块是 `s`） -/
private def State.pieces (cap : Nat) (s : State) : Bool × Array Piece := Id.run do
  let (root, g) := (State.graph (s.budget + 1) s).run {}
  let cut := g.cuts root cap
  let mut out := #[]
  for i in [0:g.nodes.size] do
    if i == root || cut[i]?.getD false then
      if let some x := g.nodes[i]? then
        let (c, refs) := g.cert cut i true #[]
        out := out.push { node := i, state := toExpr x.state, cert := c, refs }
  return (((g.nodes[root]?).map (·.win)).getD false, out)

/-- 在编译时算出 `e`（类型是 `α`）。另开一个线程执行：心跳数（`maxHeartbeats`）是按线程算的，搜索不占证明的份额 -/
private unsafe def evalUnsafe (α : Type) [Inhabited α] (type e : Expr) : MetaM α := do
  let f := mkLambda `x .default (mkConst ``Unit) e
  let f ← evalExpr (Unit → α) (← mkArrow (mkConst ``Unit) type) f
  return (Task.spawn f).get

@[implemented_by evalUnsafe]
private opaque evalNow (α : Type) [Inhabited α] (type e : Expr) : MetaM α

/-- 目标里的局面：`neg` 为真时目标是 `¬ s.Wins`，否则是 `s.Wins` -/
private def goalState (name : String) (neg : Bool) (target : Expr) : MetaM Expr := do
  let target ← instantiateMVars target
  let bad := throwError "{name}：目标要写成 `{if neg then "¬ " else ""}s.Wins`"
  let w ← if neg then (match target.not? with | some w => pure w | none => bad) else pure target
  let (``State.Wins, #[s]) := w.getAppFnArgs | bad
  if s.hasFVar || s.hasMVar then throwError "{name}：局面里不能有变量"
  return s

/-- `e` 用到的卡（类型是 `Card` 的常量；残局文件里的定义再看它的值） -/
private partial def cardsOf (e : Expr) (seen : NameSet) (acc : Array Name) : MetaM (NameSet × Array Name) := do
  let mut seen := seen
  let mut acc := acc
  for c in e.getUsedConstants do
    if seen.contains c then continue
    seen := seen.insert c
    let some info := (← getEnv).find? c | continue
    if info.type.isConstOf ``Card then acc := acc.push c
    else if (`YuGiOh.Puzzles).isPrefixOf c then
      if let some v := info.value? then (seen, acc) ← cardsOf v seen acc
  return (seen, acc)

/-- 把 `toExpr` 展开了的卡换回卡的名字，数字换成字面量（式子小得多，内核比较起来也快） -/
private def foldCards (cards : Array Name) : MetaM (Expr → Expr) := do
  let raw (e : Expr) : Option Expr :=
    if e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 1).isRawNatLit then some (e.getArg! 1) else none
  let list := cards.foldr (fun c l => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Card) (mkConst c) l)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Card))
  let vals ← evalNow (List Card) (mkApp (mkConst ``List [0]) (mkConst ``Card)) list
  let mut map : Std.HashMap Expr Expr := {}
  for (c, v) in cards.toList.zip vals do
    if let .monster m := v.kind then
      map := map.insertIfNew ((toExpr m).replace raw) (mkApp (mkConst ``Card.monsterSpec) (mkConst c))
  let spec := map
  for (c, v) in cards.toList.zip vals do
    map := map.insertIfNew (((toExpr v).replace raw).replace (spec[·]?)) (mkConst c)
  let all := map
  return fun e => ((e.replace raw).replace (spec[·]?)).replace (all[·]?)

/-- 按搜索的结果证明 `s.Wins`（`neg` 为假）或者 `¬ s.Wins`（`neg` 为真） -/
private def proveSearch (name : String) (neg : Bool) (cap : Nat) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let s ← goalState name neg (← goal.getType)
    let type := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Bool) (mkApp (mkConst ``Array [0]) (mkConst ``Piece))
    let (win, ps) ← evalNow (Bool × Array Piece) type (mkApp2 (mkConst ``State.pieces) (toExpr cap) s)
    if win == neg then throwError "{name}：回合玩家{if win then "能赢" else "赢不了"}"
    let fold ← foldCards (← cardsOf s {} #[]).2
    let list := mkApp (mkConst ``List [0]) (mkConst ``State)
    let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``State)
    let mut done : Std.HashMap Nat (Expr × Expr) := {}
    for h : i in [0:ps.size] do
      let p := ps[i]
      let mut l := nil
      let mut hl := mkConst (if neg then ``State.noneWin_nil else ``State.allWin_nil)
      for r in p.refs.reverse do
        let some (t, ht) := done[r]? | throwError "{name}：内部错误"
        hl := mkApp4 (mkConst (if neg then ``State.noneWin_cons else ``State.allWin_cons)) t l ht hl
        l := mkApp3 (mkConst ``List.cons [0]) (mkConst ``State) t l
      let t ← if i + 1 == ps.size then pure s else do
        let n ← mkAuxDeclName `state
        addDecl (.defnDecl { name := n, levelParams := [], type := mkConst ``State, value := fold p.state,
                             hints := .regular 0, safety := .safe })
        pure (mkConst n)
      let some' := mkApp2 (mkConst ``Option.some [0]) list l
      let opt := mkApp (mkConst ``Option [0]) list
      let run := mkApp2 (mkConst (if neg then ``Cert.losing else ``Cert.winning)) p.cert t
      let eq := mkApp3 (mkConst ``Eq [1]) opt run some'
      let hc := mkApp2 (mkConst ``id [0]) eq (mkApp2 (mkConst ``Eq.refl [1]) opt some')
      let wins := mkApp (mkConst ``State.Wins) t
      let sound := if neg then ``State.not_wins_of_cert else ``State.wins_of_cert
      let pf := mkAppN (mkConst sound) #[t, p.cert, l, hc, hl]
      if i + 1 == ps.size then
        goal.assign (mkConst (← mkAuxLemma [] (← goal.getType) pf))
      else
        done := done.insert p.node (t, mkConst (← mkAuxLemma [] (if neg then mkNot wins else wins) pf))
    replaceMainGoal []

/-- `no_win_search`：证明 `¬ s.Wins`（`s` 是没有变量的局面）；`no_win_search n` 换一个每一块的大小的上限 -/
elab "no_win_search" cap:(num)? : tactic => proveSearch "no_win_search" true ((cap.map (·.getNat)).getD 3000)

/-- `win_search`：证明 `s.Wins`（`s` 是没有变量的局面）；`win_search n` 换一个每一块的大小的上限 -/
elab "win_search" cap:(num)? : tactic => proveSearch "win_search" false ((cap.map (·.getNat)).getD 3000)

end YuGiOh
