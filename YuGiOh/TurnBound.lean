import YuGiOh.Solver

/-!
# 游戏王：一回合内的动作数有上界

定义一个「预算」：

  `budget s = 5 × (手卡数 + 卡组张数) + 自己每只怪兽的「潜力」之和 + 还能通常召唤时的 1 + 阶段的剩余步数`

一只怪兽的潜力（`Monster.pot`）是它这回合剩余的攻击次数，再加上「还能手动改变表示形式」时的 1；
阶段的剩余步数是主要阶段 1 为 2、战斗阶段为 1、主要阶段 2 为 0。证明了**每个合法动作都让预算严格减少**
（`State.step_budget`）：

* 通常召唤、盖放：这张卡离开手卡（-5），用掉了这回合的通常召唤（-1），解放的怪兽离场（不增加），
  新上场的怪兽这回合不能改变表示形式，最多带来 2 次攻击（+2）；
* 发动魔法：这张卡离开手卡（-5）。抽卡只是把卡从卡组移到手卡；破坏只会让怪兽离场；
  改变攻击力和表示形式不改变潜力；死者苏生特殊召唤的怪兽最多带来 2 次攻击（+2）；
* 改变表示形式：用掉了这只怪兽的这一次机会（-1）；
* 攻击：攻击的怪兽剩余攻击次数减一（-1），战斗只会让怪兽离场；
* 进入下一个阶段：阶段的剩余步数减一（-1）。对手场上发生的事不影响预算。

于是任何合法的动作序列长度都不超过 `budget s`（`State.run_length_le`），
把搜索深度取成 `budget s`，搜索器就判定了「**这回合到底有没有斩杀**」（`State.hasLethal_iff`）。
-/

namespace YuGiOh

/-! ## 潜力 -/

/-- 一只怪兽这回合还能带来的动作数：剩余的攻击次数，加上还能不能手动改变表示形式 -/
def Monster.pot (m : Monster) : Nat :=
  (m.spec.maxAttacks - m.attacks) + (if m.summoned || m.posChanged then 0 else 1)

def potential (l : List Monster) : Nat := (l.map Monster.pot).sum

def Phase.rank : Phase → Nat
  | .main1 => 2
  | .battle => 1
  | .main2 => 0

/-- 还能通常召唤时为 1 -/
def summonLeft (used : Bool) : Nat := if used then 0 else 1

def Player.budget (p : Player) : Nat :=
  5 * (p.hand.length + p.deck.length) + potential p.monsters + summonLeft p.normalSummoned

def State.budget (s : State) : Nat := s.me.budget + s.phase.rank

theorem potential_nil : potential [] = 0 := rfl

theorem potential_cons (m : Monster) (l : List Monster) :
    potential (m :: l) = m.pot + potential l := by
  simp [potential]

theorem potential_append (l₁ l₂ : List Monster) :
    potential (l₁ ++ l₂) = potential l₁ + potential l₂ := by
  simp [potential, List.sum_append]

theorem potential_eraseIdx_le (l : List Monster) (i : Nat) :
    potential (l.eraseIdx i) ≤ potential l := by
  induction l generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp [potential_cons]
    | succ i =>
      simp only [List.eraseIdx_cons_succ, potential_cons]
      have := ih i
      omega

theorem potential_dropIdxs_le (idxs : List Nat) (l : List Monster) (base : Nat) :
    potential (dropIdxs idxs l base) ≤ potential l := by
  induction l generalizing base with
  | nil => simp [dropIdxs]
  | cons x xs ih =>
    have := ih (base + 1)
    simp only [dropIdxs]
    split <;> simp only [potential_cons] <;> omega

/-- 改动第 `i` 只怪兽：潜力之和的变化就是这只怪兽潜力的变化 -/
theorem potential_updateAt (f : Monster → Monster) {l : List Monster} {i : Nat} {m : Monster}
    (hm : l[i]? = some m) : potential (updateAt f l i) + m.pot = potential l + (f m).pot := by
  induction l generalizing i with
  | nil => simp at hm
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
      subst hm
      simp only [updateAt, potential_cons]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at hm
      simp only [updateAt, potential_cons]
      have := ih hm
      omega

/-- 不改变潜力的改动（攻击力、表示形式……）不改变潜力之和 -/
theorem potential_updateAt_eq (f : Monster → Monster) (hf : ∀ m, (f m).pot = m.pot)
    (l : List Monster) (i : Nat) : potential (updateAt f l i) = potential l := by
  induction l generalizing i with
  | nil => simp [updateAt]
  | cons x xs ih =>
    cases i with
    | zero => simp [updateAt, potential_cons, hf]
    | succ i => simp [updateAt, potential_cons, ih]

/-! ## 各种操作对预算的影响 -/

theorem State.toGrave_budget (s : State) (side : Side) (ms : List Monster) :
    (s.toGrave side ms).budget = s.budget := by
  cases side <;> rfl

theorem State.destroyAt_opp_budget (s : State) (j : Nat) :
    (s.destroyAt .opp j).budget = s.budget := by
  unfold State.destroyAt
  cases (s.player .opp).monsters[j]? with
  | none => rfl
  | some m => rw [State.toGrave_budget]; rfl

theorem State.destroyAt_mine_budget (s : State) (i : Nat) :
    (s.destroyAt .mine i).budget ≤ s.budget := by
  unfold State.destroyAt
  cases (s.player .mine).monsters[i]? with
  | none => exact Nat.le_refl _
  | some m =>
    rw [State.toGrave_budget]
    have := potential_eraseIdx_le s.me.monsters i
    simp only [State.budget, Player.budget, State.modifyPlayer]
    omega

theorem State.destroyAll_budget (s : State) (side : Side) :
    (s.destroyAll side).budget ≤ s.budget := by
  unfold State.destroyAll
  rw [State.toGrave_budget]
  cases side
  · simp only [State.budget, Player.budget, State.modifyPlayer, potential_nil]
    omega
  · exact Nat.le_refl _

theorem State.modifyOpp_budget (s : State) (f : Player → Player) :
    (s.modifyPlayer .opp f).budget = s.budget := rfl

theorem State.damage_budget (s : State) (a b : Nat) :
    ({ s with opp := s.opp.damage a, me := s.me.damage b } : State).budget = s.budget := rfl

theorem State.damageOpp_budget (s : State) (a : Nat) :
    ({ s with opp := s.opp.damage a } : State).budget = s.budget := rfl

theorem State.damageMe_budget (s : State) (a : Nat) :
    ({ s with me := s.me.damage a } : State).budget = s.budget := rfl

/-- 改动 `side` 一方的某只怪兽，只要不改变潜力，预算就不变 -/
theorem State.updateMonster_budget (s : State) (side : Side) (f : Monster → Monster)
    (hf : ∀ m, (f m).pot = m.pot) (i : Nat) :
    (s.modifyPlayer side fun p => { p with monsters := updateAt f p.monsters i }).budget =
      s.budget := by
  cases side
  · simp only [State.budget, Player.budget, State.modifyPlayer, potential_updateAt_eq f hf]
  · rfl

/-- 新特殊召唤（或召唤）的怪兽这回合不能改变表示形式，最多带来 2 次攻击 -/
theorem Monster.pot_summoned (m : Monster) (h : m.summoned = true) : m.pot ≤ 2 := by
  unfold Monster.pot MonsterSpec.maxAttacks
  simp only [h, Bool.true_or, ↓reduceIte]
  split <;> omega

theorem State.addMonster_budget (s : State) (m : Monster) (h : m.summoned = true) :
    (s.modifyPlayer .mine fun p => { p with monsters := p.monsters ++ [m] }).budget ≤
      s.budget + 2 := by
  have := m.pot_summoned h
  simp only [State.budget, Player.budget, State.modifyPlayer, potential_append, potential_cons, potential_nil]
  omega

theorem State.resolve_budget (s : State) (e : Effect) (t : Option Target) :
    (s.resolve e t).budget ≤ s.budget + 2 := by
  cases e with
  | draw n =>
    simp only [State.resolve, State.budget, Player.budget, State.modifyPlayer, List.length_append,
      List.length_take, List.length_drop]
    omega
  | gainLP n => simp only [State.resolve, State.budget, Player.budget, State.modifyPlayer]; omega
  | damage a b => simp only [State.resolve, State.damage_budget]; omega
  | destroyMonsters mine opp =>
    have h1 := State.destroyAll_budget s .mine
    have h2 := State.destroyAll_budget s .opp
    have h3 := State.destroyAll_budget (s.destroyAll .mine) .opp
    cases mine <;> cases opp <;> simp only [State.resolve, Bool.false_eq_true, ↓reduceIte] <;> omega
  | pump n =>
    cases t with
    | none => simp only [State.resolve]; omega
    | some x =>
      cases x with
      | monster side i =>
        simp only [State.resolve]
        rw [State.updateMonster_budget s side (fun m => { m with atkBonus := m.atkBonus + n }) (fun m => rfl) i]
        omega
      | grave side i => simp only [State.resolve]; omega
  | toFaceDown =>
    cases t with
    | none => simp only [State.resolve]; omega
    | some x =>
      cases x with
      | monster side i =>
        simp only [State.resolve]
        rw [State.updateMonster_budget s side (fun m => { m with pos := .faceDown, atkBonus := 0 }) (fun m => rfl) i]
        omega
      | grave side i => simp only [State.resolve]; omega
  | toAttack =>
    cases t with
    | none => simp only [State.resolve]; omega
    | some x =>
      cases x with
      | monster side i =>
        simp only [State.resolve]
        rw [State.updateMonster_budget s side (fun m => { m with pos := .attack }) (fun m => rfl) i]
        omega
      | grave side i => simp only [State.resolve]; omega
  | reborn =>
    cases t with
    | none => simp only [State.resolve]; omega
    | some x =>
      cases x with
      | monster side i => simp only [State.resolve]; omega
      | grave side i =>
        simp only [State.resolve]
        cases (s.player side).grave[i]? with
        | none => simp only; omega
        | some c =>
          simp only
          cases c.kind with
          | spell _ _ => simp only; omega
          | monster spec =>
            simp only
            have h1 := State.addMonster_budget
              (s.modifyPlayer side fun p => { p with grave := p.grave.eraseIdx i })
              { name := c.name, spec, summoned := true, foreign := side == .opp } rfl
            have h2 : (s.modifyPlayer side fun p => { p with grave := p.grave.eraseIdx i }).budget =
                s.budget := by cases side <;> rfl
            omega

theorem length_eraseIdx_of_lt {α : Type} {l : List α} {i : Nat} (h : i < l.length) :
    (l.eraseIdx i).length + 1 = l.length := by
  rw [List.length_eraseIdx_of_lt h]
  omega

theorem State.activate_budget {s x : State} {i : Nat} {t : Option Target}
    (h : s.activate i t = some x) : x.budget < s.budget := by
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
      · simp only [Option.some.injEq] at h
        subst h
        have hl := length_eraseIdx_of_lt (lt_length_of_getElem? hc)
        let s1 := s.modifyPlayer .mine fun p => { p with hand := p.hand.eraseIdx i }
        have h1 : s1.budget + 5 = s.budget := by
          simp only [s1, State.budget, Player.budget, State.modifyPlayer]
          omega
        have h2 := State.resolve_budget s1 e t
        have h3 : ((s1.resolve e t).modifyPlayer .mine
            fun p => { p with grave := p.grave ++ [c] }).budget = (s1.resolve e t).budget := rfl
        show ((s1.resolve e t).modifyPlayer .mine
            fun p => { p with grave := p.grave ++ [c] }).budget < s.budget
        omega
      · contradiction

theorem State.normalSummon_budget {s x : State} {i : Nat} {ts : List Nat} {pos : Position}
    (h : s.normalSummon i ts pos = some x) : x.budget < s.budget := by
  unfold State.normalSummon at h
  split at h
  · rename_i hmain
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmain
    cases hc : s.me.hand[i]? with
    | none => simp [hc] at h
    | some c =>
      rw [hc] at h
      cases hk : c.kind with
      | spell _ _ => simp [hk] at h
      | monster spec =>
        simp only [hk] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          have hl := length_eraseIdx_of_lt (lt_length_of_getElem? hc)
          have hp := potential_dropIdxs_le ts s.me.monsters 0
          let s1 := s.modifyPlayer .mine fun p =>
            { p with hand := p.hand.eraseIdx i, monsters := dropIdxs ts p.monsters,
                     normalSummoned := true }
          have h1 : s1.budget + 6 ≤ s.budget := by
            simp only [s1, State.budget, Player.budget, State.modifyPlayer, summonLeft,
              hmain.2, Bool.false_eq_true, ↓reduceIte]
            omega
          have h2 := State.toGrave_budget s1 .mine (pickIdxs ts s.me.monsters)
          have h3 := State.addMonster_budget (s1.toGrave .mine (pickIdxs ts s.me.monsters))
            { name := c.name, spec, pos, summoned := true } rfl
          show ((s1.toGrave .mine (pickIdxs ts s.me.monsters)).modifyPlayer .mine fun p =>
            { p with monsters := p.monsters ++ [{ name := c.name, spec, pos, summoned := true }] }).budget
              < s.budget
          omega
        · contradiction
  · contradiction

theorem State.changePosition_budget {s x : State} {i : Nat} (h : s.changePosition i = some x) :
    x.budget < s.budget := by
  unfold State.changePosition at h
  cases hm : s.me.monsters[i]? with
  | none => simp [hm] at h
  | some m =>
    rw [hm] at h
    simp only at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
      simp only [Option.some.injEq] at h
      subst h
      have := potential_updateAt (fun m => { m with pos := m.pos.flip, posChanged := true }) hm
      simp only [Monster.pot, hok.1.1.2, hok.1.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        Bool.or_true] at this
      simp only [State.budget, Player.budget, State.modifyPlayer]
      omega
    · contradiction

theorem State.battle_budget (s : State) (i j : Nat) (a d : Monster) :
    (s.battle i j a d).budget ≤ s.budget := by
  unfold State.battle
  have hA := State.destroyAt_opp_budget s j
  have hM := State.destroyAt_mine_budget s i
  split
  · split
    · simp only [State.damageOpp_budget]; omega
    · split
      · simp only [State.damageMe_budget]; omega
      · split
        · omega
        · have := State.destroyAt_mine_budget (s.destroyAt .opp j) i
          omega
  · rename_i hpos
    let s1 := s.modifyPlayer .opp fun p =>
      { p with monsters := updateAt (fun m => { m with pos := .defense }) p.monsters j }
    have h1 : s1.budget = s.budget := rfl
    have h2 := State.destroyAt_opp_budget s1 j
    show (if d.dfn < a.atk then
        (if a.spec.piercing then
          { s1.destroyAt .opp j with opp := (s1.destroyAt .opp j).opp.damage (a.atk - d.dfn) }
        else s1.destroyAt .opp j)
      else if a.atk < d.dfn then { s1 with me := s1.me.damage (d.dfn - a.atk) } else s1).budget
        ≤ s.budget
    split
    · split
      · simp only [State.damageOpp_budget]; omega
      · omega
    · split
      · simp only [State.damageMe_budget]; omega
      · omega

theorem State.attack_budget {s x : State} {i : Nat} {t : Option Nat}
    (h : s.attack i t = some x) : x.budget < s.budget := by
  unfold State.attack at h
  split at h
  · cases hm : s.me.monsters[i]? with
    | none => simp [hm] at h
    | some a =>
      rw [hm] at h
      simp only at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        let s1 := s.modifyPlayer .mine fun p =>
          { p with monsters := updateAt (fun m => { m with attacks := m.attacks + 1 }) p.monsters i }
        have h1 : s1.budget < s.budget := by
          have := potential_updateAt (fun m => { m with attacks := m.attacks + 1 }) hm
          simp only [Monster.pot] at this
          simp only [s1, State.budget, Player.budget, State.modifyPlayer]
          omega
        cases t with
        | none =>
          simp only at h
          split at h
          · simp only [Option.some.injEq] at h
            subst h
            exact h1
          · contradiction
        | some j =>
          change (match s.opp.monsters[j]? with
            | some d => some (s1.battle i j a d)
            | none => none) = some x at h
          cases hd : s.opp.monsters[j]? with
          | none => rw [hd] at h; contradiction
          | some d =>
            rw [hd, Option.some.injEq] at h
            subst h
            have := State.battle_budget s1 i j a d
            omega
      · contradiction
  · contradiction

/-- **每个合法动作都让预算严格减少** -/
theorem State.step_budget {s s' : State} {a : Action} (h : s.step a = some s') :
    s'.budget < s.budget := by
  unfold State.step at h
  split at h
  · contradiction
  · cases a with
    | summon i ts => exact State.normalSummon_budget h
    | set i ts => exact State.normalSummon_budget h
    | activate i t => exact State.activate_budget h
    | changePosition i => exact State.changePosition_budget h
    | toBattle =>
      simp only [State.stepCore] at h
      split at h
      · rename_i hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        simp only [Option.some.injEq] at h
        subst h
        simp [State.budget, Phase.rank, hp.1]
      · contradiction
    | toMain2 =>
      simp only [State.stepCore] at h
      split at h
      · rename_i hp
        simp only [beq_iff_eq] at hp
        simp only [Option.some.injEq] at h
        subst h
        simp [State.budget, Phase.rank, hp]
      · contradiction
    | attack i t => exact State.attack_budget h

/-- 任何合法的动作序列，长度都不超过预算 -/
theorem State.run_length_le (as : List Action) :
    ∀ {s t : State}, s.run as = some t → as.length ≤ s.budget := by
  induction as with
  | nil => intro s t _; simp
  | cons a as ih =>
    intro s t h
    simp only [State.run] at h
    cases hs : s.step a with
    | none => simp [hs] at h
    | some s' =>
      rw [hs] at h
      have h1 := ih h
      have h2 := State.step_budget hs
      simp only [List.length_cons]
      omega

theorem State.isLethal_length_le {s : State} {as : List Action}
    (h : s.isLethal as = true) : as.length ≤ s.budget := by
  unfold State.isLethal at h
  cases hr : s.run as with
  | none => simp [hr] at h
  | some t => exact State.run_length_le as hr

/-! ## 「这回合有没有斩杀」的判定 -/

/-- 这回合是否存在斩杀（搜索深度取成预算） -/
def State.hasLethal (s : State) : Bool := (findLethal s.budget s).isSome

/-- `hasLethal` 正好判定「存在一串动作构成斩杀」，不限步数 -/
theorem State.hasLethal_iff (s : State) :
    s.hasLethal = true ↔ ∃ as, s.isLethal as = true := by
  constructor
  · intro h
    unfold State.hasLethal at h
    cases hf : findLethal s.budget s with
    | none => simp [hf] at h
    | some sol => exact ⟨sol, findLethal_sound _ _ _ hf⟩
  · rintro ⟨as, has⟩
    have hne := findLethal_complete s.budget s as (State.isLethal_length_le has) has
    unfold State.hasLethal
    cases hf : findLethal s.budget s with
    | none => exact absurd hf hne
    | some _ => rfl

/-- 「本回合存在斩杀」是可判定的 -/
instance (s : State) : Decidable (∃ as, s.isLethal as = true) :=
  decidable_of_iff _ (State.hasLethal_iff s)

/-- `hasLethal` 算出 `false`，就证明了这回合无论怎么打都斩杀不了 -/
theorem State.no_lethal {s : State} (h : s.hasLethal = false) :
    ∀ as, s.isLethal as = false := by
  intro as
  cases hl : s.isLethal as
  · rfl
  · have := (State.hasLethal_iff s).mpr ⟨as, hl⟩
    rw [h] at this
    contradiction

/-- 先执行 `pre`，之后这回合是否还存在斩杀 -/
def State.hasLethalAfter (s : State) (pre : List Action) : Bool :=
  match s.run pre with
  | none => false
  | some s' => s'.hasLethal

/-- `hasLethalAfter` 算出 `false`，就证明了：先打 `pre`，之后无论怎么打都斩杀不了 -/
theorem State.no_lethal_after {s : State} {pre : List Action}
    (h : s.hasLethalAfter pre = false) : ∀ as, s.isLethal (pre ++ as) = false := by
  intro as
  unfold State.hasLethalAfter at h
  cases hr : s.run pre with
  | none => simp [State.isLethal, State.run_append, hr]
  | some s' =>
    have hs' : s'.hasLethal = false := by simpa [hr] using h
    have heq : s.isLethal (pre ++ as) = s'.isLethal as := by
      simp [State.isLethal, State.run_append, hr]
    rw [heq]
    exact State.no_lethal hs' as

end YuGiOh
