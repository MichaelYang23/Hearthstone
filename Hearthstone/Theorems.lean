import Hearthstone.Frame

/-!
# 规则的一般性质

这里的定理对**所有**局面都成立，而不是对某一个具体局面算出来的。
这正是形式化证明和「跑模拟」的区别：模拟只能检查有限多个局面。
-/

namespace Hearthstone

/-! ## 伤害 -/

/-- 受到伤害不会让随从的生命值变高 -/
theorem Minion.takeDamage_hp_le (m : Minion) (n : Nat) : (m.takeDamage n).hp ≤ m.hp := by
  unfold Minion.takeDamage
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · exact Nat.sub_le _ _

/-- 圣盾：受到正数伤害时，生命值不变，圣盾消失 -/
theorem Minion.takeDamage_divineShield (m : Minion) (n : Nat)
    (hs : m.divineShield = true) (hn : n ≠ 0) :
    (m.takeDamage n).hp = m.hp ∧ (m.takeDamage n).divineShield = false := by
  simp [Minion.takeDamage, hs, hn]

/-- 护甲先抵扣伤害：伤害不超过护甲时，英雄的生命值不变 -/
theorem Hero.takeDamage_armor (h : Hero) (n : Nat) (hn : n ≤ h.armor) :
    (h.takeDamage n).hp = h.hp := by
  simp [Hero.takeDamage, Nat.sub_eq_zero_of_le hn]

/-- 英雄的「有效生命」（生命 + 护甲）恰好减少伤害值（最低到 0） -/
theorem Hero.takeDamage_total (h : Hero) (n : Nat) :
    (h.takeDamage n).hp + (h.takeDamage n).armor = h.hp + h.armor - n := by
  simp only [Hero.takeDamage]
  omega

/-! ## 关于 `step` 的通用引理 -/

/-- 一步成功执行，就是「核心结算」成功，再结算受伤触发器和死亡 -/
theorem State.step_some {s s' : State} {a : Action} (h : s.step a = some s') :
    ∃ x, s.stepCore a = some x ∧ s' = x.settle := by
  unfold State.step at h
  split at h
  · contradiction
  · cases hc : s.stepCore a with
    | none => simp [hc] at h
    | some x =>
      simp [hc] at h
      exact ⟨x, rfl, h.symm⟩

/-! ## 攻击 -/

/-- 攻击成功，就是：攻击者存在、这次攻击合法，结果是「标记攻击者，结算攻击触发器，再进行战斗」 -/
theorem State.attack_some {s x : State} {i : Nat} {d : Target} (h : s.attack i d = some x) :
    ∃ m, s.me.board[i]? = some m ∧ s.attackOk m d = true ∧ x = s.doAttack m i d := by
  unfold State.attack at h
  cases hm : s.me.board[i]? with
  | none => simp [hm] at h
  | some m =>
    cases hok : s.attackOk m d with
    | false => simp [hm, hok] at h
    | true =>
      simp only [hm, hok, ↓reduceIte, Option.some.injEq] at h
      exact ⟨m, rfl, hok, h.symm⟩

theorem State.step_none_of_stepCore {s : State} {a : Action} (h : s.stepCore a = none) :
    s.step a = none := by
  unfold State.step
  split
  · rfl
  · simp [h]

/-- 攻击不合法，这一步就不能执行 -/
theorem State.step_attack_none {s : State} {i : Nat} {d : Target} {m : Minion}
    (hm : s.me.board[i]? = some m) (hok : s.attackOk m d = false) :
    s.step (.attack i d) = none :=
  State.step_none_of_stepCore (by simp [State.stepCore, State.attack, hm, hok])

theorem Minion.canAttack_lt {m : Minion} {b : Bool} (h : m.canAttack b = true) :
    m.attacks < m.maxAttacks := by
  simp only [Minion.canAttack, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem State.attackOk_lt {s : State} {m : Minion} {d : Target} (h : s.attackOk m d = true) :
    m.attacks < m.maxAttacks := by
  unfold State.attackOk at h
  split at h
  · exact Minion.canAttack_lt (Bool.and_eq_true _ _ ▸ h).1
  · split at h
    · contradiction
    · simp only [Bool.and_eq_true] at h
      exact Minion.canAttack_lt h.1.1
  · contradiction

/-! ## 嘲讽、潜行、突袭、冻结 -/

theorem State.attack_face_noTaunt {s x : State} {i : Nat}
    (h : s.attack i (.hero .enemy) = some x) : s.opp.hasTaunt = false := by
  obtain ⟨m, -, hok, -⟩ := State.attack_some h
  simp only [State.attackOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
  exact hok.2

/-- 嘲讽：只要对面有（没有潜行的）嘲讽随从，就不可能攻击对方英雄 -/
theorem taunt_blocks_face {s s' : State} {i : Nat}
    (h : s.step (.attack i (.hero .enemy)) = some s') : s.opp.hasTaunt = false := by
  obtain ⟨x, hx, -⟩ := State.step_some h
  exact State.attack_face_noTaunt hx

/-- 潜行：不能攻击敌方的潜行随从 -/
theorem stealth_blocks_attack {s : State} {i j : Nat} {e : Minion}
    (he : s.opp.board[j]? = some e) (hs : e.stealth = true) :
    s.step (.attack i (.minion .enemy j)) = none := by
  apply State.step_none_of_stepCore
  cases hm : s.me.board[i]? with
  | none => simp [State.stepCore, State.attack, hm]
  | some m => simp [State.stepCore, State.attack, hm, State.attackOk, he, hs]

/-- 潜行：敌方的潜行随从不能被法术或战吼选中 -/
theorem stealth_untargetable {s : State} {j : Nat} {e : Minion} (eff : Effect) (bySpell : Bool)
    (he : s.opp.board[j]? = some e) (hs : e.stealth = true) :
    Target.minion .enemy j ∉ eff.validTargets bySpell s := by
  unfold Effect.validTargets
  split
  · simp [Target.selectable, State.player, he, hs, Side.isEnemy]
  · simp

/-- 扰魔：扰魔随从不能被法术选中（双方都一样） -/
theorem elusive_untargetable {s : State} {side : Side} {j : Nat} {e : Minion} (eff : Effect)
    (he : (s.player side).board[j]? = some e) (hs : e.elusive = true) :
    Target.minion side j ∉ eff.validTargets true s := by
  unfold Effect.validTargets
  split
  · simp [Target.selectable, he, hs]
  · simp

/-- 突袭：刚上场、没有冲锋的随从不能攻击英雄（突袭随从只能攻击随从） -/
theorem sick_no_face {s : State} {i : Nat} {m : Minion}
    (hm : s.me.board[i]? = some m) (hsick : m.sick = true) (hc : m.charge = false) :
    s.step (.attack i (.hero .enemy)) = none :=
  State.step_attack_none hm (by simp [State.attackOk, Minion.canAttack, hsick, hc])

/-- 冻结：被冻结的随从不能攻击 -/
theorem frozen_no_attack {s : State} {i : Nat} {d : Target} {m : Minion}
    (hm : s.me.board[i]? = some m) (hf : m.frozen = true) :
    s.step (.attack i d) = none := by
  apply State.step_attack_none hm
  unfold State.attackOk
  split
  · simp [Minion.canAttack, hf]
  · split <;> simp [Minion.canAttack, hf]
  · rfl

/-! ## 风怒、剧毒、治疗、法术伤害 -/

/-- 风怒：攻击过一次的风怒随从（没被冻结、攻击力不为 0、没有召唤失调）还能再攻击 -/
theorem windfury_second_attack {m : Minion} (b : Bool) (hw : m.windfury = true)
    (hf : m.frozen = false) (ha : m.atk ≠ 0) (hs : m.sick = false) (h1 : m.attacks = 1) :
    m.canAttack b = true := by
  simp [Minion.canAttack, Minion.maxAttacks, hw, hf, ha, hs, h1]

/-- 没有风怒的随从每回合只能攻击一次 -/
theorem no_windfury_once {m : Minion} (b : Bool) (hw : m.windfury = false) (h1 : 1 ≤ m.attacks) :
    m.canAttack b = false := by
  simp only [Minion.canAttack, Minion.maxAttacks, hw]
  have : ¬ m.attacks < 1 := by omega
  simp [this]

/-- 剧毒：没有圣盾的随从受到剧毒随从的正数伤害，生命值直接变成 0（不管它原来有多少生命值） -/
theorem Minion.strike_poisonous (m : Minion) {n : Nat} (hn : n ≠ 0) (hd : m.divineShield = false) :
    (m.strike n true).hp = 0 := by
  simp [Minion.strike, hn, hd]

/-- 圣盾挡住剧毒：有圣盾的随从受到剧毒伤害只失去圣盾，生命值不变 -/
theorem Minion.strike_divineShield (m : Minion) (n : Nat) (p : Bool) (hd : m.divineShield = true) :
    (m.strike n p).hp = m.hp := by
  simp only [Minion.strike, hd, ite_true]
  split <;> rfl

/-- 治疗不会超过生命值上限 -/
theorem Hero.heal_le (h : Hero) (n : Nat) : (h.heal n).hp ≤ h.maxHp := Nat.min_le_right _ _

/-- 生命值没满时，治疗恰好恢复 `n` 点 -/
theorem Hero.heal_exact (h : Hero) {n : Nat} (hn : h.hp + n ≤ h.maxHp) : (h.heal n).hp = h.hp + n :=
  Nat.min_eq_left hn

/-- 法术伤害只加在伤害上，不影响治疗、增益和冻结 -/
theorem Hit.boost_damage (k n : Nat) : (Hit.damage n).boost k = .damage (n + k) := rfl
theorem Hit.boost_heal (k n : Nat) : (Hit.heal n).boost k = .heal n := rfl
theorem Hit.boost_zero : Hit.boost 0 = id := by
  funext h; cases h <;> rfl

/-- 场上没有法术伤害时，法术的效果不变 -/
theorem Effect.boost_zero (e : Effect) : e.boost 0 = e := by
  induction e with
  | target sc hits => simp [Effect.boost, Hit.boost_zero]
  | all g hits => simp [Effect.boost, Hit.boost_zero]
  | draw n => rfl
  | gainArmor n => rfl
  | summon n tk opp => rfl
  | both e₁ e₂ ih₁ ih₂ => simp [Effect.boost, ih₁, ih₂]

/-! ## 召唤、触发器、临时攻击力 -/

/-- 召唤的衍生物这回合不能攻击（衍生物没有冲锋和突袭） -/
theorem Minion.ofToken_cannot_attack (t : Token) (b : Bool) : (Minion.ofToken t).canAttack b = false := by
  simp [Minion.canAttack, Minion.ofToken]

/-- 场上已经有 7 个随从时，召唤什么也不做 -/
theorem Player.summonToken_full (p : Player) (t : Token) (h : maxBoard ≤ p.board.length) :
    p.summonToken t = p := by
  unfold Player.summonToken
  exact ite_eq_right (by omega)

/-- 本回合 +X 攻击力在回合结束时恰好失效：和没有获得过它一样 -/
theorem Minion.tempAtk_expires (m : Minion) (n : Nat) :
    let clear := fun m : Minion => { m with atk := m.atk - m.tempAtk, tempAtk := 0 }
    clear ((Hit.tempAtk n).onMinion m) = clear m := by
  intro clear
  simp only [clear, Hit.onMinion, Nat.add_sub_add_right]

/-- 回合结束后，（刚结束回合的一方）场上没有临时攻击力 -/
theorem State.endTurn_noTemp (s : State) : ∀ m ∈ s.endTurn.opp.board, m.tempAtk = 0 := by
  intro m hm
  simp only [State.endTurn, Player.endTurn, Player.clearTemp, List.map_map, List.mem_map,
    Function.comp] at hm
  obtain ⟨x, -, rfl⟩ := hm
  split <;> rfl

/-- 对手已经死了（而自己没死），结束回合时的触发器不会改变这个结果 -/
theorem State.wins_of_won {s : State} (h : s.won = true) : s.wins = true := by
  have hg : s.gameOver = true := by
    simp only [State.won, Bool.and_eq_true] at h
    simp [State.gameOver, h.1]
  simp [State.wins, State.finishTurn, hg, h]

/-! ## 死亡结算 -/

/-- 有随从死亡时，移除死亡随从让随从总数严格减少 -/
theorem State.removeDead_count_lt (s : State) (h : s.hasDead = true) :
    (⟨s.me.removeDead, s.opp.removeDead⟩ : State).minionCount < s.minionCount := by
  simp only [State.hasDead, Bool.or_eq_true, List.any_eq_true] at h
  have h1 : (s.me.board.filter (fun m => decide (0 < m.hp))).length ≤ s.me.board.length :=
    List.length_filter_le ..
  have h2 : (s.opp.board.filter (fun m => decide (0 < m.hp))).length ≤ s.opp.board.length :=
    List.length_filter_le ..
  simp only [State.minionCount, Player.removeDead]
  rcases h with ⟨m, hm, hd⟩ | ⟨m, hm, hd⟩
  · have : (s.me.board.filter (fun m => decide (0 < m.hp))).length < s.me.board.length :=
      List.length_filter_lt_length_iff_exists.mpr
        ⟨m, hm, by simp [Minion.isDead] at hd; simp [hd]⟩
    omega
  · have : (s.opp.board.filter (fun m => decide (0 < m.hp))).length < s.opp.board.length :=
      List.length_filter_lt_length_iff_exists.mpr
        ⟨m, hm, by simp [Minion.isDead] at hd; simp [hd]⟩
    omega

/-- 没有亡语的随从死了，什么也不发生 -/
theorem State.fireAll_none (side : Side) :
    ∀ (l : List Minion) (s : State), (∀ m ∈ l, m.deathrattle = none) → s.fireAll side l = s
  | [], _, _ => rfl
  | m :: ms, s, h => by
    have hm := h m (List.mem_cons_self ..)
    simp only [State.fireAll, State.fireDeathrattle, hm]
    exact State.fireAll_none side ms s (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem State.deathMeasure_eq (s : State) :
    s.deathMeasure = 15 * (drCount s.me.board + drCount s.opp.board +
      dmgCount s.me.board + dmgCount s.opp.board) + (s.me.board.length + s.opp.board.length) := rfl

/-- **每一轮死亡结算都让 `deathMeasure` 严格减少**。
* 死亡的随从里有亡语：有亡语的随从至少少了一个（-15），而这一轮最多召唤 14 个衍生物，衍生物没有亡语；
* 没有亡语，但有还没结算的受伤次数：受伤次数清零（至少 -15），召唤同样最多 14 个；
* 都没有：什么也不会被召唤，随从总数严格减少。 -/
theorem State.deathRound_measure_lt (s : State) (h : s.hasDead = true) :
    s.deathRound.deathMeasure < s.deathMeasure := by
  obtain ⟨R, hR⟩ : ∃ R : State, R = { me := s.me.removeDead, opp := s.opp.removeDead } := ⟨_, rfl⟩
  have hround : s.deathRound =
      ((R.fireAll .friendly (s.me.board.filter Minion.isDead)).fireAll .enemy
        (s.opp.board.filter Minion.isDead)).fireDamage := by
    subst hR; rfl
  have hcount : R.minionCount < s.minionCount := hR ▸ State.removeDead_count_lt s h
  have hdr₁ : drCount R.me.board + drCount (s.me.board.filter Minion.isDead) = drCount s.me.board := by
    subst hR; exact drCount_split _
  have hdr₂ : drCount R.opp.board + drCount (s.opp.board.filter Minion.isDead) = drCount s.opp.board := by
    subst hR; exact drCount_split _
  have hdm₁ : dmgCount R.me.board ≤ dmgCount s.me.board := by subst hR; exact dmgCount_filter_le _ _
  have hdm₂ : dmgCount R.opp.board ≤ dmgCount s.opp.board := by subst hR; exact dmgCount_filter_le _ _
  have hG0 := State.fireDamage_dmg ((R.fireAll .friendly (s.me.board.filter Minion.isDead)).fireAll .enemy
        (s.opp.board.filter Minion.isDead))
  rw [← hround] at hG0
  have hle : State.Le R s.deathRound := by
    rw [hround]
    exact ((State.fireAll_le _ _ _).trans (State.fireAll_le _ _ _)).trans (State.fireDamage_le _)
  have l1 := hle.me.dr
  have l2 := hle.opp.dr
  have l3 := hle.me.len
  have l4 := hle.opp.len
  have h7 : maxBoard = 7 := rfl
  rw [State.deathMeasure_eq, State.deathMeasure_eq]
  unfold State.minionCount at hcount
  by_cases ha : drCount (s.me.board.filter Minion.isDead) + drCount (s.opp.board.filter Minion.isDead) = 0
  · have hF : (R.fireAll .friendly (s.me.board.filter Minion.isDead)).fireAll .enemy
        (s.opp.board.filter Minion.isDead) = R := by
      rw [State.fireAll_none _ _ _ (drCount_eq_zero (by omega)),
        State.fireAll_none _ _ _ (drCount_eq_zero (by omega))]
    by_cases hd : dmgCount R.me.board + dmgCount R.opp.board = 0
    · have hG : s.deathRound = R := by rw [hround, hF, State.fireDamage, ite_eq_left hd]
      rw [hG]
      omega
    · omega
  · omega

theorem State.resolveDeaths_noDead :
    ∀ (n : Nat) (s : State), s.deathMeasure ≤ n → (s.resolveDeaths n).hasDead = false := by
  intro n
  induction n with
  | zero =>
    intro s h
    rw [State.deathMeasure_eq] at h
    have h1 : s.me.board = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : s.opp.board = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [State.resolveDeaths, State.hasDead, h1, h2]
  | succ n ih =>
    intro s h
    simp only [State.resolveDeaths]
    split
    · next hd =>
      exact ih _ (by have := State.deathRound_measure_lt s hd; omega)
    · next hd => simpa using hd

/-- **死亡结算一定会结束**：轮数取 `deathMeasure` 就足够，结束后场上不再有死亡随从 -/
theorem State.cleanup_noDead (s : State) : s.cleanup.hasDead = false :=
  State.resolveDeaths_noDead _ s (Nat.le_refl _)

theorem State.settle_noDead (s : State) : s.settle.hasDead = false := State.cleanup_noDead _

theorem State.alive_of_noDead {s : State} (h : s.hasDead = false) :
    (∀ m ∈ s.me.board, 0 < m.hp) ∧ (∀ m ∈ s.opp.board, 0 < m.hp) := by
  simp [State.hasDead, Minion.isDead] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨fun m hm => by have := h1 m hm; omega, fun m hm => by have := h2 m hm; omega⟩

/-- 任何动作结算完之后（包括所有亡语连锁和触发器），场上都不会留下生命值为 0 的随从 -/
theorem step_no_dead {s s' : State} {a : Action} (h : s.step a = some s') :
    (∀ m ∈ s'.me.board, 0 < m.hp) ∧ (∀ m ∈ s'.opp.board, 0 < m.hp) := by
  obtain ⟨x, -, rfl⟩ := State.step_some h
  exact State.alive_of_noDead (State.settle_noDead x)

/-! ## 法力值：回合内只减不增 -/

/-- 出牌成功，就是：手牌里确实有这张牌、它能打出，结果是「付费后结算效果」 -/
theorem State.play_some {s x : State} {i : Nat} {t : Option Target}
    (h : s.play i t = some x) :
    ∃ c, s.me.hand[i]? = some c ∧ s.canPlay c t = true ∧
      x = (s.spend i c).resolveCard c t := by
  unfold State.play at h
  cases hc : s.me.hand[i]? with
  | none => simp [hc] at h
  | some c =>
    cases hp : s.canPlay c t with
    | false => simp [hc, hp] at h
    | true =>
      simp [hc, hp] at h
      exact ⟨c, rfl, hp, h.symm⟩

theorem State.resolveCard_me_mana (s : State) (c : Card) (t : Option Target) :
    (s.resolveCard c t).me.mana ≤ s.me.mana := by
  unfold State.resolveCard
  split
  · exact ((s.fireEvent_le _ _).trans (Effect.apply_le _ _ _)).me_mana
  · split
    · exact Nat.le_refl _
    · exact (Effect.apply_le _ _ _).me_mana
  · exact Nat.le_refl _

theorem State.play_mana {s x : State} {i : Nat} {t : Option Target}
    (h : s.play i t = some x) : x.me.mana ≤ s.me.mana := by
  obtain ⟨c, -, -, rfl⟩ := State.play_some h
  exact Nat.le_trans (State.resolveCard_me_mana _ _ _) (s.spend_le i c).me_mana

theorem State.attack_mana {s x : State} {i : Nat} {d : Target}
    (h : s.attack i d = some x) : x.me.mana ≤ s.me.mana := by
  obtain ⟨m, -, -, rfl⟩ := State.attack_some h
  exact (s.doAttack_le _ _ _).me_mana

/-- 回合内，任何动作都不会让当前玩家的法力值增加 -/
theorem mana_nonincreasing {s s' : State} {a : Action} (h : s.step a = some s') :
    s'.me.mana ≤ s.me.mana := by
  obtain ⟨x, hx, rfl⟩ := State.step_some h
  refine Nat.le_trans (State.settle_le x).me_mana ?_
  cases a with
  | play i t => exact State.play_mana hx
  | attack i d => exact State.attack_mana hx

/-! ## 场面上限：我方随从永远不超过 7 个 -/

theorem State.play_board_le {s x : State} {i : Nat} {t : Option Target}
    (hs : s.me.board.length ≤ maxBoard) (h : s.play i t = some x) :
    x.me.board.length ≤ maxBoard := by
  obtain ⟨c, -, hp, rfl⟩ := State.play_some h
  have hs' : (s.spend i c).me.board.length ≤ maxBoard := hs
  unfold State.resolveCard
  split
  · exact ((State.fireEvent_le _ _ _).trans (Effect.apply_le _ _ _)).me_board hs'
  · rename_i spec hk
    simp only [State.canPlay, hk, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨-, hb, -⟩ := hp
    have hsum : ((s.spend i c).summon (Minion.ofSpec c.name spec)).me.board.length ≤ maxBoard := by
      simp only [State.summon, State.spend, List.length_append, List.length_singleton]
      omega
    split
    · exact hsum
    · exact (Effect.apply_le _ _ _).me_board hsum
  · exact hs'

/-- 场面上限是不变量：开始时我方随从不超过 7 个，那么任何动作之后仍不超过 7 个
（召唤衍生物时场面满了就召唤不出来） -/
theorem board_le_maxBoard {s s' : State} {a : Action}
    (hs : s.me.board.length ≤ maxBoard) (h : s.step a = some s') :
    s'.me.board.length ≤ maxBoard := by
  obtain ⟨x, hx, rfl⟩ := State.step_some h
  apply (State.settle_le x).me_board
  cases a with
  | play i t => exact State.play_board_le hs hx
  | attack i d =>
    obtain ⟨m, -, -, rfl⟩ := State.attack_some hx
    exact (s.doAttack_le _ _ _).me_board hs

end Hearthstone
