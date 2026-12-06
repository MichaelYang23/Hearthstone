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
    · split
      · exact Nat.le_refl _
      · exact Nat.sub_le _ _

/-- 圣盾：（不免疫的随从）受到正数伤害时，生命值不变，圣盾消失 -/
theorem Minion.takeDamage_divineShield (m : Minion) (n : Nat)
    (hs : m.divineShield = true) (hi : m.immune = false) (hn : n ≠ 0) :
    (m.takeDamage n).hp = m.hp ∧ (m.takeDamage n).divineShield = false := by
  simp [Minion.takeDamage, hs, hi, hn]

/-- 护甲先抵扣伤害：伤害不超过护甲时，英雄的生命值不变 -/
theorem Hero.takeDamage_armor (h : Hero) (n : Nat) (hn : n ≤ h.armor) :
    (h.takeDamage n).hp = h.hp := by
  unfold Hero.takeDamage
  split
  · rfl
  · simp [Nat.sub_eq_zero_of_le hn]

/-- 英雄的「有效生命」（生命 + 护甲）恰好减少伤害值（最低到 0）。（免疫的英雄不受伤害） -/
theorem Hero.takeDamage_total (h : Hero) (n : Nat) (hi : h.immune = false) :
    (h.takeDamage n).hp + (h.takeDamage n).armor = h.hp + h.armor - n := by
  simp only [Hero.takeDamage, hi, Bool.false_eq_true, ↓reduceIte]
  omega

/-- 免疫：免疫的随从受到伤害时什么也不发生（圣盾也不会掉） -/
theorem Minion.takeDamage_immune (m : Minion) (n : Nat) (hi : m.immune = true) : m.takeDamage n = m := by
  unfold Minion.takeDamage
  split
  · rfl
  · simp

/-- 免疫：免疫的随从在战斗中也不受伤害（剧毒也没用） -/
theorem Minion.strike_immune (m : Minion) (n : Nat) (p : Bool) (hi : m.immune = true) :
    m.strike n p = m := by
  unfold Minion.strike
  split
  · rfl
  · simp

/-- 免疫：免疫的英雄受到伤害时什么也不发生 -/
theorem Hero.takeDamage_immune (h : Hero) (n : Nat) (hi : h.immune = true) : h.takeDamage n = h := by
  simp [Hero.takeDamage, hi]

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

/-- 攻击成功，就是：攻击者存在、（算上光环）这次攻击合法，结果是「标记攻击者，奥秘，攻击触发器，再进行战斗」 -/
theorem State.attack_some {s x : State} {i : Nat} {d : Target} (h : s.attack i d = some x) :
    ∃ m, s.me.board[i]? = some m ∧ s.attackOk (s.me.boosted i m) d = true ∧ x = s.doAttack m i d := by
  unfold State.attack at h
  cases hm : s.me.board[i]? with
  | none => simp [hm] at h
  | some m =>
    cases hok : s.attackOk (s.me.boosted i m) d with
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
    (hm : s.me.board[i]? = some m) (hok : s.attackOk (s.me.boosted i m) d = false) :
    s.step (.attack i d) = none :=
  State.step_none_of_stepCore (by simp [State.stepCore, State.attack, hm, hok])

theorem Minion.canAttack_lt {m : Minion} {b : Bool} (h : m.canAttack b = true) :
    m.attacks < m.maxAttacks := by
  simp only [Minion.canAttack, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- 攻击的目标合法，攻击者至少能攻击某一类目标 -/
theorem State.targetOk_can {s : State} {f : Bool → Bool} {d : Target} (h : s.targetOk f d = true) :
    ∃ b, f b = true := by
  unfold State.targetOk at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact ⟨true, h.1.1⟩
  · split at h
    · contradiction
    · simp only [Bool.and_eq_true] at h
      exact ⟨false, h.1.1.1⟩
  · contradiction

/-- 不能攻击任何目标的角色，什么也攻击不了 -/
theorem State.targetOk_false (s : State) (d : Target) : s.targetOk (fun _ => false) d = false := by
  unfold State.targetOk
  split
  · rfl
  · split <;> rfl
  · rfl

theorem State.attackOk_lt {s : State} {m : Minion} {d : Target} (h : s.attackOk m d = true) :
    m.attacks < m.maxAttacks := by
  obtain ⟨b, hb⟩ := State.targetOk_can h
  exact Minion.canAttack_lt hb

/-! ## 嘲讽、潜行、突袭、冻结 -/

theorem State.attack_face_noTaunt {s x : State} {i : Nat}
    (h : s.attack i (.hero .enemy) = some x) : s.opp.hasTaunt = false := by
  obtain ⟨m, -, hok, -⟩ := State.attack_some h
  simp only [State.attackOk, State.targetOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
  exact hok.1.2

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
  | some m => simp [State.stepCore, State.attack, hm, State.attackOk, State.targetOk, he, hs]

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
  State.step_attack_none hm (by simp [State.attackOk, State.targetOk, Minion.canAttack, Player.boosted, hsick, hc])

/-- 冻结：被冻结的随从不能攻击 -/
theorem frozen_no_attack {s : State} {i : Nat} {d : Target} {m : Minion}
    (hm : s.me.board[i]? = some m) (hf : m.frozen = true) :
    s.step (.attack i d) = none := by
  apply State.step_attack_none hm
  have : (s.me.boosted i m).canAttack = fun _ => false := by funext b; simp [Minion.canAttack, Player.boosted, hf]
  unfold State.attackOk
  rw [this]
  exact State.targetOk_false s d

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
theorem Minion.strike_poisonous (m : Minion) {n : Nat} (hn : n ≠ 0) (hd : m.divineShield = false)
    (hi : m.immune = false) : (m.strike n true).hp = 0 := by
  simp [Minion.strike, hn, hd, hi]

/-- 圣盾挡住剧毒：有圣盾的随从受到剧毒伤害只失去圣盾，生命值不变 -/
theorem Minion.strike_divineShield (m : Minion) (n : Nat) (p : Bool) (hd : m.divineShield = true) :
    (m.strike n p).hp = m.hp := by
  unfold Minion.strike
  split
  · rfl
  · split
    · rfl
    · simp

/-- 治疗不会超过生命值上限 -/
theorem Hero.heal_le (h : Hero) (n : Nat) (hh : h.hp ≤ h.maxHp) : (h.heal n).hp ≤ h.maxHp := by
  unfold Hero.heal
  split
  · exact Nat.min_le_right _ _
  · exact hh

/-- 生命值没满时，治疗恰好恢复 `n` 点 -/
theorem Hero.heal_exact (h : Hero) {n : Nat} (hn : h.hp + n ≤ h.maxHp) : (h.heal n).hp = h.hp + n := by
  unfold Hero.heal
  split
  · exact Nat.min_eq_left hn
  · rename_i hc
    have : n = 0 := by omega
    subst this
    rfl

/-- 生命值满的随从不会「受到治疗」：治疗触发器不会被触发 -/
theorem Minion.heal_full (m : Minion) (n : Nat) (hf : m.maxHp ≤ m.hp) : m.heal n = m := by
  unfold Minion.heal
  split
  · rename_i hc; omega
  · rfl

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
  | gainMana n => rfl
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

/-- 回合结束后，（刚结束回合的一方）场上没有临时攻击力，也没有免疫的随从 -/
theorem State.endTurn_noTemp (s : State) :
    ∀ m ∈ s.endTurn.opp.board, m.tempAtk = 0 ∧ m.immune = false := by
  intro m hm
  simp only [State.endTurn, Player.armSecrets, Player.endTurn, Player.clearTemp, List.map_map, List.mem_map,
    Function.comp] at hm
  obtain ⟨x, -, rfl⟩ := hm
  split <;> exact ⟨rfl, rfl⟩

/-- 回合结束后，（刚结束回合的一方）英雄的临时攻击力和免疫失效 -/
theorem State.endTurn_heroNoTemp (s : State) :
    s.endTurn.opp.hero.tempAtk = 0 ∧ s.endTurn.opp.hero.immune = false := by
  simp only [State.endTurn, Player.armSecrets, Player.endTurn, Player.clearTemp]
  by_cases h : s.finishTurn.me.heroAttacks = 0 <;> simp [h]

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

theorem State.deathMeasure_eq (s : State) :
    s.deathMeasure = 15 * (livesCount s.me.board + livesCount s.opp.board +
      dmgCount s.me.board + dmgCount s.opp.board) + (s.me.board.length + s.opp.board.length) := rfl

/-- **每一轮死亡结算都让 `deathMeasure` 严格减少**。
* 死亡的随从里有亡语或者复生：「生命」（亡语算 1、复生算 2）至少少了 1（-15）——
  复生回来的随从没有复生，至多带着亡语；而这一轮最多召唤 14 个随从（双方各 7 个），
  召唤出来的衍生物又没有亡语和复生；
* 没有亡语和复生，但有还没结算的受伤次数：受伤次数清零（至少 -15），召唤同样最多 14 个；
* 都没有：死亡、治疗、召唤触发器只结算安静的效果，什么也不会被召唤，随从总数严格减少。 -/
theorem State.deathRound_measure_lt (s : State) (h : s.hasDead = true) :
    s.deathRound.deathMeasure < s.deathMeasure := by
  obtain ⟨R, hR⟩ : ∃ R : State, R = { me := s.me.removeDead, opp := s.opp.removeDead } := ⟨_, rfl⟩
  obtain ⟨dm, hdm⟩ : ∃ l : List Minion, l = s.me.board.filter Minion.isDead := ⟨_, rfl⟩
  obtain ⟨dop, hdop⟩ : ∃ l : List Minion, l = s.opp.board.filter Minion.isDead := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : State,
      X = ((R.fireDeaths dm.length dop.length).fireAll .friendly dm).fireAll .enemy dop := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : State, Y = (X.rebornAll .friendly dm).rebornAll .enemy dop := ⟨_, rfl⟩
  have hround : s.deathRound = Y.firePending := by subst hY hX hdop hdm hR; rfl
  have hYme : Y.me = dm.foldl Player.rebornOne X.me := by subst hY; rfl
  have hYopp : Y.opp = dop.foldl Player.rebornOne X.opp := by subst hY; rfl
  have hcount : R.minionCount < s.minionCount := hR ▸ State.removeDead_count_lt s h
  have hl₁ : livesCount R.me.board + livesCount dm = livesCount s.me.board := by
    subst hR hdm; exact sum_map_split _ _
  have hl₂ : livesCount R.opp.board + livesCount dop = livesCount s.opp.board := by
    subst hR hdop; exact sum_map_split _ _
  have hd₁ : dmgCount R.me.board ≤ dmgCount s.me.board := by subst hR; exact sum_map_filter_le _ _ _
  have hd₂ : dmgCount R.opp.board ≤ dmgCount s.opp.board := by subst hR; exact sum_map_filter_le _ _ _
  have hRX : State.Le R X := by
    subst hX
    exact ((State.fireDeaths_le _ _ _).trans (State.fireAll_le _ _ _)).trans (State.fireAll_le _ _ _)
  obtain ⟨-, a2, a3, -, -, -, -⟩ := Player.rebornAll_le dm X.me
  obtain ⟨-, b2, b3, -, -, -, -⟩ := Player.rebornAll_le dop X.opp
  rw [← hYme] at a2 a3
  rw [← hYopp] at b2 b3
  have hYt := State.firePending_le Y
  rw [← hround] at hYt
  have hz := State.firePending_dmg Y
  rw [← hround] at hz
  have r1 := two_rebornCount_le_lives dm
  have r2 := two_rebornCount_le_lives dop
  have x2 := hRX.me.lives
  have x3 := hRX.me.len
  have y2 := hRX.opp.lives
  have y3 := hRX.opp.len
  have t2 := hYt.me.lives
  have t3 := hYt.me.len
  have u2 := hYt.opp.lives
  have u3 := hYt.opp.len
  have h7 : maxBoard = 7 := rfl
  rw [State.deathMeasure_eq, State.deathMeasure_eq]
  unfold State.minionCount at hcount
  by_cases ha : livesCount dm + livesCount dop = 0
  · by_cases hd : dmgCount s.me.board + dmgCount s.opp.board = 0
    · have e₁ := livesCount_eq_zero (l := dm) (by omega)
      have e₂ := livesCount_eq_zero (l := dop) (by omega)
      have hXe : X = R.fireDeaths dm.length dop.length := by
        rw [hX, State.fireAll_none _ _ _ (fun m hm => (e₁ m hm).1),
          State.fireAll_none _ _ _ (fun m hm => (e₂ m hm).1)]
      have hYe : Y = X := by
        rw [hY, State.rebornAll_none _ _ _ (fun m hm => (e₁ m hm).2),
          State.rebornAll_none _ _ _ (fun m hm => (e₂ m hm).2)]
      have c₁ := State.fireDeaths_calm R dm.length dop.length
      rw [← hXe, ← hYe] at c₁
      have c₂ := State.firePending_calm Y (by have := c₁.dmg; omega)
      rw [← hround] at c₂
      have := c₁.me
      have := c₁.opp
      have := c₂.me
      have := c₂.opp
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
theorem State.play_some {s x : State} {i : Nat} {t : Option Target} {ch : Bool} {sl : Option Nat}
    (h : s.play i t ch sl = some x) :
    ∃ c, s.me.hand[i]? = some c ∧ s.canPlay c t ch = true ∧ s.slotOk (s.kindOf c ch) sl = true ∧
      x = ((s.spend i c).resolveCard c.name (s.kindOf c ch) t c.overload (s.slotPos sl)).afterPlay := by
  unfold State.play at h
  cases hc : s.me.hand[i]? with
  | none => simp [hc] at h
  | some c =>
    cases hp : s.canPlay c t ch with
    | false => simp [hc, hp] at h
    | true =>
      cases hs : s.slotOk (s.kindOf c ch) sl with
      | false => simp [hc, hp, hs] at h
      | true =>
        simp [hc, hp, hs] at h
        exact ⟨c, rfl, hp, hs, h.symm⟩

/-- 打出一张牌之后的结算：从「放下随从（如果是随从牌）」之后起满足框架关系 -/
theorem State.resolveCard_le (s : State) (name : String) (k : CardKind) (t : Option Target) (ov p : Nat) :
    State.Le (match k with
      | .minion spec => s.summonAt p (Minion.ofSpec name spec)
      | _ => s) (s.resolveCard name k t ov p) := by
  unfold State.resolveCard
  cases k with
  | spell e => exact s.cast_le _ (fun x => (Effect.apply_le _ _ _).trans (State.owe_le _ _))
  | minion spec =>
    exact (((Effect.applyOpt_le _ _ _).trans (State.fireSecretsOn_le _ _ _)).trans
      (State.fireEventExcept_le _ _ _ _ _)).trans (State.owe_le _ _)
  | randomSpell r => exact State.Le.refl s
  | weapon spec => exact ((Effect.applyOpt_le _ _ _).trans (State.equip_le _ _)).trans (State.owe_le _ _)
  | secret x =>
    refine s.cast_le _ (fun y => ?_)
    exact (State.le_me y { y.me with dormant := y.me.dormant ++ [x] } ⟨Nat.le_refl _, Nat.le_refl _,
      Nat.le_max_left _ _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, id⟩).trans (State.owe_le _ ov)
  | combo b c => exact State.Le.refl s
  | choose a b => exact State.Le.refl s

theorem State.resolveCard_me_mana (s : State) (name : String) (k : CardKind) (t : Option Target) (ov p : Nat) :
    (s.resolveCard name k t ov p).me.mana ≤ s.me.mana := by
  have h := (s.resolveCard_le name k t ov p).me_mana
  revert h
  split <;> exact id

theorem State.play_mana {s x : State} {i : Nat} {t : Option Target} {ch : Bool} {sl : Option Nat}
    (h : s.play i t ch sl = some x) : x.me.mana ≤ s.me.mana := by
  obtain ⟨c, -, -, -, rfl⟩ := State.play_some h
  exact Nat.le_trans (State.afterPlay_le _).me_mana
    (Nat.le_trans (State.resolveCard_me_mana _ _ _ _ _ _) (s.spend_le i c).me_mana)

theorem State.attack_mana {s x : State} {i : Nat} {d : Target}
    (h : s.attack i d = some x) : x.me.mana ≤ s.me.mana := by
  obtain ⟨m, -, -, hx⟩ := State.attack_some h
  rw [hx]
  exact (s.doAttack_le m i d).me_mana

theorem State.doHeroAttack_le (s : State) (d : Target) : State.Le s (s.doHeroAttack d) := by
  have h₁ := (s.attackSecrets_le (.hero .friendly) d false).trans (State.firePending_le _)
  unfold State.doHeroAttack
  dsimp only
  split
  · exact ((h₁.trans (State.heroCombat_le _ _)).trans (State.wearWeapon_le _)).trans (State.fireEvent_le _ _ _)
  · exact h₁

/-- 英雄攻击成功，就是：这次攻击合法，结果是「奥秘，战斗、武器失去耐久度，再结算英雄攻击之后的触发器」 -/
theorem State.heroAttack_some {s x : State} {d : Target} (h : s.heroAttack d = some x) :
    s.heroAttackOk d = true ∧ x = s.markHeroAttacked.doHeroAttack d := by
  unfold State.heroAttack at h
  split at h
  · rename_i hok
    exact ⟨hok, (Option.some.inj h).symm⟩
  · contradiction

theorem State.heroAttack_le {s x : State} {d : Target} (h : s.heroAttack d = some x) :
    State.Le s.markHeroAttacked x := by
  obtain ⟨-, hx⟩ := State.heroAttack_some h
  rw [hx]
  exact State.doHeroAttack_le s.markHeroAttacked d

/-- 使用英雄技能成功，就是：有英雄技能、可以使用，结果是「支付法力、装备武器、结算效果」 -/
theorem State.heroPower_some {s x : State} {t : Option Target} (h : s.heroPower t = some x) :
    ∃ hp, s.me.heroPower = some hp ∧ s.heroPowerOk hp t = true ∧ x = s.useHeroPower hp t := by
  unfold State.heroPower at h
  cases hh : s.me.heroPower with
  | none => simp [hh] at h
  | some hp =>
    cases hok : s.heroPowerOk hp t with
    | false => simp [hh, hok] at h
    | true =>
      simp only [hh, hok, ↓reduceIte, Option.some.injEq] at h
      exact ⟨hp, rfl, hok, h.symm⟩

theorem State.heroPower_le {s x : State} {t : Option Target} (h : s.heroPower t = some x) :
    State.Le s x := by
  obtain ⟨hp, -, -, rfl⟩ := State.heroPower_some h
  exact s.useHeroPower_le hp t

/-- 回合内，任何动作都不会让当前玩家的法力值增加 -/
theorem mana_nonincreasing {s s' : State} {a : Action} (h : s.step a = some s') :
    s'.me.mana ≤ s.me.mana := by
  obtain ⟨x, hx, rfl⟩ := State.step_some h
  refine Nat.le_trans (State.settle_le x).me_mana ?_
  cases a with
  | play i t c sl => exact State.play_mana hx
  | attack i d => exact State.attack_mana hx
  | heroAttack d => exact (s.markHeroAttacked_le.trans (State.heroAttack_le hx)).me_mana
  | heroPower t => exact (State.heroPower_le hx).me_mana

/-! ## 场面上限：我方随从永远不超过 7 个 -/

theorem State.play_board_le {s x : State} {i : Nat} {t : Option Target} {ch : Bool} {sl : Option Nat}
    (hs : s.me.board.length ≤ maxBoard) (h : s.play i t ch sl = some x) :
    x.me.board.length ≤ maxBoard := by
  obtain ⟨c, -, hp, -, rfl⟩ := State.play_some h
  have hs' : (s.spend i c).me.board.length ≤ maxBoard := hs
  have hle := (s.spend i c).resolveCard_le c.name (s.kindOf c ch) t c.overload (s.slotPos sl)
  apply (State.afterPlay_le _).me_board
  revert hle
  split
  · rename_i spec hk
    intro hle
    simp only [State.canPlay, State.canPlayAs, hk, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨-, -, hb, -⟩ := hp
    apply hle.me_board
    simp only [State.summonAt, State.spend, Player.pay, length_insert]
    omega
  · intro hle
    exact hle.me_board hs'

/-- 场面上限是不变量：开始时我方随从不超过 7 个，那么任何动作之后仍不超过 7 个
（召唤衍生物、复生时场面满了就回不来） -/
theorem board_le_maxBoard {s s' : State} {a : Action}
    (hs : s.me.board.length ≤ maxBoard) (h : s.step a = some s') :
    s'.me.board.length ≤ maxBoard := by
  obtain ⟨x, hx, rfl⟩ := State.step_some h
  apply (State.settle_le x).me_board
  cases a with
  | play i t c sl => exact State.play_board_le hs hx
  | attack i d =>
    obtain ⟨m, -, -, hx'⟩ := State.attack_some hx
    rw [hx']
    exact (s.doAttack_le m i d).me_board hs
  | heroAttack d => exact (s.markHeroAttacked_le.trans (State.heroAttack_le hx)).me_board hs
  | heroPower t => exact (State.heroPower_le hx).me_board hs

/-! ## 英雄攻击、武器、英雄技能 -/

/-- 嘲讽同样挡住英雄：对面有嘲讽随从时，英雄不能攻击对方英雄 -/
theorem taunt_blocks_hero_face {s s' : State}
    (h : s.step (.heroAttack (.hero .enemy)) = some s') : s.opp.hasTaunt = false := by
  obtain ⟨x, hx, -⟩ := State.step_some h
  obtain ⟨hok, -⟩ := State.heroAttack_some hx
  simp only [State.heroAttackOk, State.targetOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true] at hok
  exact hok.1.2

/-- 免疫的英雄不能被攻击（随从和英雄都不能） -/
theorem immune_hero_no_attack {s : State} (hi : s.opp.hero.immune = true) (i : Nat) :
    s.step (.attack i (.hero .enemy)) = none ∧ s.step (.heroAttack (.hero .enemy)) = none := by
  constructor
  · apply State.step_none_of_stepCore
    cases hm : s.me.board[i]? with
    | none => simp [State.stepCore, State.attack, hm]
    | some m => simp [State.stepCore, State.attack, hm, State.attackOk, State.targetOk, hi]
  · apply State.step_none_of_stepCore
    simp [State.stepCore, State.heroAttack, State.heroAttackOk, State.targetOk, hi]

/-- 免疫的敌方随从不能被攻击 -/
theorem immune_minion_no_attack {s : State} {j : Nat} {e : Minion}
    (he : s.opp.board[j]? = some e) (hi : e.immune = true) (i : Nat) :
    s.step (.attack i (.minion .enemy j)) = none ∧ s.step (.heroAttack (.minion .enemy j)) = none := by
  constructor
  · apply State.step_none_of_stepCore
    cases hm : s.me.board[i]? with
    | none => simp [State.stepCore, State.attack, hm]
    | some m => simp [State.stepCore, State.attack, hm, State.attackOk, State.targetOk, he, hi]
  · apply State.step_none_of_stepCore
    simp [State.stepCore, State.heroAttack, State.heroAttackOk, State.targetOk, he, hi]

/-- 免疫的敌方角色不能被法术、战吼或英雄技能选中 -/
theorem immune_untargetable {s : State} (eff : Effect) (bySpell : Bool) :
    (s.opp.hero.immune = true → Target.hero .enemy ∉ eff.validTargets bySpell s) ∧
    (∀ {j : Nat} {e : Minion}, s.opp.board[j]? = some e → e.immune = true →
      Target.minion .enemy j ∉ eff.validTargets bySpell s) := by
  constructor
  · intro hi
    unfold Effect.validTargets
    split
    · simp [Target.selectable, State.player, hi, Side.isEnemy]
    · simp
  · intro j e he hi
    unfold Effect.validTargets
    split
    · simp [Target.selectable, State.player, he, hi, Side.isEnemy]
    · simp

/-- 装备武器：新武器替换掉原来的武器 -/
theorem State.equip_weapon (s : State) (w : Weapon) : (s.equip w).me.weapon = some w := rfl

/-- 英雄攻击之后，耐久度还有剩余的武器失去 1 点耐久度 -/
theorem State.wearWeapon_some (s : State) (w : Weapon) (hw : s.me.weapon = some w) (hd : 2 ≤ w.durability) :
    s.wearWeapon.me.weapon = some { w with durability := w.durability - 1 } := by
  unfold State.wearWeapon
  rw [hw]
  simp only
  rw [ite_eq_right (by omega)]

/-- 耐久度只剩 1 的武器（没有亡语时），英雄攻击之后被摧毁 -/
theorem State.wearWeapon_break (s : State) (w : Weapon) (hw : s.me.weapon = some w) (hd : w.durability ≤ 1)
    (hdr : w.deathrattle = none) : s.wearWeapon.me.weapon = none := by
  unfold State.wearWeapon State.destroyWeapon
  rw [hw]
  simp only [ite_eq_left hd, hdr, Effect.applyOpt]

/-- 本回合用过英雄技能，结算完之后还是用过（这一回合不能再用） -/
theorem State.useHeroPower_used (s : State) (hp : HeroPower) (t : Option Target) :
    (s.useHeroPower hp t).me.heroPowerUsed = true := by
  let s₁ : State := { s with me := { s.me.pay hp.cost with heroPowerUsed := true } }
  have h₂ : State.Le s₁ (match hp.equip with
      | some w => s₁.equip w
      | none => s₁) := by
    split
    · exact s₁.equip_le _
    · exact State.Le.refl _
  exact (h₂.trans (Effect.applyOpt_le hp.effect t _)).me.hpu rfl

/-- **英雄技能每回合只能使用一次** -/
theorem heroPower_once {s s' : State} {t t' : Option Target} (h : s.step (.heroPower t) = some s') :
    s'.step (.heroPower t') = none := by
  obtain ⟨x, hx, rfl⟩ := State.step_some h
  obtain ⟨hp, -, -, rfl⟩ := State.heroPower_some hx
  have hu : (s.useHeroPower hp t).settle.me.heroPowerUsed = true :=
    (State.settle_le _).me.hpu (s.useHeroPower_used hp t)
  apply State.step_none_of_stepCore
  simp only [State.stepCore, State.heroPower]
  split
  · rfl
  · simp [State.heroPowerOk, hu]

/-- **没有风怒武器时，英雄每回合只能攻击一次** -/
theorem heroAttack_once {s s' : State} {d d' : Target} (h : s.step (.heroAttack d) = some s')
    (hw : s'.me.weaponHas Weapon.windfury = false) : s'.step (.heroAttack d') = none := by
  obtain ⟨x, hx, rfl⟩ := State.step_some h
  have h1 : 1 ≤ x.settle.me.heroAttacks :=
    Nat.le_trans (Nat.le_add_left 1 s.me.heroAttacks)
      ((State.heroAttack_le hx).trans (State.settle_le x)).me.ha
  have hc : x.settle.me.heroCanAttack = false := by
    simp only [Player.heroCanAttack, Player.heroMaxAttacks, hw]
    have : ¬ x.settle.me.heroAttacks < 1 := by omega
    simp [this]
  apply State.step_none_of_stepCore
  simp only [State.stepCore, State.heroAttack, State.heroAttackOk, hc, State.targetOk_false]
  rfl

/-! ## 光环、奥秘、连击、抉择 -/

/-- 寒冰屏障：英雄受到致命伤害、而这一方有生效中的寒冰屏障时，
伤害被阻止（生命值和护甲都不变），英雄本回合免疫 -/
theorem Player.damageHero_blocked (p : Player) (n : Nat) {x : Secret} (hx : x ∈ p.secrets)
    (hb : x.blocksFatal = true) (hf : p.hero.fatal n = true) :
    (p.damageHero n).hero.hp = p.hero.hp ∧ (p.damageHero n).hero.armor = p.hero.armor ∧
      (p.damageHero n).hero.immune = true := by
  unfold Player.damageHero
  simp only [hf, ↓reduceIte]
  cases hfind : p.secrets.find? Secret.blocksFatal with
  | none =>
    have := List.find?_eq_none.mp hfind x hx
    rw [hb] at this
    contradiction
  | some y => exact ⟨rfl, rfl, rfl⟩

/-- **寒冰屏障让英雄活下来**：有生效中的寒冰屏障时，任何一次伤害都不会让（还活着的）英雄死亡 -/
theorem Player.damageHero_survives (p : Player) (n : Nat) {x : Secret} (hx : x ∈ p.secrets)
    (hb : x.blocksFatal = true) (hp : 0 < p.hero.hp) : 0 < (p.damageHero n).hero.hp := by
  cases hf : p.hero.fatal n
  · have hne : (p.damageHero n).hero = p.hero.takeDamage n := by
      unfold Player.damageHero
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
    rw [hne]
    unfold Hero.takeDamage
    split
    · exact hp
    · rename_i hi
      simp only [Hero.fatal, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
        Nat.not_lt, Nat.not_le] at hf
      dsimp only
      rcases hf with (hi' | hn) | hn
      · simp [hi'] at hi
      · omega
      · omega
  · rw [(p.damageHero_blocked n hx hb hf).1]
    exact hp

/-- 反制：被反制的法术本身没有任何效果，结果只是移除了那个反制奥秘 -/
theorem State.cast_countered {s s' : State} (h : s.counterspell = some s') (body : State → State) :
    s.cast body = s' := by
  unfold State.cast
  rw [h]

/-- 奥秘的回合切换：新回合开始时，当前玩家没有能触发的奥秘（自己的奥秘在自己的回合不触发）；
刚结束回合的一方，这回合打出的奥秘全都生效 -/
theorem State.endTurn_secrets (s : State) :
    s.endTurn.me.secrets = [] ∧ s.endTurn.opp.dormant = [] ∧
      s.endTurn.opp.secrets = s.finishTurn.me.secrets ++ s.finishTurn.me.dormant := by
  refine ⟨?_, rfl, rfl⟩
  simp only [State.endTurn, Player.startTurn, Player.drawOne]
  split
  · unfold Player.damageHero
    split
    · simp [Player.disarmSecrets, Player.clearTemp]
    · rfl
  · split <;> rfl

/-- 连击：这回合之前打出过牌时按连击效果打出，否则按普通效果打出 -/
theorem State.kindOf_combo (s : State) {c : Card} {b k : CardKind} (hc : c.kind = .combo b k) (ch : Bool) :
    s.kindOf c ch = if s.me.cardsPlayed = 0 then b else k := by
  unfold State.kindOf CardKind.select Player.comboActive
  rw [hc]
  by_cases h : s.me.cardsPlayed = 0 <;> simp [h]

/-- 抉择：选 `false` 是第一种，选 `true` 是第二种 -/
theorem State.kindOf_choose (s : State) {c : Card} {a b : CardKind} (hc : c.kind = .choose a b) :
    s.kindOf c false = a ∧ s.kindOf c true = b := by
  unfold State.kindOf CardKind.select
  rw [hc]
  exact ⟨rfl, rfl⟩

/-- 光环只会让法术变便宜，不会变贵 -/
theorem Player.costOf_le (p : Player) (c : Card) : p.costOf c ≤ c.cost := by
  unfold Player.costOf
  split
  · split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact Nat.max_le.mpr ⟨h.2, Nat.sub_le _ _⟩
    · exact Nat.sub_le _ _
  · exact Nat.le_refl _

theorem auraAtkFrom_none (i : Nat) (tr : List Tribe) : ∀ (j : Nat) (l : List Minion), (∀ m ∈ l, m.aura = none) →
    auraAtkFrom i tr j l = 0
  | _, [], _ => rfl
  | j, m :: ms, h => by
    have hm := h m (List.mem_cons_self ..)
    simp only [auraAtkFrom, hm, Nat.zero_add]
    exact auraAtkFrom_none i tr (j + 1) ms fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- 场上没有光环时，随从的攻击力就是它自己的攻击力 -/
theorem Player.boosted_noAura (p : Player) (h : ∀ m ∈ p.board, m.aura = none) (i : Nat) (m : Minion) :
    p.boosted i m = m := by
  unfold Player.boosted Player.auraAtk
  rw [auraAtkFrom_none i m.tribes 0 p.board h]
  rfl

/-! ## 复生 -/

/-- 复生回来的随从只有 1 点生命值，并且不再有复生：**复生只生效一次** -/
theorem Minion.reborned_spec (m : Minion) (spec : MinionSpec) :
    (m.reborned spec).hp = 1 ∧ (m.reborned spec).reborn = none := ⟨rfl, rfl⟩

/-- 场上满了（7 个随从）时，复生的随从回不来 -/
theorem Player.rebornOne_full (p : Player) (m : Minion) (h : maxBoard ≤ p.board.length) :
    p.rebornOne m = p := by
  unfold Player.rebornOne
  split
  · exact ite_eq_right (by omega)
  · rfl

/-! ## 沉默、过载、发现 -/

/-- 沉默之后，随从没有嘲讽、圣盾、亡语、复生、触发器、光环和法术伤害，也不再被冻结；
攻击力和生命值上限回到牌面数值 -/
theorem Minion.silence_spec (m : Minion) :
    m.silence.taunt = false ∧ m.silence.divineShield = false ∧ m.silence.deathrattle = none ∧
      m.silence.reborn = none ∧ m.silence.trigger = none ∧ m.silence.aura = none ∧
      m.silence.spellDamage = 0 ∧ m.silence.frozen = false ∧
      m.silence.atk = m.baseAtk ∧ m.silence.maxHp = m.baseHp :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 沉默不会治疗随从：生命值不增加，也不超过新的上限 -/
theorem Minion.silence_hp (m : Minion) : m.silence.hp ≤ m.hp ∧ m.silence.hp ≤ m.silence.maxHp :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-- 带发现的牌，确定性引擎不打出（它们的结果是随机的，见 `Random.lean`） -/
theorem State.canPlay_discover (s : State) {c : Card} (h : c.discover.isSome) (t : Option Target)
    (choice : Bool) : s.canPlay c t choice = false := by
  unfold State.canPlay
  cases hd : c.discover with
  | none => simp [hd] at h
  | some _ => rfl

/-- 过载：回合开始时，上回合过载的法力水晶被锁住，过载清零 -/
theorem Player.startTurn_overload (p : Player) :
    p.startTurn.mana = min (p.maxMana + 1) maxManaCap - p.overload ∧
      p.startTurn.overload = 0 ∧ p.startTurn.locked = p.overload := by
  simp only [Player.startTurn, Player.drawOne]
  split
  · unfold Player.damageHero
    split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩


/-! ## 临时的法力水晶、消灭、按条件选目标、对一组角色的触发器、站位 -/

/-- 付费先用临时的法力水晶：付 `n` 点之后，能用的法力恰好少 `n` 点（够付的时候） -/
theorem Player.pay_avail (p : Player) (n : Nat) (h : n ≤ p.avail) : (p.pay n).avail + n = p.avail := by
  unfold Player.pay Player.avail at *
  simp only
  omega

/-- 付费先用临时的法力水晶：临时的够付，法力就不动 -/
theorem Player.pay_bonus_first (p : Player) (n : Nat) (h : n ≤ p.bonus) : (p.pay n).mana = p.mana := by
  unfold Player.pay
  simp only
  omega

theorem Player.damageHero_bonus (p : Player) (n : Nat) : (p.damageHero n).bonus = p.bonus := by
  unfold Player.damageHero
  split
  · split <;> rfl
  · rfl

theorem Player.drawOne_bonus (p : Player) : p.drawOne.bonus = p.bonus := by
  unfold Player.drawOne
  split
  · exact Player.damageHero_bonus _ _
  · split <;> rfl

/-- 临时的法力水晶在回合结束时失效（双方都是）：新回合双方都没有临时的法力水晶 -/
theorem State.endTurn_bonus (s : State) : s.endTurn.me.bonus = 0 ∧ s.endTurn.opp.bonus = 0 :=
  ⟨Player.drawOne_bonus _, rfl⟩

/-- 消灭不是伤害：不管圣盾、免疫和生命值多少，随从的生命值都变成 0，也不记受伤 -/
theorem Hit.destroy_minion (m : Minion) :
    ((Hit.destroy).onMinion m).hp = 0 ∧ ((Hit.destroy).onMinion m).damaged = m.damaged ∧
      ((Hit.destroy).onMinion m).divineShield = m.divineShield :=
  ⟨rfl, rfl, rfl⟩

/-- 英雄不能被消灭（消灭只对随从有效） -/
theorem Hit.destroy_hero (h : Hero) : (Hit.destroy).onHero h = h := rfl

/-- 条件只对随从成立：英雄不满足任何条件，所以带条件的效果不能以英雄为目标 -/
theorem Scope.such_hero (b : Scope) (c : Cond) (s : State) (side : Side) :
    (Scope.such b c).accepts s (.hero side) = false := by
  simp [Scope.accepts, Cond.holds]

/-- 对一组角色做事的触发器（比如狂野炎术师）只由动作类事件结算：计数类事件（受伤、治疗、召唤、死亡）
不结算它，所以它造成的伤害不会再触发它自己，结算一定会结束 -/
theorem State.fireCountAt_area (s₀ : State) (side : Side) (count : Minion → Event → Nat) (quiet : Bool)
    (s : State) (i : Nat) (m : Minion) (ev : Event) (g : Group) (hits : List Hit)
    (hm : (s₀.player side).board[i]? = some m) (ht : m.trigger = some ⟨ev, .area g hits⟩) :
    s₀.fireCountAt side count quiet s i = s := by
  simp [State.fireCountAt, hm, ht, Reaction.counted]

/-- 放下的随从在第 `p` 个位置（`p` 不超过场上的随从数） -/
theorem State.summonAt_get (s : State) (p : Nat) (m : Minion) (h : p ≤ s.me.board.length) :
    (s.summonAt p m).me.board[p]? = some m := by
  simp [State.summonAt, List.getElem?_append_right, List.length_take, Nat.min_eq_left h]

/-- 放下随从之后，战吼的目标右移一格，指的还是原来那个随从 -/
theorem State.summonAt_shift (s : State) (p : Nat) (m : Minion) (j : Nat) (hj : j < s.me.board.length) :
    (s.summonAt p m).me.board[if p ≤ j then j + 1 else j]? = s.me.board[j]? := by
  simp only [State.summonAt]
  split
  · rename_i h
    have hl : (s.me.board.take p).length = p := by simp [List.length_take]; omega
    rw [List.getElem?_append_right (by omega), hl]
    rw [show j + 1 - p = (j - p) + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop]
    congr 1
    omega
  · rename_i h
    have hl : j < (s.me.board.take p).length := by simp [List.length_take]; omega
    rw [List.getElem?_append_left hl, List.getElem?_take]
    simp only [show j < p by omega, ↓reduceIte]

end Hearthstone
