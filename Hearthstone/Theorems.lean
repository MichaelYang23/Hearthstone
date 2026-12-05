import Hearthstone.Rules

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

/-- 一步成功执行，就是「核心结算」成功，再加一次死亡结算 -/
theorem State.step_some {s s' : State} {a : Action} (h : s.step a = some s') :
    ∃ x, s.stepCore a = some x ∧ s' = x.cleanup := by
  unfold State.step at h
  split at h
  · contradiction
  · cases hc : s.stepCore a with
    | none => simp [hc] at h
    | some x =>
      simp [hc] at h
      exact ⟨x, rfl, h.symm⟩

/-! ## 死亡结算 -/

theorem Player.removeDead_alive (p : Player) : ∀ m ∈ p.removeDead.board, 0 < m.hp := by
  intro m hm
  simp only [Player.removeDead, List.mem_filter, decide_eq_true_eq] at hm
  exact hm.2

/-- 任何动作结算完之后，场上都不会留下生命值为 0 的随从 -/
theorem step_no_dead {s s' : State} {a : Action} (h : s.step a = some s') :
    (∀ m ∈ s'.me.board, 0 < m.hp) ∧ (∀ m ∈ s'.opp.board, 0 < m.hp) := by
  obtain ⟨x, -, rfl⟩ := State.step_some h
  exact ⟨Player.removeDead_alive x.me, Player.removeDead_alive x.opp⟩

/-! ## 嘲讽 -/

theorem State.attack_face_noTaunt {s x : State} {i : Nat}
    (h : s.attack i (.hero .enemy) = some x) : s.opp.hasTaunt = false := by
  unfold State.attack at h
  repeat' split at h
  all_goals simp_all

/-- 嘲讽：只要对面有嘲讽随从，就不可能攻击对方英雄 -/
theorem taunt_blocks_face {s s' : State} {i : Nat}
    (h : s.step (.attack i (.hero .enemy)) = some s') : s.opp.hasTaunt = false := by
  obtain ⟨x, hx, -⟩ := State.step_some h
  exact State.attack_face_noTaunt hx

/-! ## 法力值：回合内只减不增 -/

@[simp] theorem Player.drawOne_mana (p : Player) : p.drawOne.mana = p.mana := by
  unfold Player.drawOne
  split
  · rfl
  · split <;> rfl

@[simp] theorem Player.drawN_mana (p : Player) (n : Nat) : (p.drawN n).mana = p.mana := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [Player.drawN, ih]

@[simp] theorem State.dealDamage_me_mana (s : State) (t : Target) (n : Nat) :
    (s.dealDamage t n).me.mana = s.me.mana := by
  cases t with
  | hero side => cases side <;> rfl
  | minion side i => cases side <;> rfl

@[simp] theorem State.buffMinion_me_mana (s : State) (t : Target) (a h : Nat) :
    (s.buffMinion t a h).me.mana = s.me.mana := by
  cases t with
  | hero side => rfl
  | minion side i => cases side <;> rfl

@[simp] theorem Effect.apply_me_mana (e : Effect) (t : Option Target) (s : State) :
    (e.apply t s).me.mana = s.me.mana := by
  cases e with
  | damage n =>
    cases t with
    | none => rfl
    | some t => exact State.dealDamage_me_mana s t n
  | damageEnemyMinions n => rfl
  | damageAllEnemies n => rfl
  | buff a h =>
    cases t with
    | none => rfl
    | some t => exact State.buffMinion_me_mana s t a h
  | draw n => exact Player.drawN_mana s.me n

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

@[simp] theorem State.resolveCard_me_mana (s : State) (c : Card) (t : Option Target) :
    (s.resolveCard c t).me.mana = s.me.mana := by
  unfold State.resolveCard
  split
  · exact Effect.apply_me_mana _ _ _
  · split
    · rfl
    · exact Effect.apply_me_mana _ _ _

theorem State.play_mana {s x : State} {i : Nat} {t : Option Target}
    (h : s.play i t = some x) : x.me.mana ≤ s.me.mana := by
  obtain ⟨c, -, -, rfl⟩ := State.play_some h
  simp [State.spend]

theorem State.attack_mana {s x : State} {i : Nat} {d : Target}
    (h : s.attack i d = some x) : x.me.mana = s.me.mana := by
  unfold State.attack at h
  repeat' split at h
  all_goals first
    | contradiction
    | (simp only [Option.some.injEq] at h
       subst h
       simp [State.exhaust])

/-- 回合内，任何动作都不会让当前玩家的法力值增加 -/
theorem mana_nonincreasing {s s' : State} {a : Action} (h : s.step a = some s') :
    s'.me.mana ≤ s.me.mana := by
  obtain ⟨x, hx, rfl⟩ := State.step_some h
  show x.me.mana ≤ s.me.mana
  cases a with
  | play i t => exact State.play_mana hx
  | attack i d => exact Nat.le_of_eq (State.attack_mana hx)

/-! ## 场面上限：我方随从永远不超过 7 个 -/

@[simp] theorem Player.drawOne_board (p : Player) : p.drawOne.board = p.board := by
  unfold Player.drawOne
  split
  · rfl
  · split <;> rfl

@[simp] theorem Player.drawN_board (p : Player) (n : Nat) : (p.drawN n).board = p.board := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [Player.drawN, ih]

@[simp] theorem State.dealDamage_me_board_length (s : State) (t : Target) (n : Nat) :
    (s.dealDamage t n).me.board.length = s.me.board.length := by
  cases t with
  | hero side => cases side <;> rfl
  | minion side i =>
    cases side
    · exact updateAt_length _ _ _
    · rfl

@[simp] theorem State.buffMinion_me_board_length (s : State) (t : Target) (a h : Nat) :
    (s.buffMinion t a h).me.board.length = s.me.board.length := by
  cases t with
  | hero side => rfl
  | minion side i =>
    cases side
    · exact updateAt_length _ _ _
    · rfl

@[simp] theorem Effect.apply_me_board_length (e : Effect) (t : Option Target) (s : State) :
    (e.apply t s).me.board.length = s.me.board.length := by
  cases e with
  | damage n =>
    cases t with
    | none => rfl
    | some t => exact State.dealDamage_me_board_length s t n
  | damageEnemyMinions n => rfl
  | damageAllEnemies n => rfl
  | buff a h =>
    cases t with
    | none => rfl
    | some t => exact State.buffMinion_me_board_length s t a h
  | draw n => simp [Effect.apply]

theorem State.play_board_le {s x : State} {i : Nat} {t : Option Target}
    (hs : s.me.board.length ≤ maxBoard) (h : s.play i t = some x) :
    x.me.board.length ≤ maxBoard := by
  obtain ⟨c, -, hp, rfl⟩ := State.play_some h
  cases hk : c.kind with
  | spell e =>
    simp [State.resolveCard, hk, State.spend, hs]
  | minion spec =>
    simp only [State.canPlay, hk, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨-, hb, -⟩ := hp
    cases hbc : spec.battlecry <;>
      simp [State.resolveCard, hk, hbc, State.spend, State.summon] <;> omega

theorem State.attack_board_length {s x : State} {i : Nat} {d : Target}
    (h : s.attack i d = some x) : x.me.board.length = s.me.board.length := by
  unfold State.attack at h
  repeat' split at h
  all_goals first
    | contradiction
    | (simp only [Option.some.injEq] at h
       subst h
       simp [State.exhaust])

/-- 场面上限是不变量：开始时我方随从不超过 7 个，那么任何动作之后仍不超过 7 个 -/
theorem board_le_maxBoard {s s' : State} {a : Action}
    (hs : s.me.board.length ≤ maxBoard) (h : s.step a = some s') :
    s'.me.board.length ≤ maxBoard := by
  obtain ⟨x, hx, rfl⟩ := State.step_some h
  have hx' : x.me.board.length ≤ maxBoard := by
    cases a with
    | play i t => exact State.play_board_le hs hx
    | attack i d => rw [State.attack_board_length hx]; exact hs
  exact Nat.le_trans (List.length_filter_le ..) hx'

end Hearthstone
