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

/-! ## 框架引理：每个效果只改动它该改动的东西 -/

@[simp] theorem Player.drawOne_mana (p : Player) : p.drawOne.mana = p.mana := by
  unfold Player.drawOne
  split
  · rfl
  · split <;> rfl

@[simp] theorem Player.drawN_mana (p : Player) (n : Nat) : (p.drawN n).mana = p.mana := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [Player.drawN, ih]

@[simp] theorem Player.drawOne_board (p : Player) : p.drawOne.board = p.board := by
  unfold Player.drawOne
  split
  · rfl
  · split <;> rfl

@[simp] theorem Player.drawN_board (p : Player) (n : Nat) : (p.drawN n).board = p.board := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [Player.drawN, ih]

@[simp] theorem State.dealDamage_me_mana (s : State) (t : Target) (n : Nat) :
    (s.dealDamage t n).me.mana = s.me.mana := by
  cases t with
  | hero side => cases side <;> rfl
  | minion side i => cases side <;> rfl

@[simp] theorem State.dealDamage_opp_mana (s : State) (t : Target) (n : Nat) :
    (s.dealDamage t n).opp.mana = s.opp.mana := by
  cases t with
  | hero side => cases side <;> rfl
  | minion side i => cases side <;> rfl

@[simp] theorem State.buffMinion_me_mana (s : State) (t : Target) (a h : Nat) :
    (s.buffMinion t a h).me.mana = s.me.mana := by
  cases t with
  | hero side => rfl
  | minion side i => cases side <;> rfl

@[simp] theorem State.buffMinion_opp_mana (s : State) (t : Target) (a h : Nat) :
    (s.buffMinion t a h).opp.mana = s.opp.mana := by
  cases t with
  | hero side => rfl
  | minion side i => cases side <;> rfl

@[simp] theorem State.dealDamage_me_board_length (s : State) (t : Target) (n : Nat) :
    (s.dealDamage t n).me.board.length = s.me.board.length := by
  cases t with
  | hero side => cases side <;> rfl
  | minion side i =>
    cases side
    · exact updateAt_length _ _ _
    · rfl

@[simp] theorem State.dealDamage_opp_board_length (s : State) (t : Target) (n : Nat) :
    (s.dealDamage t n).opp.board.length = s.opp.board.length := by
  cases t with
  | hero side => cases side <;> rfl
  | minion side i =>
    cases side
    · rfl
    · exact updateAt_length _ _ _

@[simp] theorem State.buffMinion_me_board_length (s : State) (t : Target) (a h : Nat) :
    (s.buffMinion t a h).me.board.length = s.me.board.length := by
  cases t with
  | hero side => rfl
  | minion side i =>
    cases side
    · exact updateAt_length _ _ _
    · rfl

@[simp] theorem State.buffMinion_opp_board_length (s : State) (t : Target) (a h : Nat) :
    (s.buffMinion t a h).opp.board.length = s.opp.board.length := by
  cases t with
  | hero side => rfl
  | minion side i =>
    cases side
    · rfl
    · exact updateAt_length _ _ _

@[simp] theorem Effect.apply_me_mana (e : Effect) (t : Option Target) (s : State) :
    (e.apply t s).me.mana = s.me.mana := by
  cases e with
  | damage n =>
    cases t with
    | none => rfl
    | some t => exact State.dealDamage_me_mana s t n
  | buff a h =>
    cases t with
    | none => rfl
    | some t => exact State.buffMinion_me_mana s t a h
  | draw n => exact Player.drawN_mana s.me n
  | _ => rfl

@[simp] theorem Effect.apply_opp_mana (e : Effect) (t : Option Target) (s : State) :
    (e.apply t s).opp.mana = s.opp.mana := by
  cases e with
  | damage n =>
    cases t with
    | none => rfl
    | some t => exact State.dealDamage_opp_mana s t n
  | buff a h =>
    cases t with
    | none => rfl
    | some t => exact State.buffMinion_opp_mana s t a h
  | _ => rfl

@[simp] theorem Effect.apply_me_board_length (e : Effect) (t : Option Target) (s : State) :
    (e.apply t s).me.board.length = s.me.board.length := by
  cases e with
  | damage n =>
    cases t with
    | none => rfl
    | some t => exact State.dealDamage_me_board_length s t n
  | buff a h =>
    cases t with
    | none => rfl
    | some t => exact State.buffMinion_me_board_length s t a h
  | draw n => simp [Effect.apply]
  | damageAllMinions n => simp [Effect.apply, State.damageAllMinions]
  | _ => rfl

@[simp] theorem Effect.apply_opp_board_length (e : Effect) (t : Option Target) (s : State) :
    (e.apply t s).opp.board.length = s.opp.board.length := by
  cases e with
  | damage n =>
    cases t with
    | none => rfl
    | some t => exact State.dealDamage_opp_board_length s t n
  | buff a h =>
    cases t with
    | none => rfl
    | some t => exact State.buffMinion_opp_board_length s t a h
  | damageEnemyMinions n => simp [Effect.apply, State.damageEnemyMinions]
  | damageAllEnemies n =>
    simp [Effect.apply, State.damageEnemyMinions, State.damageEnemyHero]
  | damageAllMinions n => simp [Effect.apply, State.damageAllMinions]
  | _ => rfl

/-! 亡语以某一方的视角结算：交换视角后，「我方」和「对方」的角色互换。 -/

@[simp] theorem Effect.applyAs_me_mana (side : Side) (e : Effect) (s : State) :
    (e.applyAs side s).me.mana = s.me.mana := by
  cases side
  · exact Effect.apply_me_mana e none s
  · exact Effect.apply_opp_mana e none s.swap

@[simp] theorem Effect.applyAs_me_board_length (side : Side) (e : Effect) (s : State) :
    (e.applyAs side s).me.board.length = s.me.board.length := by
  cases side
  · exact Effect.apply_me_board_length e none s
  · exact Effect.apply_opp_board_length e none s.swap

@[simp] theorem Effect.applyAs_opp_board_length (side : Side) (e : Effect) (s : State) :
    (e.applyAs side s).opp.board.length = s.opp.board.length := by
  cases side
  · exact Effect.apply_opp_board_length e none s
  · exact Effect.apply_me_board_length e none s.swap

/-! ## 死亡结算 -/

/-- 死亡结算的通用引理：如果一个量在「结算一个亡语」时不会增加，
那么整轮死亡结算不会让它超过「刚移除完死亡随从」时的值。 -/
theorem State.fireDeathrattle_le (f : State → Nat)
    (hfire : ∀ side e s, f (Effect.applyAs side e s) ≤ f s)
    (s : State) (side : Side) (m : Minion) : f (s.fireDeathrattle side m) ≤ f s := by
  unfold State.fireDeathrattle
  split
  · exact hfire _ _ _
  · exact Nat.le_refl _

theorem State.fireAll_le (f : State → Nat)
    (hfire : ∀ side e s, f (Effect.applyAs side e s) ≤ f s)
    (side : Side) (l : List Minion) : ∀ s : State, f (s.fireAll side l) ≤ f s := by
  induction l with
  | nil => intro s; exact Nat.le_refl _
  | cons m ms ih =>
    intro s
    exact Nat.le_trans (ih _) (State.fireDeathrattle_le f hfire s side m)

theorem State.deathRound_le_removed (f : State → Nat)
    (hfire : ∀ side e s, f (Effect.applyAs side e s) ≤ f s) (s : State) :
    f s.deathRound ≤ f ⟨s.me.removeDead, s.opp.removeDead⟩ := by
  unfold State.deathRound
  exact Nat.le_trans (State.fireAll_le f hfire _ _ _) (State.fireAll_le f hfire _ _ _)

/-- 一个量如果在「结算一个亡语」和「移除死亡随从」时都不增加，整个死亡结算也不会让它增加 -/
theorem State.cleanup_le (f : State → Nat)
    (hfire : ∀ side e s, f (Effect.applyAs side e s) ≤ f s)
    (hremove : ∀ s : State, f ⟨s.me.removeDead, s.opp.removeDead⟩ ≤ f s) (s : State) :
    f s.cleanup ≤ f s := by
  have hround : ∀ s : State, f s.deathRound ≤ f s := fun s =>
    Nat.le_trans (State.deathRound_le_removed f hfire s) (hremove s)
  have key : ∀ (n : Nat) (s : State), f (s.resolveDeaths n) ≤ f s := by
    intro n
    induction n with
    | zero => intro s; exact Nat.le_refl _
    | succ n ih =>
      intro s
      simp only [State.resolveDeaths]
      split
      · exact Nat.le_trans (ih _) (hround s)
      · exact Nat.le_refl _
  exact key _ s

/-! ### 死亡结算一定会结束 -/

theorem State.applyAs_minionCount (side : Side) (e : Effect) (s : State) :
    (e.applyAs side s).minionCount = s.minionCount := by
  simp [State.minionCount]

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

/-- 亡语不会召唤随从，所以有随从死亡时，每一轮死亡结算都让随从总数严格减少 -/
theorem State.deathRound_count_lt (s : State) (h : s.hasDead = true) :
    s.deathRound.minionCount < s.minionCount :=
  Nat.lt_of_le_of_lt
    (State.deathRound_le_removed State.minionCount
      (fun side e s => Nat.le_of_eq (State.applyAs_minionCount side e s)) s)
    (State.removeDead_count_lt s h)

theorem State.resolveDeaths_noDead :
    ∀ (n : Nat) (s : State), s.minionCount ≤ n → (s.resolveDeaths n).hasDead = false := by
  intro n
  induction n with
  | zero =>
    intro s h
    have h1 : s.me.board = [] :=
      List.eq_nil_of_length_eq_zero (by unfold State.minionCount at h; omega)
    have h2 : s.opp.board = [] :=
      List.eq_nil_of_length_eq_zero (by unfold State.minionCount at h; omega)
    simp [State.resolveDeaths, State.hasDead, h1, h2]
  | succ n ih =>
    intro s h
    simp only [State.resolveDeaths]
    split
    · next hd =>
      exact ih _ (by have := State.deathRound_count_lt s hd; omega)
    · next hd => simpa using hd

/-- **死亡结算一定会结束**：轮数取随从总数就足够，结束后场上不再有死亡随从 -/
theorem State.cleanup_noDead (s : State) : s.cleanup.hasDead = false :=
  State.resolveDeaths_noDead _ s (Nat.le_refl _)

theorem State.alive_of_noDead {s : State} (h : s.hasDead = false) :
    (∀ m ∈ s.me.board, 0 < m.hp) ∧ (∀ m ∈ s.opp.board, 0 < m.hp) := by
  simp [State.hasDead, Minion.isDead] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨fun m hm => by have := h1 m hm; omega, fun m hm => by have := h2 m hm; omega⟩

/-- 任何动作结算完之后（包括所有亡语连锁），场上都不会留下生命值为 0 的随从 -/
theorem step_no_dead {s s' : State} {a : Action} (h : s.step a = some s') :
    (∀ m ∈ s'.me.board, 0 < m.hp) ∧ (∀ m ∈ s'.opp.board, 0 < m.hp) := by
  obtain ⟨x, -, rfl⟩ := State.step_some h
  exact State.alive_of_noDead (State.cleanup_noDead x)

theorem State.cleanup_me_mana (x : State) : x.cleanup.me.mana ≤ x.me.mana :=
  State.cleanup_le (fun s => s.me.mana)
    (fun side e s => Nat.le_of_eq (Effect.applyAs_me_mana side e s))
    (fun _ => Nat.le_refl _) x

theorem State.cleanup_me_board_length (x : State) :
    x.cleanup.me.board.length ≤ x.me.board.length :=
  State.cleanup_le (fun s => s.me.board.length)
    (fun side e s => Nat.le_of_eq (Effect.applyAs_me_board_length side e s))
    (fun _ => List.length_filter_le ..) x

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

@[simp] theorem State.resolveCard_me_mana (s : State) (c : Card) (t : Option Target) :
    (s.resolveCard c t).me.mana = s.me.mana := by
  unfold State.resolveCard
  split
  · exact Effect.apply_me_mana _ _ _
  · split
    · rfl
    · exact Effect.apply_me_mana _ _ _
  · rfl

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
  refine Nat.le_trans (State.cleanup_me_mana x) ?_
  cases a with
  | play i t => exact State.play_mana hx
  | attack i d => exact Nat.le_of_eq (State.attack_mana hx)

/-! ## 场面上限：我方随从永远不超过 7 个 -/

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
  | randomSpell r =>
    simp [State.canPlay, hk] at hp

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
  exact Nat.le_trans (State.cleanup_me_board_length x) hx'

end Hearthstone
