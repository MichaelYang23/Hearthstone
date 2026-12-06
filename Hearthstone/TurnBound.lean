import Hearthstone.Theorems
import Hearthstone.Solver

/-!
# 一回合内的动作数有上界

定义一个「预算」：

  `budget s = 5 × (手牌数 + 牌库数) + 我方随从还能带来的攻击次数之和 + 英雄剩余的行动`

（手牌和牌库里会发现的牌算 2 张，见 `Card.weight`：打出它少了 2 张，发现又多出 1 张。）

其中一个随从还能带来的攻击次数（`Minion.pot`，定义在 `Frame.lean`）是它本回合剩余的攻击次数
（「每回合最多攻击次数（风怒为 2，否则为 1）− 本回合已经攻击的次数」；
有召唤失调、又没有冲锋和突袭的随从为 0；不考虑冻结，这样只会让上界更松），
有复生时再加 2（复生回来的随从可能有冲锋和风怒）；
英雄剩余的行动（`Player.heroBudget`）是「2 − 英雄本回合攻击的次数」加上「英雄技能还没用过时的 1」。
证明了**每个合法动作都让预算严格减少**（`State.step_budget`）：

* 出牌：这张牌离开手牌（至少 -5）；如果是随从，多一个随从，最多 +4（风怒 + 复生）；
  抽牌只是把牌从牌库移到手牌（或者爆掉），不会增加预算；
* 攻击：攻击者的攻击次数 +1（-1）；伤害、治疗、冻结、吸血、增益都不改变攻击次数；
* 英雄攻击：英雄的攻击次数 +1（-1）；英雄技能：用掉了（-1）；装备武器不改变预算；
* 召唤的衍生物有召唤失调、没有冲锋和突袭，剩余攻击次数为 0；
* 复生回来的随从用掉了复生（-2），自己最多带来 2 次攻击；
* 触发器、亡语、死亡结算都满足 `Frame.lean` 的框架关系，不会增加预算。

于是任何合法的动作序列长度都不超过 `budget s`（`State.run_length_le`）。
把搜索深度取成 `budget s`，搜索器就从「N 步之内有没有斩杀」变成了
「**这回合到底有没有斩杀**」的判定程序（`State.hasLethal_iff`）。
-/

namespace Hearthstone

/-! ## 攻击让剩余攻击次数减一 -/

/-- 能攻击的随从攻击一次，它剩余的攻击次数恰好减一 -/
theorem Minion.markAttacked_attacksLeft (m : Minion) (h : 0 < m.attacksLeft) :
    ({ m with attacks := m.attacks + 1, stealth := false } : Minion).attacksLeft + 1 = m.attacksLeft := by
  unfold Minion.attacksLeft at h ⊢
  show (if m.sick && !m.charge && !m.rush then 0 else m.maxAttacks - (m.attacks + 1)) + 1 =
    (if m.sick && !m.charge && !m.rush then 0 else m.maxAttacks - m.attacks)
  split at h
  · omega
  · rename_i hc
    rw [ite_eq_right hc, ite_eq_right hc]
    omega

/-- 一个还能攻击的随从攻击一次，剩余攻击次数之和恰好减一 -/
theorem potential_markAttacked {l : List Minion} {i : Nat} {m : Minion}
    (hm : l[i]? = some m) (hlt : 0 < m.attacksLeft) :
    potential (updateAt (fun m : Minion => { m with attacks := m.attacks + 1, stealth := false })
      l i) + 1 = potential l := by
  induction l generalizing i with
  | nil => simp at hm
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
      subst hm
      have := Minion.markAttacked_attacksLeft x hlt
      simp only [updateAt, potential, List.map_cons, List.sum_cons, Minion.pot] at this ⊢
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at hm
      have := ih hm
      simp only [updateAt, potential, List.map_cons, List.sum_cons] at this ⊢
      omega

theorem State.attackOk_attacksLeft {s : State} {m : Minion} {d : Target}
    (h : s.attackOk m d = true) : 0 < m.attacksLeft := by
  obtain ⟨b, hb⟩ := State.targetOk_can h
  exact Minion.canAttack_attacksLeft hb

/-! ## 预算 -/

/-- 本回合剩余动作数的上界 -/
def State.budget (s : State) : Nat := 5 * s.me.cards + potential s.me.board + s.me.heroBudget

/-- 满足框架关系的操作不增加预算 -/
theorem State.Le.budget {s t : State} (h : State.Le s t) : t.budget ≤ s.budget := by
  have := h.me.cards
  have := h.me.pot
  have := h.me.hb
  unfold State.budget
  omega

theorem State.summonAt_budget (s : State) (p : Nat) (m : Minion) : (s.summonAt p m).budget ≤ s.budget + 4 := by
  show 5 * s.me.cards + potential (s.me.board.take p ++ m :: s.me.board.drop p) + s.me.heroBudget ≤
    5 * s.me.cards + potential s.me.board + s.me.heroBudget + 4
  have h1 : potential (s.me.board.take p ++ m :: s.me.board.drop p) = potential s.me.board + m.pot :=
    sum_map_insert _ _ _ _
  have := m.pot_le
  omega

theorem State.resolveCard_budget (s : State) (name : String) (k : CardKind) (t : Option Target) (ov p : Nat) :
    (s.resolveCard name k t ov p).budget ≤ s.budget + 4 := by
  have h := (s.resolveCard_le name k t ov p).budget
  cases k with
  | minion spec =>
    have := State.summonAt_budget s p (Minion.ofSpec name spec)
    simp only at h
    omega
  | _ => simp only at h; omega

theorem Card.weight_pos (c : Card) : 1 ≤ c.weight := by
  unfold Card.weight; split <;> omega

/-- 支付费用、把牌移出手牌，预算恰好减「5 × 这张牌的分量」 -/
theorem State.spend_budget {s : State} {i : Nat} {c : Card} (hc : s.me.hand[i]? = some c) :
    (s.spend i c).budget + 5 * c.weight = s.budget := by
  have := weight_eraseIdx hc
  show 5 * (((s.me.hand.eraseIdx i).map Card.weight).sum + (s.me.deck.map Card.weight).sum) +
      potential s.me.board + s.me.heroBudget + 5 * c.weight =
    5 * ((s.me.hand.map Card.weight).sum + (s.me.deck.map Card.weight).sum) + potential s.me.board +
      s.me.heroBudget
  omega

theorem State.play_budget {s x : State} {i : Nat} {t : Option Target} {ch : Bool} {sl : Option Nat}
    (h : s.play i t ch sl = some x) : x.budget < s.budget := by
  obtain ⟨c, hc, -, -, hx⟩ := State.play_some h
  rw [hx]
  have h1 := State.spend_budget hc
  have h2 := State.resolveCard_budget (s.spend i c) c.name (s.kindOf c ch) t c.overload (s.slotPos sl)
  have h3 := (State.afterPlay_le ((s.spend i c).resolveCard c.name (s.kindOf c ch) t c.overload
    (s.slotPos sl))).budget
  have := c.weight_pos
  omega

theorem State.attack_budget {s x : State} {i : Nat} {d : Target}
    (h : s.attack i d = some x) : x.budget < s.budget := by
  obtain ⟨m, hm, hok, hx⟩ := State.attack_some h
  rw [hx]
  have key := potential_markAttacked hm
    ((Player.boosted_attacksLeft s.me i m) ▸ State.attackOk_attacksLeft hok)
  have h1 : (s.markAttacked i).budget + 1 = s.budget := by
    show 5 * s.me.cards + potential (updateAt _ s.me.board i) + s.me.heroBudget + 1 =
      5 * s.me.cards + potential s.me.board + s.me.heroBudget
    omega
  have h2 : (s.doAttack m i d).budget ≤ (s.markAttacked i).budget := (s.doAttack_le_marked m i d).budget
  omega

theorem State.heroAttack_budget {s x : State} {d : Target} (h : s.heroAttack d = some x) :
    x.budget < s.budget := by
  have hle := (State.heroAttack_le h).budget
  obtain ⟨hok, -⟩ := State.heroAttack_some h
  obtain ⟨b, hb⟩ := State.targetOk_can hok
  have hlt : s.me.heroAttacks < 2 := by
    simp only [Player.heroCanAttack, Bool.and_eq_true, decide_eq_true_eq] at hb
    have := hb.2
    unfold Player.heroMaxAttacks at this
    split at this <;> omega
  have : s.markHeroAttacked.budget + 1 = s.budget := by
    show 5 * s.me.cards + potential s.me.board +
        ((2 - (s.me.heroAttacks + 1)) + (if s.me.heroPowerUsed then 0 else 1)) + 1 =
      5 * s.me.cards + potential s.me.board + ((2 - s.me.heroAttacks) + (if s.me.heroPowerUsed then 0 else 1))
    omega
  omega

theorem State.heroPower_budget {s x : State} {t : Option Target} (h : s.heroPower t = some x) :
    x.budget < s.budget := by
  obtain ⟨hp, -, hok, rfl⟩ := State.heroPower_some h
  have hu : s.me.heroPowerUsed = false := by
    simp only [State.heroPowerOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
    exact hok.1.1
  let s₁ : State := { s with me := { s.me.pay hp.cost with heroPowerUsed := true } }
  have h₂ : State.Le s₁ (s.useHeroPower hp t) := by
    unfold State.useHeroPower
    refine State.Le.trans ?_ (Effect.applyOpt_le _ _ _)
    split
    · exact s₁.equip_le _
    · exact State.Le.refl _
  have h₁ : s₁.budget + 1 = s.budget := by
    show 5 * s.me.cards + potential s.me.board + ((2 - s.me.heroAttacks) + (if true = true then 0 else 1)) + 1 =
      5 * s.me.cards + potential s.me.board + ((2 - s.me.heroAttacks) + (if s.me.heroPowerUsed = true then 0 else 1))
    simp [hu] <;> omega
  have := h₂.budget
  omega

/-- 结算受伤触发器和死亡（包括亡语连锁）不会增加预算 -/
theorem State.settle_budget (x : State) : x.settle.budget ≤ x.budget := (State.settle_le x).budget

/-- **每个合法动作都让预算严格减少** -/
theorem State.step_budget {s s' : State} {a : Action} (h : s.step a = some s') :
    s'.budget < s.budget := by
  obtain ⟨x, hx, rfl⟩ := State.step_some h
  have h1 := State.settle_budget x
  have h2 : x.budget < s.budget := by
    cases a with
    | play i t c sl => exact State.play_budget hx
    | attack i d => exact State.attack_budget hx
    | heroAttack d => exact State.heroAttack_budget hx
    | heroPower t => exact State.heroPower_budget hx
  omega

/-- 任何合法的动作序列，长度都不超过预算 -/
theorem State.run_length_le (as : List Action) :
    ∀ (s s' : State), s.run as = some s' → as.length ≤ s.budget := by
  induction as with
  | nil => intro s s' _; exact Nat.zero_le _
  | cons a as ih =>
    intro s s' h
    cases hs : s.step a with
    | none => simp [State.run, hs] at h
    | some s'' =>
      simp only [State.run, hs] at h
      have h1 := ih s'' s' h
      have h2 := State.step_budget hs
      simp only [List.length_cons]
      omega

theorem State.isLethal_length_le {s : State} {as : List Action}
    (h : s.isLethal as = true) : as.length ≤ s.budget := by
  unfold State.isLethal at h
  cases hr : s.run as with
  | none => simp [hr] at h
  | some s' => exact State.run_length_le as s s' hr

/-! ## 本回合有没有斩杀：一个判定程序 -/

/-- 本回合是否存在斩杀（搜索深度取预算） -/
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

end Hearthstone
