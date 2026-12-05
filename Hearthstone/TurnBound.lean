import Hearthstone.Theorems
import Hearthstone.Solver

/-!
# 一回合内的动作数有上界

定义一个「预算」：

  `budget s = 3 × (手牌数 + 牌库数) + 我方随从剩余的攻击次数之和`

其中一个随从剩余的攻击次数（`Minion.attacksLeft`，定义在 `Frame.lean`）是
「每回合最多攻击次数（风怒为 2，否则为 1）− 本回合已经攻击的次数」；
有召唤失调、又没有冲锋和突袭的随从为 0（不考虑冻结，这样只会让上界更松）。
证明了**每个合法动作都让预算严格减少**（`State.step_budget`）：

* 出牌：这张牌离开手牌（-3）；如果是随从，多一个随从，剩余攻击次数最多 +2（风怒）；
  抽牌只是把牌从牌库移到手牌（或者爆掉），不会增加预算；
* 攻击：攻击者的攻击次数 +1（-1）；伤害、治疗、冻结、吸血、增益都不改变攻击次数；
* 召唤的衍生物有召唤失调、没有冲锋和突袭，剩余攻击次数为 0；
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
      simp only [updateAt, potential]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at hm
      have := ih hm
      simp only [updateAt, potential]
      omega

theorem State.attackOk_attacksLeft {s : State} {m : Minion} {d : Target}
    (h : s.attackOk m d = true) : 0 < m.attacksLeft := by
  unfold State.attackOk at h
  split at h
  · exact Minion.canAttack_attacksLeft (Bool.and_eq_true _ _ ▸ h).1
  · split at h
    · contradiction
    · simp only [Bool.and_eq_true] at h
      exact Minion.canAttack_attacksLeft h.1.1
  · contradiction

/-! ## 预算 -/

/-- 本回合剩余动作数的上界 -/
def State.budget (s : State) : Nat := 3 * s.me.cards + potential s.me.board

/-- 满足框架关系的操作不增加预算 -/
theorem State.Le.budget {s t : State} (h : State.Le s t) : t.budget ≤ s.budget := by
  have := h.me.cards
  have := h.me.pot
  unfold State.budget
  omega

theorem State.summon_budget (s : State) (m : Minion) : (s.summon m).budget ≤ s.budget + 2 := by
  show 3 * s.me.cards + potential (s.me.board ++ [m]) ≤ 3 * s.me.cards + potential s.me.board + 2
  rw [potential_append]
  have := potential_singleton_le m
  omega

theorem State.resolveCard_budget (s : State) (c : Card) (t : Option Target) :
    (s.resolveCard c t).budget ≤ s.budget + 2 := by
  unfold State.resolveCard
  split
  · rename_i e _
    have := ((s.fireEvent_le .friendly .castSpell).trans
      (Effect.apply_le (e.boost s.me.spellDamage) t _)).budget
    omega
  · rename_i spec _
    split
    · exact State.summon_budget s _
    · rename_i e _
      have := (Effect.apply_le e t (s.summon (Minion.ofSpec c.name spec))).budget
      have := State.summon_budget s (Minion.ofSpec c.name spec)
      omega
  · omega

/-- 支付费用、把牌移出手牌，预算恰好减 3 -/
theorem State.spend_budget {s : State} {i : Nat} (hi : i < s.me.hand.length) (c : Card) :
    (s.spend i c).budget + 3 = s.budget := by
  simp only [State.budget, State.spend, Player.cards, List.length_eraseIdx_of_lt hi]
  omega

theorem State.play_budget {s x : State} {i : Nat} {t : Option Target}
    (h : s.play i t = some x) : x.budget < s.budget := by
  obtain ⟨c, hc, -, rfl⟩ := State.play_some h
  have hi : i < s.me.hand.length := (List.getElem?_eq_some_iff.mp hc).1
  have h1 := State.spend_budget hi c
  have h2 := State.resolveCard_budget (s.spend i c) c t
  omega

theorem State.attack_budget {s x : State} {i : Nat} {d : Target}
    (h : s.attack i d = some x) : x.budget < s.budget := by
  obtain ⟨m, hm, hok, rfl⟩ := State.attack_some h
  have key := potential_markAttacked hm (State.attackOk_attacksLeft hok)
  have h1 : (s.markAttacked i).budget + 1 = s.budget := by
    show 3 * s.me.cards + potential (updateAt _ s.me.board i) + 1 =
      3 * s.me.cards + potential s.me.board
    omega
  have h2 : (s.doAttack m i d).budget ≤ (s.markAttacked i).budget :=
    (((s.markAttacked i).fireAt_le .friendly .attacks i).trans (State.combat_le _ _ _ _)).budget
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
    | play i t => exact State.play_budget hx
    | attack i d => exact State.attack_budget hx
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
