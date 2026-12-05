import Hearthstone.Theorems
import Hearthstone.Solver

/-!
# 一回合内的动作数有上界

定义一个「预算」：

  `budget s = 3 × (手牌数 + 牌库数) + 我方随从剩余的攻击次数之和`

其中一个随从剩余的攻击次数是「每回合最多攻击次数（风怒为 2，否则为 1）− 本回合已经攻击的次数」，
不考虑召唤失调和冻结（这样只会让上界更松）。证明了**每个合法动作都让预算严格减少**（`State.step_budget`）：

* 出牌：这张牌离开手牌（-3）；如果是随从，多一个随从，剩余攻击次数最多 +2（风怒）；
  抽牌只是把牌从牌库移到手牌（或者爆掉），不会增加预算；
* 攻击：攻击者的攻击次数 +1（-1）；伤害、治疗、冻结、吸血都不改变攻击次数；
* 死亡结算移除随从；亡语最多让我方抽牌（不增加手牌 + 牌库），不会增加预算。

于是任何合法的动作序列长度都不超过 `budget s`（`State.run_length_le`）。
把搜索深度取成 `budget s`，搜索器就从「N 步之内有没有斩杀」变成了
「**这回合到底有没有斩杀**」的判定程序（`State.hasLethal_iff`）。
-/

namespace Hearthstone

/-! ## 剩余的攻击次数 -/

/-- 一个随从本回合最多还能攻击几次（上界：不考虑召唤失调和冻结） -/
def Minion.attacksLeft (m : Minion) : Nat := m.maxAttacks - m.attacks

theorem Minion.attacksLeft_le (m : Minion) : m.attacksLeft ≤ 2 := by
  unfold Minion.attacksLeft Minion.maxAttacks
  split <;> omega

/-- 场上所有随从剩余的攻击次数之和 -/
def potential : List Minion → Nat
  | [] => 0
  | m :: ms => m.attacksLeft + potential ms

theorem potential_append (l₁ l₂ : List Minion) :
    potential (l₁ ++ l₂) = potential l₁ + potential l₂ := by
  induction l₁ with
  | nil => simp only [potential, List.nil_append]; omega
  | cons m ms ih => simp only [potential, List.cons_append, ih]; omega

theorem potential_singleton_le (m : Minion) : potential [m] ≤ 2 := by
  have := m.attacksLeft_le
  simp only [potential]
  omega

theorem potential_filter_le (p : Minion → Bool) (l : List Minion) :
    potential (l.filter p) ≤ potential l := by
  induction l with
  | nil => simp [potential]
  | cons m ms ih =>
    rw [List.filter_cons]
    split
    · simp only [potential]; omega
    · simp only [potential]; omega

/-- 只要不改变剩余攻击次数，修改某个随从不改变总数 -/
theorem potential_updateAt (f : Minion → Minion) (hf : ∀ m, (f m).attacksLeft = m.attacksLeft)
    (l : List Minion) (i : Nat) : potential (updateAt f l i) = potential l := by
  induction l generalizing i with
  | nil => rfl
  | cons m ms ih =>
    cases i with
    | zero => simp only [updateAt, potential, hf]
    | succ i => simp only [updateAt, potential, ih]

theorem potential_map (f : Minion → Minion) (hf : ∀ m, (f m).attacksLeft = m.attacksLeft)
    (l : List Minion) : potential (l.map f) = potential l := by
  induction l with
  | nil => rfl
  | cons m ms ih => simp only [List.map_cons, potential, hf, ih]

/-- 一个还能攻击的随从攻击一次，剩余攻击次数之和恰好减一 -/
theorem potential_markAttacked {l : List Minion} {i : Nat} {m : Minion}
    (hm : l[i]? = some m) (hlt : m.attacks < m.maxAttacks) :
    potential (updateAt (fun m : Minion => { m with attacks := m.attacks + 1, stealth := false })
      l i) + 1 = potential l := by
  induction l generalizing i with
  | nil => simp at hm
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
      subst hm
      simp only [updateAt, potential, Minion.attacksLeft, Minion.maxAttacks] at hlt ⊢
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at hm
      have := ih hm
      simp only [updateAt, potential]
      omega

/-! 伤害、治疗、增益、冻结、战斗都不改变攻击次数 -/

@[simp] theorem Minion.takeDamage_attacksLeft (m : Minion) (n : Nat) :
    (m.takeDamage n).attacksLeft = m.attacksLeft := by
  unfold Minion.takeDamage
  split
  · rfl
  · split <;> rfl

@[simp] theorem Minion.strike_attacksLeft (m : Minion) (n : Nat) (p : Bool) :
    (m.strike n p).attacksLeft = m.attacksLeft := by
  unfold Minion.strike
  split
  · rfl
  · split <;> rfl

@[simp] theorem Hit.onMinion_attacksLeft (x : Hit) (m : Minion) :
    (x.onMinion m).attacksLeft = m.attacksLeft := by
  cases x with
  | damage n => exact Minion.takeDamage_attacksLeft m n
  | _ => rfl

@[simp] theorem Hit.onMinionAll_attacksLeft (hits : List Hit) :
    ∀ m : Minion, (Hit.onMinionAll hits m).attacksLeft = m.attacksLeft := by
  induction hits with
  | nil => intro m; rfl
  | cons x xs ih =>
    intro m
    simp only [Hit.onMinionAll, List.foldl_cons] at ih ⊢
    rw [ih]
    exact Hit.onMinion_attacksLeft x m

/-! ## 手牌 + 牌库 -/

/-- 手牌数 + 牌库数 -/
def Player.cards (p : Player) : Nat := p.hand.length + p.deck.length

theorem Player.drawOne_cards (p : Player) : p.drawOne.cards ≤ p.cards := by
  unfold Player.drawOne
  cases hd : p.deck with
  | nil => simp [Player.cards]
  | cons c rest =>
    simp only [Player.cards, hd]
    split <;> simp <;> omega

theorem Player.drawN_cards (p : Player) (n : Nat) : (p.drawN n).cards ≤ p.cards := by
  induction n generalizing p with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (ih p.drawOne) (Player.drawOne_cards p)

/-! ## 效果对预算的影响 -/

@[simp] theorem Player.hitAll_cards (p : Player) (a b : Bool) (hits : List Hit) :
    (p.hitAll a b hits).cards = p.cards := rfl

@[simp] theorem Player.hitAll_potential (p : Player) (a b : Bool) (hits : List Hit) :
    potential (p.hitAll a b hits).board = potential p.board := by
  cases b
  · rfl
  · exact potential_map _ (Hit.onMinionAll_attacksLeft hits) _

@[simp] theorem State.hitTarget_me_cards (s : State) (t : Target) (hits : List Hit) :
    (s.hitTarget t hits).me.cards = s.me.cards := by
  cases t with
  | hero side => cases side <;> rfl
  | minion side i => cases side <;> rfl

@[simp] theorem State.hitTarget_opp_cards (s : State) (t : Target) (hits : List Hit) :
    (s.hitTarget t hits).opp.cards = s.opp.cards := by
  cases t with
  | hero side => cases side <;> rfl
  | minion side i => cases side <;> rfl

@[simp] theorem State.hitTarget_me_potential (s : State) (t : Target) (hits : List Hit) :
    potential (s.hitTarget t hits).me.board = potential s.me.board := by
  cases t with
  | hero side => cases side <;> rfl
  | minion side i =>
    cases side
    · exact potential_updateAt _ (Hit.onMinionAll_attacksLeft hits) _ _
    · rfl

@[simp] theorem State.hitTarget_opp_potential (s : State) (t : Target) (hits : List Hit) :
    potential (s.hitTarget t hits).opp.board = potential s.opp.board := by
  cases t with
  | hero side => cases side <;> rfl
  | minion side i =>
    cases side
    · rfl
    · exact potential_updateAt _ (Hit.onMinionAll_attacksLeft hits) _ _

theorem Effect.apply_cards (e : Effect) :
    ∀ (t : Option Target) (s : State), (e.apply t s).me.cards ≤ s.me.cards := by
  induction e with
  | target sc hits => intro t s; cases t <;> simp [Effect.apply]
  | all g hits => intro t s; simp [Effect.apply]
  | draw n => intro t s; exact Player.drawN_cards s.me n
  | gainArmor n => intro t s; exact Nat.le_refl _
  | both e₁ e₂ ih₁ ih₂ => intro t s; exact Nat.le_trans (ih₂ _ _) (ih₁ _ _)

theorem Effect.apply_opp_cards (e : Effect) :
    ∀ (t : Option Target) (s : State), (e.apply t s).opp.cards = s.opp.cards := by
  induction e with
  | target sc hits => intro t s; cases t <;> simp [Effect.apply]
  | all g hits => intro t s; simp [Effect.apply]
  | draw n => intro t s; rfl
  | gainArmor n => intro t s; rfl
  | both e₁ e₂ ih₁ ih₂ => intro t s; simp only [Effect.apply]; rw [ih₂, ih₁]

theorem Effect.apply_potential (e : Effect) :
    ∀ (t : Option Target) (s : State),
      potential (e.apply t s).me.board = potential s.me.board := by
  induction e with
  | target sc hits => intro t s; cases t <;> simp [Effect.apply]
  | all g hits => intro t s; simp [Effect.apply]
  | draw n => intro t s; simp [Effect.apply]
  | gainArmor n => intro t s; rfl
  | both e₁ e₂ ih₁ ih₂ => intro t s; simp only [Effect.apply]; rw [ih₂, ih₁]

theorem Effect.apply_opp_potential (e : Effect) :
    ∀ (t : Option Target) (s : State),
      potential (e.apply t s).opp.board = potential s.opp.board := by
  induction e with
  | target sc hits => intro t s; cases t <;> simp [Effect.apply]
  | all g hits => intro t s; simp [Effect.apply]
  | draw n => intro t s; rfl
  | gainArmor n => intro t s; rfl
  | both e₁ e₂ ih₁ ih₂ => intro t s; simp only [Effect.apply]; rw [ih₂, ih₁]

/-! ## 战斗对预算的影响 -/

@[simp] theorem State.dealDamage_me_cards (s : State) (t : Target) (n : Nat) :
    (s.dealDamage t n).me.cards = s.me.cards := by
  cases t with
  | hero side => cases side <;> rfl
  | minion side i => cases side <;> rfl

@[simp] theorem State.dealDamage_me_potential (s : State) (t : Target) (n : Nat) :
    potential (s.dealDamage t n).me.board = potential s.me.board := by
  cases t with
  | hero side => cases side <;> rfl
  | minion side i =>
    cases side
    · exact potential_updateAt _ (fun m => Minion.takeDamage_attacksLeft m n) _ _
    · rfl

@[simp] theorem State.strikeMinion_me_cards (s : State) (side : Side) (i n : Nat) (p : Bool) :
    (s.strikeMinion side i n p).me.cards = s.me.cards := by
  cases side <;> rfl

@[simp] theorem State.strikeMinion_me_potential (s : State) (side : Side) (i n : Nat) (p : Bool) :
    potential (s.strikeMinion side i n p).me.board = potential s.me.board := by
  cases side
  · exact potential_updateAt _ (fun m => Minion.strike_attacksLeft m n p) _ _
  · rfl

@[simp] theorem State.lifesteal_me_cards (s : State) (side : Side) (has : Bool) (n : Nat) :
    (s.lifesteal side has n).me.cards = s.me.cards := by
  cases has <;> cases side <;> rfl

@[simp] theorem State.combat_me_cards (s : State) (m : Minion) (ai : Nat) (d : Target) :
    (s.combat m ai d).me.cards = s.me.cards := by
  cases d with
  | hero side => cases side <;> simp [State.combat]
  | minion side j =>
    cases side
    · simp [State.combat]
    · simp only [State.combat]; split <;> simp

@[simp] theorem State.combat_me_potential (s : State) (m : Minion) (ai : Nat) (d : Target) :
    potential (s.combat m ai d).me.board = potential s.me.board := by
  cases d with
  | hero side => cases side <;> simp [State.combat]
  | minion side j =>
    cases side
    · simp [State.combat]
    · simp only [State.combat]; split <;> simp

/-! ## 预算 -/

/-- 本回合剩余动作数的上界 -/
def State.budget (s : State) : Nat := 3 * s.me.cards + potential s.me.board

theorem State.summon_potential (s : State) (m : Minion) :
    potential (s.summon m).me.board ≤ potential s.me.board + 2 := by
  show potential (s.me.board ++ [m]) ≤ _
  rw [potential_append]
  have := potential_singleton_le m
  omega

theorem State.resolveCard_cards (s : State) (c : Card) (t : Option Target) :
    (s.resolveCard c t).me.cards ≤ s.me.cards := by
  unfold State.resolveCard
  split
  · exact Effect.apply_cards _ _ _
  · split
    · exact Nat.le_refl _
    · exact Effect.apply_cards _ _ _
  · exact Nat.le_refl _

theorem State.resolveCard_potential (s : State) (c : Card) (t : Option Target) :
    potential (s.resolveCard c t).me.board ≤ potential s.me.board + 2 := by
  unfold State.resolveCard
  split
  · rw [Effect.apply_potential]; omega
  · split
    · exact State.summon_potential s _
    · rw [Effect.apply_potential]; exact State.summon_potential s _
  · omega

theorem State.play_budget {s x : State} {i : Nat} {t : Option Target}
    (h : s.play i t = some x) : x.budget < s.budget := by
  obtain ⟨c, hc, -, rfl⟩ := State.play_some h
  have hi : i < s.me.hand.length := (List.getElem?_eq_some_iff.mp hc).1
  have h1 := State.resolveCard_cards (s.spend i c) c t
  have h2 := State.resolveCard_potential (s.spend i c) c t
  have h3 : (s.spend i c).me.cards + 1 = s.me.cards := by
    simp only [State.spend, Player.cards, List.length_eraseIdx_of_lt hi]
    omega
  have h4 : potential (s.spend i c).me.board = potential s.me.board := rfl
  unfold State.budget
  omega

theorem State.attack_cards {s x : State} {i : Nat} {d : Target}
    (h : s.attack i d = some x) : x.me.cards = s.me.cards := by
  obtain ⟨m, -, -, rfl⟩ := State.attack_some h
  simp only [State.combat_me_cards]
  rfl

theorem State.attack_potential {s x : State} {i : Nat} {d : Target}
    (h : s.attack i d = some x) : potential x.me.board + 1 ≤ potential s.me.board := by
  obtain ⟨m, hm, hok, rfl⟩ := State.attack_some h
  have key := potential_markAttacked hm (State.attackOk_lt hok)
  simp only [State.combat_me_potential]
  exact Nat.le_of_eq key

theorem State.attack_budget {s x : State} {i : Nat} {d : Target}
    (h : s.attack i d = some x) : x.budget < s.budget := by
  have h1 := State.attack_cards h
  have h2 := State.attack_potential h
  unfold State.budget
  omega

/-- 亡语不会增加预算：我方的亡语最多抽牌（不增加手牌 + 牌库），敌方的亡语不碰我方的牌 -/
theorem Effect.applyAs_budget (side : Side) (e : Effect) (s : State) :
    (e.applyAs side s).budget ≤ s.budget := by
  cases side
  · have h1 := Effect.apply_cards e none s
    have h2 := Effect.apply_potential e none s
    unfold State.budget
    simp only [Effect.applyAs]
    omega
  · have h1 := Effect.apply_opp_cards e none s.swap
    have h2 := Effect.apply_opp_potential e none s.swap
    unfold State.budget
    simp only [Effect.applyAs]
    exact Nat.le_of_eq (by simp only [State.swap] at h1 h2 ⊢; omega)

/-- 死亡结算（包括亡语连锁）不会增加预算 -/
theorem State.cleanup_budget (x : State) : x.cleanup.budget ≤ x.budget :=
  State.cleanup_le State.budget Effect.applyAs_budget
    (fun s => by
      have h : potential (s.me.board.filter (fun m => decide (0 < m.hp)))
          ≤ potential s.me.board := potential_filter_le _ _
      unfold State.budget
      exact Nat.add_le_add_left h _) x

/-- **每个合法动作都让预算严格减少** -/
theorem State.step_budget {s s' : State} {a : Action} (h : s.step a = some s') :
    s'.budget < s.budget := by
  obtain ⟨x, hx, rfl⟩ := State.step_some h
  have h1 := State.cleanup_budget x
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
