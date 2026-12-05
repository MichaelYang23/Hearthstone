import Hearthstone.Theorems
import Hearthstone.Solver

/-!
# 一回合内的动作数有上界

定义一个「预算」：

  `budget s = 2 × (手牌数 + 牌库数) + 能攻击的随从数`

并证明**每个合法动作都让预算严格减少**（`State.step_budget`）：

* 出牌：这张牌离开手牌（-2）；如果是冲锋随从，多一个能攻击的随从（+1）；
  抽牌只是把牌从牌库移到手牌（或者爆掉），不会增加预算；
* 攻击：攻击者从「能攻击」变成「已攻击」（-1）；
* 死亡结算移除随从；亡语最多让我方抽牌（不增加手牌 + 牌库），不会增加预算。

于是任何合法的动作序列长度都不超过 `budget s`（`State.run_length_le`）。
把搜索深度取成 `budget s`，搜索器就从「N 步之内有没有斩杀」变成了
「**这回合到底有没有斩杀**」的判定程序（`State.hasLethal_iff`）。
-/

namespace Hearthstone

/-! ## 能攻击的随从数 -/

/-- 场上能攻击（没有疲劳）的随从数 -/
def readyCount : List Minion → Nat
  | [] => 0
  | m :: ms => (if m.exhausted then 0 else 1) + readyCount ms

theorem readyCount_append (l₁ l₂ : List Minion) :
    readyCount (l₁ ++ l₂) = readyCount l₁ + readyCount l₂ := by
  induction l₁ with
  | nil => simp only [readyCount, List.nil_append]; omega
  | cons m ms ih => simp only [readyCount, List.cons_append, ih]; omega

theorem readyCount_singleton_le (m : Minion) : readyCount [m] ≤ 1 := by
  simp only [readyCount]
  split <;> omega

theorem readyCount_filter_le (p : Minion → Bool) (l : List Minion) :
    readyCount (l.filter p) ≤ readyCount l := by
  induction l with
  | nil => simp [readyCount]
  | cons m ms ih =>
    rw [List.filter_cons]
    split
    · simp only [readyCount]; omega
    · simp only [readyCount]; omega

/-- 只要不改变「是否疲劳」，修改某个随从不改变能攻击的随从数 -/
theorem readyCount_updateAt (f : Minion → Minion) (hf : ∀ m, (f m).exhausted = m.exhausted)
    (l : List Minion) (i : Nat) : readyCount (updateAt f l i) = readyCount l := by
  induction l generalizing i with
  | nil => rfl
  | cons m ms ih =>
    cases i with
    | zero => simp only [updateAt, readyCount, hf]
    | succ i => simp only [updateAt, readyCount, ih]

theorem readyCount_map (f : Minion → Minion) (hf : ∀ m, (f m).exhausted = m.exhausted)
    (l : List Minion) : readyCount (l.map f) = readyCount l := by
  induction l with
  | nil => rfl
  | cons m ms ih => simp only [List.map_cons, readyCount, hf, ih]

/-- 让一个原本能攻击的随从进入疲劳，能攻击的随从数恰好减一 -/
theorem readyCount_exhaust {l : List Minion} {i : Nat} {m : Minion}
    (hm : l[i]? = some m) (hex : m.exhausted = false) :
    readyCount (updateAt (fun m : Minion => { m with exhausted := true }) l i) + 1
      = readyCount l := by
  induction l generalizing i with
  | nil => simp at hm
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
      subst hm
      simp [updateAt, readyCount, hex] <;> omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at hm
      have := ih hm
      simp only [updateAt, readyCount]
      omega

@[simp] theorem Minion.takeDamage_exhausted (m : Minion) (n : Nat) :
    (m.takeDamage n).exhausted = m.exhausted := by
  unfold Minion.takeDamage
  split
  · rfl
  · split <;> rfl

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

@[simp] theorem State.dealDamage_me_cards (s : State) (t : Target) (n : Nat) :
    (s.dealDamage t n).me.cards = s.me.cards := by
  cases t with
  | hero side => cases side <;> rfl
  | minion side i => cases side <;> rfl

@[simp] theorem State.dealDamage_readyCount (s : State) (t : Target) (n : Nat) :
    readyCount (s.dealDamage t n).me.board = readyCount s.me.board := by
  cases t with
  | hero side => cases side <;> rfl
  | minion side i =>
    cases side
    · exact readyCount_updateAt _ (fun m => Minion.takeDamage_exhausted m n) _ _
    · rfl

theorem State.buffMinion_me_cards (s : State) (t : Target) (a h : Nat) :
    (s.buffMinion t a h).me.cards = s.me.cards := by
  cases t with
  | hero side => rfl
  | minion side i => cases side <;> rfl

theorem State.buffMinion_readyCount (s : State) (t : Target) (a h : Nat) :
    readyCount (s.buffMinion t a h).me.board = readyCount s.me.board := by
  cases t with
  | hero side => rfl
  | minion side i =>
    cases side
    · exact readyCount_updateAt (fun m : Minion => m.buff a h) (fun _ => rfl) _ _
    · rfl

theorem State.dealDamage_opp_cards (s : State) (t : Target) (n : Nat) :
    (s.dealDamage t n).opp.cards = s.opp.cards := by
  cases t with
  | hero side => cases side <;> rfl
  | minion side i => cases side <;> rfl

theorem State.dealDamage_opp_readyCount (s : State) (t : Target) (n : Nat) :
    readyCount (s.dealDamage t n).opp.board = readyCount s.opp.board := by
  cases t with
  | hero side => cases side <;> rfl
  | minion side i =>
    cases side
    · rfl
    · exact readyCount_updateAt _ (fun m => Minion.takeDamage_exhausted m n) _ _

theorem State.buffMinion_opp_cards (s : State) (t : Target) (a h : Nat) :
    (s.buffMinion t a h).opp.cards = s.opp.cards := by
  cases t with
  | hero side => rfl
  | minion side i => cases side <;> rfl

theorem State.buffMinion_opp_readyCount (s : State) (t : Target) (a h : Nat) :
    readyCount (s.buffMinion t a h).opp.board = readyCount s.opp.board := by
  cases t with
  | hero side => rfl
  | minion side i =>
    cases side
    · rfl
    · exact readyCount_updateAt (fun m : Minion => m.buff a h) (fun _ => rfl) _ _

theorem Effect.apply_cards (e : Effect) (t : Option Target) (s : State) :
    (e.apply t s).me.cards ≤ s.me.cards := by
  cases e with
  | damage n =>
    cases t with
    | none => exact Nat.le_refl _
    | some t => exact Nat.le_of_eq (State.dealDamage_me_cards s t n)
  | buff a h =>
    cases t with
    | none => exact Nat.le_refl _
    | some t => exact Nat.le_of_eq (State.buffMinion_me_cards s t a h)
  | draw n => exact Player.drawN_cards s.me n
  | _ => exact Nat.le_refl _

theorem Effect.apply_opp_cards (e : Effect) (t : Option Target) (s : State) :
    (e.apply t s).opp.cards = s.opp.cards := by
  cases e with
  | damage n =>
    cases t with
    | none => rfl
    | some t => exact State.dealDamage_opp_cards s t n
  | buff a h =>
    cases t with
    | none => rfl
    | some t => exact State.buffMinion_opp_cards s t a h
  | _ => rfl

theorem Effect.apply_readyCount (e : Effect) (t : Option Target) (s : State) :
    readyCount (e.apply t s).me.board = readyCount s.me.board := by
  cases e with
  | damage n =>
    cases t with
    | none => rfl
    | some t => exact State.dealDamage_readyCount s t n
  | buff a h =>
    cases t with
    | none => rfl
    | some t => exact State.buffMinion_readyCount s t a h
  | draw n => simp [Effect.apply]
  | damageAllMinions n =>
    exact readyCount_map _ (fun m => Minion.takeDamage_exhausted m n) _
  | _ => rfl

theorem Effect.apply_opp_readyCount (e : Effect) (t : Option Target) (s : State) :
    readyCount (e.apply t s).opp.board = readyCount s.opp.board := by
  cases e with
  | damage n =>
    cases t with
    | none => rfl
    | some t => exact State.dealDamage_opp_readyCount s t n
  | buff a h =>
    cases t with
    | none => rfl
    | some t => exact State.buffMinion_opp_readyCount s t a h
  | damageEnemyMinions n =>
    exact readyCount_map _ (fun m => Minion.takeDamage_exhausted m n) _
  | damageAllEnemies n =>
    exact readyCount_map _ (fun m => Minion.takeDamage_exhausted m n) _
  | damageAllMinions n =>
    exact readyCount_map _ (fun m => Minion.takeDamage_exhausted m n) _
  | _ => rfl

/-! ## 预算 -/

/-- 本回合剩余动作数的上界 -/
def State.budget (s : State) : Nat := 2 * s.me.cards + readyCount s.me.board

theorem State.summon_readyCount (s : State) (m : Minion) :
    readyCount (s.summon m).me.board ≤ readyCount s.me.board + 1 := by
  show readyCount (s.me.board ++ [m]) ≤ _
  rw [readyCount_append]
  have := readyCount_singleton_le m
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

theorem State.resolveCard_readyCount (s : State) (c : Card) (t : Option Target) :
    readyCount (s.resolveCard c t).me.board ≤ readyCount s.me.board + 1 := by
  unfold State.resolveCard
  split
  · rw [Effect.apply_readyCount]; omega
  · split
    · exact State.summon_readyCount s _
    · rw [Effect.apply_readyCount]; exact State.summon_readyCount s _
  · omega

theorem State.play_budget {s x : State} {i : Nat} {t : Option Target}
    (h : s.play i t = some x) : x.budget < s.budget := by
  obtain ⟨c, hc, -, rfl⟩ := State.play_some h
  have hi : i < s.me.hand.length := (List.getElem?_eq_some_iff.mp hc).1
  have h1 := State.resolveCard_cards (s.spend i c) c t
  have h2 := State.resolveCard_readyCount (s.spend i c) c t
  have h3 : (s.spend i c).me.cards + 1 = s.me.cards := by
    simp only [State.spend, Player.cards, List.length_eraseIdx_of_lt hi]
    omega
  have h4 : readyCount (s.spend i c).me.board = readyCount s.me.board := rfl
  unfold State.budget
  omega

theorem State.attack_cards {s x : State} {i : Nat} {d : Target}
    (h : s.attack i d = some x) : x.me.cards = s.me.cards := by
  unfold State.attack at h
  repeat' split at h
  all_goals first
    | contradiction
    | (simp only [Option.some.injEq] at h
       subst h
       simp only [State.dealDamage_me_cards]
       rfl)

theorem State.attack_readyCount {s x : State} {i : Nat} {d : Target}
    (h : s.attack i d = some x) : readyCount x.me.board + 1 ≤ readyCount s.me.board := by
  unfold State.attack at h
  cases hm : s.me.board[i]? with
  | none => simp [hm] at h
  | some m =>
    cases hex : m.exhausted with
    | true => simp [hm, hex] at h
    | false =>
      have key : readyCount (s.exhaust i).me.board + 1 = readyCount s.me.board :=
        readyCount_exhaust hm hex
      simp only [hm] at h
      repeat' split at h
      all_goals first
        | contradiction
        | (simp only [Option.some.injEq] at h
           subst h
           simp only [State.dealDamage_readyCount]
           omega)

theorem State.attack_budget {s x : State} {i : Nat} {d : Target}
    (h : s.attack i d = some x) : x.budget < s.budget := by
  have h1 := State.attack_cards h
  have h2 := State.attack_readyCount h
  unfold State.budget
  omega

/-- 亡语不会增加预算：我方的亡语最多抽牌（不增加手牌 + 牌库），敌方的亡语不碰我方的牌 -/
theorem Effect.applyAs_budget (side : Side) (e : Effect) (s : State) :
    (e.applyAs side s).budget ≤ s.budget := by
  cases side
  · have h1 := Effect.apply_cards e none s
    have h2 := Effect.apply_readyCount e none s
    unfold State.budget
    simp only [Effect.applyAs]
    omega
  · have h1 := Effect.apply_opp_cards e none s.swap
    have h2 := Effect.apply_opp_readyCount e none s.swap
    unfold State.budget
    simp only [Effect.applyAs]
    exact Nat.le_of_eq (by simp only [State.swap] at h1 h2 ⊢; omega)

/-- 死亡结算（包括亡语连锁）不会增加预算 -/
theorem State.cleanup_budget (x : State) : x.cleanup.budget ≤ x.budget :=
  State.cleanup_le State.budget Effect.applyAs_budget
    (fun s => by
      have h : readyCount (s.me.board.filter (fun m => decide (0 < m.hp)))
          ≤ readyCount s.me.board := readyCount_filter_le _ _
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
