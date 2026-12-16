import Std.Data.HashSet
import Hearthstone.TurnBound

/-!
# 完整的斩杀判定，带记忆

对局的 AI 一直用的是 `Sim.lean` 的 `findLethalAI`：对手的生命加护甲不超过 20 时才找，最多 4 步、最多试 3000 个局面，
只用打敌方英雄、不指定目标、或者打敌方嘲讽随从的动作。它找到的一定是斩杀，但会漏看。

`Solver.lean` 的 `findLethal`（搜索深度取 `State.budget` 时就是 `TurnBound.lean` 的 `State.hasLethal`）
证明了可靠和完备，可是它不记忆：同一个局面从不同的顺序走到，要重新搜一遍（三个随从依次攻击英雄就有 6 种顺序），
在对局的局面上太慢。这里加一个记忆：搜完、确定没有斩杀的局面记下来，再走到时直接跳过（`memoLethal`）。
最多试 `cap` 个局面；试完还没有结论就返回「不知道」。

证明了（本文件最后）：

* **可靠**（`exactLethal_found`）：说找到了斩杀，这串动作就是斩杀；
* **完备**（`exactLethal_none`）：说没有斩杀，这回合就无论怎么打都斩杀不了；
  也就是和 `State.hasLethal` 的结论一样（`exactLethal_found_hasLethal`、`exactLethal_none_hasLethal`）。
  只有试满 `cap` 个局面时才会说「不知道」。
-/

-- 搜索时用哈希判断两个局面是否相同（以前在 `Sim.lean` 里，挪到这里，哈希值不变）
deriving instance Hashable for Hearthstone.Side, Hearthstone.Target, Hearthstone.Tribe, Hearthstone.Cond,
  Hearthstone.Scope, Hearthstone.Group, Hearthstone.Hit, Hearthstone.Token
deriving instance Hashable for Hearthstone.Effect
deriving instance Hashable for Hearthstone.Event, Hearthstone.Reaction, Hearthstone.Trigger, Hearthstone.Aura,
  Hearthstone.MinionSpec, Hearthstone.Weapon, Hearthstone.WeaponSpec,
  Hearthstone.HeroPower, Hearthstone.RandomEffect, Hearthstone.SecretTrigger, Hearthstone.SecretAction,
  Hearthstone.Secret, Hearthstone.CardKind, Hearthstone.DiscoverSource,
  Hearthstone.CardFilter, Hearthstone.Discover, Hearthstone.Card, Hearthstone.Minion, Hearthstone.Hero

namespace Hearthstone

/-- 算 `Player` 的哈希用：第 15 条以前的 `Player` 的各项（没有 `secretBelief`），顺序一样。
派生出来的哈希只看构造子的编号和各项的哈希，所以 `Player` 的哈希和以前完全一样
（`stateKey` 用它当随机数的种子，以前的对局才能逐字节重现）；`secretBelief` 不算进去。 -/
structure PlayerHashKey where
  hero : Hero
  mana : Nat
  bonus : Nat
  maxMana : Nat
  hand : List Card
  deck : List Card
  board : List Minion
  fatigue : Nat
  weapon : Option Weapon
  heroAttacks : Nat
  heroPower : Option HeroPower
  heroPowerUsed : Bool
  cardsPlayed : Nat
  secrets : List Secret
  dormant : List Secret
  overload : Nat
  locked : Nat
  pool : List Card
  deriving Hashable

/-- `Player` 去掉 `secretBelief` -/
def Player.hashKey (p : Player) : PlayerHashKey :=
  { hero := p.hero, mana := p.mana, bonus := p.bonus, maxMana := p.maxMana,
    hand := p.hand, deck := p.deck, board := p.board, fatigue := p.fatigue, weapon := p.weapon,
    heroAttacks := p.heroAttacks, heroPower := p.heroPower, heroPowerUsed := p.heroPowerUsed,
    cardsPlayed := p.cardsPlayed, secrets := p.secrets, dormant := p.dormant, overload := p.overload,
    locked := p.locked, pool := p.pool }

instance : Hashable Player := ⟨fun p => hash p.hashKey⟩

end Hearthstone

deriving instance Hashable for Hearthstone.State

namespace Hearthstone

/-- 局面的哈希。牌库只在回合内抽牌时变化（从顶上拿走），所以只算张数（以前在 `Sim.lean` 里） -/
def stateKey (s : State) : UInt64 :=
  let strip (p : Player) : Player := { p with deck := [], pool := [] }
  mixHash (hash (strip s.me)) (mixHash (hash (strip s.opp)) (hash (s.me.deck.length, s.opp.deck.length)))

/-- 记忆的键：局面本身（相等就是完全相同）；哈希用 `stateKey` -/
structure LKey where
  s : State
  deriving DecidableEq

/-- 搜索时的哈希：只算回合内会变的部分（随从按名字和身材、手牌按名字）。哈希只影响快慢，不影响结果：
两个键是不是同一个局面，用的是完整的相等 -/
def Minion.lightHash (m : Minion) : UInt64 :=
  hash (m.name, m.atk, m.hp, m.maxHp, m.attacks, m.divineShield, m.frozen, m.sick, m.tempAtk, m.taunt, m.stealth)

def Player.lightHash (p : Player) : UInt64 :=
  mixHash (hash (p.hero.hp, p.hero.armor, p.hero.tempAtk, p.mana, p.heroAttacks, p.heroPowerUsed,
      p.deck.length, p.secrets.length, p.cardsPlayed, p.weapon.map (·.durability)))
    (hash (p.board.map Minion.lightHash, p.hand.map (·.name)))

instance : Hashable LKey := ⟨fun k => mixHash k.s.me.lightHash k.s.opp.lightHash⟩

/-- 已经搜完、确定没有斩杀的局面 -/
abbrev Dead := Std.HashSet LKey

mutual
/-- 带记忆的斩杀搜索，最多 `f` 步：`dead` 里的局面直接跳过；`n` 是还能试几个局面（每执行一个动作算一个）。
返回找到的斩杀、新的 `dead`、剩下的 `n`。`n` 用完以后不再往下试，这时返回 `none` 只表示「不知道」。
一个局面搜完（所有动作都试过、`n` 没用完）还没有斩杀，才记进 `dead`。 -/
def memoLethal : Nat → State → Dead → Nat → Option (List Action) × Dead × Nat
  | 0, s, dead, n => (if s.wins then some [] else none, dead, n)
  | f + 1, s, dead, n =>
    if s.wins then (some [], dead, n)
    else if dead.contains ⟨s⟩ then (none, dead, n)
    else
      match memoEach f s s.candidates dead n with
      | (some l, dead', n') => (some l, dead', n')
      | (none, dead', n') => (none, if n' == 0 then dead' else dead'.insert ⟨s⟩, n')
  termination_by f _ _ _ => (f, 0)

/-- 依次试 `as` 里的每个动作，对执行后的局面调用 `memoLethal f` -/
def memoEach : Nat → State → List Action → Dead → Nat → Option (List Action) × Dead × Nat
  | _, _, [], dead, n => (none, dead, n)
  | f, s, a :: rest, dead, n =>
    if n == 0 then (none, dead, 0)
    else
      match s.step a with
      | none => memoEach f s rest dead n
      | some s' =>
        match memoLethal f s' dead (n - 1) with
        | (some l, dead', n') => (some (a :: l), dead', n')
        | (none, dead', n') => memoEach f s rest dead' n'
  termination_by f _ as _ _ => (f, as.length + 1)
end

/-- 不靠抽牌：拿掉自己的牌库（这回合再抽牌只会受疲劳伤害，拿不到牌）。抽到的牌放在手牌的最后，
所以在拿掉牌库的局面上找到的斩杀，在真实的局面上出牌的编号也对得上 -/
def State.noDraw (s : State) : State := { s with me := { s.me with deck := [] } }

/-- 完整的斩杀判定的结果 -/
inductive LethalAnswer where
  /-- 找到了斩杀 -/
  | found (as : List Action)
  /-- 这回合无论怎么打都斩杀不了 -/
  | none
  /-- 试了 `cap` 个局面还没有结论 -/
  | unknown
  deriving Repr, DecidableEq, Inhabited

/-- 本回合有没有斩杀，最多试 `cap` 个局面；也返回试了几个 -/
def exactLethal (cap : Nat) (s : State) : LethalAnswer × Nat :=
  match memoLethal s.budget s {} cap with
  | (some l, _, n) => (.found l, cap - n)
  | (none, _, n) => (if n == 0 then .unknown else .none, cap - n)


/-! ## 证明：带记忆的判定和 `findLethal` 一样可靠、完备

不变量：`dead` 里的局面都斩杀不了（`DeadOk`）。一个局面只有在所有动作都试过、`n` 没用完、还没找到斩杀时才记进去，
这时每个动作之后的局面都斩杀不了（归纳），所以它也斩杀不了（`noLethal_of_children`）。
搜索的深度从 `State.budget` 开始，每走一步至少少 1（`State.step_budget`），所以任何局面上剩下的深度都不小于它的预算，
深度不会截掉斩杀（`noLethal_of_budget_zero`）。 -/

/-- 这回合无论怎么打都斩杀不了 -/
def NoLethal (s : State) : Prop := ∀ as, s.isLethal as = false

/-- `dead` 里的局面都斩杀不了 -/
def DeadOk (dead : Dead) : Prop := ∀ k : LKey, dead.contains k = true → NoLethal k.s

theorem DeadOk.empty : DeadOk ({} : Dead) := by
  intro k hk
  simp at hk

theorem DeadOk.insert {dead : Dead} {s : State} (h : DeadOk dead) (hs : NoLethal s) :
    DeadOk (dead.insert ⟨s⟩) := by
  intro k hk
  simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hk
  rcases hk with hk | hk
  · subst hk; exact hs
  · exact h k hk

/-- 自己不赢、做任何一个动作以后都斩杀不了，那么这个局面也斩杀不了 -/
theorem noLethal_of_children {s : State} (hw : s.wins = false)
    (hc : ∀ a s', s.step a = some s' → NoLethal s') : NoLethal s := by
  intro as
  cases as with
  | nil => rw [State.isLethal_nil]; exact hw
  | cons a as' =>
    cases h : s.step a with
    | none => exact State.isLethal_cons_none h
    | some s' => rw [State.isLethal_cons h]; exact hc a s' h as'

/-- 预算是 0、自己不赢，就斩杀不了（任何斩杀的长度都不超过预算） -/
theorem noLethal_of_budget_zero {s : State} (hb : s.budget ≤ 0) (hw : s.wins = false) : NoLethal s := by
  intro as
  cases h : s.isLethal as with
  | false => rfl
  | true =>
    have hl := State.isLethal_length_le h
    have : as = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [State.isLethal_nil, hw] at h
    exact absurd h (by simp)

/-- `memoLethal f s dead n` 的性质：找到的是斩杀；剩下的 `n` 不会变多；`dead` 里仍然都是斩杀不了的局面；
返回 `none` 而且 `n` 没用完，就是斩杀不了 -/
def SearchOk (f : Nat) (s : State) (dead : Dead) (n : Nat) : Prop :=
  DeadOk dead → s.budget ≤ f →
    ∀ r d n', memoLethal f s dead n = (r, d, n') →
      (∀ l, r = some l → s.isLethal l = true) ∧ n' ≤ n ∧ DeadOk d ∧ (r = none → 0 < n' → NoLethal s)

/-- `memoEach f s as dead n` 的性质：同上，返回 `none` 而且 `n` 没用完时，`as` 里每个动作执行以后都斩杀不了 -/
def EachOk (f : Nat) (s : State) (as : List Action) (dead : Dead) (n : Nat) : Prop :=
  DeadOk dead → (∀ a s', s.step a = some s' → s'.budget ≤ f) →
    ∀ r d n', memoEach f s as dead n = (r, d, n') →
      (∀ l, r = some l → s.isLethal l = true) ∧ n' ≤ n ∧ DeadOk d ∧
        (r = none → 0 < n' → ∀ a ∈ as, ∀ s', s.step a = some s' → NoLethal s')

theorem searchOk_zero (s : State) (dead : Dead) (n : Nat) : SearchOk 0 s dead n := by
  intro hd hb r d n' h
  rw [memoLethal] at h
  cases hw : s.wins with
  | true =>
    simp only [hw, ↓reduceIte, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨?_, Nat.le_refl _, hd, by simp⟩
    intro l hl
    cases hl
    rw [State.isLethal_nil, hw]
  | false =>
    simp only [hw, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp, Nat.le_refl _, hd, fun _ _ => noLethal_of_budget_zero hb hw⟩

theorem eachOk_of_search (f : Nat) (hs : ∀ s dead n, SearchOk f s dead n) :
    ∀ s as dead n, EachOk f s as dead n := by
  intro s as
  induction as with
  | nil =>
    intro dead n hd _ r d n' h
    rw [memoEach] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp, Nat.le_refl _, hd, by simp⟩
  | cons a rest ih =>
    intro dead n hd hb r d n' h
    rw [memoEach] at h
    by_cases hn : n = 0
    · subst hn
      simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by simp, Nat.le_refl _, hd, by simp⟩
    · have hn' : (n == 0) = false := by simpa using hn
      simp only [hn', Bool.false_eq_true, ↓reduceIte] at h
      cases hstep : s.step a with
      | none =>
        rw [hstep] at h
        obtain ⟨h1, h2, h3, h4⟩ := ih dead n hd hb r d n' h
        refine ⟨h1, h2, h3, fun hr hp b hb' s' hs' => ?_⟩
        rcases List.mem_cons.mp hb' with rfl | hb'
        · rw [hstep] at hs'; cases hs'
        · exact h4 hr hp b hb' s' hs'
      | some s' =>
        rw [hstep] at h
        simp only at h
        rcases hr1 : memoLethal f s' dead (n - 1) with ⟨o1, d1, n1⟩
        obtain ⟨k1, k2, k3, k4⟩ := hs s' dead (n - 1) hd (hb a s' hstep) o1 d1 n1 hr1
        rw [hr1] at h
        cases o1 with
        | some l =>
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨?_, by omega, k3, by simp⟩
          intro l' hl'
          cases hl'
          rw [State.isLethal_cons hstep]
          exact k1 l rfl
        | none =>
          simp only at h
          obtain ⟨j1, j2, j3, j4⟩ := ih d1 n1 k3 hb r d n' h
          refine ⟨j1, by omega, j3, fun hr hp b hb' s'' hs'' => ?_⟩
          rcases List.mem_cons.mp hb' with rfl | hb'
          · rw [hstep] at hs''
            cases hs''
            exact k4 rfl (by omega)
          · exact j4 hr hp b hb' s'' hs''

theorem searchOk_succ (f : Nat) (he : ∀ s as dead n, EachOk f s as dead n) :
    ∀ s dead n, SearchOk (f + 1) s dead n := by
  intro s dead n hd hb r d n' h
  rw [memoLethal] at h
  cases hw : s.wins with
  | true =>
    simp only [hw, ↓reduceIte, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨?_, Nat.le_refl _, hd, by simp⟩
    intro l hl
    cases hl
    rw [State.isLethal_nil, hw]
  | false =>
    simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
    cases hc : dead.contains ⟨s⟩ with
    | true =>
      simp only [hc, ↓reduceIte, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by simp, Nat.le_refl _, hd, fun _ _ => hd ⟨s⟩ hc⟩
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      have hb' : ∀ a s', s.step a = some s' → s'.budget ≤ f := fun a s' hs' => by
        have := State.step_budget hs'
        omega
      rcases hr1 : memoEach f s s.candidates dead n with ⟨o1, d1, n1⟩
      obtain ⟨k1, k2, k3, k4⟩ := he s s.candidates dead n hd hb' o1 d1 n1 hr1
      rw [hr1] at h
      cases o1 with
      | some l =>
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨k1, k2, k3, by simp⟩
      | none =>
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hnl : 0 < n1 → NoLethal s := fun hp =>
          noLethal_of_children hw fun a s' hs' => k4 rfl hp a (State.mem_candidates hs') s' hs'
        refine ⟨by simp, k2, ?_, fun _ hp => hnl hp⟩
        by_cases hz : n1 = 0
        · subst hz; simpa using k3
        · have : (n1 == 0) = false := by simpa using hz
          simp only [this, Bool.false_eq_true, ↓reduceIte]
          exact k3.insert (hnl (by omega))

theorem memo_ok (f : Nat) :
    (∀ s dead n, SearchOk f s dead n) ∧ (∀ s as dead n, EachOk f s as dead n) := by
  induction f with
  | zero => exact ⟨searchOk_zero, eachOk_of_search 0 searchOk_zero⟩
  | succ f ih =>
    have hs := searchOk_succ f ih.2
    exact ⟨hs, eachOk_of_search (f + 1) hs⟩

/-- **可靠**：完整的判定说找到了斩杀，这串动作就真的是斩杀 -/
theorem exactLethal_found {cap : Nat} {s : State} {as : List Action} {k : Nat}
    (h : exactLethal cap s = (.found as, k)) : s.isLethal as = true := by
  unfold exactLethal at h
  rcases hr : memoLethal s.budget s {} cap with ⟨o, d, n⟩
  obtain ⟨k1, -, -, -⟩ := (memo_ok s.budget).1 s {} cap DeadOk.empty (Nat.le_refl _) o d n hr
  rw [hr] at h
  cases o with
  | some l =>
    simp only [Prod.mk.injEq, LethalAnswer.found.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact k1 l rfl
  | none =>
    simp only [Prod.mk.injEq] at h
    split at h <;> simp at h

/-- **完备**：完整的判定说没有斩杀，这回合就真的无论怎么打都斩杀不了 -/
theorem exactLethal_none {cap : Nat} {s : State} {k : Nat}
    (h : exactLethal cap s = (.none, k)) : ∀ as, s.isLethal as = false := by
  unfold exactLethal at h
  rcases hr : memoLethal s.budget s {} cap with ⟨o, d, n⟩
  obtain ⟨-, -, -, k4⟩ := (memo_ok s.budget).1 s {} cap DeadOk.empty (Nat.le_refl _) o d n hr
  rw [hr] at h
  cases o with
  | some l => simp at h
  | none =>
    simp only [Prod.mk.injEq] at h
    by_cases hz : n = 0
    · subst hz; simp at h
    · exact k4 rfl (by omega)

/-- 和 `State.hasLethal`（`Solver.lean` 的 `findLethal` 取预算做深度）对得上：找到了就是有斩杀 -/
theorem exactLethal_found_hasLethal {cap : Nat} {s : State} {as : List Action} {k : Nat}
    (h : exactLethal cap s = (.found as, k)) : s.hasLethal = true :=
  (State.hasLethal_iff s).mpr ⟨as, exactLethal_found h⟩

/-- 说没有斩杀就是 `State.hasLethal` 算出 `false` -/
theorem exactLethal_none_hasLethal {cap : Nat} {s : State} {k : Nat}
    (h : exactLethal cap s = (.none, k)) : s.hasLethal = false := by
  cases hl : s.hasLethal with
  | false => rfl
  | true =>
    obtain ⟨as, has⟩ := (State.hasLethal_iff s).mp hl
    rw [exactLethal_none h as] at has
    exact absurd has (by simp)

end Hearthstone
