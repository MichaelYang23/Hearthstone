import Hearthstone.EarlyKill.Arrive
import Hearthstone.EarlyKill.Arms

/-! # 换阶段（第 20 条）

攻击一次、结束回合，都是「将来还能发生几次」少了一次：少掉的那次记成欠账。
这里证明各种影响怎么变；`Attack.lean`、`Turn.lean` 用它们。 -/

namespace Hearthstone.EarlyKill

/-! ## 次数越少，影响越小 -/

theorem trigRate_mono {p p' : Phase} (hf : p'.fut = p.fut) (hh : p'.hero ≤ p.hero) (he : p'.ends ≤ p.ends)
    {nw nw' ft rs rs' : Nat} (h₁ : nw' ≤ nw) (h₂ : rs' ≤ rs) (ev : Event) (ρ : Reaction) (r : Rate) :
    trigRate p' nw' ft rs' ev ρ r ≤ trigRate p nw ft rs ev ρ r := by
  have o : one p' = one p := by unfold one; rw [hf]
  have a₁ : ∀ x, (nw' + ft) * x ≤ (nw + ft) * x := fun x => Nat.mul_le_mul_right x (by omega)
  have a₂ : ∀ x, (nw' + rs' + ft) * x ≤ (nw + rs + ft) * x := fun x => Nat.mul_le_mul_right x (by omega)
  have a₃ : ∀ x, (if (nw' + rs' + ft) * x = 0 then 0 else 1) ≤ if (nw + rs + ft) * x = 0 then 0 else 1 := fun x => by
    have := a₂ x
    by_cases h0 : (nw + rs + ft) * x = 0
    · rw [ite_eq_left (show (nw' + rs' + ft) * x = 0 by omega)]; exact Nat.zero_le _
    · rw [ite_eq_right h0]; split <;> omega
  have a₄ : p'.ends - 1 ≤ p.ends - 1 := Nat.sub_le_sub_right he 1
  unfold trigRate
  rw [o, hf]
  split <;> first
    | exact Nat.le_refl _
    | exact a₁ _
    | exact a₂ _
    | exact a₃ _
    | exact he
    | exact Nat.mul_le_mul_right _ h₁
    | exact Nat.mul_le_mul_left _ he
    | exact Nat.mul_le_mul (a₁ _) hh
    | (split <;> first
        | exact Nat.le_refl _
        | exact Nat.mul_le_mul_left _ hh
        | exact Nat.mul_le_mul_left _ he
        | exact Nat.mul_le_mul_left _ a₄
        | exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
        | exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)))

/-! ## 三种事件：结算一次，少一次 -/

theorem fire_attacks {p : Phase} {m : Minion} {nw rs : Nat} {ρ : Reaction}
    (hb : trigRate p nw (futS p m) rs .attacks ρ .bad = 0) (h : nowS p m + rushS p m + 1 ≤ nw + rs) (r : Rate) (hr : r ≠ .hurt) :
    trigRate p (nowS p m) (futS p m) (rushS p m) .attacks ρ r + cost p m ρ r ≤ trigRate p nw (futS p m) rs .attacks ρ r := by
  revert h hb
  generalize nowS p m = nw'
  generalize rushS p m = rs'
  generalize futS p m = ft
  intro hb h
  have gain : ∀ x : Nat, (if (nw + rs + ft) * x = 0 then 0 else 1) = 0 → x = 0 := fun x h => by
    cases x with
    | zero => rfl
    | succ x =>
      have : (nw + rs + ft) * (x + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      rw [ite_eq_right this] at h; omega
  cases ρ with
  | gain x y =>
    obtain rfl := gain x hb
    cases r <;> simp [trigRate, cost]
  | gainArmor n => cases r <;> exact Nat.le_refl _
  | hero mine hits =>
    cases mine <;> rcases hits with _ | ⟨x, _ | ⟨y, zs⟩⟩ <;> first
      | (cases hb; done)
      | (cases x <;> (cases hb; done))
      | (cases x <;> first | (cases hb; done) | skip)
    · rename_i n
      cases r <;> first
        | exact absurd rfl hr
        | (show (nw' + rs' + ft) * n + n ≤ (nw + rs + ft) * n
           rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega))
        | exact Nat.le_refl _
    · cases r <;> first | exact absurd rfl hr | exact Nat.le_refl _
  | _ => cases hb

theorem fire_hero {p : Phase} (h1 : 1 ≤ p.hero) {m : Minion} {ρ : Reaction}
    (hb : trigRate p (nowS p m) (futS p m) (rushS p m) .heroAttacks ρ .bad = 0) (r : Rate) (hr : r ≠ .hurt) :
    trigRate { p with hero := p.hero - 1 } (nowS p m) (futS p m) (rushS p m) .heroAttacks ρ r
        + cost { p with hero := p.hero - 1 } m ρ r
      ≤ trigRate p (nowS p m) (futS p m) (rushS p m) .heroAttacks ρ r := by
  obtain ⟨now, fut, ends, hero⟩ := p
  obtain ⟨h, rfl⟩ : ∃ h, hero = h + 1 := ⟨hero - 1, by dsimp only at h1; omega⟩
  dsimp only [Nat.add_sub_cancel]
  have e₁ : nowS ⟨now, fut, ends, h⟩ m = nowS ⟨now, fut, ends, h + 1⟩ m := rfl
  have e₂ : futS ⟨now, fut, ends, h⟩ m = futS ⟨now, fut, ends, h + 1⟩ m := rfl
  have e₃ : one ⟨now, fut, ends, h⟩ = one ⟨now, fut, ends, h + 1⟩ := rfl
  cases ρ with
  | gain x y =>
    cases r <;> first
      | exact absurd rfl hr
      | exact Nat.le_refl _
      | (simp only [trigRate, cost, e₁, e₂]
         rw [Nat.mul_succ, Nat.mul_comm x]; exact Nat.le_refl _)
  | gainArmor n => cases r <;> exact Nat.le_refl _
  | summon c t =>
    have hp : plainTok t = true := by
      cases e : plainTok t
      · simp [trigRate, e] at hb
      · rfl
    cases r <;> simp only [trigRate, cost, drRate, e₃, hp, ite_true] <;> first
      | exact Nat.le_refl _
      | exact absurd rfl hr
      | (rw [Nat.mul_succ, Nat.add_mul]; exact Nat.le_refl _)
      | (rw [Nat.mul_succ]; exact Nat.le_refl _)
      | (rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul]; exact Nat.le_refl _)
  | area g hits =>
    rcases hits with _ | ⟨x, _ | ⟨y, zs⟩⟩ <;> first
      | (cases hb; done)
      | (cases x <;> (cases hb; done))
      | (cases x <;> first | (cases hb; done) | skip)
    rename_i n
    obtain ⟨mh, mm, eh, em⟩ := g
    have : mm = false ∧ mh = false := by
      cases mm <;> cases mh <;> first | exact ⟨rfl, rfl⟩ | cases hb
    obtain ⟨rfl, rfl⟩ := this
    cases r <;> first
      | exact absurd rfl hr
      | exact Nat.le_refl _
      | (cases eh
         · exact Nat.le_refl _
         · show n * h + n ≤ n * (h + 1)
           rw [Nat.mul_succ]; exact Nat.le_refl _)
  | _ => cases hb

/-- 结束回合之后的阶段 -/
def Phase.over (p : Phase) : Phase := ⟨false, p.fut, p.ends - 1, one p⟩

theorem over_now (p : Phase) (m : Minion) : nowS p.over m = 0 := by simp [nowS, Phase.over]
theorem over_rush (p : Phase) (m : Minion) : rushS p.over m = 0 := by simp [rushS, Phase.over]
theorem over_fut (p : Phase) (m : Minion) : futS p.over m = futS p m := rfl
theorem over_one (p : Phase) : one p.over = one p := rfl

theorem fire_end {p : Phase} (he : p.ends = one p + 1) {m : Minion} {ρ : Reaction}
    (hb : trigRate p (nowS p m) (futS p m) (rushS p m) .endOfTurn ρ .bad = 0) (r : Rate) (hr : r ≠ .hurt) :
    trigRate p.over 0 (futS p m) 0 .endOfTurn ρ r + cost p.over m ρ r
      ≤ trigRate p (nowS p m) (futS p m) (rushS p m) .endOfTurn ρ r := by
  have ho : one p ≤ 1 := by unfold one; split <;> omega
  have e₀ : p.over.ends = one p := by show p.ends - 1 = _; omega
  have key : ∀ c, c * one p + c ≤ c * p.ends := fun c => by rw [he, Nat.mul_succ]; exact Nat.le_refl _
  cases ρ with
  | gain x y =>
    have hz : futS p m * x = 0 := by
      have : (nowS p m + rushS p m + futS p m) * x = 0 := by
        by_cases h : (nowS p m + rushS p m + futS p m) * x = 0
        · exact h
        · simp only [trigRate, ite_eq_right h] at hb; omega
      rw [Nat.add_mul] at this; omega
    cases r <;> simp only [trigRate, cost, over_now, over_fut, Nat.zero_add, Nat.add_zero, hz, ite_true, Nat.le_refl, Nat.zero_le]
    rw [Nat.mul_comm x, hz]; exact Nat.zero_le _
  | gainArmor n => cases r <;> exact Nat.le_refl _
  | draw n =>
    cases r <;> first
      | exact absurd rfl hr
      | exact Nat.le_refl _
      | (show n * p.over.ends + n ≤ n * p.ends
         rw [e₀]; exact key n)
  | summon c t =>
    have hp : plainTok t = true := by
      cases e : plainTok t
      · simp [trigRate, e] at hb
      · rfl
    have h0 : p.over.ends - 1 = 0 := by omega
    have h1 : p.ends - 1 = one p := by omega
    have h2 : one p - 1 = 0 := by omega
    cases r <;> simp only [trigRate, cost, drRate, over_one, hp, ite_true, h0, h1, h2, e₀, Nat.mul_zero, Nat.zero_add] <;> first
      | exact Nat.le_refl _
      | exact absurd rfl hr
      | exact key c
  | hero mine hits =>
    cases mine <;> rcases hits with _ | ⟨x, _ | ⟨y, zs⟩⟩ <;> first
      | (cases hb; done)
      | (cases x <;> (cases hb; done))
      | (cases x <;> first | (cases hb; done) | skip)
    · rename_i n
      cases r <;> first
        | exact absurd rfl hr
        | exact Nat.le_refl _
        | (show n * p.over.ends + n ≤ n * p.ends
           rw [e₀]; exact key n)
    · cases r <;> first | exact absurd rfl hr | exact Nat.le_refl _
    · cases r <;> first
        | exact absurd rfl hr
        | exact Nat.le_refl _
        | (show p.over.ends + (0 + 1) ≤ p.ends
           omega)
  | area g hits =>
    rcases hits with _ | ⟨x, _ | ⟨y, zs⟩⟩ <;> first
      | (cases hb; done)
      | (cases x <;> (cases hb; done))
      | (cases x <;> first | (cases hb; done) | skip)
    · rename_i n
      obtain ⟨mh, mm, eh, em⟩ := g
      have : mm = false ∧ mh = false := by
        cases mm <;> cases mh <;> first | exact ⟨rfl, rfl⟩ | cases hb
      obtain ⟨rfl, rfl⟩ := this
      cases r <;> first
        | exact absurd rfl hr
        | exact Nat.le_refl _
        | (cases eh
           · exact Nat.le_refl _
           · show n * p.over.ends + n ≤ n * p.ends
             rw [e₀]; exact key n)
    · cases r <;> first
        | exact absurd rfl hr
        | exact Nat.le_refl _
        | (simp only [trigRate, cost, drRate, hitRate]
           rw [e₀]; exact key _)
        | (simp only [trigRate] at hb
           simp only [trigRate, cost, drRate, hitRate, hb]; exact Nat.le_refl _)
  | _ => cases hb

/-- 会伤到自己英雄的触发器：本来就算在 `hurt` 里 -/
theorem fire_hurt {p p' : Phase} {m' : Minion} {nw ft rs : Nat} {ev : Event}
    (h : ev = .attacks ∨ ev = .heroAttacks ∨ ev = .endOfTurn) {ρ : Reaction} (hb : trigRate p nw ft rs ev ρ .bad = 0) :
    cost p' m' ρ .hurt ≤ trigRate p nw ft rs ev ρ .hurt ∧ Local ρ := by
  cases ρ with
  | gain x y => rcases h with rfl | rfl | rfl <;> exact ⟨Nat.zero_le _, trivial⟩
  | gainArmor n => exact ⟨Nat.zero_le _, trivial⟩
  | gainTemp x => rcases h with rfl | rfl | rfl <;> cases hb
  | draw n => rcases h with rfl | rfl | rfl <;> first | (cases hb; done) | exact ⟨Nat.le_refl _, trivial⟩
  | summon c t => rcases h with rfl | rfl | rfl <;> first | (cases hb; done) | exact ⟨Nat.zero_le _, trivial⟩
  | hero mine hits =>
    refine ⟨?_, trivial⟩
    cases mine <;> rcases hits with _ | ⟨x, _ | ⟨y, zs⟩⟩ <;> rcases h with rfl | rfl | rfl <;> first
      | (cases hb; done)
      | exact Nat.zero_le _
      | (cases x <;> first | (cases hb; done) | exact Nat.le_refl _)
  | area g hits =>
    obtain ⟨mh, mm, eh, em⟩ := g
    rcases hits with _ | ⟨x, _ | ⟨y, zs⟩⟩ <;> rcases h with rfl | rfl | rfl <;> first
      | (cases hb; done)
      | (cases x <;> first
          | (cases hb; done)
          | (cases mm <;> cases mh <;> first | (cases hb; done) | exact ⟨Nat.le_refl _, rfl⟩))

/-! ## 一个随从 -/

/-- 触发器、光环、亡语、复生都没变 -/
def Same (m m' : Minion) : Prop :=
  m'.trigger = m.trigger ∧ m'.aura = m.aura ∧ m'.deathrattle = m.deathrattle ∧ m'.reborn = m.reborn

theorem rate_shift {p p' : Phase} (hf : p'.fut = p.fut) {m m' : Minion} (hs : Same m m') {r : Rate} {x : Nat} {ev : Event}
    (hbody : bodyRate p' m' r + x ≤ bodyRate p m r)
    (hev : ∀ ρ, m.trigger = some ⟨ev, ρ⟩ → trigRate p' (nowS p' m') (futS p' m') (rushS p' m') ev ρ r + cost p' m' ρ r
      ≤ trigRate p (nowS p m) (futS p m) (rushS p m) ev ρ r)
    (hmono : ∀ e ρ, trigRate p' (nowS p' m') (futS p' m') (rushS p' m') e ρ r ≤ trigRate p (nowS p m) (futS p m) (rushS p m) e ρ r) :
    rate p' r m' + (costOn p' ev m' r + x) ≤ rate p r m := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs
  have o : one p' = one p := by unfold one; rw [hf]
  have e₃ : ∀ e, drRate p' e r = drRate p e r := fun e => by unfold drRate; rw [o]
  have e₄ : ∀ s, rebornRate p' s r = rebornRate p s r := fun s => by unfold rebornRate; rw [o]
  unfold rate costOn
  rw [h₁, h₂, h₃, h₄]
  simp only [e₃, e₄]
  cases ht : m.trigger with
  | none => simp only [zero_apply]; omega
  | some t =>
    obtain ⟨e, ρ⟩ := t
    dsimp only
    by_cases he : e = ev
    · subst he
      have := hev ρ ht
      rw [ite_eq_left rfl]; omega
    · have := hmono e ρ
      rw [ite_eq_right he, zero_apply]; omega

/-! ## 整个局面 -/

theorem cold_owed {B : List Minion} (h : ∀ m ∈ B, m.damaged = 0) (p : Phase) : owedT p B = 0 ∧ owedK p B = 0 :=
  ⟨sum_map_zero fun m hm => by rw [h m hm]; omega, sum_map_zero fun m hm => by rw [h m hm]; omega⟩

theorem fresh_owed {B : List Minion} (h : freshes B = 0) (p : Phase) : owedS p (freshes B) B = 0 :=
  sum_map_zero fun m _ => by rw [h, Nat.zero_sub, Nat.zero_mul]

/-- 结算完之后，概括里的数和局面的关系（没有欠账、没有没结算的触发） -/
theorem Settled.nums {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Settled K p s a) :
    dealt s + heroPot p s + phi (val p s.me.board zero) (val p s.me.board zero .ph + wlife p s) ≤ a.T ∧
    s.me.hand.length + val p s.me.board zero .kap ≤ a.k ∧ misses s.me.board ≤ a.X ∧
    (∀ m ∈ s.me.board, m.damaged = 0 ∧ 0 < m.hp) := by
  obtain ⟨m, c⟩ := h
  have cold := (m.num.cold rfl).2
  have h₁ := m.num.T
  have h₂ := m.num.k
  have h₃ := m.missX
  obtain ⟨o₁, o₂⟩ := cold_owed (fun m hm => (cold m hm).1) p
  rw [c.heal, fresh_owed c.fresh, o₁, Nat.zero_mul] at h₁
  rw [o₂, Nat.zero_mul] at h₂
  exact ⟨by omega, by omega, h₃, cold⟩

/-- 换一个阶段：没有没结算的触发时，只要各种影响（加上欠账）没有变大 -/
theorem shift_mid {K : Kit} {p : Phase} {s : State} {a : Abs} {g : Cred} (sta : Sta p s.me.board g a)
    (cold : ∀ m ∈ s.me.board, m.damaged = 0 ∧ 0 < m.hp) (fr : freshes s.me.board = 0) (heal : s.characterHeals = 0)
    (hT : dealt s + heroPot p s + phi (val p s.me.board g) (val p s.me.board g .ph + wlife p s) ≤ a.T)
    (hk : s.me.hand.length + val p s.me.board g .kap ≤ a.k) (hph : val p s.me.board g .ph + wlife p s ≤ a.ph)
    (hn : 20 ≤ a.n ∨ s.me.board.length + val p s.me.board g .pend ≤ a.n) (hX : misses s.me.board ≤ a.X) (env : Env K p s a) :
    Mid K p g 0 0 s a := by
  obtain ⟨o₁, o₂⟩ := cold_owed (fun m hm => (cold m hm).1) p
  refine ⟨sta, ⟨?_, ?_, hph, hn, by omega, .inl rfl, fun _ => ⟨rfl, cold⟩⟩, env⟩
  · rw [heal, fresh_owed fr, o₁, Nat.zero_mul]; omega
  · rw [o₂, Nat.zero_mul]; omega

/-! ## 用欠账抵伤害和治疗 -/

/-- 对敌方英雄造成 `n` 点伤害 -/
theorem Mid.face {K : Kit} {p : Phase} {g g' : Cred} {rb hot : Nat} {s : State} {a : Abs} (h : Mid K p g rb hot s a) {n : Nat}
    (hg : ∀ r, g' r + (if r = .face then n else 0) ≤ g r) : Mid K p g' rb hot (s.dealDamage (.hero .enemy) n) a :=
  h.damageOpp (T := a.T) (fun r => Nat.le_trans (Nat.le_add_right _ _) (hg r))
    (by have := hg .face; rw [ite_eq_left rfl] at this; omega)

/-- 吸血 -/
theorem Mid.leech {K : Kit} {p : Phase} {g g' : Cred} {rb hot : Nat} {s : State} {a : Abs} (h : Mid K p g rb hot s a)
    {b : Bool} {n : Nat} (hg : ∀ r, g' r + (if r = .ph then (if b then 1 else 0) else 0) ≤ g r) :
    Mid K p g' rb hot (s.lifesteal .friendly b n) a := by
  have hle : ∀ r, g' r ≤ g r := fun r => Nat.le_trans (Nat.le_add_right _ _) (hg r)
  cases b with
  | false => exact h.shrink hle
  | true =>
    have h₁ := hg .ph
    rw [ite_eq_left rfl, ite_eq_left rfl] at h₁
    obtain ⟨hp, healed, e, h₂, -⟩ := Hero.heal_kept s.me.hero n
    exact h.healMe (T := a.T) (x := 0) hle n (by rw [e]; dsimp only; omega) (by omega)

/-- 对手的随从互相打：没有触发器，攻击力为 0 的还是 0 -/
theorem Mid.strikeFoe {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs} (h : Mid K p g rb hot s a)
    (j n : Nat) (b : Bool) : Mid K p g rb hot (s.strikeMinion .enemy j n b) a := by
  have hc : healCount (updateAt (fun m : Minion => m.strike n b) s.opp.board j) = healCount s.opp.board := by
    unfold healCount
    generalize s.opp.board = B
    induction B generalizing j with
    | nil => rfl
    | cons m ms ih =>
      cases j with
      | zero =>
        have : (m.strike n b).healed = m.healed := by
          unfold Minion.strike
          split
          · rfl
          · split
            · rfl
            · split <;> rfl
        simp [updateAt, this]
      | succ j => simp [updateAt, ih j]
  refine h.oppBoard (B := updateAt (fun m : Minion => m.strike n b) s.opp.board j) (T := a.T) (x := 0) (fun m hm => ?_)
    (Nat.le_of_eq hc) (Nat.le_refl _)
  rcases mem_updateAt hm with hm | ⟨y, hy, rfl⟩
  · exact h.env.oBoard m hm
  · obtain ⟨h₁, h₂⟩ := h.env.oBoard y hy
    refine ⟨h₁.strike n b, fun h0 => ?_⟩
    have := h₂ h0
    unfold Minion.strike
    split
    · exact this
    · split
      · exact this
      · split <;> exact this

/-- 对手的随从没有光环，也没有吸血 -/
theorem foe_plain {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs} (h : Mid K p g rb hot s a) {j : Nat}
    {e : Minion} (he : s.opp.board[j]? = some e) :
    (s.opp.boosted j e).atk = e.atk ∧ (s.opp.boosted j e).lifesteal = false ∧ (a.bite = 0 → e.atk = 0) := by
  obtain ⟨h₁, h₂⟩ := h.env.oBoard e (List.mem_of_getElem? he)
  refine ⟨?_, h₁.2.2.2.2, fun h0 => (h₂ h0).1⟩
  have : ∀ (tr : List Tribe) (i j : Nat) (B : List Minion), (∀ m ∈ B, m.aura = none) → auraAtkFrom i tr j B = 0 := by
    intro tr i j B
    induction B generalizing j with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro h
      unfold auraAtkFrom
      rw [h x (by simp), ih (j + 1) fun m hm => h m (by simp [hm])]
  show e.atk + auraAtkFrom j e.tribes 0 s.opp.board = e.atk
  rw [this _ _ _ _ fun m hm => (h.env.oBoard m hm).1.2.1]; rfl

/-- 我方光环的加成不超过 `au` -/
theorem aura_le (p : Phase) (tr : List Tribe) (i j : Nat) (B : List Minion) : auraAtkFrom i tr j B ≤ tot p .au B := by
  induction B generalizing j with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    unfold auraAtkFrom
    rw [tot_cons]
    refine Nat.add_le_add ?_ (ih (j + 1))
    unfold rate
    cases x.aura with
    | none => exact Nat.zero_le _
    | some a =>
      have : a.atkBonus j i tr ≤ auraRate a .au := by
        cases a <;> simp only [Aura.atkBonus, auraRate] <;> first
          | exact Nat.le_refl _
          | (split <;> first | exact Nat.le_refl _ | exact Nat.zero_le _ | (split <;> first | exact Nat.le_refl _ | exact Nat.zero_le _))
      dsimp only
      omega

end Hearthstone.EarlyKill
