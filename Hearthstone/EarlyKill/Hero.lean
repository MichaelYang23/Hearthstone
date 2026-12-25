import Hearthstone.EarlyKill.Attack

/-! # 英雄攻击（第 20 条） -/

namespace Hearthstone.EarlyKill

/-! ## 场面不变，换一个阶段 -/

theorem tot_shift {p p' : Phase} {r : Rate} {f : Minion → Minion} {C : Minion → Cred} {B : List Minion}
    (h : ∀ m ∈ B, rate p' r (f m) + C m r ≤ rate p r m) : tot p' r (B.map f) + due C B r ≤ tot p r B := by
  induction B with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih fun m hm => h m (by simp [hm])
    rw [List.map_cons, tot_cons, tot_cons, due_cons]; omega

/-- 事件 `ev` 将来发生的次数少一次：少掉的那次记成欠账 -/
theorem Settled.rephase {K : Kit} {p p' : Phase} {s s' : State} {a : Abs} (h : Settled K p s a) (ev : Event) {y L : Nat}
    (hbd : s'.me.board = s.me.board) (hhand : s'.me.hand = s.me.hand) (hheal : s'.characterHeals = s.characterHeals)
    (hf : p'.fut = p.fut) (now : ∀ m, nowS p' m ≤ nowS p m)
    (rates : ∀ m ∈ s.me.board, ∀ r, r ≠ .hurt → rate p' r m + costOn p' ev m r ≤ rate p r m)
    (hurts : ∀ m ∈ s.me.board, rate p' .hurt m ≤ rate p .hurt m ∧ costOn p' ev m .hurt ≤ rate p .hurt m)
    (hT : dealt s' + heroPot p' s' + y ≤ dealt s + heroPot p s) (hw : wlife p' s' + L ≤ wlife p s) (env : Env K p' s' a) :
    Mid K p' (fun r => hitC y L r + due (costOn p' ev) s'.me.board r) 0 0 s' a := by
  obtain ⟨nT, nk, nX, cold⟩ := h.nums
  obtain ⟨⟨sta, num, -⟩, calm⟩ := h
  have z : ∀ r, val p s.me.board zero r = tot p r s.me.board := fun r => Nat.add_zero _
  have key : ∀ r, r ≠ .hurt → tot p' r s.me.board + due (costOn p' ev) s.me.board r ≤ tot p r s.me.board := fun r hr => by
    have := tot_shift (f := id) (C := costOn p' ev) (B := s.me.board) (p := p) (p' := p') (r := r) fun m hm => rates m hm r hr
    rwa [List.map_id] at this
  have futE : ∀ m, futS p' m = futS p m := fun m => by unfold futS; rw [hf]
  rw [hbd]
  generalize hg : (fun r => hitC y L r + due (costOn p' ev) s.me.board r) = g
  have v : ∀ r, r ≠ .hurt → r ≠ .face → r ≠ .ph → val p' s.me.board g r ≤ tot p r s.me.board := fun r h₁ h₂ h₃ => by
    have := key r h₁
    subst hg
    unfold val
    cases r <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | exact absurd rfl h₃ | (simp only [hitC]; omega)
  have vf : val p' s.me.board g .face ≤ tot p .face s.me.board + y := by
    have := key .face (by simp); subst hg; simp only [val, hitC]; omega
  have vp : val p' s.me.board g .ph ≤ tot p .ph s.me.board + L := by
    have := key .ph (by simp); subst hg; simp only [val, hitC]; omega
  refine shift_mid ?_ (by rw [hbd]; exact cold) (by rw [hbd]; exact calm.fresh) (by rw [hheal]; exact calm.heal) ?_ ?_ ?_ ?_ ?_ env
  · rw [hbd]
    refine ⟨by rw [hf]; exact sta.two, fun r hr => ?_, fun m hm => Nat.le_trans (now m) (sta.un m hm),
      fun m hm => by rw [futE]; exact sta.uf m hm, fun h0 => ?_, ?_, fun h0 => ?_, fun h0 => ?_, sta.both, fun h0 => ?_, sta.sane⟩
    · refine Nat.le_trans (v r ?_ ?_ ?_) (by rw [← z]; exact sta.rt r hr) <;> rintro rfl <;> cases hr
    · exact sta.uf1 (by rw [z]; exact Nat.lt_of_lt_of_le h0 (v .sf (by simp) (by simp) (by simp)))
    · have := v .bad (by simp) (by simp) (by simp); have := sta.bad; rw [z] at this; omega
    · have h0 := sta.hurt h0; rw [z] at h0
      have h1 : tot p' .hurt s.me.board ≤ tot p .hurt s.me.board := sum_le_sum fun m hm => (hurts m hm).1
      have h2 : due (costOn p' ev) s.me.board .hurt ≤ tot p .hurt s.me.board := due_le fun m hm => (hurts m hm).2
      subst hg
      simp only [val, hitC]; omega
    · have h0 := sta.bite h0; rw [z] at h0
      have := v .bite (by simp) (by simp) (by simp); omega
    · have h1 := v .pend (by simp) (by simp) (by simp)
      have h2 := sta.imp (by rw [z]; omega); rw [z] at h2
      have := v .gS (by simp) (by simp) (by simp); omega
  · rw [hbd]
    unfold phi at nT ⊢
    simp only [z] at nT
    have m₁ := Nat.mul_le_mul (v .au (by simp) (by simp) (by simp)) (Nat.add_le_add (v .sn (by simp) (by simp) (by simp)) (v .sf (by simp) (by simp) (by simp)))
    have m₂ := Nat.mul_le_mul (v .hl (by simp) (by simp) (by simp)) (show val p' s.me.board g .ph + wlife p' s' ≤ tot p .ph s.me.board + wlife p s by omega)
    have m₃ := Nat.mul_le_mul (v .gS (by simp) (by simp) (by simp)) (v .pend (by simp) (by simp) (by simp))
    have := v .w (by simp) (by simp) (by simp)
    omega
  · rw [hbd, hhand]
    have := v .kap (by simp) (by simp) (by simp); rw [z] at nk; omega
  · rw [hbd]; have h1 := num.ph; rw [z] at h1; omega
  · rw [hbd]
    have := v .pend (by simp) (by simp) (by simp)
    rcases num.n with h1 | h1
    · exact .inl h1
    · rw [z] at h1; exact .inr (by omega)
  · rw [hbd]; exact nX

theorem costOn_some {p : Phase} {ev : Event} {m : Minion} {ρ : Reaction} (h : m.trigger = some ⟨ev, ρ⟩) (r : Rate) :
    costOn p ev m r = cost p m ρ r := by
  unfold costOn; rw [h]; dsimp only; rw [ite_eq_left rfl]

theorem costOn_le {p : Phase} {ev : Event} {m : Minion} {r : Rate} {n : Nat} (h : ∀ ρ, m.trigger = some ⟨ev, ρ⟩ → cost p m ρ r ≤ n) :
    costOn p ev m r ≤ n := by
  unfold costOn
  cases ht : m.trigger with
  | none => exact Nat.zero_le _
  | some t =>
    obtain ⟨e, ρ⟩ := t
    dsimp only
    split
    · rename_i he; subst he; exact h ρ ht
    · exact Nat.zero_le _

/-- 三种事件的触发器都不会伤到自己的随从 -/
theorem local_ev {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs} (h : Mid K p g rb hot s a) {ev : Event}
    (he : ev = .attacks ∨ ev = .heroAttacks ∨ ev = .endOfTurn) :
    ∀ m ∈ s.me.board, ∀ tr, m.trigger = some tr → tr.event = ev → Local tr.reaction := by
  intro m hm tr ht e
  have hb := trig_bad h.bad0 hm ht
  rw [e] at hb
  exact (fire_hurt (p' := p) (m' := m) he hb).2

/-! ## 英雄攻击 -/

/-- 英雄攻击一次之后的阶段 -/
def Phase.hit (p : Phase) : Phase := { p with hero := p.hero - 1 }

theorem Settled.markHero {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Settled K p s a) (hp : p.now = true)
    (h0 : s.me.heroAttacks = 0) :
    Mid K p.hit (fun r => hitC s.me.heroAtk (if s.me.weaponHas Weapon.lifesteal then 1 else 0) r
      + due (costOn p.hit .heroAttacks) s.me.board r) 0 0 s.markHeroAttacked a := by
  have env := h.mid.env
  have hh : p.hero = 1 + one p := by rw [env.hero]; unfold heroNow; rw [hp, h0]; rfl
  have bad : ∀ m ∈ s.me.board, ∀ ρ, m.trigger = some ⟨.heroAttacks, ρ⟩ →
      trigRate p (nowS p m) (futS p m) (rushS p m) .heroAttacks ρ .bad = 0 := fun m hm ρ ht => trig_bad h.mid.bad0 hm ht
  refine h.rephase (p' := p.hit) (s' := s.markHeroAttacked) .heroAttacks rfl rfl rfl rfl (fun m => Nat.le_refl _) (fun m hm r hr => ?_)
    (fun m hm => ⟨?_, ?_⟩) ?_ ?_ ?_
  · have := rate_shift (p := p) (p' := p.hit) (m := m) (m' := m) (r := r) (x := 0) (ev := .heroAttacks) rfl ⟨rfl, rfl, rfl, rfl⟩
      (Nat.le_refl _) (fun ρ ht => fire_hero (by omega) (bad m hm ρ ht) r hr)
      (fun e ρ => trigRate_mono (p := p) (p' := p.hit) rfl (Nat.sub_le _ _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) e ρ r)
    omega
  · unfold rate
    refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _) _) _
    cases m.trigger with
    | none => exact Nat.le_refl _
    | some t => exact trigRate_mono (p := p) (p' := p.hit) rfl (Nat.sub_le _ _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) _ _ _
  · exact costOn_le fun ρ ht => Nat.le_trans (fire_hurt (.inr (.inl rfl)) (bad m hm ρ ht)).1 (trig_le p .hurt ht)
  · have e₁ : heroNow p s = 1 := by unfold heroNow; rw [hp, h0]; rfl
    have e₂ : heroNow p.hit s.markHeroAttacked = 0 := by
      unfold heroNow; show (if p.now then 1 - (s.me.heroAttacks + 1) else 0) = 0; split <;> omega
    show dealt s + (heroNow p.hit s.markHeroAttacked * s.me.hero.tempAtk + (p.hero - 1) * watk s) + (s.me.hero.tempAtk + watk s)
      ≤ dealt s + (heroNow p s * s.me.hero.tempAtk + p.hero * watk s)
    rw [e₁, e₂, hh, Nat.add_sub_cancel_left, Nat.add_mul]; omega
  · show (if s.me.weaponHas Weapon.lifesteal then p.hero - 1 else 0) + (if s.me.weaponHas Weapon.lifesteal then 1 else 0)
      ≤ if s.me.weaponHas Weapon.lifesteal then p.hero else 0
    split <;> omega
  · have e₂ : heroNow p.hit s.markHeroAttacked = 0 := by
      unfold heroNow; show (if p.now then 1 - (s.me.heroAttacks + 1) else 0) = 0; split <;> omega
    exact { env with hero := by rw [e₂]; show p.hero - 1 = 0 + one p; omega }

theorem damageHero0 (q : Player) : q.damageHero 0 = q := by
  have : q.hero.fatal 0 = false := by simp [Hero.fatal]
  unfold Player.damageHero
  rw [this]
  have : q.hero.takeDamage 0 = q.hero := by
    unfold Hero.takeDamage; split
    · rfl
    · simp
  simp [this]

/-- 英雄战斗的结算 -/
theorem Mid.heroClash {K : Kit} {p : Phase} {g : Cred} {s : State} {a : Abs}
    (h : Mid K p (fun r => hitC s.me.heroAtk (if s.me.weaponHas Weapon.lifesteal then 1 else 0) r + g r) 0 0 s a) {d : Target}
    (hd : d = .hero .enemy ∨ ∃ j, d = .minion .enemy j) :
    Mid K p g 0 0 (s.heroCombat d) a ∧ (s.heroCombat d).me.board = s.me.board ∧ (s.heroCombat d).me.weapon = s.me.weapon := by
  have board : ∀ (s : State) (b : Bool) (n : Nat), (s.lifesteal .friendly b n).me.board = s.me.board ∧
      (s.lifesteal .friendly b n).me.weapon = s.me.weapon := fun s b n => by cases b <;> exact ⟨rfl, rfl⟩
  rcases hd with rfl | ⟨j, rfl⟩
  · exact ⟨h.smack _ (Nat.le_refl _) (Nat.le_refl _), board _ _ _⟩
  · have hz : Mid K p g 0 0 s a := h.shrink fun r => Nat.le_add_left _ _
    show Mid K p g 0 0 (match s.opp.board[j]? with | none => s | some e₀ => _) a ∧
      (match s.opp.board[j]? with | none => s | some e₀ => _ : State).me.board = _ ∧
      (match s.opp.board[j]? with | none => s | some e₀ => _ : State).me.weapon = _
    cases he : s.opp.board[j]? with
    | none => exact ⟨hz, rfl, rfl⟩
    | some e₀ =>
      obtain ⟨f₁, f₂, f₃⟩ := foe_plain h he
      dsimp only
      rw [f₂, f₁]
      generalize hn : (if s.me.weaponHas Weapon.immuneAttacking || s.me.hero.immune then 0 else e₀.atk) = n
      have hn0 : a.bite = 0 → n = 0 := fun h0 => by rw [← hn, f₃ h0]; split <;> rfl
      have h₁ := h.strikeFoe j s.me.heroAtk (s.me.weaponHas Weapon.poisonous)
      have h₂ : Mid K p (fun r => hitC s.me.heroAtk (if s.me.weaponHas Weapon.lifesteal then 1 else 0) r + g r) 0 0
          ((s.strikeMinion .enemy j s.me.heroAtk (s.me.weaponHas Weapon.poisonous)).dealDamage (.hero .friendly) n) a := by
        show Mid K p _ 0 0 { s.strikeMinion .enemy j s.me.heroAtk (s.me.weaponHas Weapon.poisonous) with
          me := s.me.damageHero n } a
        rcases h.sta.both with h0 | h0
        · rw [hn0 h0, damageHero0]; exact h₁
        · exact h₁.heroHurt h0 n
      have h₃ : Mid K p g 0 0 (((s.strikeMinion .enemy j s.me.heroAtk (s.me.weaponHas Weapon.poisonous)).dealDamage
          (.hero .friendly) n).lifesteal .friendly (s.me.weaponHas Weapon.lifesteal)
          ((s.opp.boosted j e₀).damageDealt s.me.heroAtk)) a := h₂.leech fun r => by
        cases r <;> simp only [hitC, reduceCtorEq, ite_false, ite_true] <;> omega
      obtain ⟨b₁, b₂⟩ := board ((s.strikeMinion .enemy j s.me.heroAtk (s.me.weaponHas Weapon.poisonous)).dealDamage
          (.hero .friendly) n) (s.me.weaponHas Weapon.lifesteal) ((s.opp.boosted j e₀).damageDealt s.me.heroAtk)
      obtain ⟨_, _, _, _, e⟩ := damageHero_kept s.me n
      refine ⟨h₃, b₁.trans ?_, b₂.trans ?_⟩
      · show (s.me.damageHero n).board = _; rw [e]
      · show (s.me.damageHero n).weapon = _; rw [e]

/-- 所有随从都死了，触发器就不结算 -/
theorem fireEvent_dead {s : State} (h : ∀ m ∈ s.me.board, m.hp = 0) (ev : Event) : s.fireEvent .friendly ev = s := by
  have : ∀ i, s.fireAt .friendly ev i = s := fun i => by
    unfold State.fireAt
    show (match s.me.board[i]? with | some m => _ | none => _) = s
    cases hi : s.me.board[i]? with
    | none => rfl
    | some m =>
      dsimp only
      cases m.trigger with
      | none => rfl
      | some tr =>
        dsimp only
        rw [ite_eq_right (by rw [h m (List.mem_of_getElem? hi)]; omega)]
  show (List.range s.me.board.length).foldl (fun x i => x.fireAt .friendly ev i) s = s
  generalize List.range s.me.board.length = l
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, this]; exact ih

/-- 英雄攻击 -/
theorem Settled.heroAttack {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Settled K p s a) (hp : p.now = true) {d : Target}
    {x : State} (hx : s.heroAttack d = some x) : ∃ b, (b = a ∨ b ∈ a.attacks) ∧ Run K p.hit x b := by
  obtain ⟨hok, hx'⟩ := State.heroAttack_some hx
  rw [hx']
  clear hx hx'
  have env := h.mid.env
  have tgt : (d = .hero .enemy ∨ ∃ j, d = .minion .enemy j) ∧ s.me.heroCanAttack = true := by
    unfold State.heroAttackOk State.targetOk at hok
    split at hok
    · simp only [Bool.and_eq_true] at hok; exact ⟨.inl rfl, hok.1.1⟩
    · split at hok
      · cases hok
      · simp only [Bool.and_eq_true] at hok; exact ⟨.inr ⟨_, rfl⟩, hok.1.1.1⟩
    · cases hok
  obtain ⟨hd, hc⟩ := tgt
  have h0 : s.me.heroAttacks = 0 := by
    simp only [Player.heroCanAttack, Bool.and_eq_true, decide_eq_true_eq] at hc
    have : s.me.heroMaxAttacks = 1 := by
      unfold Player.heroMaxAttacks Player.weaponHas
      cases hw : s.me.weapon with
      | none => rfl
      | some w => simp [(env.weapon w hw).1]
    omega
  have h₁ := h.markHero hp h0
  have calm : Calm s.markHeroAttacked := ⟨h.calm.dmg, h.calm.heal, h.calm.fresh, h.calm.oDmg, h.calm.oFresh⟩
  unfold State.doHeroAttack
  rw [attackSecrets_nil h₁.env.oSec.1]
  dsimp only
  rw [calm.firePending]
  have h₂ := Mid.heroClash (s := s.markHeroAttacked) (g := due (costOn p.hit .heroAttacks) s.me.board) h₁ hd
  split
  · obtain ⟨h₃, hb, hw⟩ := h₂
    revert h₃ hb hw
    generalize s.markHeroAttacked.heroCombat d = s₁
    intro h₃ hb hw
    have hb : s₁.me.board = s.me.board := hb
    have hw : s₁.me.weapon = s.me.weapon := hw
    -- 触发器
    have fire : ∀ {s₂ : State}, s₂.me.board = s.me.board → Mid K p.hit (due (costOn p.hit .heroAttacks) s.me.board) 0 0 s₂ a →
        Run K p.hit (s₂.fireEvent .friendly .heroAttacks) a := fun e h => by
      refine ⟨0, Mid.fireEvent (g := zero) (local_ev h (.inr (.inl rfl))) (Nat.le_refl _) ?_⟩
      rw [e]; exact h.shrink fun r => by rw [zero_apply]; omega
    unfold State.wearWeapon
    cases hw₁ : s₁.me.weapon with
    | none => exact ⟨a, .inl rfl, fire hb h₃⟩
    | some w =>
      dsimp only
      split
      · unfold State.destroyWeapon
        rw [hw₁]
        dsimp only
        rcases (h₃.env.weapon w hw₁).2 with hdr | ⟨h0, hdr⟩
        · rw [hdr]; exact ⟨a, .inl rfl, fire hb h₃.unarm⟩
        · rw [hdr]
          refine ⟨a.killAll, .inr ?_, ?_⟩
          · unfold Abs.attacks
            exact List.mem_append.mpr (.inr (by rw [ite_eq_right h0]; exact List.mem_singleton.mpr rfl))
          · have r := Run.doom (s := { s₁ with me := { s₁.me with weapon := none } })
              ⟨0, (h₃.unarm).shrink (g' := zero) fun r => Nat.zero_le _⟩
            show Run K p.hit (((Effect.all ⟨false, true, false, true⟩ [.destroy]).apply none
              { s₁ with me := { s₁.me with weapon := none } }).fireEvent .friendly .heroAttacks) _
            rw [fireEvent_dead ?_]
            · exact r
            · intro m hm
              have hm : m ∈ s₁.me.board.map fun m => Hit.onMinionAll [.destroy] m := hm
              obtain ⟨y, -, rfl⟩ := List.mem_map.mp hm
              rfl
      · refine ⟨a, .inl rfl, fire hb ?_⟩
        refine h₃.side0 (s' := { s₁ with me := { s₁.me with weapon := some { w with durability := w.durability - 1 } } }) rfl
          (fun _ => Nat.le_refl _) ?_ ?_ ?_ (Nat.le_refl _) (Nat.le_refl _)
        · have hw₂ : ∀ w', some { w with durability := w.durability - 1 } = some w' → w'.windfury = false ∧
              (w'.deathrattle = none ∨ a.wd ≠ 0 ∧ w'.deathrattle = some (.all ⟨false, true, false, true⟩ [.destroy])) :=
            fun w' hw' => by cases hw'; exact h₃.env.weapon w hw₁
          exact { h₃.env with weapon := hw₂ }
        · unfold wlife Player.weaponHas
          rw [hw₁]; rfl
        · unfold heroPot watk
          rw [hw₁]; exact Nat.le_refl _
  · exact ⟨a, .inl rfl, 0, h₁.shrink fun r => Nat.zero_le _⟩

end Hearthstone.EarlyKill
