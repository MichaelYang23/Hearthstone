import Hearthstone.EarlyKill.Shift

/-! # 随从攻击（第 20 条）

攻击敌方英雄的伤害早就算在 `T` 里了：攻击一次，把随从少掉的那次攻击记成欠账，再用它抵伤害。 -/

namespace Hearthstone.EarlyKill

/-- 发起一次攻击之后的随从 -/
def marked (m : Minion) : Minion := { m with attacks := m.attacks + 1, stealth := false }

/-- 能攻击的随从，这回合还能攻击的次数至少是 1；攻击一次就少 1 -/
theorem can_attack {p : Phase} (hp : p.now = true) {m : Minion} {atk : Nat} {b : Bool}
    (h : ({ m with atk } : Minion).canAttack b = true) :
    (nowS p (marked m) + 1 = nowS p m ∧ rushS p (marked m) = 0 ∧ rushS p m = 0) ∨
      (b = false ∧ nowS p (marked m) = 0 ∧ nowS p m = 0 ∧ rushS p (marked m) + 1 = rushS p m) := by
  have h : (!m.frozen && atk != 0 && decide (m.attacks < m.maxAttacks) && (!m.sick || m.charge || (m.rush && !b))) = true := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, h₁⟩, h₂⟩ := h
  have e : (marked m).maxAttacks = m.maxAttacks := rfl
  unfold nowS rushS
  rw [hp, e]
  show ((if (true && (!m.sick || m.charge)) = true then m.maxAttacks - (m.attacks + 1) else 0) + 1 = _ ∧
      (if (true && m.sick && !m.charge && m.rush) = true then m.maxAttacks - (m.attacks + 1) else 0) = 0 ∧ _) ∨
    (_ ∧ (if (true && (!m.sick || m.charge)) = true then m.maxAttacks - (m.attacks + 1) else 0) = 0 ∧ _ ∧
      (if (true && m.sick && !m.charge && m.rush) = true then m.maxAttacks - (m.attacks + 1) else 0) + 1 = _)
  revert h₂
  cases m.sick <;> cases m.charge <;> cases m.rush <;> cases b <;> simp <;> omega

/-- 攻击一次留下的欠账：`x` 是能打到英雄脸上的伤害 -/
def atkC (p : Phase) (m : Minion) (x : Nat) : Cred := fun r =>
  costOn p .attacks (marked m) r + (match r with | .face => x | .ph => if m.lifesteal then 1 else 0 | _ => 0)

/-- 随从自己少掉的那次攻击，值多少 -/
def saved (p : Phase) (m : Minion) : Cred
  | .sn => nowS p m - nowS p (marked m)
  | .sr => rushS p m - rushS p (marked m)
  | .ph => if m.lifesteal then 1 else 0
  | .w => (nowS p m - nowS p (marked m)) * m.atk
  | _ => 0

theorem rate_marked {p : Phase} {m : Minion} (hb : rate p .bad m = 0)
    (h : nowS p (marked m) + rushS p (marked m) + 1 = nowS p m + rushS p m) (h₁ : nowS p (marked m) ≤ nowS p m)
    (h₂ : rushS p (marked m) ≤ rushS p m) (r : Rate) (hr : r ≠ .hurt) :
    rate p r (marked m) + (costOn p .attacks (marked m) r + saved p m r) ≤ rate p r m := by
  refine rate_shift (p := p) (p' := p) (m := m) (m' := marked m) rfl ⟨rfl, rfl, rfl, rfl⟩ ?_ (fun ρ ht => ?_) (fun e ρ => ?_)
  · have hf : futS p (marked m) = futS p m := rfl
    cases r with
    | sn => show nowS p (marked m) + (nowS p m - nowS p (marked m)) ≤ nowS p m; omega
    | sr => show rushS p (marked m) + (rushS p m - rushS p (marked m)) ≤ rushS p m; omega
    | ph =>
      show (if m.lifesteal then nowS p (marked m) + rushS p (marked m) + futS p m else 0) + (if m.lifesteal then 1 else 0)
        ≤ if m.lifesteal then nowS p m + rushS p m + futS p m else 0
      split <;> omega
    | w =>
      show nowS p (marked m) * m.atk + futS p m * (m.atk - m.tempAtk) + (nowS p m - nowS p (marked m)) * m.atk
        ≤ nowS p m * m.atk + futS p m * (m.atk - m.tempAtk)
      have : nowS p m * m.atk = nowS p (marked m) * m.atk + (nowS p m - nowS p (marked m)) * m.atk := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    | _ => exact Nat.le_refl _
  · have hb' : trigRate p (nowS p m) (futS p m) (rushS p m) .attacks ρ .bad = 0 := by
      have := trig_le p .bad ht; dsimp only at this; omega
    exact fire_attacks (m := marked m) hb' (by omega) r hr
  · exact trigRate_mono rfl (Nat.le_refl _) (Nat.le_refl _) h₁ h₂ e ρ r

theorem rate_marked_hurt {p : Phase} {m : Minion} (hb : rate p .bad m = 0)
    (h₁ : nowS p (marked m) ≤ nowS p m) (h₂ : rushS p (marked m) ≤ rushS p m) :
    rate p .hurt (marked m) ≤ rate p .hurt m ∧ costOn p .attacks (marked m) .hurt ≤ rate p .hurt m ∧
      ∀ ρ, m.trigger = some ⟨.attacks, ρ⟩ → Local ρ := by
  have key : ∀ ρ, m.trigger = some ⟨.attacks, ρ⟩ → cost p (marked m) ρ .hurt ≤ rate p .hurt m ∧ Local ρ := fun ρ ht => by
    have hb' : trigRate p (nowS p m) (futS p m) (rushS p m) .attacks ρ .bad = 0 := by
      have := trig_le p .bad ht; dsimp only at this; omega
    obtain ⟨k₁, k₂⟩ := fire_hurt (p' := p) (m' := marked m) (.inl rfl) hb'
    exact ⟨Nat.le_trans k₁ (trig_le p .hurt ht), k₂⟩
  refine ⟨?_, ?_, fun ρ ht => (key ρ ht).2⟩
  · unfold rate
    show bodyRate p (marked m) .hurt + (match m.trigger with | some t => trigRate p (nowS p (marked m)) (futS p m) (rushS p (marked m)) t.event t.reaction .hurt | none => 0) + _ + _ + _ ≤ _
    have : (match m.trigger with | some t => trigRate p (nowS p (marked m)) (futS p m) (rushS p (marked m)) t.event t.reaction .hurt | none => 0)
        ≤ (match m.trigger with | some t => trigRate p (nowS p m) (futS p m) (rushS p m) t.event t.reaction .hurt | none => 0) := by
      split
      · exact trigRate_mono rfl (Nat.le_refl _) (Nat.le_refl _) h₁ h₂ _ _ _
      · exact Nat.le_refl _
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left this _) _) _) _
  · unfold costOn
    show (match m.trigger with | some tr => if tr.event = Event.attacks then cost p (marked m) tr.reaction else zero | none => zero) .hurt ≤ _
    cases ht : m.trigger with
    | none => exact Nat.zero_le _
    | some t =>
      obtain ⟨e, ρ⟩ := t
      dsimp only
      split
      · rename_i he; subst he; exact (key ρ ht).1
      · exact Nat.zero_le _

theorem nowS_marked (p : Phase) (m : Minion) : nowS p (marked m) ≤ nowS p m := by
  have e : (marked m).maxAttacks = m.maxAttacks := rfl
  unfold nowS
  rw [e]
  show (if (p.now && (!m.sick || m.charge)) = true then m.maxAttacks - (m.attacks + 1) else 0) ≤ _
  split <;> omega

theorem sum_upd {f : Minion → Minion} (g : Minion → Nat) (hg : ∀ m, g (f m) = g m) (B : List Minion) (i : Nat) :
    ((updateAt f B i).map g).sum = (B.map g).sum := by
  have := sum_updateAt g f B i
  cases hi : B[i]? with
  | none => rw [hi] at this; exact this
  | some m => rw [hi] at this; dsimp only at this; have := hg m; omega

theorem sum_marked (g : Minion → Nat) (hg : ∀ m, g (marked m) = g m) (B : List Minion) (i : Nat) :
    ((updateAt marked B i).map g).sum = (B.map g).sum := sum_upd g hg B i

/-- 发起攻击：少掉的那次攻击，变成能打到英雄脸上的伤害 -/
theorem Settled.mark {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Settled K p s a) {i : Nat} {m : Minion}
    (hi : s.me.board[i]? = some m) {dn dr x : Nat} (h₁ : nowS p (marked m) + dn = nowS p m)
    (h₂ : rushS p (marked m) + dr = rushS p m) (h₃ : dn + dr = 1) (hx : x = dn * (m.atk + tot p .au s.me.board)) :
    Mid K p (atkC p m x) 0 0 (s.markAttacked i) { a with sn := a.sn - dn, sr := a.sr - dr } ∧ dn ≤ a.sn ∧ dr ≤ a.sr := by
  obtain ⟨nT, nk, nX, cold⟩ := h.nums
  obtain ⟨mid, calm⟩ := h
  obtain ⟨sta, num, env⟩ := mid
  have hm := List.mem_of_getElem? hi
  have hb : rate p .bad m = 0 := bad_zero (by have := sta.bad; unfold val at this; exact this) hm
  have e₁ : nowS p m - nowS p (marked m) = dn := by omega
  have e₂ : rushS p m - rushS p (marked m) = dr := by omega
  obtain ⟨u₁, u₂, -⟩ := rate_marked_hurt hb (nowS_marked p m) (by omega)
  -- 每一种影响
  have up : ∀ r, tot p r (updateAt marked s.me.board i) + rate p r m = tot p r s.me.board + rate p r (marked m) := fun r => by
    have := sum_updateAt (rate p r) marked s.me.board i
    rw [hi] at this; exact this
  have key : ∀ r, r ≠ .hurt →
      tot p r (updateAt marked s.me.board i) + (costOn p .attacks (marked m) r + saved p m r) ≤ tot p r s.me.board := fun r hr => by
    have := up r; have := rate_marked hb (by omega) (nowS_marked p m) (by omega) r hr; omega
  have khurt : tot p .hurt (updateAt marked s.me.board i) ≤ tot p .hurt s.me.board := by have := up .hurt; omega
  have khurt' : rate p .hurt m ≤ tot p .hurt s.me.board := rate_le_tot hm
  have z : ∀ r, val p s.me.board zero r = tot p r s.me.board := fun r => Nat.add_zero _
  have v : ∀ r, r ≠ .hurt → r ≠ .face → val p (updateAt marked s.me.board i) (atkC p m x) r ≤ tot p r s.me.board := fun r h₁ h₂ => by
    have := key r h₁
    unfold val atkC
    cases r <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | (simp only [saved] at this ⊢; omega)
  have vsn : val p (updateAt marked s.me.board i) (atkC p m x) .sn + dn ≤ tot p .sn s.me.board := by
    have := key .sn (by simp); simp only [saved, e₁] at this
    show tot p .sn _ + (costOn p .attacks (marked m) .sn + 0) + _ ≤ _; omega
  have vsr : val p (updateAt marked s.me.board i) (atkC p m x) .sr + dr ≤ tot p .sr s.me.board := by
    have := key .sr (by simp); simp only [saved, e₂] at this
    show tot p .sr _ + (costOn p .attacks (marked m) .sr + 0) + _ ≤ _; omega
  have vw : val p (updateAt marked s.me.board i) (atkC p m x) .w + dn * m.atk ≤ tot p .w s.me.board := by
    have := key .w (by simp); simp only [saved, e₁] at this
    show tot p .w _ + (costOn p .attacks (marked m) .w + 0) + _ ≤ _; omega
  have vf : val p (updateAt marked s.me.board i) (atkC p m x) .face ≤ tot p .face s.me.board + x := by
    have := key .face (by simp); simp only [saved] at this
    show tot p .face _ + (costOn p .attacks (marked m) .face + x) ≤ _; omega
  have asn : tot p .sn s.me.board ≤ a.sn := by have := sta.rt .sn rfl; rwa [z] at this
  have asr : tot p .sr s.me.board ≤ a.sr := by have := sta.rt .sr rfl; rwa [z] at this
  refine ⟨?_, by omega, by omega⟩
  refine shift_mid (s := s.markAttacked i) ?_ (fun y hy => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨sta.two, fun r hr => ?_, fun y hy => ?_, fun y hy => ?_, fun h0 => ?_, ?_, fun h0 => ?_, fun h0 => ?_, sta.both,
      fun h0 => ?_, fun y hy => ?_⟩
    · have hh := sta.rt r hr
      rw [z] at hh
      cases r <;> first
        | (cases hr; done)
        | (show val p (updateAt marked s.me.board i) (atkC p m x) .sn ≤ a.sn - dn; omega)
        | (show val p (updateAt marked s.me.board i) (atkC p m x) .sr ≤ a.sr - dr; omega)
        | exact Nat.le_trans (v _ (by simp) (by simp)) hh
    · rcases mem_updateAt hy with hy' | ⟨w, hw, rfl⟩
      · exact sta.un y hy'
      · exact Nat.le_trans (nowS_marked p w) (sta.un w hw)
    · rcases mem_updateAt hy with hy' | ⟨w, hw, rfl⟩
      · exact sta.uf y hy'
      · exact sta.uf w hw
    · exact sta.uf1 (by rw [z]; exact Nat.lt_of_lt_of_le h0 (v .sf (by simp) (by simp)))
    · have := v .bad (by simp) (by simp); have := sta.bad; rw [z] at this; exact Nat.le_zero.mp (by
        show val p (updateAt marked s.me.board i) (atkC p m x) .bad ≤ 0; omega)
    · have h0 := sta.hurt h0; rw [z] at h0
      show tot p .hurt (updateAt marked s.me.board i) + (costOn p .attacks (marked m) .hurt + 0) = 0
      omega
    · have h0 := sta.bite h0; rw [z] at h0
      have := v .bite (by simp) (by simp)
      show val p (updateAt marked s.me.board i) (atkC p m x) .bite = 0
      omega
    · have := v .pend (by simp) (by simp)
      have h1 := sta.imp (by rw [z]; exact Nat.le_trans h0 this); rw [z] at h1
      have := v .gS (by simp) (by simp)
      show val p (updateAt marked s.me.board i) (atkC p m x) .gS = 0
      omega
    · rcases mem_updateAt hy with hy' | ⟨w, hw, rfl⟩
      · exact sta.sane y hy'
      · exact sta.sane w hw
  · rcases mem_updateAt hy with hy' | ⟨w, hw, rfl⟩
    · exact cold y hy'
    · exact cold w hw
  · show freshes (updateAt marked s.me.board i) = 0
    unfold freshes; rw [sum_marked fresh1 fun _ => rfl]; exact calm.fresh
  · have hh := calm.heal
    unfold State.characterHeals State.minionHeals healCount at hh ⊢
    show ((updateAt marked s.me.board i).map Minion.healed).sum + _ + _ + _ = 0
    rw [sum_marked Minion.healed fun _ => rfl]; exact hh
  · show dealt s + heroPot p s + phi (val p (updateAt marked s.me.board i) (atkC p m x))
      (val p (updateAt marked s.me.board i) (atkC p m x) .ph + wlife p s) ≤ a.T
    unfold phi at nT ⊢
    simp only [z] at nT
    have w₁ := v .au (by simp) (by simp)
    have w₂ := v .sf (by simp) (by simp)
    have m₁ := Nat.mul_le_mul w₁ (show val p (updateAt marked s.me.board i) (atkC p m x) .sn
      + val p (updateAt marked s.me.board i) (atkC p m x) .sf ≤ tot p .sn s.me.board + tot p .sf s.me.board - dn by omega)
    have m₂ := Nat.mul_le_mul (v .hl (by simp) (by simp)) (Nat.add_le_add_right (v .ph (by simp) (by simp)) (wlife p s))
    have m₃ := Nat.mul_le_mul (v .gS (by simp) (by simp)) (v .pend (by simp) (by simp))
    have m₄ : tot p .au s.me.board * (tot p .sn s.me.board + tot p .sf s.me.board - dn) + dn * tot p .au s.me.board
        = tot p .au s.me.board * (tot p .sn s.me.board + tot p .sf s.me.board) := by
      rw [Nat.mul_comm dn, ← Nat.mul_add]; congr 1; omega
    rw [Nat.mul_add] at hx
    omega
  · have := v .kap (by simp) (by simp)
    show s.me.hand.length + val p (updateAt marked s.me.board i) (atkC p m x) .kap ≤ a.k
    rw [z] at nk; omega
  · have := v .ph (by simp) (by simp)
    have h1 := num.ph; rw [z] at h1
    show val p (updateAt marked s.me.board i) (atkC p m x) .ph + wlife p s ≤ a.ph
    omega
  · have := v .pend (by simp) (by simp)
    show 20 ≤ a.n ∨ (updateAt marked s.me.board i).length + val p (updateAt marked s.me.board i) (atkC p m x) .pend ≤ a.n
    rw [updateAt_length]
    rcases num.n with h1 | h1
    · exact .inl h1
    · rw [z] at h1; exact .inr (by omega)
  · show misses (updateAt marked s.me.board i) ≤ a.X
    unfold misses; rw [sum_marked missing fun _ => rfl]; exact nX
  · exact { env with len := by show (updateAt marked s.me.board i).length ≤ 7; rw [updateAt_length]; exact env.len }

theorem Calm.mark {s : State} (h : Calm s) (i : Nat) : Calm (s.markAttacked i) := by
  refine ⟨?_, ?_, ?_, h.oDmg, h.oFresh⟩
  · show ((updateAt marked s.me.board i).map Minion.damaged).sum = 0
    rw [sum_marked Minion.damaged fun _ => rfl]; exact h.dmg
  · have hh := h.heal
    unfold State.characterHeals State.minionHeals healCount at hh ⊢
    show ((updateAt marked s.me.board i).map Minion.healed).sum + _ + _ + _ = 0
    rw [sum_marked Minion.healed fun _ => rfl]; exact hh
  · show ((updateAt marked s.me.board i).map fresh1).sum = 0
    rw [sum_marked fresh1 fun _ => rfl]; exact h.fresh

/-! ## 战斗 -/

/-- 攻击触发器只会是这几种：不改变自己的攻击力 -/
theorem attack_react_board {p : Phase} {nw ft rs : Nat} (h1 : 1 ≤ nw + rs) {ρ : Reaction}
    (hb : trigRate p nw ft rs .attacks ρ .bad = 0) (s : State) (i : Nat) :
    ∃ y, (s.react .friendly i ρ).me.board = updateAt (fun m : Minion => m.buff 0 y) s.me.board i ∨
      (s.react .friendly i ρ).me.board = s.me.board := by
  cases ρ with
  | gain x y =>
    have : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        have : (nw + rs + ft) * (x + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
        simp only [trigRate, ite_eq_right this] at hb; omega
    subst this
    exact ⟨y, .inl rfl⟩
  | gainArmor n => exact ⟨0, .inr rfl⟩
  | hero mine hits => exact ⟨0, .inr (by cases mine <;> first | exact onPlayerAll_board hits s.me | rfl)⟩
  | _ => cases hb

theorem hit1_mem {a : Abs} (h : a.bite ≠ 0) {dn dr : Nat} (h₃ : dn + dr = 1) (h₁ : dn ≤ a.sn) (h₂ : dr ≤ a.sr) :
    Abs.hit1 { a with sn := a.sn - dn, sr := a.sr - dr } ∈ a.attacks := by
  unfold Abs.attacks
  rw [ite_eq_right h]
  refine List.mem_append.mpr (.inl (List.mem_append.mpr ?_))
  have : (dn = 1 ∧ dr = 0) ∨ (dn = 0 ∧ dr = 1) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl (by rw [ite_eq_right (show a.sn ≠ 0 by omega)]; exact List.mem_singleton.mpr rfl)
  · exact .inr (by rw [ite_eq_right (show a.sr ≠ 0 by omega)]; exact List.mem_singleton.mpr rfl)

/-- 攻击次数多算几次，也还盖得住 -/
theorem Mid.more {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs} {dn dr : Nat}
    (h : Mid K p g rb hot s { a with sn := a.sn - dn, sr := a.sr - dr }) : Mid K p g rb hot s a := by
  obtain ⟨⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂⟩, ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩, env⟩ := h
  refine ⟨⟨a₁, fun r hr => ?_, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂⟩, ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩, { env with }⟩
  have := a₂ r hr
  cases r <;> first
    | (cases hr; done)
    | exact this
    | exact Nat.le_trans this (Nat.sub_le _ _)

/-- 自己的一个随从在战斗中受伤 -/
theorem Run.struck {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Run K p s a) (i n : Nat) (b : Bool) :
    Run K p (s.strikeMinion .friendly i n b) a.hit1 := by
  obtain ⟨hot, h⟩ := h
  have c : BChg p 0 (1 * tot p .gD s.me.board) (1 * tot p .dD s.me.board) 0 1 s.me.board
      (updateAt (fun m : Minion => m.strike n b) s.me.board i) := BChg.updAt (fun m _ => Pt.strike p m n b) i
  have hX := h.missX
  have hl := h.lenN
  have hm := misses_le (updateAt (fun m : Minion => m.strike n b) s.me.board i)
  have hlen := c.len
  have hmiss := c.miss
  have gd : tot p .gD s.me.board ≤ a.gD := h.sta.rt .gD rfl
  have dd : tot p .dD s.me.board ≤ a.dD := h.sta.rt .dD rfl
  exact h.hurt (dT := a.gD) (dk := a.dD) (x := min (min 7 a.n) (a.X + 1)) c (by omega) (by omega) (by omega)

/-- 能打到英雄脸上的 `x` 点伤害，和 `L` 次治疗 -/
def hitC (x L : Nat) : Cred
  | .face => x
  | .ph => L
  | _ => 0

/-- 用 `n ≤ x` 点伤害打敌方英雄，再结算吸血 -/
theorem Mid.smack {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs} {x L n : Nat} {b : Bool} (k : Nat)
    (h : Mid K p (fun r => hitC x L r + g r) rb hot s a) (hn : n ≤ x) (hL : (if b then 1 else 0) ≤ L) :
    Mid K p g rb hot ((s.dealDamage (.hero .enemy) n).lifesteal .friendly b k) a := by
  have h₁ : Mid K p (fun r => hitC 0 L r + g r) rb hot (s.dealDamage (.hero .enemy) n) a := h.face fun r => by
    cases r <;> simp only [hitC, reduceCtorEq, ite_false, ite_true] <;> omega
  exact h₁.leech fun r => by
    cases r <;> simp only [hitC, reduceCtorEq, ite_false, ite_true] <;> omega

theorem strike0 (s : State) (i : Nat) (b : Bool) : s.strikeMinion .friendly i 0 b = s := by
  have : (fun m : Minion => m.strike 0 b) = fun m => m := funext fun m => by unfold Minion.strike; rw [ite_eq_left rfl]
  show { s with me := { s.me with board := updateAt (fun m : Minion => m.strike 0 b) s.me.board i } } = s
  rw [this, updateAt_id]

/-- 和一个敌方随从战斗 -/
theorem Mid.clash {K : Kit} {p : Phase} {x L : Nat} {s : State} {a : Abs} (h : Mid K p (hitC x L) 0 0 s a) (M : Minion)
    (hL : (if M.lifesteal then 1 else 0) ≤ L) (i j : Nat) :
    Run K p (s.combat M i (.minion .enemy j)) a ∨ (a.bite ≠ 0 ∧ Run K p (s.combat M i (.minion .enemy j)) a.hit1) := by
  have z : ∀ r, zero r ≤ hitC x L r := fun r => Nat.zero_le _
  show Run K p (match s.opp.board[j]? with
     | none => s
     | some e₀ => _) a ∨ (a.bite ≠ 0 ∧ Run K p (match s.opp.board[j]? with
     | none => s
     | some e₀ => _) a.hit1)
  cases he : s.opp.board[j]? with
  | none => exact .inl ⟨0, h.shrink z⟩
  | some e₀ =>
    obtain ⟨-, f₂, f₃⟩ := foe_plain h he
    obtain ⟨f₁, -, -⟩ := foe_plain h he
    dsimp only
    generalize s.opp.boosted j e₀ = e at f₁ f₂ ⊢
    have h₁ : Mid K p zero 0 0 (s.lifesteal .friendly M.lifesteal (e.damageDealt M.atk)) a := h.leech fun r => by
      cases r <;> simp only [hitC, zero_apply, reduceCtorEq, ite_false, ite_true] <;> omega
    have h₂ := h₁.strikeFoe j M.atk M.poisonous
    have eq : ∀ n b, ((((s.strikeMinion .enemy j M.atk M.poisonous).strikeMinion .friendly i n b).lifesteal .friendly M.lifesteal
          (e.damageDealt M.atk)).lifesteal .enemy e.lifesteal (M.damageDealt n))
        = (((s.lifesteal .friendly M.lifesteal (e.damageDealt M.atk)).strikeMinion .enemy j M.atk M.poisonous).strikeMinion
          .friendly i n b) := fun n b => by
      rw [f₂]; cases M.lifesteal <;> rfl
    rw [eq]
    by_cases h0 : a.bite = 0
    · rw [f₁, f₃ h0, strike0]; exact .inl ⟨0, h₂⟩
    · exact .inr ⟨h0, Run.struck ⟨0, h₂⟩ i _ _⟩

/-- 随从攻击：伤害早就算在 `T` 里；攻击敌方随从时自己可能受伤 -/
theorem Settled.attack {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Settled K p s a) (hp : p.now = true) {i : Nat}
    {d : Target} {x : State} (hx : s.attack i d = some x) : ∃ b, (b = a ∨ b ∈ a.attacks) ∧ Run K p x b := by
  obtain ⟨m, hi, hok, rfl⟩ := State.attack_some hx
  -- 目标是谁，决定这次攻击用掉的是哪一种次数
  have tgt : (d = .hero .enemy ∧ (s.me.boosted i m).canAttack true = true) ∨
      ((∃ j, d = .minion .enemy j) ∧ (s.me.boosted i m).canAttack false = true) := by
    unfold State.attackOk State.targetOk at hok
    split at hok
    · simp only [Bool.and_eq_true] at hok; exact .inl ⟨rfl, hok.1.1⟩
    · split at hok
      · cases hok
      · simp only [Bool.and_eq_true] at hok; exact .inr ⟨⟨_, rfl⟩, hok.1.1.1⟩
    · cases hok
  obtain ⟨dn, dr, h₁, h₂, h₃, h₄⟩ : ∃ dn dr, nowS p (marked m) + dn = nowS p m ∧ rushS p (marked m) + dr = rushS p m ∧
      dn + dr = 1 ∧ (d = .hero .enemy → dn = 1) := by
    rcases tgt with ⟨hd, hc⟩ | ⟨⟨j, hd⟩, hc⟩
    · rcases can_attack hp hc with ⟨k₁, k₂, k₃⟩ | ⟨k₀, -⟩
      · exact ⟨1, 0, k₁, by omega, rfl, fun _ => rfl⟩
      · cases k₀
    · rcases can_attack hp hc with ⟨k₁, k₂, k₃⟩ | ⟨-, k₁, k₂, k₃⟩
      · exact ⟨1, 0, k₁, by omega, rfl, fun _ => rfl⟩
      · exact ⟨0, 1, by omega, k₃, rfl, fun e => by rw [hd] at e; cases e⟩
  obtain ⟨h₅, h₆, h₇⟩ := h.mark hi h₁ h₂ h₃ rfl
  have hb : rate p .bad m = 0 := bad_zero h.mid.bad0 (List.mem_of_getElem? hi)
  obtain ⟨-, -, hloc⟩ := rate_marked_hurt hb (nowS_marked p m) (by omega)
  have calm := h.calm.mark i
  have hsec : (s.markAttacked i).opp.secrets = [] := h.mid.env.oSec.1
  unfold State.doAttack
  rw [attackSecrets_nil hsec]
  dsimp only
  rw [calm.firePending]
  have hi₁ : (s.markAttacked i).me.board[i]? = some (marked m) := by
    show (updateAt marked s.me.board i)[i]? = _
    rw [getElem?_updateAt, ite_eq_left rfl, hi]; rfl
  have hau : tot p .au (s.markAttacked i).me.board ≤ tot p .au s.me.board := by
    have h1 := sum_updateAt (rate p .au) marked s.me.board i
    rw [hi] at h1
    have h2 := rate_marked hb (by omega) (nowS_marked p m) (by omega) .au (by simp)
    show ((updateAt marked s.me.board i).map (rate p .au)).sum ≤ (s.me.board.map (rate p .au)).sum
    dsimp only at h1
    omega
  -- 攻击触发器
  obtain ⟨m₂, h₈, hi₂, ha, hl, hau₂⟩ : ∃ m₂, Mid K p (hitC (dn * (m.atk + tot p .au s.me.board)) (if m.lifesteal then 1 else 0)) 0 0
      ((s.markAttacked i).fireAt .friendly .attacks i) { a with sn := a.sn - dn, sr := a.sr - dr } ∧
      ((s.markAttacked i).fireAt .friendly .attacks i).me.board[i]? = some m₂ ∧ m₂.atk = m.atk ∧ m₂.lifesteal = m.lifesteal ∧
      tot p .au ((s.markAttacked i).fireAt .friendly .attacks i).me.board ≤ tot p .au s.me.board := by
    have e : (s.markAttacked i).fireAt .friendly .attacks i = match m.trigger with
        | some tr => if tr.event = Event.attacks ∧ 0 < m.hp then (s.markAttacked i).react .friendly i tr.reaction else s.markAttacked i
        | none => s.markAttacked i := by
      unfold State.fireAt
      show (match (s.markAttacked i).me.board[i]? with | some m => _ | none => _) = _
      rw [hi₁]; rfl
    have still : ∃ m₂, Mid K p (hitC (dn * (m.atk + tot p .au s.me.board)) (if m.lifesteal then 1 else 0)) 0 0
        (s.markAttacked i) { a with sn := a.sn - dn, sr := a.sr - dr } ∧
        (s.markAttacked i).me.board[i]? = some m₂ ∧ m₂.atk = m.atk ∧ m₂.lifesteal = m.lifesteal ∧
        tot p .au (s.markAttacked i).me.board ≤ tot p .au s.me.board :=
      ⟨marked m, h₅.shrink fun r => by unfold atkC; cases r <;> simp only [hitC] <;> omega, hi₁, rfl, rfl, hau⟩
    rw [e]
    cases ht : m.trigger with
    | none => exact still
    | some tr =>
      obtain ⟨ev, ρ⟩ := tr
      dsimp only
      by_cases hc : ev = Event.attacks ∧ 0 < m.hp
      · rw [ite_eq_left hc]
        obtain ⟨he, -⟩ := hc
        subst he
        have hb' : trigRate p (nowS p m) (futS p m) (rushS p m) .attacks ρ .bad = 0 := by
          have := trig_le p .bad ht; dsimp only at this; omega
        have h₉ : Mid K p (hitC (dn * (m.atk + tot p .au s.me.board)) (if m.lifesteal then 1 else 0)) 0 0
            ((s.markAttacked i).react .friendly i ρ) { a with sn := a.sn - dn, sr := a.sr - dr } := by
          refine h₅.react hi₁ (hloc ρ ht) (fun r => ?_) (Nat.zero_le _)
          have : costOn p .attacks (marked m) r = cost p (marked m) ρ r := by
            unfold costOn
            show (match m.trigger with | some tr => if tr.event = Event.attacks then cost p (marked m) tr.reaction else zero | none => zero) r = _
            rw [ht]; rfl
          unfold atkC
          rw [this]
          cases r <;> simp only [hitC] <;> omega
        obtain ⟨y, hy | hy⟩ := attack_react_board (p := p) (ft := futS p m) (show 1 ≤ nowS p m + rushS p m by omega) hb' (s.markAttacked i) i
        · refine ⟨(marked m).buff 0 y, h₉, ?_, rfl, rfl, ?_⟩
          · rw [hy, getElem?_updateAt, ite_eq_left rfl, hi₁]; rfl
          · rw [hy]
            refine Nat.le_trans (Nat.le_of_eq ?_) hau
            exact sum_upd (f := fun m : Minion => m.buff 0 y) (rate p .au) (fun _ => rfl) _ _
        · exact ⟨marked m, h₉, by rw [hy]; exact hi₁, rfl, rfl, by rw [hy]; exact hau⟩
      · rw [ite_eq_right hc]; exact still
  have z : ∀ x L r, zero r ≤ hitC x L r := fun _ _ r => Nat.zero_le _
  split
  · split
    · rw [hi₂]
      generalize (s.markAttacked i).fireAt .friendly .attacks i = s₂ at h₈ hau₂ ⊢
      have hM : (s₂.me.boosted i m₂).atk ≤ m.atk + tot p .au s.me.board := by
        have := aura_le p m₂.tribes i 0 s₂.me.board
        show m₂.atk + auraAtkFrom i m₂.tribes 0 s₂.me.board ≤ _
        omega
      have hML : (s₂.me.boosted i m₂).lifesteal = m.lifesteal := hl
      rw [Option.getD_some]
      rcases tgt with ⟨hd, -⟩ | ⟨⟨j, hd⟩, -⟩
      · have := h₄ hd
        subst hd this
        refine ⟨a, .inl rfl, 0, ?_⟩
        refine Mid.more (dn := 1) (dr := dr) ?_
        have h₉ : Mid K p (fun r => hitC (1 * (m.atk + tot p .au s.me.board)) (if m.lifesteal then 1 else 0) r + zero r) 0 0 s₂
            { a with sn := a.sn - 1, sr := a.sr - dr } := h₈
        exact h₉.smack _ (by omega) (by rw [hML]; exact Nat.le_refl _)
      · subst hd
        rcases h₈.clash (s₂.me.boosted i m₂) (by rw [hML]; exact Nat.le_refl _) i j with h₉ | ⟨h0, h₉⟩
        · obtain ⟨hot, h₉⟩ := h₉
          exact ⟨a, .inl rfl, hot, h₉.more⟩
        · exact ⟨_, .inr (hit1_mem (a := a) h0 h₃ h₆ h₇), h₉⟩
    · exact ⟨a, .inl rfl, 0, (h₈.shrink (z _ _)).more⟩
  · exact ⟨a, .inl rfl, 0, (h₅.shrink fun r => Nat.zero_le _).more⟩

end Hearthstone.EarlyKill
