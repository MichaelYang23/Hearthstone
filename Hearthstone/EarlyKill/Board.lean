import Hearthstone.EarlyKill.Inv

/-! # 场面的变化（第 20 条）

`Pt` 说一个随从变了多少，`BChg` 说一整个场面变了多少：将来的伤害、抽牌、治疗次数、缺血的随从数。
每一种 `Hit`（伤害、治疗、加攻……）打在一个随从或者所有随从上，都给出这样的上界。 -/

namespace Hearthstone.EarlyKill

/-- 一个随从从 `m` 变成 `m'`：攻击的伤害最多多 `dw`，受伤次数最多多 `dd`，受到治疗的次数最多多 `dh`，缺血的个数最多多 `dm` -/
structure Pt (p : Phase) (dw dd dh dm : Nat) (m m' : Minion) : Prop where
  rt : ∀ r, r ≠ .w → rate p r m' ≤ rate p r m
  w : rate p .w m' ≤ rate p .w m + dw
  now : nowS p m' ≤ nowS p m
  fut : futS p m' ≤ futS p m
  sane : Sane m → Sane m'
  dmg : m'.damaged ≤ m.damaged + dd
  heal : m'.healed ≤ m.healed + dh
  fresh : fresh1 m' = fresh1 m
  miss : missing m' ≤ missing m + dm

theorem Pt.same {p : Phase} {m m' : Minion} {dd dh dm : Nat} (h : ∀ r, rate p r m' = rate p r m)
    (now : nowS p m' = nowS p m) (fut : futS p m' = futS p m) (sane : Sane m → Sane m')
    (dmg : m'.damaged ≤ m.damaged + dd) (heal : m'.healed ≤ m.healed + dh)
    (fresh : fresh1 m' = fresh1 m) (miss : missing m' ≤ missing m + dm) : Pt p 0 dd dh dm m m' :=
  ⟨fun r _ => Nat.le_of_eq (h r), by rw [h]; omega, Nat.le_of_eq now, Nat.le_of_eq fut, sane, dmg, heal, fresh, miss⟩

theorem miss_mono {a b c d : Nat} (h : a < b → c < d) :
    (if a < b then 1 else 0) ≤ (if c < d then 1 else 0) + 0 := by
  by_cases h₁ : a < b
  · rw [ite_eq_left h₁, ite_eq_left (h h₁)]; exact Nat.le_refl _
  · rw [ite_eq_right h₁]; exact Nat.zero_le _

theorem missing_le (m : Minion) : missing m ≤ 1 := by unfold missing; split <;> omega

theorem Pt.refl (p : Phase) (m : Minion) : Pt p 0 0 0 0 m m :=
  .same (fun _ => rfl) rfl rfl id (Nat.le_refl _) (Nat.le_refl _) rfl (Nat.le_refl _)

theorem Pt.takeDamage (p : Phase) (m : Minion) (n : Nat) : Pt p 0 1 0 1 m (m.takeDamage n) := by
  have hm := missing_le (m.takeDamage n)
  have hm' : missing (m.takeDamage n) ≤ missing m + 1 := by omega
  revert hm'
  unfold Minion.takeDamage
  intro hm'
  split
  · exact .same (fun _ => rfl) rfl rfl id (by omega) (by omega) rfl (by omega)
  · split
    · exact .same (fun _ => rfl) rfl rfl id (by omega) (by omega) rfl (by omega)
    · split
      · exact .same (fun _ => rfl) rfl rfl id (by simp) (by simp) rfl (Nat.le_succ _)
      · rename_i h₁ h₂ h₃
        rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃] at hm'
        exact .same (fun _ => rfl) rfl rfl id (Nat.le_refl _) (Nat.le_refl _) rfl hm'

theorem Pt.strike (p : Phase) (m : Minion) (n : Nat) (b : Bool) : Pt p 0 1 0 1 m (m.strike n b) := by
  have hm := missing_le (m.strike n b)
  have hm' : missing (m.strike n b) ≤ missing m + 1 := by omega
  revert hm'
  unfold Minion.strike
  intro hm'
  split
  · exact .same (fun _ => rfl) rfl rfl id (by omega) (by omega) rfl (by omega)
  · split
    · exact .same (fun _ => rfl) rfl rfl id (by omega) (by omega) rfl (by omega)
    · split
      · exact .same (fun _ => rfl) rfl rfl id (by simp) (by simp) rfl (Nat.le_succ _)
      · rename_i h₁ h₂ h₃
        rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃] at hm'
        exact .same (fun _ => rfl) rfl rfl id (Nat.le_refl _) (Nat.le_refl _) rfl hm'

theorem Pt.ofHeal (p : Phase) (m : Minion) (n : Nat) : Pt p 0 0 (missing m) 0 m (m.heal n) := by
  unfold Minion.heal
  split
  · rename_i h
    have hm : missing m = 1 := by unfold missing; rw [ite_eq_left h.2]
    refine .same (fun _ => rfl) rfl rfl id (Nat.le_refl _) ?_ rfl ?_
    · rw [hm]; exact Nat.le_refl _
    · rw [hm]; exact missing_le _
  · exact .same (fun _ => rfl) rfl rfl id (by omega) (by omega) rfl (Nat.le_refl _)

theorem Pt.buff (p : Phase) (m : Minion) (x y : Nat) :
    Pt p (x * (nowS p m + futS p m)) 0 0 0 m (m.buff x y) := by
  obtain ⟨c, hc⟩ := rate_w p m
  have e₁ : rate p .w (m.buff x y) = _ := hc (m.atk + x) m.tempAtk (m.hp + y) (m.maxHp + y)
  have e₂ : rate p .w m = _ := hc m.atk m.tempAtk m.hp m.maxHp
  refine ⟨fun r hr => Nat.le_of_eq (rate_atk p r m _ m.tempAtk _ _ hr), ?_, Nat.le_refl _, Nat.le_refl _, ?_,
    Nat.le_refl _, Nat.le_refl _, rfl, ?_⟩
  · rw [e₁, e₂]
    have h₁ : futS p m * (m.atk + x - m.tempAtk) ≤ futS p m * (m.atk - m.tempAtk) + futS p m * x := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm x, Nat.mul_comm x]
    omega
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by simp only [Minion.buff]; omega, by simp only [Minion.buff]; omega, h₃⟩
  · exact miss_mono fun h => by simp only [Minion.buff] at h; omega

theorem Pt.tempAtk (p : Phase) (m : Minion) (x : Nat) :
    Pt p (x * nowS p m) 0 0 0 m { m with atk := m.atk + x, tempAtk := m.tempAtk + x } := by
  obtain ⟨c, hc⟩ := rate_w p m
  have e₁ : rate p .w { m with atk := m.atk + x, tempAtk := m.tempAtk + x } = _ :=
    hc (m.atk + x) (m.tempAtk + x) m.hp m.maxHp
  have e₂ : rate p .w m = _ := hc m.atk m.tempAtk m.hp m.maxHp
  refine ⟨fun r hr => Nat.le_of_eq (rate_atk p r m _ _ m.hp m.maxHp hr), ?_, Nat.le_refl _, Nat.le_refl _, ?_,
    Nat.le_refl _, Nat.le_refl _, rfl, Nat.le_refl _⟩
  · rw [e₁, e₂, Nat.add_sub_add_right, Nat.mul_add, Nat.mul_comm x]
    omega
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by dsimp only; omega, h₂, h₃⟩

theorem nowS_silence_aux (a b c d : Bool) (n : Nat) :
    (if (a && (!b || false)) = true then (if false = true then 2 else 1) - n else 0) ≤
      (if (a && (!b || c)) = true then (if d = true then 2 else 1) - n else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp <;> omega

theorem nowS_silence (p : Phase) (m : Minion) : nowS p m.silence ≤ nowS p m := by
  exact nowS_silence_aux _ _ _ _ _

theorem futS_silence (p : Phase) (m : Minion) : futS p m.silence ≤ futS p m := by
  simp only [futS, Minion.silence, Minion.maxAttacks]
  generalize p.fut = a; generalize m.windfury = d
  cases a <;> cases d <;> simp

theorem rushS_silence (p : Phase) (m : Minion) : rushS p m.silence = 0 := by
  simp [rushS, Minion.silence]

theorem rate_silence (p : Phase) (r : Rate) (m : Minion) : rate p r m.silence = bodyRate p m.silence r := by
  simp [rate, Minion.silence]

theorem Pt.silence (p : Phase) (m : Minion) (hs : Sane m) : Pt p 0 0 0 0 m m.silence := by
  have h₁ := nowS_silence p m
  have h₂ := futS_silence p m
  obtain ⟨s₁, s₂, s₃⟩ := hs
  refine ⟨fun r hr => ?_, ?_, h₁, h₂, fun _ => ?_, Nat.le_refl _, Nat.le_refl _, rfl, ?_⟩
  · rw [rate_silence]
    have hb : bodyRate p m r ≤ rate p r m := by unfold rate; omega
    refine Nat.le_trans ?_ hb
    cases r <;> simp only [bodyRate, Nat.le_refl]
    · exact h₁
    · rw [rushS_silence]; omega
    · exact h₂
    · exact h₂
    · simp [Minion.silence]
    · simp [Minion.silence]
    · exact absurd rfl hr
  · rw [rate_silence]
    have hb : bodyRate p m .w ≤ rate p .w m := by unfold rate; omega
    refine Nat.le_trans ?_ hb
    simp only [bodyRate]
    have a₁ : m.silence.atk = m.baseAtk := rfl
    have a₂ : m.silence.tempAtk = 0 := rfl
    rw [a₁, a₂]
    exact Nat.add_le_add (Nat.mul_le_mul h₁ (by omega)) (Nat.mul_le_mul h₂ (by omega))
  · exact ⟨by simp [Minion.silence], by simp [Minion.silence], s₃⟩
  · exact miss_mono fun h => by simp only [Minion.silence] at h; omega

/-! ## 整个场面 -/

/-- 场面从 `B` 变成 `B'`：将来的伤害最多多 `dW`，欠着的受伤触发最多多 `dD`（伤害）、`dK`（抽牌），
受到治疗的次数最多多 `dH`，缺血的随从最多多 `dM` 个 -/
structure BChg (p : Phase) (dW dD dK dH dM : Nat) (B B' : List Minion) : Prop where
  rt : ∀ r, r ≠ .w → tot p r B' ≤ tot p r B
  w : tot p .w B' ≤ tot p .w B + dW
  each : ∀ m' ∈ B', ∃ m ∈ B, nowS p m' ≤ nowS p m ∧ futS p m' ≤ futS p m ∧ (Sane m → Sane m')
  owedT : owedT p B' ≤ owedT p B + dD
  owedK : owedK p B' ≤ owedK p B + dK
  heal : healCount B' ≤ healCount B + dH
  owedS : ∀ f, owedS p f B' ≤ owedS p f B
  fresh : freshes B' = freshes B
  miss : misses B' ≤ misses B + dM
  len : B'.length = B.length

theorem mul_step {a b c x y : Nat} (h₁ : a ≤ b + c) (h₂ : x ≤ y) : a * x ≤ b * y + c * y := by
  rw [← Nat.add_mul]; exact Nat.mul_le_mul h₁ h₂

theorem BChg.refl (p : Phase) (B : List Minion) : BChg p 0 0 0 0 0 B B :=
  ⟨fun _ _ => Nat.le_refl _, Nat.le_refl _, fun m h => ⟨m, h, Nat.le_refl _, Nat.le_refl _, id⟩,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun _ => Nat.le_refl _, rfl, Nat.le_refl _, rfl⟩

theorem BChg.cons {p : Phase} {dW dD dK dH dM : Nat} {B B' : List Minion} (h : BChg p dW dD dK dH dM B B')
    {dw dd dh dm : Nat} {m m' : Minion} (hm : Pt p dw dd dh dm m m') :
    BChg p (dw + dW) (dd * rate p .gD m + dD) (dd * rate p .dD m + dK) (dh + dH) (dm + dM) (m :: B) (m' :: B') := by
  refine ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, fun f => ?_, ?_, ?_, ?_⟩
  · have := h.rt r hr; have := hm.rt r hr; rw [tot_cons, tot_cons]; omega
  · have := h.w; have := hm.w; rw [tot_cons, tot_cons]; omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨m, by simp, hm.now, hm.fut, hm.sane⟩
    · obtain ⟨y, hy, h'⟩ := h.each x hx
      exact ⟨y, by simp [hy], h'⟩
  · have h₁ := h.owedT
    have h₂ := mul_step hm.dmg (hm.rt .gD (by simp))
    simp only [EarlyKill.owedT, List.map_cons, List.sum_cons] at h₁ ⊢; omega
  · have h₁ := h.owedK
    have h₂ := mul_step hm.dmg (hm.rt .dD (by simp))
    simp only [EarlyKill.owedK, List.map_cons, List.sum_cons] at h₁ ⊢; omega
  · have h₁ := h.heal; have h₂ := hm.heal
    simp only [healCount, List.map_cons, List.sum_cons] at h₁ ⊢; omega
  · have h₁ := h.owedS f
    have h₂ := Nat.mul_le_mul (Nat.le_of_eq (congrArg (f - ·) hm.fresh)) (hm.rt .gS (by simp))
    simp only [EarlyKill.owedS, List.map_cons, List.sum_cons] at h₁ h₂ ⊢; omega
  · have h₁ := h.fresh; have h₂ := hm.fresh
    simp only [freshes, List.map_cons, List.sum_cons] at h₁ ⊢; omega
  · have h₁ := h.miss; have h₂ := hm.miss
    simp only [misses, List.map_cons, List.sum_cons] at h₁ ⊢; omega
  · simp [h.len]

theorem BChg.weaken {p : Phase} {dW dD dK dH dM dW' dD' dK' dH' dM' : Nat} {B B' : List Minion}
    (h : BChg p dW dD dK dH dM B B') (h₁ : dW ≤ dW') (h₂ : dD ≤ dD') (h₃ : dK ≤ dK') (h₄ : dH ≤ dH') (h₅ : dM ≤ dM') :
    BChg p dW' dD' dK' dH' dM' B B' :=
  ⟨h.rt, by have := h.w; omega, h.each, by have := h.owedT; omega, by have := h.owedK; omega,
    by have := h.heal; omega, h.owedS, h.fresh, by have := h.miss; omega, h.len⟩

/-- 只改一个随从 -/
theorem BChg.updAt {p : Phase} {f : Minion → Minion} {dw dd dh dm : Nat} {B : List Minion}
    (h : ∀ m ∈ B, Pt p dw dd dh dm m (f m)) (i : Nat) :
    BChg p dw (dd * tot p .gD B) (dd * tot p .dD B) dh dm B (updateAt f B i) := by
  induction B generalizing i with
  | nil => exact (BChg.refl p []).weaken (by omega) (by omega) (by omega) (by omega) (by omega)
  | cons x xs ih =>
    cases i with
    | zero =>
      refine ((BChg.refl p xs).cons (h x (by simp))).weaken (by omega) ?_ ?_ (by omega) (by omega)
      · rw [tot_cons, Nat.mul_add]; omega
      · rw [tot_cons, Nat.mul_add]; omega
    | succ i =>
      refine ((ih (fun m hm => h m (by simp [hm])) i).cons (Pt.refl p x)).weaken (by omega) ?_ ?_ (by omega) (by omega)
      · rw [tot_cons, Nat.mul_add]; omega
      · rw [tot_cons, Nat.mul_add]; omega

/-- 所有随从都改 -/
theorem BChg.map {p : Phase} {f : Minion → Minion} {dw dh dm : Minion → Nat} {dd : Nat} {B : List Minion}
    (h : ∀ m ∈ B, Pt p (dw m) dd (dh m) (dm m) m (f m)) :
    BChg p ((B.map dw).sum) (dd * tot p .gD B) (dd * tot p .dD B) ((B.map dh).sum) ((B.map dm).sum) B (B.map f) := by
  induction B with
  | nil => exact (BChg.refl p []).weaken (by simp) (by omega) (by omega) (by simp) (by simp)
  | cons x xs ih =>
    refine ((ih fun m hm => h m (by simp [hm])).cons (h x (by simp))).weaken (by simp) ?_ ?_ (by simp) (by simp)
    · rw [tot_cons, Nat.mul_add]; omega
    · rw [tot_cons, Nat.mul_add]; omega

theorem sum_const (B : List Minion) (c : Nat) : (B.map fun _ => c).sum = B.length * c := by
  induction B with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_mul]; omega

theorem sum_mul (B : List Minion) (g : Minion → Nat) (c : Nat) : (B.map fun m => c * g m).sum = c * (B.map g).sum := by
  induction B with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_le_sum {B : List Minion} {f g : Minion → Nat} (h : ∀ m ∈ B, f m ≤ g m) : (B.map f).sum ≤ (B.map g).sum := by
  induction B with
  | nil => simp
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih fun m hm => h m (by simp [hm])
    simp only [List.map_cons, List.sum_cons]; omega

theorem misses_le (B : List Minion) : misses B ≤ B.length := by
  have := sum_le_sum (B := B) (f := missing) (g := fun _ => 1) fun m _ => missing_le m
  rw [sum_const] at this
  unfold misses; omega

theorem sum_slots_le (p : Phase) (B : List Minion) :
    (B.map fun m => nowS p m + futS p m).sum ≤ tot p .sn B + tot p .sf B := by
  induction B with
  | nil => simp
  | cons x xs ih =>
    have := rate_sn p x; have := rate_sf p x
    simp only [List.map_cons, List.sum_cons, tot_cons]; omega

theorem sum_now_le (p : Phase) (B : List Minion) : (B.map fun m => nowS p m).sum ≤ tot p .sn B :=
  sum_le_sum fun m _ => rate_sn p m

/-- 一件事打在第 `i` 个随从上，将来的伤害、受伤、治疗、缺血各最多多多少 -/
def one1 (un uf : Nat) : Hit → Nat × Nat × Nat × Nat
  | .damage _ => (0, 1, 0, 1)
  | .heal _ => (0, 0, 1, 0)
  | .buff x _ => (x * (un + uf), 0, 0, 0)
  | .tempAtk x => (x * un, 0, 0, 0)
  | .destroy => (0, 0, 0, 1)
  | _ => (0, 0, 0, 0)

theorem BChg.hitAt {p : Phase} {B : List Minion} {un uf : Nat} (h₁ : ∀ m ∈ B, nowS p m ≤ un)
    (h₂ : ∀ m ∈ B, futS p m ≤ uf) (hs : ∀ m ∈ B, Sane m) (x : Hit) (i : Nat) :
    BChg p (one1 un uf x).1 ((one1 un uf x).2.1 * tot p .gD B) ((one1 un uf x).2.1 * tot p .dD B)
      (one1 un uf x).2.2.1 (one1 un uf x).2.2.2 B (Hearthstone.updateAt x.onMinion B i) := by
  refine BChg.updAt (fun m hm => ?_) i
  cases x with
  | damage n => exact Pt.takeDamage p m n
  | heal n =>
    have h := Pt.ofHeal p m n
    exact ⟨h.rt, h.w, h.now, h.fut, h.sane, h.dmg, by have h₁ := h.heal; have h₂ := missing_le m; change (m.heal n).healed ≤ m.healed + 1; omega, h.fresh, h.miss⟩
  | buff a b =>
    have h := Pt.buff p m a b
    exact ⟨h.rt, Nat.le_trans h.w (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add (h₁ m hm) (h₂ m hm))) _),
      h.now, h.fut, h.sane, h.dmg, h.heal, h.fresh, h.miss⟩
  | freeze => exact .same (fun _ => rfl) rfl rfl id (Nat.le_refl _) (Nat.le_refl _) rfl (Nat.le_refl _)
  | tempAtk a =>
    have h := Pt.tempAtk p m a
    exact ⟨h.rt, Nat.le_trans h.w (Nat.add_le_add_left (Nat.mul_le_mul_left _ (h₁ m hm)) _),
      h.now, h.fut, h.sane, h.dmg, h.heal, h.fresh, h.miss⟩
  | immune => exact .same (fun _ => rfl) rfl rfl id (Nat.le_refl _) (Nat.le_refl _) rfl (Nat.le_refl _)
  | silence => exact Pt.silence p m (hs m hm)
  | destroy =>
    exact .same (fun _ => rfl) rfl rfl id (Nat.le_refl _) (Nat.le_refl _) rfl
      (by have := missing_le (Hit.destroy.onMinion m); change _ ≤ _ + 1; omega)

/-- 一件事打在所有随从上 -/
def all1 (p : Phase) (B : List Minion) : Hit → Nat × Nat × Nat × Nat
  | .damage _ => (0, 1, 0, B.length)
  | .heal _ => (0, 0, misses B, 0)
  | .buff x _ => (x * (tot p .sn B + tot p .sf B), 0, 0, 0)
  | .tempAtk x => (x * tot p .sn B, 0, 0, 0)
  | .destroy => (0, 0, 0, B.length)
  | _ => (0, 0, 0, 0)

theorem BChg.hitAll {p : Phase} {B : List Minion} (hs : ∀ m ∈ B, Sane m) (x : Hit) :
    BChg p (all1 p B x).1 ((all1 p B x).2.1 * tot p .gD B) ((all1 p B x).2.1 * tot p .dD B)
      (all1 p B x).2.2.1 (all1 p B x).2.2.2 B (B.map x.onMinion) := by
  have z : (B.map fun _ => 0).sum = 0 := by rw [sum_const]; omega
  have o : (B.map fun _ => 1).sum = B.length := by rw [sum_const]; omega
  cases x with
  | damage n =>
    exact (BChg.map (dw := fun _ => 0) (dh := fun _ => 0) (dm := fun _ => 1) fun m _ => Pt.takeDamage p m n).weaken
      (Nat.le_of_eq z) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq z) (Nat.le_of_eq o)
  | heal n =>
    exact (BChg.map (dw := fun _ => 0) (dh := missing) (dm := fun _ => 0) fun m _ => Pt.ofHeal p m n).weaken
      (Nat.le_of_eq z) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq z)
  | buff a b =>
    refine (BChg.map (dw := fun m => a * (nowS p m + futS p m)) (dh := fun _ => 0) (dm := fun _ => 0)
      fun m _ => Pt.buff p m a b).weaken ?_ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq z) (Nat.le_of_eq z)
    rw [sum_mul]
    exact Nat.mul_le_mul_left _ (sum_slots_le p B)
  | freeze =>
    exact (BChg.map (p := p) (f := Hit.freeze.onMinion) (dw := fun _ => 0) (dh := fun _ => 0) (dm := fun _ => 0) (dd := 0) fun m _ =>
      .same (fun _ => rfl) rfl rfl id (Nat.le_refl _) (Nat.le_refl _) rfl (Nat.le_refl _)).weaken
      (Nat.le_of_eq z) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq z) (Nat.le_of_eq z)
  | tempAtk a =>
    refine (BChg.map (dw := fun m => a * nowS p m) (dh := fun _ => 0) (dm := fun _ => 0)
      fun m _ => Pt.tempAtk p m a).weaken ?_ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq z) (Nat.le_of_eq z)
    rw [sum_mul]
    exact Nat.mul_le_mul_left _ (sum_now_le p B)
  | immune =>
    exact (BChg.map (p := p) (f := Hit.immune.onMinion) (dw := fun _ => 0) (dh := fun _ => 0) (dm := fun _ => 0) (dd := 0) fun m _ =>
      .same (fun _ => rfl) rfl rfl id (Nat.le_refl _) (Nat.le_refl _) rfl (Nat.le_refl _)).weaken
      (Nat.le_of_eq z) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq z) (Nat.le_of_eq z)
  | silence =>
    exact (BChg.map (dw := fun _ => 0) (dh := fun _ => 0) (dm := fun _ => 0) (dd := 0) fun m hm =>
      Pt.silence p m (hs m hm)).weaken
      (Nat.le_of_eq z) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq z) (Nat.le_of_eq z)
  | destroy =>
    exact (BChg.map (p := p) (f := Hit.destroy.onMinion) (dw := fun _ => 0) (dh := fun _ => 0) (dm := fun _ => 1) (dd := 0) fun m _ =>
      .same (fun _ => rfl) rfl rfl id (Nat.le_refl _) (Nat.le_refl _) rfl
        (by have := missing_le (Hit.destroy.onMinion m); omega)).weaken
      (Nat.le_of_eq z) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_eq z) (Nat.le_of_eq o)

end Hearthstone.EarlyKill
