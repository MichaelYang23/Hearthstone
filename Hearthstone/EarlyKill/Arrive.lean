import Hearthstone.EarlyKill.Spell

/-! # 打出一张随从牌（第 20 条）

`Settled.arrive`：随从放到场上，概括走 `Abs.arrive`；`Run.minion`：再结算战吼，和「在你打出一张随从牌之后」。 -/

namespace Hearthstone.EarlyKill

/-- 英雄能攻击的次数越多，触发器带来的影响越大 -/
theorem trigRate_hero (q : Phase) {x y : Nat} (h : x ≤ y) (nw ft rs : Nat) (ev : Event) (ρ : Reaction) (r : Rate) :
    trigRate { q with hero := x } nw ft rs ev ρ r ≤ trigRate { q with hero := y } nw ft rs ev ρ r := by
  unfold trigRate
  split <;> first
    | exact Nat.le_refl _
    | exact Nat.mul_le_mul_left _ h
    | (split <;> first
        | exact Nat.le_refl _
        | exact Nat.mul_le_mul_left _ h
        | exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
        | exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)))

theorem rate_hero (q : Phase) {x y : Nat} (h : x ≤ y) (r : Rate) (m : Minion) :
    rate { q with hero := x } r m ≤ rate { q with hero := y } r m := by
  unfold rate
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) (Nat.le_refl _)) ?_) ?_
  · cases r <;> exact Nat.le_refl _
  · cases m.trigger with
    | none => exact Nat.le_refl _
    | some t => exact trigRate_hero q h _ _ _ _ _ _
  · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem rate_fu (p : Phase) (m : Minion) : futS p m ≤ rate p .fu m := by simp only [rate, bodyRate]; omega

theorem arrive_get (a : Abs) (C : Rate → Nat) {r : Rate} (h : r.lin = true) : (a.arrive C).get r = a.get r + C r := by
  cases r <;> first | rfl | cases h

/-- 把两边的乘积都展开，再逐项比较 -/
theorem arrive_num {Va Wa aa Ca Vn Wn an Cn Vf Wf af Cf Vh Wh ah Ch Vp Wp ap Cp wl Vg Wg ag Cg Vd Wd ad Cd : Nat}
    (h₁ : Va ≤ aa) (h₂ : Wa ≤ Ca) (h₃ : Vn ≤ an) (h₄ : Wn ≤ Cn) (h₅ : Vf ≤ af) (h₆ : Wf ≤ Cf) (h₇ : Vh ≤ ah) (h₈ : Wh ≤ Ch)
    (h₉ : Vp + wl ≤ ap) (i₁ : Wp ≤ Cp) (i₂ : Vg ≤ ag) (i₃ : Wg ≤ Cg) (i₄ : Wg = 0 ∨ Vd ≤ ad) (i₅ : Wd ≤ Cd) :
    (Va + Wa) * (Vn + Wn + (Vf + Wf)) + (Vh + Wh) * (Vp + Wp + wl) + (Vg + Wg) * (Vd + Wd) + Vg ≤
      Va * (Vn + Vf) + Vh * (Vp + wl) + Vg * Vd
        + (aa * (Cn + Cf) + Ca * (an + af + (Cn + Cf)) + ah * Cp + Ch * (ap + Cp) + ag * (1 + Cd) + Cg * (ad + Cd)) := by
  have e₁ : (Va + Wa) * (Vn + Wn + (Vf + Wf)) ≤ Va * (Vn + Vf) + (aa * (Cn + Cf) + Ca * (an + af + (Cn + Cf))) := by
    rw [show Vn + Wn + (Vf + Wf) = Vn + Vf + (Wn + Wf) by omega, Nat.add_mul, Nat.mul_add Va]
    have := Nat.mul_le_mul h₁ (Nat.add_le_add h₄ h₆)
    have := Nat.mul_le_mul h₂ (Nat.add_le_add (Nat.add_le_add h₃ h₅) (Nat.add_le_add h₄ h₆))
    omega
  have e₂ : (Vh + Wh) * (Vp + Wp + wl) ≤ Vh * (Vp + wl) + (ah * Cp + Ch * (ap + Cp)) := by
    rw [show Vp + Wp + wl = Vp + wl + Wp by omega, Nat.add_mul, Nat.mul_add Vh]
    have := Nat.mul_le_mul h₇ i₁
    have := Nat.mul_le_mul h₈ (Nat.add_le_add h₉ i₁)
    omega
  have e₃ : (Vg + Wg) * (Vd + Wd) + Vg ≤ Vg * Vd + (ag * (1 + Cd) + Cg * (ad + Cd)) := by
    rw [Nat.add_mul, Nat.mul_add Vg]
    have a₁ := Nat.mul_le_mul i₂ (show Wd + 1 ≤ 1 + Cd by omega)
    rw [Nat.mul_add Vg, Nat.mul_one] at a₁
    have a₂ : Wg * (Vd + Wd) ≤ Cg * (ad + Cd) := by
      rcases i₄ with h | h
      · rw [h, Nat.zero_mul]; exact Nat.zero_le _
      · exact Nat.mul_le_mul i₃ (Nat.add_le_add h i₅)
    omega
  omega

/-- 随从 `m` 放到场上第 `i` 个位置 -/
theorem Settled.arrive {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Settled K p s a) (hp : Main p a) {m : Minion} (i : Nat)
    (h0 : m.damaged = 0 ∧ m.healed = 0 ∧ m.fresh = true ∧ 0 < m.hp) (hm : m.hp = m.maxHp) (hs : Sane m)
    (hl : s.me.board.length < 7) (hT : (a.arrive fun r => rate a.phase r m).T < 1000) :
    Mid K p zero 0 0 (s.summonAt i m) (a.arrive fun r => rate a.phase r m) := by
  obtain ⟨⟨sta, num, env⟩, calm⟩ := h
  have W : ∀ r, rate p r m ≤ rate a.phase r m := fun r => by
    have := hp.eq
    rw [this.1]; exact rate_hero a.phase this.2 r m
  have nS : nowS p m = nowS a.phase m := by rw [hp.eq.1]; rfl
  have fS : futS p m = futS a.phase m := by rw [hp.eq.1]; rfl
  have csn := rate_sn a.phase m
  have cfu := rate_fu a.phase m
  revert hT
  generalize hC : (fun r => rate a.phase r m) = C
  have W : ∀ r, rate p r m ≤ C r := fun r => by rw [← hC]; exact W r
  have csn : nowS p m ≤ C .sn := by rw [nS, ← hC]; exact csn
  have cfu : futS p m ≤ C .fu := by rw [fS, ← hC]; exact cfu
  intro hT
  have S : ∀ f : Minion → Nat, ((s.me.board.take i ++ m :: s.me.board.drop i).map f).sum = (s.me.board.map f).sum + f m :=
    fun f => sum_map_insert f _ _ _
  have v0 : ∀ r, val p s.me.board zero r = tot p r s.me.board := fun r => Nat.add_zero _
  have v : ∀ r, val p (s.summonAt i m).me.board zero r = tot p r s.me.board + rate p r m := fun r =>
    (Nat.add_zero _).trans (S (rate p r))
  have mem : ∀ x ∈ (s.summonAt i m).me.board, x ∈ s.me.board ∨ x = m := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl (List.mem_of_mem_take hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr rfl
      · exact .inl (List.mem_of_mem_drop hx)
  simp only [Abs.arrive] at hT
  have hbad : C .bad = 0 := by omega
  have hpg : 20 ≤ a.n + C .pend → C .gS = 0 ∧ a.gS = 0 := fun h => by rw [ite_eq_left h] at hT; omega
  have hn : 20 ≤ a.n ∨ s.me.board.length + tot p .pend s.me.board ≤ a.n := by have := num.n; rwa [v0] at this
  have rgS : tot p .gS s.me.board ≤ a.gS := by have := sta.rt .gS rfl; rwa [v0] at this
  have wpd := W .pend
  have wgs := W .gS
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨sta.two, fun r hr => ?_, fun x hx => ?_, fun x hx => ?_, fun h => ?_, ?_, fun h => ?_, fun h => ?_, ?_, fun h => ?_,
      fun x hx => ?_⟩
    · have h₁ := sta.rt r hr
      rw [v0] at h₁
      rw [v, arrive_get a C hr]; exact Nat.add_le_add h₁ (W r)
    · show nowS p x ≤ max a.un (C .sn)
      rcases mem x hx with hx | rfl
      · have := sta.un x hx; omega
      · omega
    · show futS p x ≤ max a.uf (max (C .fu) (min 1 (C .sf)))
      rcases mem x hx with hx | rfl
      · have := sta.uf x hx; omega
      · omega
    · show 0 < max a.uf (max (C .fu) (min 1 (C .sf)))
      rw [v] at h
      by_cases h1 : tot p .sf s.me.board = 0
      · have := W .sf; omega
      · have := sta.uf1 (by rw [v0]; omega); omega
    · have h₁ := sta.bad; rw [v0] at h₁
      have := W .bad
      rw [v]; omega
    · have h : max a.hurt (min 1 (C .hurt + C .bite)) = 0 := h
      have h₁ := sta.hurt (by omega); rw [v0] at h₁
      have := W .hurt
      rw [v]; omega
    · have h : max a.bite (min 1 (C .bite)) = 0 := h
      have h₁ := sta.bite (by omega); rw [v0] at h₁
      have := W .bite
      rw [v]; omega
    · show max a.bite (min 1 (C .bite)) = 0 ∨ max a.hurt (min 1 (C .hurt + C .bite)) ≠ 0
      have := sta.both; omega
    · rw [v] at h
      have := hpg (by omega)
      rw [v]; omega
    · rcases mem x hx with hx | rfl
      · exact sta.sane x hx
      · exact hs
  · have cold := num.cold rfl
    have fr : freshes (s.summonAt i m).me.board = 1 := by
      have := S fresh1
      have e : fresh1 m = 1 := by unfold fresh1; rw [h0.2.2.1]; rfl
      have := calm.fresh
      show ((s.me.board.take i ++ m :: s.me.board.drop i).map fresh1).sum = 1
      unfold freshes at this; omega
    have oS : owedS p 1 (s.summonAt i m).me.board = tot p .gS s.me.board := by
      have e : fresh1 m = 1 := by unfold fresh1; rw [h0.2.2.1]; rfl
      have := S fun x => (1 - fresh1 x) * rate p .gS x
      show ((s.me.board.take i ++ m :: s.me.board.drop i).map _).sum = _
      rw [this, e, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      unfold tot
      congr 1
      refine List.map_congr_left fun x hx => ?_
      rw [fresh0 calm.fresh x hx, Nat.sub_zero, Nat.one_mul]
    have oT : owedT p (s.summonAt i m).me.board = 0 := by
      refine sum_map_zero fun x hx => ?_
      rcases mem x hx with hx | rfl
      · rw [(cold.2 x hx).1, Nat.zero_mul]
      · rw [h0.1, Nat.zero_mul]
    have oK : owedK p (s.summonAt i m).me.board = 0 := by
      refine sum_map_zero fun x hx => ?_
      rcases mem x hx with hx | rfl
      · rw [(cold.2 x hx).1, Nat.zero_mul]
      · rw [h0.1, Nat.zero_mul]
    have ch : (s.summonAt i m).characterHeals = 0 := by
      have h₁ := calm.heal
      have h₂ := S Minion.healed
      show ((s.me.board.take i ++ m :: s.me.board.drop i).map Minion.healed).sum + healCount s.opp.board + s.me.hero.healed
        + s.opp.hero.healed = 0
      unfold State.characterHeals State.minionHeals healCount at h₁
      unfold healCount
      have := h0.2.1; omega
    have hph := num.ph; rw [v0] at hph
    refine ⟨?_, ?_, ?_, ?_, ?_, .inl rfl, fun _ => ⟨rfl, fun x hx => ?_⟩⟩
    · have hN := num.T
      rw [calm.heal, calm.fresh] at hN
      rw [fr, oS, oT, ch]
      unfold phi at hN ⊢
      simp only [v, v0, Nat.zero_mul, Nat.add_zero] at hN ⊢
      have key := arrive_num (Vd := tot p .pend s.me.board) (Wd := rate p .pend m) (ad := a.n) (Cd := C .pend)
        (by have := sta.rt .au rfl; rwa [v0] at this) (W .au) (by have := sta.rt .sn rfl; rwa [v0] at this) (W .sn)
        (by have := sta.rt .sf rfl; rwa [v0] at this) (W .sf) (by have := sta.rt .hl rfl; rwa [v0] at this) (W .hl) hph (W .ph)
        rgS wgs (by rcases hn with h | h
                    · have := hpg (by omega); exact .inl (by omega)
                    · exact .inr (by omega)) (W .pend)
      simp only [Abs.get] at key
      have := W .w
      have := W .face
      have e₁ : wlife p (s.summonAt i m) = wlife p s := rfl
      have e₂ : dealt (s.summonAt i m) = dealt s := rfl
      have e₃ : heroPot p (s.summonAt i m) = heroPot p s := rfl
      rw [e₁, e₂, e₃]
      simp only [Abs.arrive]
      omega
    · have hN := num.k
      rw [oK, v]
      rw [v0] at hN
      have := W .kap
      show s.me.hand.length + _ + 0 + 0 * _ ≤ a.k + C .kap
      omega
    · have := W .ph
      rw [v]
      show _ + wlife p s ≤ a.ph + C .ph
      omega
    · rw [v]
      show 20 ≤ a.n + 1 + C .pend ∨ (s.me.board.take i ++ m :: s.me.board.drop i).length + _ ≤ a.n + 1 + C .pend
      rw [length_insert]; omega
    · have h₁ := num.X
      have h₂ : missing m = 0 := by unfold missing; rw [ite_eq_right (by omega)]
      have h₃ := S missing
      show min 7 (((s.me.board.take i ++ m :: s.me.board.drop i).map missing).sum + 0) ≤ a.X
      unfold misses at h₁; omega
    · rcases mem x hx with hx | rfl
      · exact cold.2 x hx
      · exact ⟨h0.1, h0.2.2.2⟩
  · exact { env with
      oBoard := fun x hx => ⟨(env.oBoard x hx).1, fun h => (env.oBoard x hx).2 (by
        have h : max a.bite (min 1 (C .bite)) = 0 := h
        omega)⟩
      hurt := fun h => env.hurt (by
        have h : max a.hurt (min 1 (C .hurt + C .bite)) = 0 := h
        omega)
      len := by
        show (s.me.board.take i ++ m :: s.me.board.drop i).length ≤ 7
        rw [length_insert]; omega }

/-! ## 战吼，和「在你打出一张随从牌之后」 -/

theorem updateAt_length (f : Minion → Minion) (l : List Minion) (i : Nat) : (updateAt f l i).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih => cases i <;> simp [updateAt, ih]

/-- 效果不会让随从马上离场 -/
theorem apply_length (e : Effect) (t : Option Target) (s : State) :
    s.me.board.length ≤ (e.apply t s).me.board.length := by
  induction e generalizing s with
  | target sc hs =>
    cases t with
    | none => exact Nat.le_refl _
    | some t =>
      cases t with
      | hero side =>
        cases side with
        | friendly =>
          show _ ≤ (Hit.onPlayerAll hs s.me).board.length
          rw [onPlayerAll_board]; exact Nat.le_refl _
        | enemy => exact Nat.le_refl _
      | minion side i =>
        cases side with
        | friendly =>
          show _ ≤ (updateAt (Hit.onMinionAll hs) s.me.board i).length
          rw [updateAt_length]; exact Nat.le_refl _
        | enemy => exact Nat.le_refl _
  | all g hs =>
    show _ ≤ (s.me.hitAll g.myHero g.myMinions hs).board.length
    have : (if g.myHero = true then Hit.onPlayerAll hs s.me else s.me).board = s.me.board := by
      split
      · exact onPlayerAll_board hs s.me
      · rfl
    show _ ≤ (if g.myMinions = true then (if g.myHero = true then Hit.onPlayerAll hs s.me else s.me).board.map (Hit.onMinionAll hs)
      else (if g.myHero = true then Hit.onPlayerAll hs s.me else s.me).board).length
    rw [this]
    split
    · rw [List.length_map]; exact Nat.le_refl _
    · exact Nat.le_refl _
  | draw n =>
    obtain ⟨_, _, _, _, _, _, _, e, -⟩ := drawN_kept n s.me
    show _ ≤ (s.me.drawN n).board.length
    rw [e]; exact Nat.le_refl _
  | gainArmor n => exact Nat.le_refl _
  | summon n t opp =>
    cases opp with
    | true => exact Nat.le_refl _
    | false =>
      obtain ⟨L, e⟩ := summonTokens_board t n s.me
      show _ ≤ (s.me.summonTokens t n).board.length
      rw [e, List.length_append]; omega
  | gainMana n => exact Nat.le_refl _
  | both x y ih₁ ih₂ => exact Nat.le_trans (ih₁ s) (ih₂ _)

theorem Run.played {K : Kit} {p : Phase} {s : State} {b : Abs} (h : Run K p s b) (i n : Nat) (hn : n < s.me.board.length)
    {q : Nat} (hq : b.Q = q) : Run K p (s.fireEventExcept .friendly .played i n) (Abs.ticks q b) := by
  subst hq
  obtain ⟨hot, h'⟩ := h
  have hp : tot p .Q s.me.board ≤ b.Q := h'.sta.rt .Q rfl
  refine Run.foldTick (R := .Q) (.inr ⟨rfl, rfl⟩) h'.bad0 _ b.Q s b (fun j hj => ?_) ?_ (Keeps.refl p _) ⟨hot, h'⟩
  · have := List.mem_range.mp (List.mem_filter.mp hj).1; omega
  · exact Nat.le_trans (sum_filter_nat _ _ _) (Nat.le_trans (sum_rateAt p .Q _ _) hp)

theorem ticks_T (c : Nat) (a : Abs) : a.T ≤ (Abs.ticks c a).T := by
  induction c generalizing a with
  | zero => exact Nat.le_refl _
  | succ c ih => exact Nat.le_trans (hitMine_T a (.damage 0)) (ih _)

theorem Is.shift {t : Option Target} {τ : Abs.Tgt} (h : Is t τ) (i : Nat) : Is (t.map (Target.shift i)) τ := by
  cases t with
  | none => exact h
  | some t =>
    cases t with
    | hero side => cases side <;> exact h
    | minion side j => cases side <;> exact h

/-- 打出一张随从牌：上场，结算战吼，再结算「在你打出一张随从牌之后」 -/
theorem Settled.minion {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Settled K p s a) (hp : Main p a) {name : String}
    {sp : MinionSpec} (hok : sp.printedAtk ≤ sp.atk ∧ sp.printedHp ≤ sp.hp ∧ 0 < sp.printedHp) (hl : s.me.board.length < 7)
    (i ov : Nat) (t : Option Target) (b : Abs) (hb : b = a.arrive fun r => rate a.phase r (Minion.ofSpec name sp))
    (b' : Abs) (hb' : (sp.battlecry = none ∧ b' = b) ∨ ∃ e τ, sp.battlecry = some e ∧ Is t τ ∧ b' = Abs.eff 0 τ e b)
    (hT : (Abs.ticks b.Q b').T < 1000) : Run K p (s.resolveCard name (.minion sp) t ov i) (Abs.ticks b.Q b') := by
  have hT' : b'.T < 1000 := Nat.lt_of_le_of_lt (ticks_T _ _) hT
  have hTb : b.T < 1000 := by
    rcases hb' with ⟨-, rfl⟩ | ⟨e, τ, -, -, rfl⟩
    · exact hT'
    · exact Nat.lt_of_le_of_lt (eff_T 0 τ e b) hT'
  have h₁ : Run K p (s.summonAt i (Minion.ofSpec name sp)) b := by
    subst hb
    exact ⟨0, h.arrive hp i ⟨rfl, rfl, rfl, Nat.lt_of_lt_of_le hok.2.2 hok.2.1⟩ rfl ⟨hok.1, hok.2.1, hok.2.2⟩ hl hTb⟩
  have h₂ : Run K p (Effect.applyOpt sp.battlecry (t.map (Target.shift i)) (s.summonAt i (Minion.ofSpec name sp))) b' ∧
      b'.Q = b.Q ∧ s.me.board.length < (Effect.applyOpt sp.battlecry (t.map (Target.shift i))
        (s.summonAt i (Minion.ofSpec name sp))).me.board.length := by
    have hlen : (s.summonAt i (Minion.ofSpec name sp)).me.board.length = s.me.board.length + 1 := length_insert _ _ _
    rcases hb' with ⟨e₀, rfl⟩ | ⟨e, τ, e₀, ht, rfl⟩
    · rw [e₀]; exact ⟨h₁, rfl, by show _ < (s.summonAt i (Minion.ofSpec name sp)).me.board.length; omega⟩
    · rw [e₀]
      refine ⟨?_, (eff_PQ 0 τ e b).2, ?_⟩
      · have := h₁.eff (k := 0) (b := 0) (Nat.le_refl _) (ht.shift i) e hT'
        rwa [Effect.boost_zero] at this
      · have := apply_length e (t.map (Target.shift i)) (s.summonAt i (Minion.ofSpec name sp))
        show _ < (e.apply (t.map (Target.shift i)) (s.summonAt i (Minion.ofSpec name sp))).me.board.length
        omega
  obtain ⟨h₂, hQ, hn⟩ := h₂
  show Run K p ((((Effect.applyOpt sp.battlecry (t.map (Target.shift i)) (s.summonAt i (Minion.ofSpec name sp))
    ).fireSecretsOn .minionPlayed (some (.minion .friendly i))).fireEventExcept .friendly .played i s.me.board.length).owe ov) _
  rw [fireSecretsOn_nil h₂.sec]
  exact (h₂.played i _ hn hQ).owe ov

end Hearthstone.EarlyKill
