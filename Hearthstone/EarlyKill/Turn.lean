import Hearthstone.EarlyKill.Hero

/-! # 回合结束，下个回合开始（第 20 条） -/

namespace Hearthstone.EarlyKill

/-! ## 结束回合时的触发器 -/

/-- 结束回合：结算「在你的回合结束时」 -/
theorem Settled.finish {K : Kit} {p : Phase} {s : State} {a : Abs} (h : Settled K p s a) (he : p.ends = one p + 1)
    (hg : s.gameOver = false) : Settled K p.over s.finishTurn a ∧ s.finishTurn.hasDead = false := by
  have env := h.mid.env
  have bad : ∀ m ∈ s.me.board, ∀ ρ, m.trigger = some ⟨.endOfTurn, ρ⟩ →
      trigRate p (nowS p m) (futS p m) (rushS p m) .endOfTurn ρ .bad = 0 := fun m hm ρ ht => trig_bad h.mid.bad0 hm ht
  have now : ∀ m, nowS p.over m ≤ nowS p m := fun m => by rw [over_now]; exact Nat.zero_le _
  have rush : ∀ m, rushS p.over m ≤ rushS p m := fun m => by rw [over_rush]; exact Nat.zero_le _
  have hh : p.over.hero ≤ p.hero := by rw [env.hero]; exact Nat.le_add_left _ _
  have hz : heroNow p.over s = 0 := rfl
  have h₁ : Mid K p.over (fun r => hitC 0 0 r + due (costOn p.over .endOfTurn) s.me.board r) 0 0 s a := by
    refine h.rephase (p' := p.over) (s' := s) .endOfTurn rfl rfl rfl rfl now (fun m hm r hr => ?_) (fun m hm => ⟨?_, ?_⟩) ?_ ?_ ?_
    · have := rate_shift (p := p) (p' := p.over) (m := m) (m' := m) (r := r) (x := 0) (ev := .endOfTurn) rfl ⟨rfl, rfl, rfl, rfl⟩
        ?_ (fun ρ ht => by rw [over_now, over_rush]; exact fire_end he (bad m hm ρ ht) r hr)
        (fun e ρ => trigRate_mono (p := p) (p' := p.over) rfl hh (Nat.sub_le _ _) (now m) (rush m) e ρ r)
      · omega
      · have := over_now p m; have := over_rush p m; have hf := over_fut p m
        cases r <;> simp only [bodyRate, over_now, over_rush, hf, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_le, Nat.le_refl,
          Nat.le_add_left]
        split <;> omega
    · unfold rate
      refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _) _) _
      cases m.trigger with
      | none => exact Nat.le_refl _
      | some t => exact trigRate_mono (p := p) (p' := p.over) rfl hh (Nat.sub_le _ _) (now m) (rush m) _ _ _
    · exact costOn_le fun ρ ht => Nat.le_trans (fire_hurt (.inr (.inr rfl)) (bad m hm ρ ht)).1 (trig_le p .hurt ht)
    · show dealt s + (heroNow p.over s * s.me.hero.tempAtk + p.over.hero * watk s) + 0
        ≤ dealt s + (heroNow p s * s.me.hero.tempAtk + p.hero * watk s)
      have := Nat.mul_le_mul_right (watk s) hh
      rw [hz]; omega
    · unfold wlife; split <;> omega
    · have hh' : p.over.hero = heroNow p.over s + one p.over := by rw [hz]; exact (Nat.zero_add _).symm
      exact { env with hero := hh' }
  have h₂ : Run K p.over (s.fireEvent .friendly .endOfTurn) a := by
    refine ⟨0, Mid.fireEvent (g := zero) (local_ev h₁ (.inr (.inr rfl))) (Nat.le_refl _) (h₁.shrink fun r => ?_)⟩
    rw [zero_apply]; omega
  have e : s.finishTurn = (s.fireEvent .friendly .endOfTurn).settle := by
    unfold State.finishTurn; rw [hg, ite_eq_right (by simp)]
  rw [e]
  exact ⟨h₂.settle, State.settle_noDead _⟩

/-! ## 各种影响：第一个回合结束后 → 第二个回合开始时 -/

/-- 第一个回合结束之后的阶段，和第二个回合开始时的阶段 -/
def gap : Phase := ⟨false, true, 1, 1⟩
def last : Phase := ⟨true, false, 1, 1⟩

/-- 随从过了一个回合：临时攻击力没了，解除召唤失调和冻结，又能攻击 -/
def renew (m : Minion) : Minion :=
  { m with
      atk := m.atk - m.tempAtk, tempAtk := 0, immune := false
      frozen := if m.attacks = 0 then false else m.frozen
      sick := false, attacks := 0 }

/-- 各种影响怎么搬到下个回合 -/
def up (f : Rate → Nat) : Rate → Nat
  | .sn => f .sf
  | .sr | .sf | .fu | .gF => 0
  | .gC => f .gC + f .gF
  | .w => f .w
  | .hl => f .hl | .au => f .au | .sd => f .sd | .gD => f .gD | .gS => f .gS | .dD => f .dD | .ph => f .ph | .px => f .px
  | .d => f .d | .P => f .P | .Q => f .Q | .pend => f .pend | .kap => f .kap | .face => f .face | .hurt => f .hurt
  | .bite => f .bite | .bad => f .bad

theorem trig_none (p : Phase) (nw ft rs : Nat) (ev : Event) (ρ : Reaction) :
    trigRate p nw ft rs ev ρ .sn = 0 ∧ trigRate p nw ft rs ev ρ .sr = 0 ∧ trigRate p nw ft rs ev ρ .fu = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold trigRate <;> split <;> first | rfl | contradiction

theorem trig_next (mx : Nat) (ev : Event) (ρ : Reaction) (r : Rate) :
    trigRate last mx 0 0 ev ρ r ≤ up (trigRate gap 0 mx 0 ev ρ) r := by
  obtain ⟨z₁, z₂, z₃⟩ := trig_none last mx 0 0 ev ρ
  have gen : r ≠ .gC → r ≠ .gF → r ≠ .sf → trigRate last mx 0 0 ev ρ r ≤ trigRate gap 0 mx 0 ev ρ r := by
    intro h₁ h₂ h₃
    unfold trigRate
    simp only [Nat.add_zero, Nat.zero_add]
    split <;> first
      | exact Nat.le_refl _
      | exact absurd rfl h₁
      | exact absurd rfl h₂
      | (split <;> first
          | exact Nat.le_refl _
          | exact absurd rfl h₃
          | exact Nat.zero_le _
          | (show _ * 0 ≤ _; exact Nat.zero_le _)
          | (rename_i t _; cases plainTok t <;> exact Nat.le_of_ble_eq_true rfl))
  have sf : trigRate last mx 0 0 ev ρ .sf = 0 := by
    unfold trigRate
    split <;> first
      | rfl
      | contradiction
  have gF : trigRate last mx 0 0 ev ρ .gF = 0 := by
    unfold trigRate
    split <;> first
      | rfl
      | exact Nat.zero_mul _
      | contradiction
  have gC : trigRate last mx 0 0 ev ρ .gC ≤ trigRate gap 0 mx 0 ev ρ .gC + trigRate gap 0 mx 0 ev ρ .gF := by
    cases ev <;> cases ρ <;> first
      | exact Nat.zero_le _
      | (rename_i x y
         show (mx + 0) * x ≤ (0 + mx) * x + 0
         rw [Nat.add_zero, Nat.zero_add]; exact Nat.le_refl _)
      | (rename_i x
         show mx * x ≤ 0 * x + mx * x
         omega)
      | (rename_i g hits
         cases g <;> rcases hits with _ | ⟨h, _ | ⟨h', t⟩⟩ <;> first | exact Nat.zero_le _ | (cases h <;> exact Nat.zero_le _))
  cases r <;> first
    | exact Nat.le_trans (Nat.le_of_eq z₁) (Nat.zero_le _)
    | exact Nat.le_of_eq z₂
    | exact Nat.le_of_eq z₃
    | exact Nat.le_of_eq sf
    | exact Nat.le_of_eq gF
    | exact gC
    | exact gen (by simp) (by simp) (by simp)

theorem up_add (f g : Rate → Nat) (r : Rate) : up (fun r => f r + g r) r = up f r + up g r := by
  cases r <;> simp only [up] <;> omega

theorem renew_slots (m : Minion) : nowS last (renew m) = futS gap m ∧ futS last (renew m) = 0 ∧ rushS last (renew m) = 0 ∧
    nowS gap m = 0 ∧ rushS gap m = 0 := by
  refine ⟨?_, rfl, by simp [rushS, renew], rfl, by simp [rushS, gap]⟩
  show (if (true && (!false || m.charge)) = true then m.maxAttacks - 0 else 0) = m.maxAttacks
  simp

theorem rate_next (m : Minion) (r : Rate) : rate last r (renew m) ≤ up (fun r => rate gap r m) r := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := renew_slots m
  have body : bodyRate last (renew m) r ≤ up (bodyRate gap m) r := by
    cases r <;> simp only [bodyRate, up, e₁, e₂, e₃, e₄, e₅, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.le_refl]
    all_goals exact Nat.le_refl _
  have trig : (match (renew m).trigger with | some t => trigRate last (nowS last (renew m)) (futS last (renew m)) (rushS last (renew m)) t.event t.reaction r | none => 0)
      ≤ up (fun r => match m.trigger with | some t => trigRate gap (nowS gap m) (futS gap m) (rushS gap m) t.event t.reaction r | none => 0) r := by
    rw [e₁, e₂, e₃, e₄, e₅]
    show (match m.trigger with | some t => _ | none => 0) ≤ _
    cases m.trigger with
    | none => exact Nat.zero_le _
    | some t => exact trig_next _ _ _ r
  have aura : (match (renew m).aura with | some a => auraRate a r | none => 0) ≤ up (fun r => match m.aura with | some a => auraRate a r | none => 0) r := by
    show (match m.aura with | some a => auraRate a r | none => 0) ≤ _
    cases m.aura with
    | none => exact Nat.zero_le _
    | some a => cases a <;> cases r <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
  have dr : (match (renew m).deathrattle with | some e => drRate last e r | none => 0) ≤ up (fun r => match m.deathrattle with | some e => drRate gap e r | none => 0) r := by
    show (match m.deathrattle with | some e => drRate last e r | none => 0) ≤ _
    cases m.deathrattle with
    | none => exact Nat.zero_le _
    | some e =>
      dsimp only
      cases e with
      | all g hits =>
        rcases hits with _ | ⟨h, _ | ⟨h', t⟩⟩
        · cases r <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
        · cases h <;> cases r <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
        · cases r <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
      | summon n t opp =>
        cases opp <;> cases r <;> first | exact Nat.le_refl _ | exact Nat.zero_le _ | (show _ * 0 ≤ _; exact Nat.zero_le _)
      | _ => cases r <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
  have rb : (match (renew m).reborn with | some s => rebornRate last s r | none => 0) ≤ up (fun r => match m.reborn with | some s => rebornRate gap s r | none => 0) r := by
    show (match m.reborn with | some s => rebornRate last s r | none => 0) ≤ _
    cases m.reborn with
    | none => exact Nat.zero_le _
    | some s => cases r <;> first | exact Nat.le_refl _ | exact Nat.zero_le _ | (show _ * 0 ≤ _; exact Nat.zero_le _)
  unfold rate
  rw [up_add, up_add, up_add, up_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add body trig) aura) dr) rb

theorem tot_next (B : List Minion) (r : Rate) : tot last r (B.map renew) ≤ up (fun r => tot gap r B) r := by
  induction B with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have h₁ := rate_next x r
    show rate last r (renew x) + tot last r (xs.map renew) ≤ up (fun r => rate gap r x + tot gap r xs) r
    rw [up_add]; omega

/-! ## 对手什么也不做的一个回合 -/

/-- 交换双方，新的一方开始回合 -/
def flip (s : State) : State :=
  { me := s.opp.clearTemp.disarmSecrets.startTurn, opp := s.me.clearTemp.endTurn.armSecrets }

theorem endTurn_flip (s : State) : s.endTurn = flip s.finishTurn := rfl

/-- 没有触发器，结束回合时什么也不发生 -/
theorem fireEvent_none {s : State} (h : ∀ m ∈ s.me.board, m.trigger = none) (ev : Event) : s.fireEvent .friendly ev = s := by
  have : ∀ i, s.fireAt .friendly ev i = s := fun i => by
    unfold State.fireAt
    show (match s.me.board[i]? with | some m => _ | none => _) = s
    cases hi : s.me.board[i]? with
    | none => rfl
    | some m => dsimp only; rw [h m (List.mem_of_getElem? hi)]
  show (List.range s.me.board.length).foldl (fun x i => x.fireAt .friendly ev i) s = s
  generalize List.range s.me.board.length = l
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, this]; exact ih

theorem settle_id {s : State} (h : Calm s) (hd : s.hasDead = false) : s.settle = s := by
  show s.firePending.cleanup = s
  rw [h.firePending]
  unfold State.cleanup
  cases s.deathMeasure with
  | zero => rfl
  | succ n => unfold State.resolveDeaths; rw [hd]; rfl

theorem finish_id {s : State} (h : Calm s) (hd : s.hasDead = false) (ht : ∀ m ∈ s.me.board, m.trigger = none) : s.finishTurn = s := by
  unfold State.finishTurn
  split
  · rfl
  · rw [fireEvent_none ht, settle_id h hd]

/-- 对手的随从过了一个回合 -/
def renewFoe (m : Minion) : Minion :=
  { m with atk := m.atk - m.tempAtk, tempAtk := 0, immune := false, frozen := false, sick := false, attacks := 0 }

/-- 牌库不空时，开始回合不会改变英雄 -/
theorem startTurn_shape {q : Player} (h : q.deck ≠ []) : ∃ hand deck, q.startTurn =
    { q with
        maxMana := min (q.maxMana + 1) maxManaCap, mana := min (q.maxMana + 1) maxManaCap - q.overload
        overload := 0, locked := q.overload, board := q.board.map fun m : Minion => { m with sick := false, attacks := 0 }
        heroAttacks := 0, heroPowerUsed := false, cardsPlayed := 0, hand, deck } := by
  unfold Player.startTurn Player.drawOne
  cases hd : q.deck with
  | nil => exact absurd hd h
  | cons c rest =>
    dsimp only
    split
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩

/-- 自己的回合结束之后（`s`），对手抽一张牌，什么也不做就结束回合，然后自己开始回合：场面变成什么样 -/
theorem flip_flip {s : State} (hd : s.opp.deck ≠ []) (hs : s.opp.secrets = [] ∧ s.opp.dormant = []) :
    ((flip s).me.board = s.opp.board.map fun m => { m with atk := m.atk - m.tempAtk, tempAtk := 0, immune := false, sick := false, attacks := 0 }) ∧
    ((flip s).opp.board = s.me.board.map fun m => if m.attacks = 0
      then { m with atk := m.atk - m.tempAtk, tempAtk := 0, immune := false, frozen := false }
      else { m with atk := m.atk - m.tempAtk, tempAtk := 0, immune := false }) ∧
    (flip s).me.hero.healed = s.opp.hero.healed ∧ (flip s).opp.hero.healed = s.me.hero.healed ∧
    (flip (flip s)).opp.board = s.opp.board.map renewFoe ∧ (flip (flip s)).opp.secrets = [] ∧ (flip (flip s)).opp.dormant = [] ∧
    (flip (flip s)).opp.hero.hp = s.opp.hero.hp ∧ (flip (flip s)).opp.hero.maxHp = s.opp.hero.maxHp ∧
    (flip (flip s)).opp.hero.healed = s.opp.hero.healed ∧
    (flip (flip s)).me = ({ s.me with
        bonus := 0, maxMana := min (s.me.maxMana + 1) maxManaCap, mana := min (s.me.maxMana + 1) maxManaCap - s.me.overload
        overload := 0, locked := s.me.overload, board := s.me.board.map renew, heroAttacks := 0, heroPowerUsed := false
        cardsPlayed := 0, secrets := [], dormant := s.me.secrets ++ s.me.dormant ++ []
        hero := { s.me.hero with tempAtk := 0, immune := false, frozen := if s.me.heroAttacks = 0 then false else s.me.hero.frozen } } : Player).drawOne := by
  obtain ⟨hand, deck, e⟩ := startTurn_shape (q := s.opp.clearTemp.disarmSecrets) hd
  have e₁ : (flip s).me = _ := e
  have eb : s.me.clearTemp.endTurn.board = s.me.board.map fun m => if m.attacks = 0
      then { m with atk := m.atk - m.tempAtk, tempAtk := 0, immune := false, frozen := false }
      else { m with atk := m.atk - m.tempAtk, tempAtk := 0, immune := false } := by
    show (s.me.board.map _).map _ = _
    rw [List.map_map]
    rfl
  refine ⟨?_, eb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e₁]
    show (s.opp.board.map _).map _ = _
    rw [List.map_map]; rfl
  · rw [e₁]; rfl
  · show s.me.clearTemp.endTurn.armSecrets.hero.healed = _
    unfold Player.armSecrets Player.endTurn; dsimp only; split <;> rfl
  · show (flip s).me.clearTemp.endTurn.armSecrets.board = _
    rw [e₁]
    show (((s.opp.board.map _).map _).map _).map _ = _
    rw [List.map_map, List.map_map, List.map_map]
    exact List.map_congr_left fun m _ => rfl
  · show (flip s).me.clearTemp.endTurn.armSecrets.secrets = _
    rw [e₁]; show [] ++ (s.opp.secrets ++ s.opp.dormant) = []; rw [hs.1, hs.2]; rfl
  · show (flip s).me.clearTemp.endTurn.armSecrets.dormant = _; rw [e₁]; rfl
  · show (flip s).me.clearTemp.endTurn.armSecrets.hero.hp = _; rw [e₁]; rfl
  · show (flip s).me.clearTemp.endTurn.armSecrets.hero.maxHp = _; rw [e₁]; rfl
  · show (flip s).me.clearTemp.endTurn.armSecrets.hero.healed = _; rw [e₁]; rfl
  · show (flip s).opp.clearTemp.disarmSecrets.startTurn = _
    unfold Player.startTurn
    congr 1
    have e₂ : (flip s).opp = s.me.clearTemp.endTurn.armSecrets := rfl
    have e₃ : ((flip s).opp.clearTemp.disarmSecrets.board.map fun m : Minion => { m with sick := false, attacks := 0 }) = s.me.board.map renew := by
      show ((s.me.clearTemp.endTurn.board.map _).map _) = _
      rw [eb, List.map_map, List.map_map]
      refine List.map_congr_left fun m _ => ?_
      by_cases h : m.attacks = 0 <;> simp [Function.comp, renew, h]
    rw [e₃]
    have e₄ : (flip s).opp.clearTemp.disarmSecrets.hero = { s.me.hero with
        tempAtk := 0, immune := false, frozen := if s.me.heroAttacks = 0 then false else s.me.hero.frozen } := by
      show ({ s.me.clearTemp.endTurn.armSecrets.hero with tempAtk := 0, immune := false } : Hero) = _
      show ({ (if s.me.heroAttacks = 0 then { s.me.clearTemp.hero with frozen := false } else s.me.clearTemp.hero) with
        tempAtk := 0, immune := false } : Hero) = _
      by_cases h : s.me.heroAttacks = 0
      · rw [ite_eq_left h, ite_eq_left h]; rfl
      · rw [ite_eq_right h, ite_eq_right h]; rfl
    rw [e₄]
    rfl

/-- 对手什么也不做：我结束回合，对手抽牌、结束回合，又轮到我 -/
def pass (s : State) : State := s.endTurn.endTurn

theorem sum_map_same {α : Type} (l : List Minion) (f : Minion → Minion) (g : Minion → α) (h : ∀ m, g (f m) = g m) :
    (l.map f).map g = l.map g := by rw [List.map_map]; exact List.map_congr_left fun m _ => h m

/-- 第一个回合结束后的局面 `s`，到第二个回合开始：概括走 `Abs.endT1` -/
theorem Settled.next {K : Kit} {s : State} {a : Abs} (h : Settled K gap s a) (hd : s.hasDead = false) :
    Settled K last (flip (flip s)) a.endT1 ∧ (flip s).finishTurn = flip s := by
  obtain ⟨nT, nk, nX, cold⟩ := h.nums
  obtain ⟨⟨sta, num, env⟩, calm⟩ := h
  have hdeck := env.oDeck rfl
  obtain ⟨b₁, b₂, h₁, h₂, c₁, c₂, c₃, c₄, c₅, c₆, eme⟩ := flip_flip hdeck env.oSec
  have heal := calm.heal
  unfold State.characterHeals State.minionHeals at heal
  have alive := State.alive_of_noDead hd
  constructor
  · obtain ⟨hand, deck, fat, sec, hp, ar, im, e, l, m, c, dk⟩ := drawN_kept 1 ({ s.me with
        bonus := 0, maxMana := min (s.me.maxMana + 1) maxManaCap, mana := min (s.me.maxMana + 1) maxManaCap - s.me.overload
        overload := 0, locked := s.me.overload, board := s.me.board.map renew, heroAttacks := 0, heroPowerUsed := false
        cardsPlayed := 0, secrets := [], dormant := s.me.secrets ++ s.me.dormant ++ []
        hero := { s.me.hero with tempAtk := 0, immune := false, frozen := if s.me.heroAttacks = 0 then false else s.me.hero.frozen } } : Player)
    have full : a.hurt = 0 → hp = s.me.hero.hp := fun h0 => by
      have hne : s.me.deck ≠ [] := (env.hurt h0).2 rfl
      revert e
      unfold Player.drawN Player.drawN Player.drawOne
      cases hh : s.me.deck with
      | nil => exact absurd hh hne
      | cons c rest =>
        dsimp only
        split <;> intro e <;> exact (congrArg (fun q : Player => q.hero.hp) e).symm
    have eme : (flip (flip s)).me = _ := eme.trans e
    clear e
    generalize flip (flip s) = v at c₁ c₂ c₃ c₄ c₅ c₆ eme ⊢
    have z : ∀ r, val gap s.me.board zero r = tot gap r s.me.board := fun r => Nat.add_zero _
    have w : ∀ r, val last (s.me.board.map renew) zero r ≤ up (fun r => tot gap r s.me.board) r := tot_next s.me.board
    have mm : s.me.maxMana = 1 := env.maxMana rfl
    obtain ⟨vm, vo⟩ := v
    dsimp only at c₁ c₂ c₃ c₄ c₅ c₆ eme
    subst eme
    simp only [z] at nT nk
    have ds : ∀ r, tot gap r s.me.board = val gap s.me.board zero r := fun r => (z r).symm
    have hh : (healCount (s.me.board.map renew)) + healCount vo.board + s.me.hero.healed + vo.hero.healed = 0 := by
      rw [c₁, c₆]; unfold healCount at heal ⊢
      rw [sum_map_same _ renew _ fun _ => rfl, sum_map_same _ renewFoe _ fun _ => rfl]; exact heal
    have fr : freshes (s.me.board.map renew) = 0 := by
      unfold freshes; rw [sum_map_same _ renew _ fun _ => rfl]; exact calm.fresh
    have mem : ∀ m ∈ s.me.board.map renew, ∃ x ∈ s.me.board, m = renew x := fun m hm => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm; exact ⟨x, hx, rfl⟩
    refine ⟨shift_mid ?_ ?_ fr hh ?_ ?_ ?_ ?_ ?_ ?_, ⟨?_, hh, fr, ?_, ?_⟩⟩
    · refine ⟨rfl, fun r hr => Nat.le_trans (w r) ?_, fun m hm => ?_, fun m hm => ?_, fun h0 => ?_, ?_, fun h0 => ?_, fun h0 => ?_,
        sta.both, fun h0 => ?_, fun m hm => ?_⟩
      · have q := fun r hr => (z r) ▸ sta.rt r hr
        cases r <;> first
          | (cases hr; done)
          | exact Nat.zero_le _
          | exact Nat.add_le_add (q .gC rfl) (q .gF rfl)
          | exact q _ rfl
      · obtain ⟨x, hx, rfl⟩ := mem m hm
        rw [(renew_slots x).1]; exact sta.uf x hx
      · obtain ⟨x, hx, rfl⟩ := mem m hm
        rw [(renew_slots x).2.1]; exact Nat.zero_le _
      · exact absurd (Nat.lt_of_lt_of_le h0 (w .sf)) (Nat.lt_irrefl _)
      · have q := sta.bad; rw [z] at q; exact Nat.le_zero.mp (Nat.le_trans (w .bad) (Nat.le_of_eq q))
      · have q := sta.hurt h0; rw [z] at q; exact Nat.le_zero.mp (Nat.le_trans (w .hurt) (Nat.le_of_eq q))
      · have q := sta.bite h0; rw [z] at q; exact Nat.le_zero.mp (Nat.le_trans (w .bite) (Nat.le_of_eq q))
      · have q := sta.imp (by rw [z]; exact Nat.le_trans h0 (w .pend))
        rw [z] at q; exact Nat.le_zero.mp (Nat.le_trans (w .gS) (Nat.le_of_eq q))
      · obtain ⟨x, hx, rfl⟩ := mem m hm
        obtain ⟨k₁, k₂, k₃⟩ := sta.sane x hx
        refine ⟨?_, k₂, k₃⟩
        show x.baseAtk + 0 ≤ x.atk - x.tempAtk; omega
    · intro m hm
      obtain ⟨x, hx, rfl⟩ := mem m hm
      exact cold x hx
    · have m₁ := Nat.mul_le_mul (w .au) (Nat.add_le_add (w .sn) (w .sf))
      have m₂ := Nat.mul_le_mul (w .hl) (Nat.add_le_add_right (w .ph) (wlife gap s))
      have m₃ := Nat.mul_le_mul (w .gS) (w .pend)
      have m₄ := w .w
      have m₅ := w .face
      have m₆ : tot gap .au s.me.board * tot gap .sf s.me.board ≤ tot gap .au s.me.board * (tot gap .sn s.me.board + tot gap .sf s.me.board) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      simp only [up, Nat.add_zero] at m₁ m₂ m₃ m₄ m₅
      have e₁ : heroPot gap s = watk s := by show 0 * _ + 1 * watk s = _; omega
      rw [e₁] at nT
      unfold phi dealt at nT
      unfold phi
      simp only [z] at nT
      show (30 - vo.hero.hp) + ((1 - 0) * 0 + 1 * watk s) + (val last (s.me.board.map renew) zero .w + val last (s.me.board.map renew) zero .face
        + val last (s.me.board.map renew) zero .au * (val last (s.me.board.map renew) zero .sn + val last (s.me.board.map renew) zero .sf)
        + val last (s.me.board.map renew) zero .hl * (val last (s.me.board.map renew) zero .ph + wlife gap s)
        + val last (s.me.board.map renew) zero .gS * val last (s.me.board.map renew) zero .pend) ≤ a.T
      rw [c₄]
      omega
    · have := w .kap; simp only [up] at this
      show hand.length + val last (s.me.board.map renew) zero .kap ≤ a.k + 1
      have l : hand.length ≤ s.me.hand.length + 1 := l
      omega
    · have := w .ph; simp only [up] at this
      have q := num.ph; rw [z] at q
      show val last (s.me.board.map renew) zero .ph + wlife gap s ≤ a.ph
      omega
    · have := w .pend; simp only [up] at this
      show 20 ≤ a.n ∨ (s.me.board.map renew).length + val last (s.me.board.map renew) zero .pend ≤ a.n
      rw [List.length_map]
      rcases num.n with q | q
      · exact .inl q
      · rw [z] at q; exact .inr (by omega)
    · show misses (s.me.board.map renew) ≤ a.X
      unfold misses; rw [sum_map_same _ renew _ fun _ => rfl]; exact nX
    · have foe : ∀ m ∈ vo.board, Inert m ∧ (a.bite = 0 → Weak m) := fun m hm => by
        rw [c₁] at hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        obtain ⟨k₁, k₂⟩ := env.oBoard x hx
        exact ⟨k₁, fun h0 => ⟨by show x.atk - x.tempAtk = 0; rw [(k₂ h0).1, Nat.zero_sub], (k₂ h0).2⟩⟩
      have mana : (min (s.me.maxMana + 1) maxManaCap - s.me.overload) + 0 ≤ 2 := by rw [mm]; exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_refl _)
      refine ⟨by rw [← env.oMax]; exact c₅, by have := env.oHp; show vo.hero.hp ≤ 30; omega, ⟨c₂, c₃⟩, fun h => (by cases h), foe, mana,
        fun h => (by cases h), env.power, env.pool, fun x hx => env.cards x (m x hx), fun x hx => env.deck x (dk x hx),
        Nat.le_trans (c _) env.c0, env.c1.imp id (Nat.le_trans (c _)), env.c2.imp id (Nat.le_trans (c _)),
        fun h0 => ⟨by show s.me.hero.maxHp ≤ hp; rw [full h0]; exact (env.hurt h0).1, fun h => (by cases h)⟩, env.weapon, rfl, ?_⟩
      show (s.me.board.map renew).length ≤ 7
      rw [List.length_map]; exact env.len
    · show dmgCount (s.me.board.map renew) = 0
      unfold dmgCount; rw [sum_map_same _ renew _ fun _ => rfl]; exact calm.dmg
    · show dmgCount vo.board = 0
      rw [c₁]; unfold dmgCount; rw [sum_map_same _ renewFoe _ fun _ => rfl]; exact calm.oDmg
    · show freshCount vo.board = 0
      rw [c₁, freshCount_eq]; have q := calm.oFresh; rw [freshCount_eq] at q
      unfold freshes at q ⊢; rw [sum_map_same _ renewFoe _ fun _ => rfl]; exact q
  · have g₁ : ∀ {α : Type} (g : Minion → α), (∀ m : Minion, g { m with atk := m.atk - m.tempAtk, tempAtk := 0, immune := false, sick := false, attacks := 0 } = g m) →
        (flip s).me.board.map g = s.opp.board.map g := fun g hg => by rw [b₁]; exact sum_map_same _ _ g hg
    have g₂ : ∀ {α : Type} (g : Minion → α), (∀ (m : Minion) (b : Bool), g { m with atk := m.atk - m.tempAtk, tempAtk := 0, immune := false, frozen := b } = g m) →
        (flip s).opp.board.map g = s.me.board.map g := fun g hg => by
      rw [b₂]; exact sum_map_same _ _ g fun m => by split <;> exact hg m _
    refine finish_id ⟨?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
    · unfold dmgCount; rw [g₁ _ fun _ => rfl]; exact calm.oDmg
    · unfold State.characterHeals State.minionHeals healCount
      unfold healCount at heal
      rw [g₁ _ fun _ => rfl, g₂ _ fun _ _ => rfl, h₁, h₂]; omega
    · unfold freshes; rw [g₁ _ fun _ => rfl]; have q := calm.oFresh; rw [freshCount_eq] at q; exact q
    · unfold dmgCount; rw [g₂ _ fun _ _ => rfl]; exact calm.dmg
    · rw [freshCount_eq]; unfold freshes; rw [g₂ _ fun _ _ => rfl]; exact calm.fresh
    · have k₁ : (flip s).me.board.any Minion.isDead = s.opp.board.any Minion.isDead := by
        have := congrArg (fun l : List Bool => l.any id) (g₁ Minion.isDead fun _ => rfl)
        simpa [List.any_map] using this
      have k₂ : (flip s).opp.board.any Minion.isDead = s.me.board.any Minion.isDead := by
        have := congrArg (fun l : List Bool => l.any id) (g₂ Minion.isDead fun _ _ => rfl)
        simpa [List.any_map] using this
      unfold State.hasDead at hd ⊢
      rw [k₁, k₂, Bool.or_comm]; exact hd
    · intro m hm
      rw [b₁] at hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact (env.oBoard x hx).1.1

theorem Settled.pass {K : Kit} {s : State} {a : Abs} (h : Settled K gap s.finishTurn a) (hd : s.finishTurn.hasDead = false) :
    Settled K last (pass s) a.endT1 := by
  obtain ⟨h₁, h₂⟩ := h.next hd
  have e : EarlyKill.pass s = flip (flip s.finishTurn) := by
    show flip (flip s.finishTurn).finishTurn = _
    rw [h₂]
  rw [e]; exact h₁

end Hearthstone.EarlyKill
