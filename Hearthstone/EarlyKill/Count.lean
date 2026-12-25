import Hearthstone.EarlyKill.Trig

/-! # 计数类触发器：受伤、治疗、召唤（第 20 条）

引擎先按次数结算触发器，最后才把次数清零。这里先证明两件事可以换个顺序：
先清零、再结算，结果一样。清零的同时，把次数换成欠账，之后就和别的触发器一样了。 -/

namespace Hearthstone.EarlyKill

/-! ## 清零 -/

/-- 每个随从做 `c`；`z` 为真时英雄受到治疗的次数也清零 -/
def wipeP (c : Minion → Minion) (z : Bool) (q : Player) : Player :=
  { q with hero := { q.hero with healed := if z then 0 else q.hero.healed }, board := q.board.map c }

def wipe (c : Minion → Minion) (z : Bool) (s : State) : State := ⟨wipeP c z s.me, wipeP c z s.opp⟩

def cD (m : Minion) : Minion := { m with damaged := 0 }
def cH (m : Minion) : Minion := { m with healed := 0 }
def cF (m : Minion) : Minion := { m with fresh := false }

theorem wipeP_damageHero (c : Minion → Minion) (z : Bool) (q : Player) (n : Nat) :
    wipeP c z (q.damageHero n) = (wipeP c z q).damageHero n := by
  unfold Player.damageHero
  by_cases h : q.hero.fatal n = true
  · have h' : (wipeP c z q).hero.fatal n = true := h
    rw [ite_eq_left h, ite_eq_left h']
    show wipeP c z (match q.secrets.find? Secret.blocksFatal with | some x => _ | none => _)
      = (match q.secrets.find? Secret.blocksFatal with | some x => _ | none => _)
    cases q.secrets.find? Secret.blocksFatal with
    | some x => rfl
    | none =>
      cases hi : q.hero.immune <;> simp [wipeP, Hero.takeDamage, hi]
  · have h' : ¬ (wipeP c z q).hero.fatal n = true := h
    rw [ite_eq_right h, ite_eq_right h']
    cases hi : q.hero.immune <;> simp [wipeP, Hero.takeDamage, hi]

theorem wipeP_drawOne (c : Minion → Minion) (z : Bool) (q : Player) : wipeP c z q.drawOne = (wipeP c z q).drawOne := by
  obtain ⟨hero, mana, bonus, maxMana, hand, deck, board, fatigue, weapon, ha, hp, hu, cp, sec, dor, ov, lk, pool, sb⟩ := q
  cases deck with
  | nil =>
    exact wipeP_damageHero c z ⟨hero, mana, bonus, maxMana, hand, [], board, fatigue + 1, weapon, ha, hp, hu, cp, sec, dor, ov,
      lk, pool, sb⟩ (fatigue + 1)
  | cons x rest =>
    show wipeP c z (if hand.length < maxHand then _ else _) = (if hand.length < maxHand then _ else _)
    split <;> rfl

theorem wipeP_drawN (c : Minion → Minion) (z : Bool) (n : Nat) (q : Player) : wipeP c z (q.drawN n) = (wipeP c z q).drawN n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    show wipeP c z (q.drawOne.drawN n) = ((wipeP c z q).drawOne).drawN n
    rw [ih, wipeP_drawOne]

theorem wipeP_summon (c : Minion → Minion) (z : Bool) (t : Token) (hc : c (Minion.ofToken t) = Minion.ofToken t) (n : Nat)
    (q : Player) : wipeP c z (q.summonTokens t n) = (wipeP c z q).summonTokens t n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    show wipeP c z ((q.summonToken t).summonTokens t n) = ((wipeP c z q).summonToken t).summonTokens t n
    rw [ih]
    congr 1
    unfold Player.summonToken
    show wipeP c z (if q.board.length < maxBoard then _ else _) = (if (q.board.map c).length < maxBoard then _ else _)
    rw [List.length_map]
    split
    · simp [wipeP, hc]
    · rfl

theorem map_updateAt (f c : Minion → Minion) (h : ∀ m, c (f m) = f (c m)) (l : List Minion) (i : Nat) :
    (updateAt f l i).map c = updateAt f (l.map c) i := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih => cases i <;> simp [updateAt, h, ih]

/-- 计数类触发器里允许的效果 -/
inductive Mild (tok : Bool) : Reaction → Prop where
  | gain (x y : Nat) : Mild tok (.gain x y)
  | armor (n : Nat) : Mild tok (.gainArmor n)
  | draw (n : Nat) : tok = true → Mild tok (.draw n)
  | summon (c : Nat) (t : Token) : tok = true → Mild tok (.summon c t)
  | hero (n : Nat) : Mild tok (.hero true [.damage n])

theorem Mild.local {tok : Bool} {ρ : Reaction} (h : Mild tok ρ) : Local ρ := by cases h <;> trivial
theorem Mild.counted {tok : Bool} {ρ : Reaction} (h : Mild tok ρ) : ρ.counted = true := by cases h <;> rfl

/-- 清零的函数可以是哪些：和加身材可以交换；允许召唤的时候，衍生物清零之后不变 -/
structure Wiper (tok : Bool) (c : Minion → Minion) : Prop where
  buff : ∀ m x y, c (m.buff x y) = (c m).buff x y
  token : tok = true → ∀ t, c (Minion.ofToken t) = Minion.ofToken t

theorem react_wipe {tok : Bool} {c : Minion → Minion} (hc : Wiper tok c) (z : Bool) (s : State) (i : Nat) {ρ : Reaction}
    (hρ : Mild tok ρ) : wipe c z (s.react .friendly i ρ) = (wipe c z s).react .friendly i ρ := by
  cases hρ with
  | gain x y =>
    show (⟨wipeP c z { s.me with board := updateAt (fun m => m.buff x y) s.me.board i }, wipeP c z s.opp⟩ : State)
      = ⟨{ wipeP c z s.me with board := updateAt (fun m => m.buff x y) (s.me.board.map c) i }, wipeP c z s.opp⟩
    unfold wipeP
    dsimp only
    rw [map_updateAt _ c fun m => hc.buff m x y]
  | armor n => rfl
  | draw n _ =>
    show (⟨wipeP c z (s.me.drawN n), wipeP c z s.opp⟩ : State) = ⟨(wipeP c z s.me).drawN n, wipeP c z s.opp⟩
    rw [wipeP_drawN]
  | summon k t ht =>
    show (⟨wipeP c z (s.me.summonTokens t k), wipeP c z s.opp⟩ : State) = ⟨(wipeP c z s.me).summonTokens t k, wipeP c z s.opp⟩
    rw [wipeP_summon c z t (hc.token ht t)]
  | hero n =>
    show (⟨wipeP c z (s.me.damageHero n), wipeP c z s.opp⟩ : State) = ⟨(wipeP c z s.me).damageHero n, wipeP c z s.opp⟩
    rw [wipeP_damageHero]

theorem reactN_wipe {tok : Bool} {c : Minion → Minion} (hc : Wiper tok c) (z : Bool) (i : Nat) {ρ : Reaction}
    (hρ : Mild tok ρ) (k : Nat) (s : State) :
    wipe c z (s.reactN .friendly i ρ k) = (wipe c z s).reactN .friendly i ρ k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    show wipe c z ((s.react .friendly i ρ).reactN .friendly i ρ k) = ((wipe c z s).react .friendly i ρ).reactN .friendly i ρ k
    rw [ih, react_wipe hc z s i hρ]

/-- 场上每个随从的触发器如果会结算，效果都是 `Mild` 的 -/
def AllMild (tok quiet : Bool) (count : Minion → Event → Nat) (L : List Minion) : Prop :=
  ∀ m ∈ L, ∀ tr, m.trigger = some tr → (tr.reaction.counted && (!quiet || tr.reaction.quiet)) = true →
    count m tr.event ≠ 0 → Mild tok tr.reaction

theorem fireCountAt_wipe {tok : Bool} {c : Minion → Minion} (hc : Wiper tok c) (z : Bool) (s₀ : State)
    (count : Minion → Event → Nat) (quiet : Bool) (hm : AllMild tok quiet count s₀.me.board) (s : State) (i : Nat) :
    wipe c z (s₀.fireCountAt .friendly count quiet s i) = s₀.fireCountAt .friendly count quiet (wipe c z s) i := by
  unfold State.fireCountAt
  show wipe c z (match s₀.me.board[i]? with | some m => _ | none => _) = (match s₀.me.board[i]? with | some m => _ | none => _)
  cases hi : s₀.me.board[i]? with
  | none => rfl
  | some m =>
    dsimp only
    cases ht : m.trigger with
    | none => rfl
    | some tr =>
      dsimp only
      split
      · rename_i h
        by_cases h0 : count m tr.event = 0
        · rw [h0]; rfl
        · exact reactN_wipe hc z i (hm m (List.mem_of_getElem? hi) tr ht h h0) _ s
      · rfl

theorem fold_wipe {tok : Bool} {c : Minion → Minion} (hc : Wiper tok c) (z : Bool) (s₀ : State)
    (count : Minion → Event → Nat) (quiet : Bool) (hm : AllMild tok quiet count s₀.me.board) (l : List Nat) (s : State) :
    wipe c z (l.foldl (s₀.fireCountAt .friendly count quiet) s) = l.foldl (s₀.fireCountAt .friendly count quiet) (wipe c z s) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, List.foldl_cons, ih, fireCountAt_wipe hc z s₀ count quiet hm]

/-- 对手的随从没有触发器 -/
theorem foldEnemy_id (s₀ : State) (count : Minion → Event → Nat) (quiet : Bool) (h : ∀ m ∈ s₀.opp.board, m.trigger = none)
    (l : List Nat) (s : State) : l.foldl (s₀.fireCountAt .enemy count quiet) s = s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons]
    have : s₀.fireCountAt .enemy count quiet s i = s := by
      unfold State.fireCountAt
      show (match s₀.opp.board[i]? with | some m => _ | none => _) = s
      cases hi : s₀.opp.board[i]? with
      | none => rfl
      | some m => dsimp only; rw [h m (List.mem_of_getElem? hi)]
    rw [this]; exact ih s

/-- 先清零、再结算，结果和引擎一样 -/
theorem fireCounted_wipe {tok : Bool} {c : Minion → Minion} (hc : Wiper tok c) (z : Bool) (s : State)
    (count : Side → Minion → Event → Nat) (quiet : Bool) (hm : AllMild tok quiet (count .friendly) s.me.board)
    (ho : ∀ m ∈ s.opp.board, m.trigger = none) :
    wipe c z (s.fireCounted count quiet) =
      (List.range s.me.board.length).foldl (s.fireCountAt .friendly (count .friendly) quiet) (wipe c z s) := by
  unfold State.fireCounted
  rw [foldEnemy_id s _ quiet ho, fold_wipe hc z s _ quiet hm]

/-! ## 次数换成欠账 -/

/-- 触发器一共要结算的欠账 -/
def costN (p : Phase) (count : Minion → Event → Nat) (quiet : Bool) (m : Minion) : Cred :=
  match m.trigger with
  | some tr => if (tr.reaction.counted && (!quiet || tr.reaction.quiet)) = true
      then fun r => count m tr.event * cost p m tr.reaction r else zero
  | none => zero

theorem Mid.foldCount {K : Kit} {p : Phase} {rb hot : Nat} {a : Abs} {s₀ s : State} {g : Cred} {tok quiet : Bool}
    {count : Minion → Event → Nat} (hm : AllMild tok quiet count s₀.me.board) (hk : Keeps p s₀.me.board s.me.board)
    (hrb : rb ≤ g .pend) (h : Mid K p (fun r => g r + due (costN p count quiet) s₀.me.board r) rb hot s a) :
    Mid K p g rb hot ((List.range s₀.me.board.length).foldl (s₀.fireCountAt .friendly count quiet) s) a := by
  refine foldFire0 (L := s₀.me.board) (costN p count quiet) _ ?_ hrb hk h
  intro i m m' g s' hi hi' l hrb h
  have h0 : Mid K p g rb hot s' a := h.shrink fun r => Nat.le_add_right _ _
  have e : s₀.fireCountAt .friendly count quiet s' i = (match m.trigger with
      | some tr => if (tr.reaction.counted && (!quiet || tr.reaction.quiet)) = true
        then s'.reactN .friendly i tr.reaction (count m tr.event) else s'
      | none => s') := by
    unfold State.fireCountAt
    show (match s₀.me.board[i]? with | some m => _ | none => _) = _
    rw [hi]
    rfl
  rw [e]
  cases ht : m.trigger with
  | none => exact ⟨h0, Keeps.refl p _⟩
  | some tr =>
    dsimp only
    by_cases hc : (tr.reaction.counted && (!quiet || tr.reaction.quiet)) = true
    · rw [ite_eq_left hc]
      by_cases hn : count m tr.event = 0
      · rw [hn]; exact ⟨h0, Keeps.refl p _⟩
      refine h.reactN (hm m (List.mem_of_getElem? hi) tr ht hc hn).local _ hi' (fun r => ?_) hrb
      rw [cost_like l]
      simp only [costN, ht, ite_eq_left hc]
      exact Nat.le_refl _
    · rw [ite_eq_right hc]
      exact ⟨h0, Keeps.refl p _⟩

/-- 清零的同时把次数换成欠账。`dT`、`dK`、`dP`：换出来的欠账（伤害、抽牌、召唤） -/
theorem Mid.recast {K : Kit} {p : Phase} {hot : Nat} {s : State} {a : Abs} (h : Mid K p zero 0 hot s a)
    {c : Minion → Minion} {z : Bool} {G : Cred} {T : Nat}
    (rates : ∀ r m, rate p r (c m) = rate p r m)
    (same : ∀ m, nowS p (c m) = nowS p m ∧ futS p (c m) = futS p m ∧ (Sane m → Sane (c m)) ∧ (c m).hp = m.hp
      ∧ (c m).maxHp = m.maxHp ∧ (m.damaged = 0 → (c m).damaged = 0) ∧ (Inert m → Inert (c m)) ∧ (Weak m → Weak (c m)))
    (hG : ∀ r, r ≠ .face → r ≠ .kap → r ≠ .pend → r ≠ .hurt → G r = 0) (hh : a.hurt = 0 → G .hurt = 0)
    (hp : G .pend = 0 ∨ 20 ≤ tot p .pend s.me.board)
    (hT : G .face + tot p .hl s.me.board * (wipe c z s).characterHeals
        + owedS p (freshes (s.me.board.map c)) (s.me.board.map c) + owedT p (s.me.board.map c) + a.T
      ≤ tot p .hl s.me.board * s.characterHeals + owedS p (freshes s.me.board) s.me.board + owedT p s.me.board + T)
    (hk : G .kap + owedK p (s.me.board.map c) ≤ owedK p s.me.board) :
    Mid K p G 0 hot (wipe c z s) { a with T } := by
  obtain ⟨sta, num, env⟩ := h
  have tr : ∀ r, tot p r (s.me.board.map c) = tot p r s.me.board := fun r => tot_map_congr fun m _ => rates r m
  have v0 : ∀ r, val p s.me.board zero r = tot p r s.me.board := fun r => Nat.add_zero _
  have v : ∀ r, val p (s.me.board.map c) G r = tot p r s.me.board + G r := fun r => by unfold val; rw [tr]
  have big : 20 ≤ tot p .pend s.me.board → 20 ≤ a.n ∧ tot p .gS s.me.board = 0 := by
    intro h0
    refine ⟨?_, by have := sta.imp (by rw [v0]; exact h0); rwa [v0] at this⟩
    rcases num.n with h1 | h1
    · exact h1
    · rw [v0] at h1; omega
  have ms : misses (s.me.board.map c) = misses s.me.board := by
    simp only [misses, List.map_map]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    obtain ⟨-, -, -, h₁, h₂, -⟩ := same m
    simp only [Function.comp, missing, h₁, h₂]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨sta.two, fun r hr => ?_, fun m hm => ?_, fun m hm => ?_, fun h0 => ?_, ?_, fun h0 => ?_, fun h0 => ?_, sta.both,
      fun h0 => ?_, fun m hm => ?_⟩
    · have := sta.rt r hr
      show val p (s.me.board.map c) G r ≤ a.get r
      rw [v0] at this
      rw [v, hG r (by rintro rfl; cases hr) (by rintro rfl; cases hr) (by rintro rfl; cases hr) (by rintro rfl; cases hr)]
      exact this
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      rw [(same y).1]; exact sta.un y hy
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      rw [(same y).2.1]; exact sta.uf y hy
    · refine sta.uf1 ?_
      change 0 < val p (s.me.board.map c) G .sf at h0
      rw [v, hG .sf (by simp) (by simp) (by simp) (by simp)] at h0
      rw [v0]; exact h0
    · show val p (s.me.board.map c) G .bad = 0
      have := sta.bad
      rw [v0] at this
      rw [v, hG .bad (by simp) (by simp) (by simp) (by simp)]; exact this
    · show val p (s.me.board.map c) G .hurt = 0
      have := sta.hurt h0
      rw [v0] at this
      rw [v, hh h0]; exact this
    · show val p (s.me.board.map c) G .bite = 0
      have := sta.bite h0
      rw [v0] at this
      rw [v, hG .bite (by simp) (by simp) (by simp) (by simp)]; exact this
    · show val p (s.me.board.map c) G .gS = 0
      change 20 ≤ val p (s.me.board.map c) G .pend at h0
      rw [v] at h0
      rw [v, hG .gS (by simp) (by simp) (by simp) (by simp)]
      rcases hp with hp | hp
      · rw [hp] at h0; exact (big h0).2
      · exact (big hp).2
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact (same y).2.2.1 (sta.sane y hy)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hN := num.T
      show dealt s + heroPot p s + phi (val p (s.me.board.map c) G)
          (val p (s.me.board.map c) G .ph + wlife p s + (wipe c z s).characterHeals)
        + owedS p (freshes (s.me.board.map c)) (s.me.board.map c) + owedT p (s.me.board.map c)
        + hot * (val p (s.me.board.map c) G .gD * val p (s.me.board.map c) G .px) ≤ T
      unfold phi at hN ⊢
      simp only [v, v0] at hN ⊢
      have z₀ := fun r a b c d => hG r a b c d
      rw [z₀ .w (by simp) (by simp) (by simp) (by simp), z₀ .au (by simp) (by simp) (by simp) (by simp),
        z₀ .sn (by simp) (by simp) (by simp) (by simp), z₀ .sf (by simp) (by simp) (by simp) (by simp),
        z₀ .hl (by simp) (by simp) (by simp) (by simp), z₀ .ph (by simp) (by simp) (by simp) (by simp),
        z₀ .gS (by simp) (by simp) (by simp) (by simp), z₀ .gD (by simp) (by simp) (by simp) (by simp),
        z₀ .px (by simp) (by simp) (by simp) (by simp)]
      simp only [Nat.add_zero]
      have e : tot p .gS s.me.board * (tot p .pend s.me.board + G .pend) = tot p .gS s.me.board * tot p .pend s.me.board := by
        rcases hp with hp | hp
        · rw [hp, Nat.add_zero]
        · rw [(big hp).2, Nat.zero_mul, Nat.zero_mul]
      rw [e]
      rw [Nat.mul_add (tot p .hl s.me.board)] at hN ⊢
      omega
    · have hN := num.k
      show s.me.hand.length + val p (s.me.board.map c) G .kap + owedK p (s.me.board.map c)
        + hot * (val p (s.me.board.map c) G .dD * val p (s.me.board.map c) G .px) ≤ a.k
      simp only [v, v0] at hN ⊢
      rw [hG .dD (by simp) (by simp) (by simp) (by simp), hG .px (by simp) (by simp) (by simp) (by simp)]
      simp only [Nat.add_zero]
      omega
    · have hN := num.ph
      show val p (s.me.board.map c) G .ph + wlife p s ≤ a.ph
      rw [v0] at hN
      rw [v, hG .ph (by simp) (by simp) (by simp) (by simp)]
      exact hN
    · show 20 ≤ a.n ∨ (s.me.board.map c).length + val p (s.me.board.map c) G .pend ≤ a.n
      rcases hp with hp | hp
      · have hN := num.n
        rw [v0] at hN
        rw [v, hp, List.length_map]; exact hN
      · exact .inl (big hp).1
    · have hN := num.X
      show min 7 (misses (s.me.board.map c) + 0) ≤ a.X
      rw [ms]; exact hN
    · have hN := num.hotX
      show hot = 0 ∨ val p (s.me.board.map c) G .px = 0 ∨ min 7 a.n ≤ a.X
      rw [v0] at hN
      rw [v, hG .px (by simp) (by simp) (by simp) (by simp)]; exact hN
    · intro h0
      refine ⟨rfl, fun m hm => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      obtain ⟨h₁, h₂⟩ := (num.cold h0).2 y hy
      exact ⟨(same y).2.2.2.2.2.1 h₁, by rw [(same y).2.2.2.1]; exact h₂⟩
  · exact { env with
      oBoard := fun m hm => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        obtain ⟨h₁, h₂⟩ := env.oBoard y hy
        exact ⟨(same y).2.2.2.2.2.2.1 h₁, fun h0 => (same y).2.2.2.2.2.2.2 (h₂ h0)⟩
      len := by show (s.me.board.map c).length ≤ 7; rw [List.length_map]; exact env.len }

end Hearthstone.EarlyKill
