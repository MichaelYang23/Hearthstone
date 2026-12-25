import Hearthstone.EarlyKill.Card

/-! # 触发器（第 20 条）

场上的随从从左到右依次结算触发器。每个随从先欠下一笔账，轮到它时结算掉。 -/

namespace Hearthstone.EarlyKill

/-! ## 结算一次触发器 -/

/-- 随从 `m` 的触发器效果 `ρ` 结算一次要用掉的欠账 -/
def cost (p : Phase) (m : Minion) : Reaction → Cred
  | .gain x _ => fun r => match r with | .face => x * (nowS p m + futS p m) | _ => 0
  | .gainTemp x => fun r => match r with | .face => x * nowS p m | _ => 0
  | .draw n => drRate p (.draw n)
  | .gainArmor _ => zero
  | .hero mine hits => drRate p (.all (if mine then .myHeroOnly else .enemyHeroOnly) hits)
  | .summon c t => drRate p (.summon c t false)
  | .area g hits => drRate p (.all g hits)

/-- 不对友方随从做事的触发器效果（只改自己的身材除外） -/
def Local : Reaction → Prop
  | .area g _ => g.myMinions = false
  | _ => True

theorem hitRate_px (g : Group) (h : g.myMinions = false) (x : Hit) : hitRate g x .px = 0 := by
  cases x <;> simp [hitRate, h]

theorem cost_px {p : Phase} {m : Minion} {ρ : Reaction} (h : Local ρ) : cost p m ρ .px = 0 := by
  cases ρ with
  | area g hits =>
    match hits with
    | [] => rfl
    | [x] => exact hitRate_px g h x
    | _ :: _ :: _ => rfl
  | hero mine hits =>
    match hits with
    | [] => rfl
    | [x] => exact hitRate_px _ (by cases mine <;> rfl) x
    | _ :: _ :: _ => rfl
  | _ => rfl

theorem Mid.react {K : Kit} {p : Phase} {g g' : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) {i : Nat} {m : Minion} (hi : s.me.board[i]? = some m) {ρ : Reaction} (hl : Local ρ)
    (hg : ∀ r, g' r + cost p m ρ r ≤ g r) (hrb : rb ≤ g' .pend) : Mid K p g' rb hot (s.react .friendly i ρ) a := by
  have hle : ∀ r, g' r ≤ g r := fun r => Nat.le_trans (Nat.le_add_right _ _) (hg r)
  have eff : ∀ e : Effect, (∀ r, cost p m ρ r = drRate p e r) → Mid K p g' rb hot (e.apply none s) a := fun e he =>
    h.fire (fun r => by rw [← he]; exact hg r) (.inl (by rw [← he]; exact cost_px hl)) hrb
  have upd : ∀ (f : Minion → Minion) (dw : Nat), Pt p dw 0 0 0 m (f m) → dw + g' .face ≤ g .face →
      (∀ m, m.damaged = 0 ∧ 0 < m.hp → (f m).damaged = 0 ∧ 0 < (f m).hp) →
      Mid K p g' rb hot (withBoard s (updateAt f s.me.board i)) a := by
    intro f dw hf hw hc
    refine h.boardA (x := 0) (BChg.updAtSome (dw := dw) fun x hx => ?_) hle (hle _) (by omega) fun h0 x hx => ?_
    · rw [hi] at hx; cases hx; exact hf
    · have hh := (h.num.cold h0).2
      rcases mem_updateAt hx with hx | ⟨y, hy, rfl⟩
      · exact hh x hx
      · exact hc y (hh y hy)
  cases ρ with
  | gain x y =>
    have := hg .face
    exact upd _ _ (Pt.buff p m x y) (by simp only [cost] at this; omega)
      fun m hm => ⟨hm.1, by simp only [Minion.buff]; omega⟩
  | gainTemp x =>
    have := hg .face
    exact upd _ _ (Pt.tempAtk p m x) (by simp only [cost] at this; omega) fun m hm => hm
  | draw n => exact eff (.draw n) fun _ => rfl
  | gainArmor n => exact eff (.gainArmor n) fun _ => rfl
  | hero mine hits => exact eff (.all (if mine then .myHeroOnly else .enemyHeroOnly) hits) fun _ => rfl
  | summon c t => exact eff (.summon c t false) fun _ => rfl
  | area grp hits => exact eff (.all grp hits) fun _ => rfl

/-! ## 其他随从不变 -/

/-- 触发器和能攻击的次数都一样 -/
def Like (p : Phase) (m m' : Minion) : Prop := m'.trigger = m.trigger ∧ nowS p m' = nowS p m ∧ futS p m' = futS p m

theorem Like.refl (p : Phase) (m : Minion) : Like p m m := ⟨rfl, rfl, rfl⟩
theorem Like.trans {p : Phase} {m₁ m₂ m₃ : Minion} (h₁ : Like p m₁ m₂) (h₂ : Like p m₂ m₃) : Like p m₁ m₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.trans h₁.2.2⟩

/-- 场上原来的随从都还在原来的位置上，触发器和能攻击的次数不变 -/
def Keeps (p : Phase) (B B' : List Minion) : Prop :=
  ∀ (j : Nat) (m : Minion), B[j]? = some m → ∃ m', B'[j]? = some m' ∧ Like p m m'

theorem Keeps.refl (p : Phase) (B : List Minion) : Keeps p B B := fun _ m h => ⟨m, h, Like.refl p m⟩
theorem Keeps.trans {p : Phase} {B₁ B₂ B₃ : List Minion} (h₁ : Keeps p B₁ B₂) (h₂ : Keeps p B₂ B₃) : Keeps p B₁ B₃ := by
  intro j m h
  obtain ⟨m', h', l'⟩ := h₁ j m h
  obtain ⟨m'', h'', l''⟩ := h₂ j m' h'
  exact ⟨m'', h'', l'.trans l''⟩

theorem Keeps.append (p : Phase) (B L : List Minion) : Keeps p B (B ++ L) := fun j m h =>
  ⟨m, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h, Like.refl p m⟩

theorem getElem?_updateAt (f : Minion → Minion) (l : List Minion) (i j : Nat) :
    (updateAt f l i)[j]? = if j = i then (l[j]?).map f else l[j]? := by
  induction l generalizing i j with
  | nil => simp [updateAt]
  | cons x xs ih =>
    cases i with
    | zero => cases j <;> simp [updateAt]
    | succ i => cases j <;> simp [updateAt, ih]

theorem Keeps.updateAt {p : Phase} {f : Minion → Minion} (hf : ∀ m, Like p m (f m)) (B : List Minion) (i : Nat) :
    Keeps p B (updateAt f B i) := by
  intro j m h
  rw [getElem?_updateAt]
  split
  · exact ⟨f m, by rw [h]; rfl, hf m⟩
  · exact ⟨m, h, Like.refl p m⟩

theorem Keeps.map {p : Phase} {f : Minion → Minion} (hf : ∀ m, Like p m (f m)) (B : List Minion) :
    Keeps p B (B.map f) := fun j m h => ⟨f m, by rw [List.getElem?_map, h]; rfl, hf m⟩

theorem onPlayer_board (x : Hit) (q : Player) : (x.onPlayer q).board = q.board := by
  cases x with
  | damage n =>
    obtain ⟨_, _, _, _, e⟩ := damageHero_kept q n
    show (q.damageHero n).board = _
    rw [e]
  | _ => rfl

theorem onPlayerAll_board (hs : List Hit) (q : Player) : (Hit.onPlayerAll hs q).board = q.board := by
  induction hs generalizing q with
  | nil => rfl
  | cons x xs ih => exact (ih (x.onPlayer q)).trans (onPlayer_board x q)

theorem summonTokens_board (t : Token) (n : Nat) (q : Player) : ∃ L, (q.summonTokens t n).board = q.board ++ L := by
  induction n generalizing q with
  | zero => exact ⟨[], (List.append_nil _).symm⟩
  | succ n ih =>
    obtain ⟨L, e⟩ := ih (q.summonToken t)
    show ∃ L, ((q.summonToken t).summonTokens t n).board = _
    rw [e]
    unfold Player.summonToken
    split
    · exact ⟨[Minion.ofToken t] ++ L, by simp⟩
    · exact ⟨L, rfl⟩

theorem hitAll_board (q : Player) (b : Bool) (hits : List Hit) : (q.hitAll b false hits).board = q.board := by
  cases b
  · rfl
  · exact onPlayerAll_board hits q

theorem react_keeps {p : Phase} (s : State) (i : Nat) {ρ : Reaction} (hl : Local ρ) :
    Keeps p s.me.board (s.react .friendly i ρ).me.board := by
  cases ρ with
  | gain x y => exact Keeps.updateAt (f := fun m => m.buff x y) (fun m => ⟨rfl, rfl, rfl⟩) _ i
  | gainTemp x => exact Keeps.updateAt (f := Hit.onMinion (.tempAtk x)) (fun m => ⟨rfl, rfl, rfl⟩) _ i
  | draw n =>
    obtain ⟨_, _, _, _, _, _, _, e, -⟩ := drawN_kept n s.me
    show Keeps p _ (s.me.drawN n).board
    rw [e]; exact Keeps.refl p _
  | gainArmor n => exact Keeps.refl p _
  | hero mine hits =>
    have e : (s.react .friendly i (.hero mine hits)).me.board = s.me.board := by
      cases mine
      · exact hitAll_board s.me false hits
      · exact hitAll_board s.me true hits
    rw [e]; exact Keeps.refl p _
  | summon c t =>
    obtain ⟨L, e⟩ := summonTokens_board t c s.me
    show Keeps p _ (s.me.summonTokens t c).board
    rw [e]; exact Keeps.append p _ L
  | area g hits =>
    show Keeps p _ (s.me.hitAll g.myHero g.myMinions hits).board
    rw [show g.myMinions = false from hl, hitAll_board]; exact Keeps.refl p _

theorem cost_like {p : Phase} {m m' : Minion} (h : Like p m m') (ρ : Reaction) (r : Rate) : cost p m' ρ r = cost p m ρ r := by
  obtain ⟨-, h₁, h₂⟩ := h
  cases ρ <;> cases r <;> simp only [cost, h₁, h₂]

/-- 结算 `k` 次 -/
theorem Mid.reactN {K : Kit} {p : Phase} {rb hot : Nat} {a : Abs} {i : Nat} {ρ : Reaction} (hl : Local ρ) (k : Nat)
    {g g' : Cred} {s : State} {m : Minion} (h : Mid K p g rb hot s a) (hi : s.me.board[i]? = some m)
    (hg : ∀ r, g' r + k * cost p m ρ r ≤ g r) (hrb : rb ≤ g' .pend) :
    Mid K p g' rb hot (s.reactN .friendly i ρ k) a ∧ Keeps p s.me.board (s.reactN .friendly i ρ k).me.board := by
  induction k generalizing g s m with
  | zero => exact ⟨h.shrink fun r => Nat.le_trans (Nat.le_add_right _ _) (hg r), Keeps.refl p _⟩
  | succ k ih =>
    have h1 : Mid K p (fun r => g' r + k * cost p m ρ r) rb hot (s.react .friendly i ρ) a :=
      h.react hi hl (fun r => by have := hg r; rw [Nat.succ_mul] at this; omega) (Nat.le_trans hrb (Nat.le_add_right _ _))
    have k1 := react_keeps (p := p) s i hl
    obtain ⟨m', hi', l'⟩ := k1 i m hi
    obtain ⟨h2, k2⟩ := ih h1 hi' fun r => by rw [cost_like l']; exact Nat.le_refl _
    exact ⟨h2, k1.trans k2⟩

/-! ## 从左到右依次结算 -/

/-- 一列随从一共欠的账 -/
def due (C : Minion → Cred) (L : List Minion) : Cred := fun r => (L.map fun m => C m r).sum

theorem due_cons (C : Minion → Cred) (m : Minion) (L : List Minion) (r : Rate) : due C (m :: L) r = C m r + due C L r := rfl

theorem foldFire {K : Kit} {p : Phase} {rb hot : Nat} {a : Abs} {L : List Minion} (C : Minion → Cred) (F : State → Nat → State)
    (step : ∀ (i : Nat) (m m' : Minion) (g : Cred) (s : State), L[i]? = some m → s.me.board[i]? = some m' → Like p m m' →
      rb ≤ g .pend → Mid K p (fun r => g r + C m r) rb hot s a →
      Mid K p g rb hot (F s i) a ∧ Keeps p s.me.board (F s i).me.board)
    {g : Cred} (hrb : rb ≤ g .pend) :
    ∀ (L₂ : List Minion) (n : Nat) (s : State), L.drop n = L₂ → Keeps p L s.me.board →
      Mid K p (fun r => g r + due C L₂ r) rb hot s a → Mid K p g rb hot ((List.range' n L₂.length).foldl F s) a := by
  intro L₂
  induction L₂ with
  | nil => intro n s _ _ h; exact h.shrink fun r => Nat.le_refl _
  | cons m L₂ ih =>
    intro n s hn hk h
    have hm : L[n]? = some m := by
      have := congrArg (·[0]?) hn
      simpa [List.getElem?_drop] using this
    obtain ⟨m', hi, l⟩ := hk n m hm
    obtain ⟨h1, k1⟩ := step n m m' (fun r => g r + due C L₂ r) s hm hi l (Nat.le_trans hrb (Nat.le_add_right _ _))
      (h.shrink fun r => by rw [due_cons]; omega)
    rw [List.length_cons, List.range'_succ, List.foldl_cons]
    refine ih (n + 1) (F s n) ?_ (hk.trans k1) h1
    have := congrArg List.tail hn
    simpa [List.tail_drop] using this

/-- `foldFire` 用在整个场面上 -/
theorem foldFire0 {K : Kit} {p : Phase} {rb hot : Nat} {a : Abs} {L : List Minion} (C : Minion → Cred) (F : State → Nat → State)
    (step : ∀ (i : Nat) (m m' : Minion) (g : Cred) (s : State), L[i]? = some m → s.me.board[i]? = some m' → Like p m m' →
      rb ≤ g .pend → Mid K p (fun r => g r + C m r) rb hot s a →
      Mid K p g rb hot (F s i) a ∧ Keeps p s.me.board (F s i).me.board)
    {g : Cred} (hrb : rb ≤ g .pend) {s : State} (hk : Keeps p L s.me.board)
    (h : Mid K p (fun r => g r + due C L r) rb hot s a) : Mid K p g rb hot ((List.range L.length).foldl F s) a := by
  rw [List.range_eq_range']
  exact foldFire C F step hrb L 0 s rfl hk h

/-! ## 动作类触发器 -/

/-- 监听 `ev` 的触发器结算一次的欠账 -/
def costOn (p : Phase) (ev : Event) (m : Minion) : Cred :=
  match m.trigger with
  | some tr => if tr.event = ev then cost p m tr.reaction else zero
  | none => zero

theorem Mid.fireEvent {K : Kit} {p : Phase} {rb hot : Nat} {a : Abs} {s : State} {g : Cred} {ev : Event}
    (hl : ∀ m ∈ s.me.board, ∀ tr, m.trigger = some tr → tr.event = ev → Local tr.reaction) (hrb : rb ≤ g .pend)
    (h : Mid K p (fun r => g r + due (costOn p ev) s.me.board r) rb hot s a) :
    Mid K p g rb hot (s.fireEvent .friendly ev) a := by
  refine foldFire0 (L := s.me.board) (costOn p ev) (fun x i => x.fireAt .friendly ev i) ?_ hrb (Keeps.refl p _) h
  intro i m m' g s' hm hi l hrb h
  show Mid K p g rb hot (match s'.me.board[i]? with
    | some m => match m.trigger with
      | some tr => if tr.event = ev ∧ 0 < m.hp then s'.react .friendly i tr.reaction else s'
      | none => s'
    | none => s') a ∧ Keeps p _ (match s'.me.board[i]? with
    | some m => match m.trigger with
      | some tr => if tr.event = ev ∧ 0 < m.hp then s'.react .friendly i tr.reaction else s'
      | none => s'
    | none => s').me.board
  rw [hi]
  dsimp only
  have h0 : Mid K p g rb hot s' a := h.shrink fun r => Nat.le_add_right _ _
  cases ht : m'.trigger with
  | none => exact ⟨h0, Keeps.refl p _⟩
  | some tr =>
    dsimp only
    split
    · rename_i hc
      have ht' : m.trigger = some tr := by rw [← l.1]; exact ht
      have hL := hl m (List.mem_of_getElem? hm) tr ht' hc.1
      refine ⟨h.react hi hL (fun r => ?_) hrb, react_keeps s' i hL⟩
      rw [cost_like l]
      simp only [costOn, ht', ite_eq_left hc.1]
      exact Nat.le_refl _
    · exact ⟨h0, Keeps.refl p _⟩

end Hearthstone.EarlyKill
