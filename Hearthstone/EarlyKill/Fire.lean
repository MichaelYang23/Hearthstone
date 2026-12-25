import Hearthstone.EarlyKill.Hit

/-! # 结算一笔欠账（第 20 条）

`Mid.fire`：结算一个亡语（或者触发器）的效果，欠账里减掉它这一笔，概括出来的局面不用变。 -/

namespace Hearthstone.EarlyKill

/-! ## 场面以外的变化 -/

/-- 场面不变，其他的变了：对手的英雄受到伤害、有角色受到治疗、抽牌、英雄获得攻击力…… -/
theorem Mid.side {K : Kit} {p : Phase} {g g' : Cred} {rb hot : Nat} {s s' : State} {a : Abs}
    (h : Mid K p g rb hot s a) (hb : s'.me.board = s.me.board) (hg : ∀ r, g' r ≤ g r)
    {T k hurt bite mana x : Nat} (h₁ : hurt = 0 → a.hurt = 0) (h₂ : bite = 0 → a.bite = 0) (h₃ : bite = 0 ∨ hurt ≠ 0)
    (env : Env K p s' { a with T, k, hurt, bite, mana })
    (wl : wlife p s' = wlife p s)
    (hT : dealt s' + heroPot p s' + g' .face + a.hl * x + a.T ≤ dealt s + heroPot p s + g .face + T)
    (hh : g' .ph + s'.characterHeals ≤ g .ph + s.characterHeals + x)
    (hk : s'.me.hand.length + g' .kap + a.k ≤ s.me.hand.length + g .kap + k) :
    Mid K p g' rb hot s' { a with T, k, hurt, bite, mana } := by
  obtain ⟨sta, num, -⟩ := h
  have v : ∀ r, val p s.me.board g' r ≤ val p s.me.board g r := fun r => Nat.add_le_add_left (hg r) _
  refine ⟨?_, ?_, env⟩
  · rw [hb]
    refine ⟨sta.two, fun r hr => Nat.le_trans (v r) (sta.rt r hr), sta.un, sta.uf,
      fun h0 => sta.uf1 (Nat.lt_of_lt_of_le h0 (v _)), ?_, fun h0 => ?_, fun h0 => ?_, h₃, fun h0 => ?_, sta.sane⟩
    · have := v .bad; have := sta.bad; omega
    · have := v .hurt; have := sta.hurt (h₁ h0); omega
    · have := v .bite; have := sta.bite (h₂ h0); omega
    · have := v .gS; have := sta.imp (Nat.le_trans h0 (v _)); omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hN := num.T
      rw [hb, wl]
      show _ ≤ T
      have e₁ := Nat.mul_le_mul (v .au) (Nat.add_le_add (v .sn) (v .sf))
      have e₂ : val p s.me.board g' .hl * (val p s.me.board g' .ph + wlife p s + s'.characterHeals)
          ≤ val p s.me.board g .hl * (val p s.me.board g .ph + wlife p s + s.characterHeals) + a.hl * x := by
        refine Nat.le_trans (Nat.mul_le_mul (v .hl) (show _ ≤ (val p s.me.board g .ph + wlife p s + s.characterHeals) + x by
          unfold val; omega)) ?_
        rw [Nat.mul_add]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (sta.rt .hl rfl)) _
      have e₃ := Nat.mul_le_mul (v .gS) (v .pend)
      have e₄ := Nat.mul_le_mul_left hot (Nat.mul_le_mul (v .gD) (v .px))
      have := v .w
      have f₁ : val p s.me.board g' .face = tot p .face s.me.board + g' .face := rfl
      have f₂ : val p s.me.board g .face = tot p .face s.me.board + g .face := rfl
      unfold phi at hN ⊢
      omega
    · have hN := num.k
      rw [hb]
      show _ ≤ k
      have e₄ := Nat.mul_le_mul_left hot (Nat.mul_le_mul (v .dD) (v .px))
      have f₁ : val p s.me.board g' .kap = tot p .kap s.me.board + g' .kap := rfl
      have f₂ : val p s.me.board g .kap = tot p .kap s.me.board + g .kap := rfl
      omega
    · rw [hb, wl]; exact Nat.le_trans (Nat.add_le_add_right (v .ph) _) num.ph
    · rw [hb]
      rcases num.n with h | h
      · exact .inl h
      · exact .inr (Nat.le_trans (Nat.add_le_add_left (v .pend) _) h)
    · rw [hb]; exact num.X
    · rw [hb]
      rcases num.hotX with h | h | h
      · exact .inl h
      · exact .inr (.inl (by have := v .px; omega))
      · exact .inr (.inr h)
    · rw [hb]; exact num.cold

/-- 把 `a` 换成 `a` 自己的形式（分量没变） -/
theorem Mid.side0 {K : Kit} {p : Phase} {g g' : Cred} {rb hot : Nat} {s s' : State} {a : Abs}
    (h : Mid K p g rb hot s a) (hb : s'.me.board = s.me.board) (hg : ∀ r, g' r ≤ g r)
    (env : Env K p s' a) (wl : wlife p s' = wlife p s)
    (hT : dealt s' + heroPot p s' + g' .face ≤ dealt s + heroPot p s + g .face)
    (hh : g' .ph + s'.characterHeals ≤ g .ph + s.characterHeals)
    (hk : s'.me.hand.length + g' .kap ≤ s.me.hand.length + g .kap) :
    Mid K p g' rb hot s' a :=
  h.side (T := a.T) (k := a.k) (hurt := a.hurt) (bite := a.bite) (mana := a.mana) (x := 0) hb hg id
    id h.sta.both env wl (by omega) (by omega) (by omega)

theorem Mid.shrink {K : Kit} {p : Phase} {g g' : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) (hg : ∀ r, g' r ≤ g r) : Mid K p g' rb hot s a :=
  h.side0 rfl hg h.env rfl (by have := hg .face; omega) (by have := hg .ph; omega) (by have := hg .kap; omega)

/-! ### 对手的英雄 -/

theorem oppHero_damage {q : Player} (h₃ : q.secrets = []) (n : Nat) : ∃ hp armor,
    q.damageHero n = { q with hero := { q.hero with hp, armor } } ∧ hp ≤ q.hero.hp ∧ q.hero.hp ≤ hp + n := by
  have e : ∃ hp armor, q.hero.takeDamage n = { q.hero with hp, armor } ∧ hp ≤ q.hero.hp ∧ q.hero.hp ≤ hp + n := by
    unfold Hero.takeDamage
    split
    · exact ⟨q.hero.hp, q.hero.armor, rfl, Nat.le_refl _, Nat.le_add_right _ _⟩
    · exact ⟨_, _, rfl, Nat.sub_le _ _, by omega⟩
  obtain ⟨hp, armor, e, h⟩ := e
  refine ⟨hp, armor, ?_, h⟩
  unfold Player.damageHero
  rw [h₃, e]
  split <;> rfl

theorem Env.oppHp {K : Kit} {p : Phase} {s : State} {a : Abs} (e : Env K p s a) {hp healed : Nat} {frozen : Bool}
    {tempAtk : Nat} (h : hp ≤ 30) :
    Env K p { s with opp := { s.opp with hero := { s.opp.hero with hp, healed, frozen, tempAtk } } } a :=
  { e with oHp := h }

/-! ### 自己的英雄 -/

/-- 自己的英雄受到伤害：除了生命值、护甲、奥秘和免疫，什么也不变 -/
theorem damageHero_kept (q : Player) (n : Nat) : ∃ sec hp armor immune,
    q.damageHero n = { q with secrets := sec, hero := { q.hero with hp, armor, immune } } := by
  unfold Player.damageHero Hero.takeDamage
  split
  · split
    · exact ⟨_, q.hero.hp, q.hero.armor, true, rfl⟩
    · split
      · exact ⟨q.secrets, q.hero.hp, q.hero.armor, q.hero.immune, rfl⟩
      · exact ⟨q.secrets, _, _, q.hero.immune, rfl⟩
  · split
    · exact ⟨q.secrets, q.hero.hp, q.hero.armor, q.hero.immune, rfl⟩
    · exact ⟨q.secrets, _, _, q.hero.immune, rfl⟩

theorem Mid.heroHurt {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) (h0 : a.hurt ≠ 0) (n : Nat) :
    Mid K p g rb hot { s with me := s.me.damageHero n } a := by
  obtain ⟨sec, hp, armor, immune, e⟩ := damageHero_kept s.me n
  rw [e]
  exact h.side0 rfl (fun _ => Nat.le_refl _) { h.env with hurt := fun h => absurd h h0 } rfl (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _)

theorem Hero.heal_kept (q : Hero) (n : Nat) : ∃ hp healed, q.heal n = { q with hp, healed } ∧ healed ≤ q.healed + 1 ∧
    q.hp ≤ hp ∧ hp ≤ max q.hp q.maxHp ∧ (q.maxHp ≤ q.hp → healed = q.healed) := by
  unfold Hero.heal
  split
  · exact ⟨_, _, rfl, Nat.le_refl _, by omega, by omega, fun _ => by omega⟩
  · exact ⟨q.hp, q.healed, rfl, by omega, Nat.le_refl _, by omega, fun _ => rfl⟩

/-! ### 抽牌 -/

theorem damageHero_cards (q : Player) (n : Nat) : (q.damageHero n).hand = q.hand ∧ (q.damageHero n).deck = q.deck := by
  obtain ⟨sec, hp, armor, immune, e⟩ := damageHero_kept q n
  rw [e]; exact ⟨rfl, rfl⟩

/-- 抽 `n` 张牌：只动手牌、牌库、疲劳和英雄的生命值；手牌和牌库里的牌只少不多 -/
theorem drawN_kept (n : Nat) (q : Player) : ∃ hand deck fatigue sec hp armor immune,
    q.drawN n = { q with hand, deck, fatigue, secrets := sec, hero := { q.hero with hp, armor, immune } } ∧
      hand.length ≤ q.hand.length + n ∧ (∀ c ∈ hand ++ deck, c ∈ q.hand ++ q.deck) ∧
      (∀ x, cnt (hand ++ deck) x ≤ cnt (q.hand ++ q.deck) x) ∧ ∀ c ∈ deck, c ∈ q.deck := by
  induction n generalizing q with
  | zero =>
    exact ⟨q.hand, q.deck, q.fatigue, q.secrets, q.hero.hp, q.hero.armor, q.hero.immune, rfl, Nat.le_refl _,
      fun _ h => h, fun _ => Nat.le_refl _, fun _ h => h⟩
  | succ n ih =>
    have h1 : ∃ hand deck fatigue sec hp armor immune,
        q.drawOne = { q with hand, deck, fatigue, secrets := sec, hero := { q.hero with hp, armor, immune } } ∧
          hand.length ≤ q.hand.length + 1 ∧ (∀ c ∈ hand ++ deck, c ∈ q.hand ++ q.deck) ∧
          (∀ x, cnt (hand ++ deck) x ≤ cnt (q.hand ++ q.deck) x) ∧ ∀ c ∈ deck, c ∈ q.deck := by
      unfold Player.drawOne
      cases hd : q.deck with
      | nil =>
        obtain ⟨sec, hp, armor, immune, e⟩ := damageHero_kept { q with fatigue := q.fatigue + 1, deck := [] } (q.fatigue + 1)
        exact ⟨q.hand, [], q.fatigue + 1, sec, hp, armor, immune, by rw [e], Nat.le_succ _, fun _ h => h,
          fun _ => Nat.le_refl _, fun _ h => by cases h⟩
      | cons c rest =>
        dsimp only
        split
        · refine ⟨q.hand ++ [c], rest, q.fatigue, q.secrets, q.hero.hp, q.hero.armor, q.hero.immune, rfl, by simp,
            fun x hx => by simpa using hx, fun x => ?_, fun x hx => by simp [hx]⟩
          simp [cnt, List.countP_append, List.countP_cons]
        · refine ⟨q.hand, rest, q.fatigue, q.secrets, q.hero.hp, q.hero.armor, q.hero.immune, rfl, by simp,
            fun x hx => ?_, fun x => ?_, fun x hx => by simp [hx]⟩
          · simp at hx ⊢; rcases hx with h | h <;> simp [h]
          · simp [cnt, List.countP_append, List.countP_cons]
    obtain ⟨hand₁, deck₁, fat₁, sec₁, hp₁, ar₁, im₁, e₁, l₁, m₁, c₁, d₁⟩ := h1
    obtain ⟨hand₂, deck₂, fat₂, sec₂, hp₂, ar₂, im₂, e₂, l₂, m₂, c₂, d₂⟩ := ih q.drawOne
    refine ⟨hand₂, deck₂, fat₂, sec₂, hp₂, ar₂, im₂, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Player.drawN, e₂, e₁]
    · rw [e₁] at l₂; dsimp only at l₂; omega
    · rw [e₁] at m₂; exact fun c hc => m₁ c (m₂ c hc)
    · rw [e₁] at c₂; exact fun x => Nat.le_trans (c₂ x) (c₁ x)
    · rw [e₁] at d₂; exact fun c hc => d₁ c (d₂ c hc)

theorem Env.draw {K : Kit} {p : Phase} {s : State} {a : Abs} (e : Env K p s a) {hand deck : List Card} {fatigue : Nat}
    {sec : List Secret} {hp armor : Nat} {immune : Bool} (h₁ : ∀ c ∈ hand ++ deck, c ∈ s.me.hand ++ s.me.deck)
    (h₂ : ∀ x, cnt (hand ++ deck) x ≤ cnt (s.me.hand ++ s.me.deck) x) (h₃ : a.hurt ≠ 0)
    (h₄ : ∀ c ∈ deck, c ∈ s.me.deck) :
    Env K p { s with me := { s.me with hand, deck, fatigue, secrets := sec, hero := { s.me.hero with hp, armor, immune } } } a :=
  { e with
    cards := fun c hc => e.cards c (h₁ c hc)
    deck := fun c hc => e.deck c (h₄ c hc)
    c0 := Nat.le_trans (h₂ _) e.c0
    c1 := e.c1.imp id (Nat.le_trans (h₂ _))
    c2 := e.c2.imp id (Nat.le_trans (h₂ _))
    hurt := fun h => absurd h h₃ }

theorem Mid.draw {K : Kit} {p : Phase} {g g' : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) (h0 : a.hurt ≠ 0) {n k : Nat} (hg : ∀ r, g' r ≤ g r)
    (hk : n + g' .kap + a.k ≤ g .kap + k) :
    Mid K p g' rb hot { s with me := s.me.drawN n } { a with k } := by
  obtain ⟨hand, deck, fat, sec, hp, ar, im, e, l, m, c, dk⟩ := drawN_kept n s.me
  rw [e]
  have env : Env K p { s with me := { s.me with
      hand, deck, fatigue := fat, secrets := sec, hero := { s.me.hero with hp, armor := ar, immune := im } } } a :=
    h.env.draw m c h0 dk
  refine h.side (T := a.T) (k := k) (hurt := a.hurt) (bite := a.bite) (mana := a.mana) (x := 0) ?_ hg id id h.sta.both
    ?_ ?_ ?_ ?_ ?_
  · rfl
  · exact { env with }
  · rfl
  · have := hg .face
    show dealt s + heroPot p s + g' .face + a.hl * 0 + a.T ≤ dealt s + heroPot p s + g .face + a.T
    omega
  · have := hg .ph
    show g' .ph + s.characterHeals ≤ g .ph + s.characterHeals + 0
    omega
  · show hand.length + g' .kap + a.k ≤ s.me.hand.length + g .kap + k
    omega

/-! ### 英雄受到治疗，对手的英雄受到伤害 -/

theorem Mid.healMe {K : Kit} {p : Phase} {g g' : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) {T x : Nat} (hg : ∀ r, g' r ≤ g r) (n : Nat)
    (hh : g' .ph + (s.me.hero.heal n).healed ≤ g .ph + s.me.hero.healed + x) (hT : a.T + a.hl * x ≤ T) :
    Mid K p g' rb hot { s with me := { s.me with hero := s.me.hero.heal n } } { a with T } := by
  obtain ⟨hp, healed, e, h₁, h₂, h₃, h₄⟩ := Hero.heal_kept s.me.hero n
  rw [e] at hh ⊢
  refine h.side (T := T) (k := a.k) (hurt := a.hurt) (bite := a.bite) (mana := a.mana) (x := x) ?_ hg id id h.sta.both
    ?_ ?_ ?_ ?_ ?_
  · rfl
  · exact { h.env with hurt := fun h0 => ⟨Nat.le_trans (h.env.hurt h0).1 h₂, (h.env.hurt h0).2⟩ }
  · rfl
  · have := hg .face
    show dealt s + heroPot p s + g' .face + a.hl * x + a.T ≤ dealt s + heroPot p s + g .face + T
    omega
  · simp only [State.characterHeals, State.minionHeals] at hh ⊢
    omega
  · have := hg .kap
    show s.me.hand.length + g' .kap + a.k ≤ s.me.hand.length + g .kap + a.k
    omega

theorem Mid.healOpp {K : Kit} {p : Phase} {g g' : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) {T x : Nat} (hg : ∀ r, g' r ≤ g r) (n : Nat)
    (hh : g' .ph + 1 ≤ g .ph + x) (hT : a.T + a.hl * x ≤ T) :
    Mid K p g' rb hot { s with opp := { s.opp with hero := s.opp.hero.heal n } } { a with T } := by
  obtain ⟨hp, healed, e, h₁, h₂, h₃, h₄⟩ := Hero.heal_kept s.opp.hero n
  rw [e]
  have m := h.env.oMax
  have m' := h.env.oHp
  refine h.side (T := T) (k := a.k) (hurt := a.hurt) (bite := a.bite) (mana := a.mana) (x := x) ?_ hg id id h.sta.both
    ?_ ?_ ?_ ?_ ?_
  · rfl
  · exact { h.env with oHp := by dsimp only; omega }
  · rfl
  · have := hg .face
    show (30 - hp) + heroPot p s + g' .face + a.hl * x + a.T ≤ (30 - s.opp.hero.hp) + heroPot p s + g .face + T
    omega
  · simp only [State.characterHeals, State.minionHeals] at hh ⊢
    omega
  · have := hg .kap
    show s.me.hand.length + g' .kap + a.k ≤ s.me.hand.length + g .kap + a.k
    omega

theorem Mid.damageOpp {K : Kit} {p : Phase} {g g' : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) {T n : Nat} (hg : ∀ r, g' r ≤ g r) (hT : n + g' .face + a.T ≤ g .face + T) :
    Mid K p g' rb hot { s with opp := s.opp.damageHero n } { a with T } := by
  obtain ⟨hp, armor, e, l₁, l₂⟩ := oppHero_damage h.env.oSec.1 n
  rw [e]
  have m' := h.env.oHp
  refine h.side (T := T) (k := a.k) (hurt := a.hurt) (bite := a.bite) (mana := a.mana) (x := 0) ?_ hg id id h.sta.both
    ?_ ?_ ?_ ?_ ?_
  · rfl
  · exact { h.env with oHp := by dsimp only; omega }
  · rfl
  · show (30 - hp) + heroPot p s + g' .face + a.hl * 0 + a.T ≤ (30 - s.opp.hero.hp) + heroPot p s + g .face + T
    omega
  · have := hg .ph
    show g' .ph + s.characterHeals ≤ g .ph + s.characterHeals + 0
    omega
  · have := hg .kap
    show s.me.hand.length + g' .kap + a.k ≤ s.me.hand.length + g .kap + a.k
    omega

/-! ### 对手的随从 -/

theorem Inert.hit {m : Minion} (h : Inert m) (x : Hit) : Inert (x.onMinion m) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  cases x with
  | damage n =>
    simp only [Hit.onMinion, Minion.takeDamage]
    split
    · exact ⟨h₁, h₂, h₃, h₄, h₅⟩
    · split
      · exact ⟨h₁, h₂, h₃, h₄, h₅⟩
      · split <;> exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  | heal n =>
    simp only [Hit.onMinion, Minion.heal]
    split <;> exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  | silence => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | _ => exact ⟨h₁, h₂, h₃, h₄, h₅⟩

theorem Inert.strike {m : Minion} (h : Inert m) (n : Nat) (b : Bool) : Inert (m.strike n b) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  unfold Minion.strike
  split
  · exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  · split
    · exact ⟨h₁, h₂, h₃, h₄, h₅⟩
    · split <;> exact ⟨h₁, h₂, h₃, h₄, h₅⟩

/-- 对手场上的随从变了：还是没有触发器之类的随从；攻击力为 0 的还是 0（除非 `bite` 不为 0） -/
theorem Mid.oppBoard {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) {B : List Minion} {T x : Nat} (hB : ∀ m ∈ B, Inert m ∧ (a.bite = 0 → Weak m))
    (hh : healCount B ≤ healCount s.opp.board + x) (hT : a.T + a.hl * x ≤ T) :
    Mid K p g rb hot { s with opp := { s.opp with board := B } } { a with T } := by
  refine h.side (T := T) (k := a.k) (hurt := a.hurt) (bite := a.bite) (mana := a.mana) (x := x) ?_
    (fun _ => Nat.le_refl _) id id h.sta.both ?_ ?_ ?_ ?_ (Nat.le_refl _)
  · rfl
  · exact { h.env with oBoard := hB }
  · rfl
  · show dealt s + heroPot p s + g .face + a.hl * x + a.T ≤ dealt s + heroPot p s + g .face + T
    omega
  · simp only [State.characterHeals, State.minionHeals]
    omega

/-- 一件不会让对手的随从获得攻击力的事 -/
def Hit.tame : Hit → Bool
  | .buff _ _ | .tempAtk _ => false
  | _ => true

theorem Weak.hit {x : Hit} (hx : Hit.tame x = true) {m : Minion} (h : Weak m) : Weak (x.onMinion m) := by
  cases x with
  | damage n =>
    simp only [Hit.onMinion, Minion.takeDamage]
    split
    · exact h
    · split
      · exact h
      · split <;> exact h
  | heal n =>
    simp only [Hit.onMinion, Minion.heal]
    split <;> exact h
  | silence => exact ⟨h.2, h.2⟩
  | buff _ _ => cases hx
  | tempAtk _ => cases hx
  | _ => exact h

theorem healCount_updateAt (x : Hit) (B : List Minion) (i : Nat) :
    healCount (updateAt x.onMinion B i) ≤ healCount B + (if x.isHeal then 1 else 0) := by
  induction B generalizing i with
  | nil => exact Nat.zero_le _
  | cons m ms ih =>
    cases i with
    | zero =>
      have : (x.onMinion m).healed ≤ m.healed + (if x.isHeal then 1 else 0) := by
        cases x with
        | damage n =>
          simp only [Hit.onMinion, Minion.takeDamage]
          split
          · simp
          · split
            · simp
            · split <;> simp
        | heal n =>
          simp only [Hit.onMinion, Minion.heal]
          split <;> simp [Hit.isHeal]
        | _ => exact Nat.le_add_right _ _
      simp only [updateAt, healCount, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      have := ih i
      simp only [updateAt, healCount, List.map_cons, List.sum_cons] at this ⊢
      omega

theorem healCount_map (x : Hit) (hx : x.isHeal = false) (B : List Minion) :
    healCount (B.map x.onMinion) = healCount B := by
  induction B with
  | nil => rfl
  | cons m ms ih =>
    have := healCount_updateAt x [m] 0
    have : (x.onMinion m).healed = m.healed := by
      cases x with
      | damage n =>
        simp only [Hit.onMinion, Minion.takeDamage]
        split
        · rfl
        · split
          · rfl
          · split <;> rfl
      | heal n => cases hx
      | _ => rfl
    simp only [healCount, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- 对一个敌方随从做一件事 -/
theorem Mid.foeAt {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) (x : Hit) (hx : Hit.tame x = true ∨ a.bite ≠ 0) (i : Nat) {T : Nat}
    (hT : a.T + (if x.isHeal then a.hl else 0) ≤ T) :
    Mid K p g rb hot { s with opp := { s.opp with board := updateAt x.onMinion s.opp.board i } } { a with T } := by
  refine h.oppBoard (x := if x.isHeal then 1 else 0) (fun m hm => ?_) (healCount_updateAt x _ i) ?_
  · rcases mem_updateAt hm with hm | ⟨y, hy, rfl⟩
    · exact h.env.oBoard m hm
    · obtain ⟨h₁, h₂⟩ := h.env.oBoard y hy
      refine ⟨h₁.hit x, fun h0 => ?_⟩
      rcases hx with hx | hx
      · exact Weak.hit hx (h₂ h0)
      · exact absurd h0 hx
  · split at hT <;> simp_all

/-- 对所有敌方随从做一件事 -/
theorem Mid.foeAll {K : Kit} {p : Phase} {g : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) (x : Hit) (hx : Hit.tame x = true) (hx' : x.isHeal = false) :
    Mid K p g rb hot { s with opp := { s.opp with board := s.opp.board.map x.onMinion } } a := by
  refine h.oppBoard (x := 0) (T := a.T) (fun m hm => ?_) (Nat.le_of_eq (healCount_map x hx' _)) (Nat.le_refl _)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
  obtain ⟨h₁, h₂⟩ := h.env.oBoard y hy
  exact ⟨h₁.hit x, fun h0 => Weak.hit hx (h₂ h0)⟩

/-! ## 场面多了一个随从 -/

theorem owedS_succ (p : Phase) (f : Nat) (B : List Minion) : owedS p (f + 1) B ≤ owedS p f B + tot p .gS B := by
  induction B with
  | nil => simp [owedS]
  | cons m ms ih =>
    have e : (f + 1 - fresh1 m) * rate p .gS m ≤ (f - fresh1 m) * rate p .gS m + rate p .gS m := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    simp only [owedS, List.map_cons, List.sum_cons, tot_cons] at ih ⊢
    omega

/-- 一个新来的普通随从（衍生物，或者复生回来的随从）带来的影响 -/
def newRate (p : Phase) (atk : Nat) : Cred
  | .sf | .fu => one p
  | .w => one p * atk
  | _ => 0

/-- 召唤一个普通随从的欠账 -/
def summonRate (p : Phase) (atk : Nat) : Cred
  | .sf => one p
  | .pend => 1
  | .face => atk * one p
  | _ => 0

/-- 场上最右边多了一个普通随从，欠账里减掉它 -/
theorem Mid.append {K : Kit} {p : Phase} {g g' : Cred} {rb rb' hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) {m : Minion} {atk : Nat} (hr : ∀ r, rate p r m = newRate p atk r)
    (hg : ∀ r, g' r + summonRate p atk r ≤ g r)
    (h0 : m.damaged = 0 ∧ m.healed = 0 ∧ m.fresh = true ∧ 0 < m.hp) (hs : Sane m)
    (hrb : rb' + missing m ≤ rb) (hl : s.me.board.length < 7) :
    Mid K p g' rb' hot (withBoard s (s.me.board ++ [m])) a := by
  obtain ⟨sta, num, env⟩ := h
  obtain ⟨d0, h0', f0, hp0⟩ := h0
  have tv : ∀ r, val p (s.me.board ++ [m]) g' r = tot p r s.me.board + newRate p atk r + g' r := fun r => by
    unfold val; rw [tot_append, tot_cons, tot_nil, hr]; omega
  have v : ∀ r, r ≠ .w → r ≠ .face → r ≠ .fu → r ≠ .pend → val p (s.me.board ++ [m]) g' r ≤ val p s.me.board g r := by
    intro r h₁ h₂ h₃ h₄
    have := hg r
    rw [tv]; unfold val
    cases r <;> simp only [newRate, summonRate] at this ⊢ <;> first | omega | exact absurd rfl ‹_›
  have vp : val p (s.me.board ++ [m]) g' .pend + 1 ≤ val p s.me.board g .pend := by
    have := hg .pend
    rw [tv]; unfold val; simp only [newRate, summonRate] at this ⊢; omega
  have n0 : nowS p m = 0 := by have := rate_sn p m; rw [hr] at this; simpa [newRate] using this
  have f1 : futS p m ≤ one p := by have := rate_sf p m; rwa [hr] at this
  refine ⟨?_, ?_, ?_⟩
  · refine sta.mono (T := a.T) (k := a.k) (X := a.X) (fun r h₁ h₂ h₃ => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · by_cases h₄ : r = .pend
      · subst h₄; exact Nat.le_of_succ_le vp
      · exact v r h₁ h₂ h₃ h₄
    · rcases List.mem_append.mp hx with hx | hx
      · exact sta.un x hx
      · rw [List.mem_singleton.mp hx, n0]; exact Nat.zero_le _
    · rcases List.mem_append.mp hx with hx | hx
      · exact sta.uf x hx
      · rw [List.mem_singleton.mp hx]
        by_cases h₁ : one p = 0
        · omega
        · have := hg .sf
          have := sta.uf1 (by unfold val; simp only [summonRate] at this; omega)
          have : one p ≤ 1 := by unfold one; split <;> omega
          omega
    · rcases List.mem_append.mp hx with hx | hx
      · exact sta.sane x hx
      · rw [List.mem_singleton.mp hx]; exact hs
  · have fr : freshes (s.me.board ++ [m]) = freshes s.me.board + 1 := by
      simp [freshes, fresh1, f0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hN := num.T
      show dealt s + heroPot p s + phi (val p (s.me.board ++ [m]) g') (val p (s.me.board ++ [m]) g' .ph + wlife p s
        + (withBoard s (s.me.board ++ [m])).characterHeals) + owedS p (freshes (s.me.board ++ [m])) (s.me.board ++ [m])
        + owedT p (s.me.board ++ [m]) + hot * (val p (s.me.board ++ [m]) g' .gD * val p (s.me.board ++ [m]) g' .px) ≤ a.T
      have hh : (withBoard s (s.me.board ++ [m])).characterHeals = s.characterHeals := by
        simp [State.characterHeals, State.minionHeals, withBoard, healCount, h0']
      rw [hh, fr]
      have e₁ := Nat.mul_le_mul (v .au (by simp) (by simp) (by simp) (by simp))
        (Nat.add_le_add (v .sn (by simp) (by simp) (by simp) (by simp)) (v .sf (by simp) (by simp) (by simp) (by simp)))
      have e₂ := Nat.mul_le_mul (v .hl (by simp) (by simp) (by simp) (by simp))
        (Nat.add_le_add_right (v .ph (by simp) (by simp) (by simp) (by simp)) (wlife p s + s.characterHeals))
      have e₃ := Nat.mul_le_mul (v .gS (by simp) (by simp) (by simp) (by simp)) vp
      rw [Nat.mul_succ] at e₃
      have e₄ := Nat.mul_le_mul_left hot (Nat.mul_le_mul (v .gD (by simp) (by simp) (by simp) (by simp))
        (v .px (by simp) (by simp) (by simp) (by simp)))
      have e₅ : owedS p (freshes s.me.board + 1) (s.me.board ++ [m]) = owedS p (freshes s.me.board + 1) s.me.board := by
        simp [owedS, hr, newRate]
      have e₆ := owedS_succ p (freshes s.me.board) s.me.board
      have e₇ : owedT p (s.me.board ++ [m]) = owedT p s.me.board := by simp [owedT, d0]
      have e₈ := hg .face
      have e₉ : tot p .gS s.me.board ≤ val p (s.me.board ++ [m]) g' .gS := by rw [tv]; omega
      have f₁ := tv .face
      have f₂ := tv .w
      have f₃ : val p s.me.board g .face = tot p .face s.me.board + g .face := rfl
      have f₄ : val p s.me.board g .w = tot p .w s.me.board + g .w := rfl
      have f₅ := hg .w
      simp only [newRate, summonRate, Nat.mul_comm (one p) atk] at f₁ f₂ e₈ f₅
      rw [← Nat.add_assoc, ← Nat.add_assoc] at e₂
      rw [e₅, e₇]
      unfold phi at hN ⊢
      omega
    · have hN := num.k
      have e₇ : owedK p (s.me.board ++ [m]) = owedK p s.me.board := by simp [owedK, d0]
      have e₄ := Nat.mul_le_mul_left hot (Nat.mul_le_mul (v .dD (by simp) (by simp) (by simp) (by simp))
        (v .px (by simp) (by simp) (by simp) (by simp)))
      have := v .kap (by simp) (by simp) (by simp) (by simp)
      show s.me.hand.length + val p (s.me.board ++ [m]) g' .kap + owedK p (s.me.board ++ [m])
        + hot * (val p (s.me.board ++ [m]) g' .dD * val p (s.me.board ++ [m]) g' .px) ≤ a.k
      rw [e₇]
      omega
    · exact Nat.le_trans (Nat.add_le_add_right (v .ph (by simp) (by simp) (by simp) (by simp)) _) num.ph
    · rcases num.n with h | h
      · exact .inl h
      · refine .inr ?_
        show (s.me.board ++ [m]).length + val p (s.me.board ++ [m]) g' .pend ≤ a.n
        rw [List.length_append, List.length_singleton]; omega
    · have hN := num.X
      have : misses (s.me.board ++ [m]) = misses s.me.board + missing m := by simp [misses]
      show min 7 (misses (s.me.board ++ [m]) + rb') ≤ a.X
      omega
    · rcases num.hotX with h | h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        have := v .px (by simp) (by simp) (by simp) (by simp)
        show val p (s.me.board ++ [m]) g' .px = 0
        omega
      · exact .inr (.inr h)
    · intro h0
      obtain ⟨h₁, h₂⟩ := num.cold h0
      refine ⟨by omega, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact h₂ x hx
      · rw [List.mem_singleton.mp hx]; exact ⟨d0, hp0⟩
  · refine env.board (T := a.T) (k := a.k) (X := a.X) ?_
    rw [List.length_append, List.length_singleton]; omega

theorem rate_token (p : Phase) {t : Token} (ht : plainTok t = true) (r : Rate) :
    rate p r (Minion.ofToken t) = newRate p t.atk r := by
  simp only [plainTok, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ht
  obtain ⟨⟨h₁, h₂⟩, -⟩ := ht
  cases r <;> simp [rate, bodyRate, newRate, Minion.ofToken, nowS, rushS, futS, one, Minion.maxAttacks, h₁, h₂]

/-- 召唤一个衍生物（场上满了就不召唤） -/
theorem Mid.token {K : Kit} {p : Phase} {g g' : Cred} {rb hot : Nat} {s : State} {a : Abs}
    (h : Mid K p g rb hot s a) {t : Token} (ht : plainTok t = true) (hg : ∀ r, g' r + summonRate p t.atk r ≤ g r) :
    Mid K p g' rb hot { s with me := s.me.summonToken t } a := by
  unfold Player.summonToken
  by_cases hl : s.me.board.length < maxBoard
  · rw [ite_eq_left hl]
    have hp : 0 < t.hp := by
      simp only [plainTok, Bool.and_eq_true, decide_eq_true_eq] at ht; exact ht.2
    refine h.append (rate_token p ht) hg ⟨rfl, rfl, rfl, hp⟩ ⟨Nat.le_refl _, Nat.le_refl _, hp⟩ ?_ hl
    simp [missing, Minion.ofToken]
  · rw [ite_eq_right hl]
    exact h.shrink fun r => Nat.le_trans (Nat.le_add_right _ _) (hg r)

theorem Mid.tokens {K : Kit} {p : Phase} {rb hot : Nat} {a : Abs} {t : Token} (ht : plainTok t = true) (n : Nat)
    {g g' : Cred} {s : State} (h : Mid K p g rb hot s a) (hg : ∀ r, g' r + n * summonRate p t.atk r ≤ g r) :
    Mid K p g' rb hot { s with me := s.me.summonTokens t n } a := by
  induction n generalizing g s with
  | zero => exact h.shrink fun r => Nat.le_trans (Nat.le_add_right _ _) (hg r)
  | succ n ih =>
    refine ih (g := fun r => g' r + n * summonRate p t.atk r) (h.token ht fun r => ?_) (fun r => Nat.le_refl _)
    have := hg r
    rw [Nat.succ_mul] at this
    omega

end Hearthstone.EarlyKill
