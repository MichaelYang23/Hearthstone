import Hearthstone.EarlyKill
import Hearthstone.Theorems

/-!
# 概括是对的：真实的规则引擎走一步，概括出来的局面也走相应的一步（第 20 条）

`Mid K p g rb hot s a`：在阶段 `p`，概括 `a` 盖得住真实局面 `s`。
`g` 是还没结算的「欠账」；`rb` 是还没回来的复生随从数；`hot` 表示这个动作里可能有友方随从受伤或者死亡
（所以会伤到友方随从的亡语可能触发，它们引起的伤害要先算上）。
-/

namespace Hearthstone.EarlyKill

/-! ## 求和 -/

/-- 一列随从某种影响之和 -/
def tot (p : Phase) (r : Rate) (l : List Minion) : Nat := (l.map (rate p r)).sum

@[simp] theorem tot_nil (p : Phase) (r : Rate) : tot p r [] = 0 := rfl
@[simp] theorem tot_cons (p : Phase) (r : Rate) (m : Minion) (l : List Minion) :
    tot p r (m :: l) = rate p r m + tot p r l := rfl
@[simp] theorem tot_append (p : Phase) (r : Rate) (l₁ l₂ : List Minion) :
    tot p r (l₁ ++ l₂) = tot p r l₁ + tot p r l₂ := sum_map_append _ _ _

theorem rate_le_tot {p : Phase} {r : Rate} {l : List Minion} {m : Minion} (h : m ∈ l) :
    rate p r m ≤ tot p r l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [tot_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem tot_map_congr {p : Phase} {r : Rate} {f : Minion → Minion} {l : List Minion}
    (h : ∀ m ∈ l, rate p r (f m) = rate p r m) : tot p r (l.map f) = tot p r l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, tot_cons, tot_cons, h x (by simp), ih fun m hm => h m (by simp [hm])]

theorem tot_map_le {p : Phase} {r : Rate} {f : Minion → Minion} {l : List Minion}
    (h : ∀ m ∈ l, rate p r (f m) ≤ rate p r m) : tot p r (l.map f) ≤ tot p r l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih fun m hm => h m (by simp [hm])
    rw [List.map_cons, tot_cons, tot_cons]; omega

theorem mem_updateAt {f : Minion → Minion} {l : List Minion} {i : Nat} {m : Minion} (h : m ∈ updateAt f l i) :
    m ∈ l ∨ ∃ x ∈ l, m = f x := by
  induction l generalizing i with
  | nil => simp [updateAt] at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [updateAt, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inr ⟨x, by simp, rfl⟩
      · exact .inl (by simp [h])
    | succ i =>
      simp only [updateAt, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inl (by simp)
      · rcases ih h with h | ⟨y, hy, rfl⟩
        · exact .inl (by simp [h])
        · exact .inr ⟨y, by simp [hy], rfl⟩

/-- 只改第 `i` 个随从：和只差它这一项 -/
theorem sum_updateAt (g : Minion → Nat) (f : Minion → Minion) (l : List Minion) (i : Nat) :
    ((updateAt f l i).map g).sum + (match l[i]? with | some m => g m | none => 0) =
      (l.map g).sum + (match l[i]? with | some m => g (f m) | none => 0) := by
  induction l generalizing i with
  | nil => simp [updateAt]
  | cons x xs ih =>
    cases i with
    | zero => simp [updateAt]; omega
    | succ i => have := ih i; simp [updateAt] at this ⊢; omega

theorem updateAt_none {f : Minion → Minion} {l : List Minion} {i : Nat} (h : l[i]? = none) : updateAt f l i = l := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp at h
    | succ i => simp only [updateAt]; rw [ih (by simpa using h)]

theorem updateAt_comp (f g : Minion → Minion) (l : List Minion) (i : Nat) :
    updateAt g (updateAt f l i) i = updateAt (g ∘ f) l i := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih => cases i <;> simp [updateAt, ih]

theorem updateAt_id (l : List Minion) (i : Nat) : updateAt (fun m => m) l i = l := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih => cases i <;> simp [updateAt, ih]

/-! ## 欠账

已经离场的随从的亡语和复生、已经触发但还没结算的触发器，都先记成一笔「欠账」：
它和随从一样，是每一种影响各多少。结算一次，就从欠账里减掉一笔。 -/

abbrev Cred := Rate → Nat

def zero : Cred := fun _ => 0

@[simp] theorem zero_apply (r : Rate) : zero r = 0 := rfl

/-- 场上的随从和欠账合起来的影响 -/
def val (p : Phase) (B : List Minion) (g : Cred) (r : Rate) : Nat := tot p r B + g r

/-! ## 伤害的估计 -/

/-- 场上的随从将来能造成的伤害。`V r`：各种影响之和；`ph`：将来和还没结算的「角色受到治疗」的次数 -/
def phi (V : Rate → Nat) (ph : Nat) : Nat :=
  V .w + V .face + V .au * (V .sn + V .sf) + V .hl * ph + V .gS * V .pend

theorem phi_le {V W : Rate → Nat} {ph ph' x y : Nat} (wf : V .w + V .face ≤ W .w + W .face + x)
    (au : V .au ≤ W .au) (sl : V .sn + V .sf ≤ W .sn + W .sf) (hl : V .hl ≤ W .hl) (h : ph ≤ ph' + y)
    (gS : V .gS ≤ W .gS) (pd : V .pend ≤ W .pend) : phi V ph ≤ phi W ph' + x + W .hl * y := by
  have e₁ := Nat.mul_le_mul au sl
  have e₂ := Nat.mul_le_mul hl h
  have e₃ := Nat.mul_le_mul gS pd
  rw [Nat.mul_add (W .hl)] at e₂
  unfold phi; omega

theorem phi_mono {V W : Rate → Nat} (h : ∀ r, V r ≤ W r) {ph ph' : Nat} (h₁ : ph ≤ ph') : phi V ph ≤ phi W ph' := by
  have := phi_le (V := V) (W := W) (ph := ph) (ph' := ph') (x := 0) (y := 0)
    (by have := h .w; have := h .face; omega) (h .au) (by have := h .sn; have := h .sf; omega) (h .hl) h₁ (h .gS) (h .pend)
  omega

/-- 只影响到 `Abs` 里同名分量的那些影响 -/
def Rate.lin : Rate → Bool
  | .sn | .sr | .sf | .hl | .au | .sd | .gC | .gF | .gD | .gS | .dD | .px | .d | .P | .Q => true
  | _ => false

def Abs.get (a : Abs) : Rate → Nat
  | .sn => a.sn | .sr => a.sr | .sf => a.sf | .hl => a.hl | .au => a.au | .sd => a.sd | .gC => a.gC | .gF => a.gF
  | .gD => a.gD | .gS => a.gS | .dD => a.dD | .px => a.px | .d => a.d | .P => a.P | .Q => a.Q
  | _ => 0

/-! ## 不变量 -/

/-- 一个随从的身材合乎常理：攻击力不低于牌面加临时攻击力，牌面生命值不超过生命值上限 -/
def Sane (m : Minion) : Prop := m.baseAtk + m.tempAtk ≤ m.atk ∧ m.baseHp ≤ m.maxHp ∧ 0 < m.baseHp

/-- 静态部分：随从和欠账的各种影响 -/
structure Sta (p : Phase) (B : List Minion) (g : Cred) (a : Abs) : Prop where
  two : a.two = !p.fut
  rt : ∀ r, r.lin = true → val p B g r ≤ a.get r
  un : ∀ m ∈ B, nowS p m ≤ a.un
  uf : ∀ m ∈ B, futS p m ≤ a.uf
  uf1 : 0 < val p B g .sf → 0 < a.uf
  bad : val p B g .bad = 0
  hurt : a.hurt = 0 → val p B g .hurt = 0
  bite : a.bite = 0 → val p B g .bite = 0
  both : a.bite = 0 ∨ a.hurt ≠ 0
  /-- 「受伤就召唤」的随从召唤多少个没有上界，所以它在场时不能有「召唤就加攻」的随从 -/
  imp : 20 ≤ val p B g .pend → val p B g .gS = 0
  sane : ∀ m ∈ B, Sane m

def fresh1 (m : Minion) : Nat := if m.fresh then 1 else 0
def missing (m : Minion) : Nat := if m.hp < m.maxHp then 1 else 0
def backs (m : Minion) : Nat := if m.reborn.isSome then 1 else 0

def freshes (l : List Minion) : Nat := (l.map fresh1).sum
def misses (l : List Minion) : Nat := (l.map missing).sum
def reborns (l : List Minion) : Nat := (l.map backs).sum

/-- 还没结算的受伤，会让将来的伤害增加多少、抽几张牌 -/
def owedT (p : Phase) (l : List Minion) : Nat := (l.map fun m => m.damaged * rate p .gD m).sum
def owedK (p : Phase) (l : List Minion) : Nat := (l.map fun m => m.damaged * rate p .dD m).sum
/-- 还没结算的召唤（一共 `f` 个，不算自己），会让将来的伤害增加多少 -/
def owedS (p : Phase) (f : Nat) (l : List Minion) : Nat := (l.map fun m => (f - fresh1 m) * rate p .gS m).sum

def heroNow (p : Phase) (s : State) : Nat := if p.now then 1 - s.me.heroAttacks else 0
def watk (s : State) : Nat := (s.me.weapon.map Weapon.atk).getD 0

/-- 英雄自己将来攻击的伤害 -/
def heroPot (p : Phase) (s : State) : Nat := heroNow p s * s.me.hero.tempAtk + p.hero * watk s

/-- 吸血武器将来治疗英雄的次数 -/
def wlife (p : Phase) (s : State) : Nat := if s.me.weaponHas Weapon.lifesteal then p.hero else 0

def dealt (s : State) : Nat := 30 - s.opp.hero.hp

/-- 数量部分：伤害、手牌、随从数、缺血的随从数。
`rb`：还没回来的复生随从数；`hot`：这个动作里是不是有友方随从受伤或者死亡 -/
structure Num (p : Phase) (g : Cred) (rb hot : Nat) (s : State) (a : Abs) : Prop where
  T : dealt s + heroPot p s
      + phi (val p s.me.board g) (val p s.me.board g .ph + wlife p s + s.characterHeals)
      + owedS p (freshes s.me.board) s.me.board + owedT p s.me.board
      + hot * (val p s.me.board g .gD * val p s.me.board g .px) ≤ a.T
  k : s.me.hand.length + val p s.me.board g .kap + owedK p s.me.board
      + hot * (val p s.me.board g .dD * val p s.me.board g .px) ≤ a.k
  ph : val p s.me.board g .ph + wlife p s ≤ a.ph
  n : 20 ≤ a.n ∨ s.me.board.length + val p s.me.board g .pend ≤ a.n
  X : min 7 (misses s.me.board + rb) ≤ a.X
  hotX : hot = 0 ∨ val p s.me.board g .px = 0 ∨ min 7 a.n ≤ a.X
  cold : hot = 0 → rb = 0 ∧ ∀ m ∈ s.me.board, m.damaged = 0 ∧ 0 < m.hp

/-- 对手的随从：没有触发器、光环、亡语、复生和吸血 -/
def Inert (m : Minion) : Prop :=
  m.trigger = none ∧ m.aura = none ∧ m.deathrattle = none ∧ m.reborn = none ∧ m.lifesteal = false

/-- 没有攻击力，沉默之后也没有 -/
def Weak (m : Minion) : Prop := m.atk = 0 ∧ m.baseAtk = 0

/-- 一个职业：能组哪些牌、英雄技能、要数张数的牌 -/
structure Kit where
  pool : List Card
  power : Option HeroPower
  lim : Lim

def cnt (l : List Card) (n : String) : Nat := l.countP fun c => c.name == n

/-- 环境部分：对手、法力、手牌和牌库、武器、自己的英雄 -/
structure Env (K : Kit) (p : Phase) (s : State) (a : Abs) : Prop where
  oMax : s.opp.hero.maxHp = 30
  oHp : s.opp.hero.hp ≤ 30
  oSec : s.opp.secrets = [] ∧ s.opp.dormant = []
  oDeck : p.fut = true → s.opp.deck ≠ []
  oBoard : ∀ m ∈ s.opp.board, Inert m ∧ (a.bite = 0 → Weak m)
  mana : s.me.avail ≤ a.mana
  maxMana : p.fut = true → s.me.maxMana = 1
  power : s.me.heroPower = K.power
  pool : ∀ c ∈ s.me.pool, c ∈ K.pool
  cards : ∀ c ∈ s.me.hand ++ s.me.deck, c = coin ∨ c ∈ K.pool
  deck : ∀ c ∈ s.me.deck, c ∈ K.pool
  c0 : cnt (s.me.hand ++ s.me.deck) coinName ≤ a.c0
  c1 : K.lim.l1 = "" ∨ cnt (s.me.hand ++ s.me.deck) K.lim.l1 ≤ a.c1
  c2 : K.lim.l2 = "" ∨ cnt (s.me.hand ++ s.me.deck) K.lim.l2 ≤ a.c2
  hurt : a.hurt = 0 → s.me.hero.maxHp ≤ s.me.hero.hp ∧ (p.fut = true → s.me.deck ≠ [])
  weapon : ∀ w, s.me.weapon = some w → w.windfury = false ∧
    (w.deathrattle = none ∨ a.wd ≠ 0 ∧ w.deathrattle = some (.all ⟨false, true, false, true⟩ [.destroy]))
  hero : p.hero = heroNow p s + one p
  len : s.me.board.length ≤ 7

structure Mid (K : Kit) (p : Phase) (g : Cred) (rb hot : Nat) (s : State) (a : Abs) : Prop where
  sta : Sta p s.me.board g a
  num : Num p g rb hot s a
  env : Env K p s a

/-! ## 只改生命值、受伤次数之类：影响不变 -/

theorem rate_hp (p : Phase) (r : Rate) (m : Minion) (hp maxHp damaged healed : Nat) (fresh immune frozen ds : Bool) :
    rate p r { m with hp, maxHp, damaged, healed, fresh, immune, frozen, divineShield := ds } = rate p r m := rfl

/-- 除了 `w`，加攻不改变影响 -/
theorem rate_atk (p : Phase) (r : Rate) (m : Minion) (atk tempAtk hp maxHp : Nat) (h : r ≠ .w) :
    rate p r { m with atk, tempAtk, hp, maxHp } = rate p r m := by
  cases r <;> first | rfl | exact absurd rfl h

theorem rate_w (p : Phase) (m : Minion) : ∃ c, ∀ atk tempAtk hp maxHp,
    rate p .w { m with atk, tempAtk, hp, maxHp } = nowS p m * atk + futS p m * (atk - tempAtk) + c :=
  ⟨(match m.trigger with | some t => trigRate p (nowS p m) (futS p m) (rushS p m) t.event t.reaction .w | none => 0)
    + (match m.aura with | some a => auraRate a .w | none => 0)
    + (match m.deathrattle with | some e => drRate p e .w | none => 0)
    + (match m.reborn with | some s => rebornRate p s .w | none => 0), fun _ _ _ _ => by
    show _ + _ + _ + _ + _ + _ = _
    simp only [Nat.add_assoc]
    rfl⟩

theorem rate_sn (p : Phase) (m : Minion) : nowS p m ≤ rate p .sn m := by
  simp only [rate, bodyRate]; omega
theorem rate_sf (p : Phase) (m : Minion) : futS p m ≤ rate p .sf m := by
  simp only [rate, bodyRate]; omega
theorem rate_sd (p : Phase) (m : Minion) : m.spellDamage ≤ rate p .sd m := by
  simp only [rate, bodyRate]; omega

end Hearthstone.EarlyKill
