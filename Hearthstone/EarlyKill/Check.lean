import Hearthstone.EarlyKill.Closure
import Lean.Elab.SyntheticMVars
import Lean.Data.RArray

/-!
# 让内核检查清单（第 20 条）

`Closure.lean` 的总定理需要一张「封闭的清单」（`Cert`）。直接按定义检查太慢，这里换成一个算得快的检查程序，
并证明它通过了，清单就真的封闭：

* 一张牌对概括出来的局面的影响只取决于几个数和它的效果（`Sig`）。影响一样的牌只查一次；
* 清单放在一棵查找树（`RArray`）里，每个局面带着一个提示：它走一步以后去的是清单里的哪几个局面。

清单和提示都是 `EarlyKillGen.lean` 找出来的，**不需要相信它**：错了的话内核检查就通不过。
-/

namespace Hearthstone.EarlyKill

open Lean (RArray)

/-! ## 一张牌的影响 -/

/-- 每一种影响的大小，写成一张表 -/
structure Rates where
  sn : Nat
  sr : Nat
  sf : Nat
  fu : Nat
  hl : Nat
  au : Nat
  sd : Nat
  gC : Nat
  gF : Nat
  gD : Nat
  gS : Nat
  dD : Nat
  ph : Nat
  px : Nat
  d : Nat
  P : Nat
  Q : Nat
  pend : Nat
  kap : Nat
  w : Nat
  face : Nat
  hurt : Nat
  bite : Nat
  bad : Nat
  deriving DecidableEq

def Rates.get (C : Rates) : Rate → Nat
  | .sn => C.sn | .sr => C.sr | .sf => C.sf | .fu => C.fu | .hl => C.hl | .au => C.au | .sd => C.sd | .gC => C.gC
  | .gF => C.gF | .gD => C.gD | .gS => C.gS | .dD => C.dD | .ph => C.ph | .px => C.px | .d => C.d | .P => C.P | .Q => C.Q
  | .pend => C.pend | .kap => C.kap | .w => C.w | .face => C.face | .hurt => C.hurt | .bite => C.bite | .bad => C.bad

def Rates.of (f : Rate → Nat) : Rates :=
  ⟨f .sn, f .sr, f .sf, f .fu, f .hl, f .au, f .sd, f .gC, f .gF, f .gD, f .gS, f .dD, f .ph, f .px, f .d, f .P, f .Q, f .pend, f .kap,
    f .w, f .face, f .hurt, f .bite, f .bad⟩

theorem Rates.get_of (f : Rate → Nat) : (Rates.of f).get = f := by funext r; cases r <;> rfl

/-- 一张牌（的一种打法）做的事，去掉和估计无关的部分 -/
inductive Act where
  | spell (e : Effect)
  | missiles (m : Nat)
  | secret
  | minion (C : Rates) (bc : Option Effect)
  | weapon (w : Weapon) (bc : Option Effect)
  | bad
  deriving DecidableEq

def actOf (p : Phase) : CardKind → Act
  | .spell e => .spell e
  | .randomSpell (.missiles m) => .missiles m
  | .secret _ => .secret
  | .minion m => .minion (Rates.of fun r => rate p r (Minion.ofSpec "" m)) m.battlecry
  | .weapon w => .weapon (Weapon.ofSpec "" w) w.battlecry
  | _ => .bad

/-! 下面两个函数和 `Abs.arrive`、`Abs.ticks` 一样，只是写成内核算得最快的加减乘：
`x + (y - x)` 是较大的数，`x - (x - y)` 是较小的数，`1 - (20 - x)` 在 `x ≥ 20` 时是 1、否则是 0。 -/

/-- 和 `Abs.arrive` 一样 -/
def arriveN (a : Abs) (C : Rates) : Abs :=
  { two := a.two
    T := Nat.add a.T (Nat.add C.w (Nat.add C.face (Nat.add (Nat.mul a.au (Nat.add C.sn C.sf))
      (Nat.add (Nat.mul C.au (Nat.add a.sn (Nat.add a.sf (Nat.add C.sn C.sf)))) (Nat.add (Nat.mul a.hl C.ph)
      (Nat.add (Nat.mul C.hl (Nat.add a.ph C.ph)) (Nat.add (Nat.mul a.gS (Nat.add C.pend 1)) (Nat.add (Nat.mul C.gS (Nat.add a.n C.pend))
      (Nat.mul 1000 (Nat.add C.bad (Nat.mul (Nat.add C.gS a.gS) (Nat.sub 1 (Nat.sub 20 (Nat.add a.n C.pend))))))))))))))
    mana := a.mana
    k := Nat.add a.k C.kap
    c0 := a.c0
    c1 := a.c1
    c2 := a.c2
    sn := Nat.add a.sn C.sn
    sr := Nat.add a.sr C.sr
    sf := Nat.add a.sf C.sf
    hl := Nat.add a.hl C.hl
    au := Nat.add a.au C.au
    sd := Nat.add a.sd C.sd
    gC := Nat.add a.gC C.gC
    gF := Nat.add a.gF C.gF
    gD := Nat.add a.gD C.gD
    gS := Nat.add a.gS C.gS
    dD := Nat.add a.dD C.dD
    ph := Nat.add a.ph C.ph
    px := Nat.add a.px C.px
    d := Nat.add a.d C.d
    P := Nat.add a.P C.P
    Q := Nat.add a.Q C.Q
    n := Nat.add a.n (Nat.add C.pend 1)
    X := a.X
    un := Nat.add a.un (Nat.sub C.sn a.un)
    uf := Nat.add a.uf (Nat.sub (Nat.add C.fu (Nat.sub (Nat.sub 1 (Nat.sub 1 C.sf)) C.fu)) a.uf)
    hurt := Nat.add a.hurt (Nat.sub (Nat.sub 1 (Nat.sub 1 (Nat.add C.hurt C.bite))) a.hurt)
    bite := Nat.add a.bite (Nat.sub (Nat.sub 1 (Nat.sub 1 C.bite)) a.bite)
    wd := a.wd }

theorem arriveN_eq (a : Abs) (C : Rates) : arriveN a C = a.arrive C.get := by
  have mx : ∀ x y : Nat, x + (y - x) = max x y := fun x y => by omega
  have mn : ∀ x : Nat, 1 - (1 - x) = min 1 x := fun x => by omega
  have t : ∀ x y : Nat, y * (1 - (20 - x)) = if 20 ≤ x then y else 0 := fun x y => by
    split
    · rw [show 1 - (20 - x) = 1 by omega, Nat.mul_one]
    · rw [show 1 - (20 - x) = 0 by omega, Nat.mul_zero]
  unfold arriveN Abs.arrive
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Rates.get, t, mn, mx, Nat.add_assoc, Nat.add_comm C.pend 1]
  rfl

/-- 和 `Abs.ticks` 一样 -/
def ticksN (n : Nat) (a : Abs) : Abs :=
  match n with
  | 0 => a
  | n + 1 => { a with
    T := Nat.add a.T (Nat.mul (Nat.succ n) (Nat.mul a.gD (Nat.succ a.px)))
    k := Nat.add a.k (Nat.mul (Nat.succ n) (Nat.mul a.dD (Nat.succ a.px)))
    X := Nat.sub 7 (Nat.sub 7 a.n) }

theorem hitAll_eq (a : Abs) : a.hitAll = { a with T := a.T + a.gD * (a.px + 1), k := a.k + a.dD * (a.px + 1), X := min 7 a.n } := by
  unfold Abs.hitAll Abs.pay
  dsimp only
  split
  · rename_i h
    rw [h]; simp
  · simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm (a.gD * a.px), Nat.add_comm (a.dD * a.px)]

theorem ticksN_eq (n : Nat) (a : Abs) : ticksN n a = Abs.ticks n a := by
  have mn : ∀ x : Nat, 7 - (7 - x) = min 7 x := fun x => by omega
  have key : ∀ (n : Nat) (a : Abs), Abs.ticks (n + 1) a =
      { a with T := a.T + (n + 1) * (a.gD * (a.px + 1)), k := a.k + (n + 1) * (a.dD * (a.px + 1)), X := min 7 a.n } := fun n => by
    induction n with
    | zero => intro a; show a.hitAll = _; rw [hitAll_eq]; simp only [Nat.zero_add, Nat.one_mul]
    | succ n ih =>
      intro a
      show Abs.ticks (n + 1) a.hitAll = _
      rw [ih, hitAll_eq]
      simp only [Nat.succ_mul (n + 1), Nat.add_assoc, Nat.add_comm (a.gD * (a.px + 1)), Nat.add_comm (a.dD * (a.px + 1))]
  cases n with
  | zero => rfl
  | succ n =>
    rw [key]
    unfold ticksN
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.succ_eq_add_one, mn]

def Act.run (a : Abs) : Act → List Abs
  | .spell e => (Abs.effT e).map fun t => a.cast (Abs.eff a.sd t e)
  | .missiles m => [a.cast fun a => { a with T := a.T + (m + a.sd) }]
  | .secret => [a.cast id]
  | .minion C bc =>
    let q := Nat.add a.Q C.Q
    match bc with
    | none => [ticksN q (arriveN a C)]
    | some e => (Abs.effT e).map fun t => ticksN q (Abs.eff 0 t e (arriveN a C))
  | .weapon w bc =>
    match bc with
    | none => [a.equip w]
    | some e => (Abs.effT e).map fun t => (Abs.eff 0 t e a).equip w
  | .bad => [a.bad 1]

theorem run_actOf (a : Abs) (n : String) (k : CardKind) : (actOf a.phase k).run a = a.playKind n k := by
  cases k with
  | minion m =>
    unfold actOf Act.run Abs.playKind
    dsimp only
    simp only [ticksN_eq, arriveN_eq, Rates.get_of]; rfl
  | randomSpell r => cases r <;> rfl
  | _ => rfl

/-- 一张牌的影响：是哪一张要数张数的牌、是不是法术、发现什么、有哪几种打法 -/
structure Sig where
  lim : Nat
  spell : Bool
  disc : Option (Nat × Nat × Bool)
  acts : List Act
  deriving DecidableEq

def phaseOf (two : Bool) : Phase := if two then ⟨true, false, 1, 1⟩ else ⟨true, true, 2, 2⟩

def limOf (l : Lim) (n : String) : Nat := if n = coinName then 1 else if n = l.l1 then 2 else if n = l.l2 then 3 else 0

def discOf (K : Kit) (d : Discover) : Nat × Nat × Bool :=
  let has (n : String) : Nat := if d.source ≠ .deck ∧ K.pool.any (fun c => c.name == n && d.filter.ok c && c.discover.isNone) then 1 else 0
  (has K.lim.l1, has K.lim.l2, decide (d.source = .deck))

def sigOf (K : Kit) (two : Bool) (c : Card) : Sig :=
  ⟨limOf K.lim c.name, c.kind.isSpell, c.discover.map (discOf K), (Abs.kinds c.kind).map (actOf (phaseOf two))⟩

/-- 用掉一张要数张数的牌 -/
def useN (a : Abs) : Nat → Option Abs
  | 0 => some a
  | 1 => if a.c0 = 0 then none else some { a with c0 := a.c0 - 1 }
  | 2 => if a.c1 = 0 then none else some { a with c1 := a.c1 - 1 }
  | _ => if a.c2 = 0 then none else some { a with c2 := a.c2 - 1 }

def found (a : Abs) (d : Nat × Nat × Bool) : Abs :=
  { a with k := a.k + 1, c1 := a.c1 + d.1, c2 := a.c2 + d.2.1, hurt := if d.2.2 then 1 else a.hurt }

/-- 打出一张费用是 `m`、影响是 `s` 的牌 -/
def Sig.run (a : Abs) (m : Nat) (s : Sig) : List Abs :=
  let cost := bif s.spell then Nat.sub m a.d else m
  bif Nat.blt a.mana cost || Nat.beq a.k 0 then [] else
  match useN { a with k := a.k - 1, mana := a.mana - cost } s.lim with
  | none => []
  | some b =>
    let r := s.acts.flatMap (Act.run b)
    match s.disc with
    | none => r
    | some d => r.map (found · d)

theorem useN_limOf (l : Lim) (a : Abs) (c : Card) : useN a (limOf l c.name) = Abs.useLim l a c := by
  unfold limOf Abs.useLim
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem useLim_two {l : Lim} {a b : Abs} {c : Card} (h : Abs.useLim l a c = some b) : b.two = a.two := by
  unfold Abs.useLim at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (obtain rfl := Option.some.inj h; rfl)

theorem disc_eq (K : Kit) (a : Abs) (d : Discover) : found a (discOf K d) = Abs.disc K.lim K.pool a d := by
  unfold found discOf Abs.disc
  by_cases h : d.source = .deck <;> simp [h]

theorem run_sigOf (K : Kit) (a : Abs) (c : Card) : (sigOf K a.two c).run a c.cost = a.play K.lim K.pool c := by
  unfold Sig.run Abs.play sigOf
  dsimp only
  have ec : (bif c.kind.isSpell then Nat.sub c.cost a.d else c.cost) = a.costOf c := by
    unfold Abs.costOf; cases c.kind.isSpell <;> rfl
  rw [ec]
  have e : (Nat.blt a.mana (a.costOf c) || Nat.beq a.k 0) = (decide (a.k = 0) || decide (a.mana < a.costOf c)) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq, decide_eq_true_eq, decide_eq_true_eq]
    exact Or.comm
  rw [e, cond_eq_ite]
  split
  · rfl
  · rw [useN_limOf]
    cases h : Abs.useLim K.lim { a with k := a.k - 1, mana := a.mana - a.costOf c } c with
    | none => rfl
    | some b =>
      have e : (Abs.kinds c.kind).map (actOf (phaseOf a.two)) = (Abs.kinds c.kind).map (actOf b.phase) := by
        have := useLim_two h
        show _ = (Abs.kinds c.kind).map (actOf (phaseOf b.two))
        rw [this]
      have r : ((Abs.kinds c.kind).map (actOf (phaseOf a.two))).flatMap (Act.run b) = (Abs.kinds c.kind).flatMap (b.playKind c.name) := by
        rw [e, List.flatMap_map]
        congr 1; funext k; exact run_actOf b c.name k
      dsimp only
      rw [r]
      cases c.discover with
      | none => rfl
      | some d => simp only [Option.map_some, disc_eq]

theorem run_dear {a : Abs} {m : Nat} {s : Sig} (h : (if s.spell then a.mana + a.d else a.mana) < m) : s.run a m = [] := by
  unfold Sig.run
  dsimp only
  have : Nat.blt a.mana (bif s.spell then Nat.sub m a.d else m) = true := by
    rw [Nat.blt_eq]
    cases e : s.spell
    · rw [e] at h; exact h
    · rw [e] at h; exact Nat.lt_sub_of_add_lt h
  rw [this]; rfl

/-! ## 牌表 -/

/-- 牌表：按费用分组，每组是这个费用的牌的各种影响 -/
abbrev Tab := List (Nat × List Sig)

/-- 费用不超过 `M` 的牌（法术可能减费，不超过 `M'`；包括幸运币）的影响都在表里 -/
def tabOk (K : Kit) (two : Bool) (M M' : Nat) (T : Tab) : Bool :=
  (coin :: K.pool).all fun c => Nat.blt (bif c.kind.isSpell then M' else M) c.cost || T.any fun g => Nat.beq g.1 c.cost && g.2.any (decide <| sigOf K two c = ·)

/-- 打出表里的每一张牌，结果都满足 `ok` -/
def tabAll (ok : Abs → Bool) (a : Abs) : Tab → Bool
  | [] => true
  | g :: T => (Nat.blt (Nat.add a.mana a.d) g.1 || g.2.all fun s => (s.run a g.1).all ok) && tabAll ok a T

theorem tabAll_spec {ok : Abs → Bool} {a : Abs} {T : Tab} (h : tabAll ok a T = true) {g : Nat × List Sig} (hg : g ∈ T) {s : Sig} (hs : s ∈ g.2)
    {b : Abs} (hb : b ∈ s.run a g.1) : ok b = true := by
  induction T with
  | nil => cases hg
  | cons g' T ih =>
    unfold tabAll at h
    rw [Bool.and_eq_true, Bool.or_eq_true] at h
    rcases List.mem_cons.mp hg with rfl | hg
    · rcases h.1 with h | h
      · rw [run_dear (by have := Nat.blt_eq.mp h; have : a.mana + a.d < g.1 := this; split <;> omega)] at hb; cases hb
      · exact List.all_eq_true.mp (List.all_eq_true.mp h s hs) b hb
    · exact ih h.2 hg

/-! ## 清单 -/

/-- 清单里的一个局面，和提示：走一步以后去清单里的哪几个局面 -/
structure Node where
  a : Abs
  next : List Nat

/-- `b` 不比提示里的某个局面坏 -/
def Node.ok (S : RArray Node) (x : Node) (b : Abs) : Bool := x.next.any fun j => b.le (S.get j).a

/-- 清单里的一个局面合格：伤害不到 30，走一步还在清单里 -/
def Node.chk (K : Kit) (M M' : Nat) (T₁ T₂ : Tab) (S : RArray Node) (x : Node) : Bool :=
  Nat.ble x.a.T 29 && (Nat.beq x.a.bite 0 || Nat.blt 0 x.a.hurt) && Nat.ble x.a.mana M && Nat.ble (Nat.add x.a.mana x.a.d) M'
    && tabAll (x.ok S) x.a (if x.a.two then T₂ else T₁)
    && (x.a.power K.power).all (x.ok S) && x.a.attacks.all (x.ok S) && (x.a.two || x.ok S x.a.endT1)

def allR (p : Node → Bool) : RArray Node → Bool
  | .leaf a => p a
  | .branch _ l r => allR p l && allR p r

def absOf : RArray Node → List Abs
  | .leaf a => [a.a]
  | .branch _ l r => absOf l ++ absOf r

theorem get_mem (S : RArray Node) (i : Nat) : (S.get i).a ∈ absOf S := by
  rw [RArray.get_eq_getImpl]
  induction S with
  | leaf a => exact List.mem_singleton.mpr rfl
  | branch p l r hl hr =>
    unfold RArray.getImpl absOf
    split
    · exact List.mem_append.mpr (.inl hl)
    · exact List.mem_append.mpr (.inr hr)

theorem allR_mem {p : Node → Bool} {S : RArray Node} (h : allR p S = true) {a : Abs} (ha : a ∈ absOf S) : ∃ x, x.a = a ∧ p x = true := by
  induction S with
  | leaf x => exact ⟨x, (List.mem_singleton.mp ha).symm, h⟩
  | branch _ l r hl hr =>
    unfold allR at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_append.mp ha with ha | ha
    · exact hl h.1 ha
    · exact hr h.2 ha

/-- 把清单分成 `2 ^ d` 份，第 `k` 份。分开检查，内核用的内存少得多 -/
def part : Nat → Nat → RArray Node → RArray Node
  | d + 1, k, .branch _ l r => if k % 2 = 0 then part d (k / 2) l else part d (k / 2) r
  | _, _, S => S

theorem allR_part {p : Node → Bool} : ∀ (d : Nat) (S : RArray Node), (∀ k < 2 ^ d, allR p (part d k S) = true) → allR p S = true
  | 0, S, h => by have := h 0 (by decide); cases S <;> exact this
  | d + 1, .leaf a, h => h 0 (Nat.two_pow_pos _)
  | d + 1, .branch i l r, h => by
    have e : 2 ^ (d + 1) = 2 * 2 ^ d := Nat.pow_succ'
    unfold allR
    rw [Bool.and_eq_true]
    refine ⟨allR_part d l fun k hk => ?_, allR_part d r fun k hk => ?_⟩
    · have := h (2 * k) (by omega)
      unfold part at this
      rwa [ite_eq_left (by omega), show 2 * k / 2 = k by omega] at this
    · have := h (2 * k + 1) (by omega)
      unfold part at this
      rwa [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega] at this

/-- 检查程序通过了，清单就真的封闭 -/
theorem cert_of {K : Kit} {M M' : Nat} {T₁ T₂ : Tab} {S : RArray Node} (hK : K.pool.all okCard = true) (h₁ : tabOk K false M M' T₁ = true)
    (h₂ : tabOk K true M M' T₂ = true) (hS : allR (Node.chk K M M' T₁ T₂ S) S = true) (h0 : (opening K.lim).le (S.get 0).a = true) :
    Cert K (absOf S) := by
  have key : ∀ a ∈ absOf S, a.T ≤ 29 ∧ (a.bite = 0 ∨ a.hurt ≠ 0) ∧ a.mana ≤ M ∧ a.mana + a.d ≤ M' ∧ ∃ x : Node, x.a = a ∧
      tabAll (x.ok S) a (if a.two then T₂ else T₁) = true ∧ (a.power K.power).all (x.ok S) = true ∧ a.attacks.all (x.ok S) = true ∧
      (a.two || x.ok S a.endT1) = true := fun a ha => by
    obtain ⟨x, rfl, hx⟩ := allR_mem hS ha
    unfold Node.chk at hx
    simp only [Bool.and_eq_true] at hx
    obtain ⟨⟨⟨⟨⟨⟨⟨g₁, g₂⟩, g₃⟩, g₃'⟩, g₄⟩, g₅⟩, g₆⟩, g₇⟩ := hx
    refine ⟨Nat.le_of_ble_eq_true g₁, ?_, Nat.le_of_ble_eq_true g₃, Nat.le_of_ble_eq_true g₃', x, rfl, g₄, g₅, g₆, g₇⟩
    rcases Bool.or_eq_true _ _ |>.mp g₂ with h | h
    · exact .inl (Nat.eq_of_beq_eq_true h)
    · exact .inr (Nat.ne_of_gt (Nat.blt_eq.mp h))
  have ok : ∀ {x : Node} {b : Abs}, x.ok S b = true → ∃ c ∈ absOf S, b.le c = true := fun {x b} h => by
    obtain ⟨j, -, hj⟩ := List.any_eq_true.mp h
    exact ⟨_, get_mem S j, hj⟩
  refine ⟨fun c hc => List.all_eq_true.mp hK c hc, fun a ha => ⟨(key a ha).1, (key a ha).2.1⟩, fun a ha b hb => ?_, fun a ha h2 => ?_,
    ⟨_, get_mem S 0, h0⟩⟩
  · obtain ⟨-, -, hM, hM', x, -, g₄, g₅, g₆, -⟩ := key a ha
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨c, hc, hb⟩ := List.mem_flatMap.mp hb
        rw [← run_sigOf] at hb
        by_cases hd : (if c.kind.isSpell then a.mana + a.d else a.mana) < c.cost
        · rw [run_dear hd] at hb; cases hb
        · have t : tabOk K a.two M M' (if a.two then T₂ else T₁) = true := by cases a.two <;> assumption
          have t := List.all_eq_true.mp t c hc
          rcases Bool.or_eq_true _ _ |>.mp t with t | t
          · refine absurd (Nat.blt_eq.mp t) ?_
            cases e : c.kind.isSpell <;> rw [e] at hd
            · exact fun h => hd (Nat.lt_of_le_of_lt hM h)
            · exact fun h => hd (Nat.lt_of_le_of_lt hM' h)
          · obtain ⟨g, hg, t⟩ := List.any_eq_true.mp t
            rw [Bool.and_eq_true] at t
            obtain ⟨t₁, t₂⟩ := t
            obtain ⟨s, hs, t₂⟩ := List.any_eq_true.mp t₂
            obtain rfl := of_decide_eq_true t₂
            exact ok (tabAll_spec g₄ hg hs (by rw [Nat.eq_of_beq_eq_true t₁]; exact hb))
      · exact ok (List.all_eq_true.mp g₅ b hb)
    · exact ok (List.all_eq_true.mp g₆ b hb)
  · obtain ⟨-, -, -, -, x, -, -, -, -, g₇⟩ := key a ha
    rw [h2] at g₇
    exact ok g₇

/-! ## 写清单用的记号

下面的程序只负责把清单和牌表写成内核算得快的样子（全是数字，没有要展开的定义）。写错了的话，内核检查通不过。 -/

open Lean Meta

/-- 用内核把一个式子完全算出来 -/
partial def nf (e : Expr) : MetaM Expr := do
  let e ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
  if e.isRawNatLit || e.isStringLit then return e
  let some (c, _) := e.getAppFn.const? | throwError "算不出来：{e}"
  let some (.ctorInfo v) := (← getEnv).find? c | throwError "算不出来：{e}"
  if c == ``Nat.zero then return mkRawNatLit 0
  let args ← e.getAppArgs.mapIdxM fun i x => if i < v.numParams then pure x else nf x
  if c == ``Nat.succ then
    if let some n := args[0]!.rawNatLit? then return mkRawNatLit (n + 1)
  return mkAppN e.getAppFn args

/-- `table% K two M M'`：职业 `K` 费用不超过 `M`（法术是 `M'`）的牌的牌表 -/
elab "table% " K:term:max two:term:max M:num M':num : term => do
  let K ← Elab.Term.elabTermEnsuringType K (mkConst ``Kit)
  let two ← Elab.Term.elabTermEnsuringType two (mkConst ``Bool)
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let K ← instantiateMVars K
  let two ← instantiateMVars two
  let card := mkConst ``Card
  let mut rest := mkApp3 (mkConst ``List.cons [0]) card (mkConst ``coin) (mkApp (mkConst ``Kit.pool) K)
  let mut groups : Array (Array Expr) := Array.replicate (max M.getNat M'.getNat + 1) #[]
  repeat
    let l ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) rest)
    if l.isAppOfArity ``List.cons 3 then
      let c := l.getArg! 1
      rest := l.getArg! 2
      let some m := (← nf (mkApp (mkConst ``Card.cost) c)).rawNatLit? | throwError "费用算不出来"
      let spell := (← nf (mkApp (mkConst ``CardKind.isSpell) (mkApp (mkConst ``Card.kind) c))).isConstOf ``Bool.true
      if m ≤ (if spell then M'.getNat else M.getNat) then
        let s ← nf (mkApp3 (mkConst ``sigOf) K two c)
        unless groups[m]!.contains s do groups := groups.modify m (·.push s)
    else break
  let sig := mkConst ``Sig
  let ls := mkApp (mkConst ``List [0]) sig
  let pair := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) ls
  let gs ← groups.toList.zipIdx.mapM fun (g, m) => do
    return mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) ls (mkRawNatLit m) (← mkListLit sig g.toList)
  mkListLit pair gs

/-- `nodes% "…"`：每行一个局面，先是 `two`（0 或 1）和 29 个数，后面是提示 -/
elab "nodes% " s:str : term => do
  let lines : List String := (s.getString.splitOn "\n").filter (·.any (·.isDigit))
  let xs ← lines.toArray.mapM fun (l : String) => do
    let ns : List Nat := (l.splitOn " ").filterMap (·.toNat?)
    let lit (n : Nat) := mkRawNatLit n
    let a := mkAppN (mkConst ``Abs.mk) (#[if ns.head! = 0 then mkConst ``Bool.false else mkConst ``Bool.true] ++ ((ns.drop 1).take 29).toArray.map lit)
    return mkApp2 (mkConst ``Node.mk) a (← mkListLit (mkConst ``Nat) ((ns.drop 30).map lit))
  if h : 0 < xs.size then (RArray.ofArray xs h).toExpr (mkConst ``Node) id else throwError "空的清单"

end Hearthstone.EarlyKill
