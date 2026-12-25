import Hearthstone.CardClass
import Hearthstone.Random

/-!
# 最早第几回合能打死人：对所有牌组成立的上界（第 20 条）

一个职业能组的牌组多到试不完。这里不去试牌组，而是把局面**概括**成二十几个数（`Abs`）：
已经和将来最多能造成多少伤害、还有多少法力、手里最多几张牌、场上的随从还能攻击几次……
每打一张牌，这些数怎么变，由 `Abs.play` 等函数给出，**只往坏处估计**（宁可多算伤害）。

* 这个文件：概括出来的局面，和它的每一步；
* `EarlyKill/` 里的其他文件：证明真实的规则引擎走一步，概括出来的局面也走相应的一步，伤害不会超过估计；
* `EarlyKill/Cert/`：每个职业一张「安全局面」的清单，由内核检查：从开局出发，不管打什么牌都走不出这张清单，
  而清单里的伤害都不到 30。

对手什么也不做（金鱼）。所以这里证明的是：**前两个回合不管用什么牌组、抽到什么牌、怎么打，都打不死人**。
-/

namespace Hearthstone.EarlyKill

/-! ## 阶段 -/

/-- 现在处在哪个阶段：这回合还能不能攻击（`now`），后面还有没有一个回合（`fut`），
还有几次「在你的回合结束时」（`ends`），英雄最多还能攻击几次（`hero`） -/
structure Phase where
  now : Bool
  fut : Bool
  ends : Nat
  hero : Nat
  deriving DecidableEq, Repr

/-- 一个随从这回合最多还能攻击英雄几次 -/
def nowS (p : Phase) (m : Minion) : Nat :=
  if p.now && (!m.sick || m.charge) then m.maxAttacks - m.attacks else 0

/-- 刚上场的突袭随从：这回合只能攻击随从的次数 -/
def rushS (p : Phase) (m : Minion) : Nat :=
  if p.now && m.sick && !m.charge && m.rush then m.maxAttacks - m.attacks else 0

/-- 一个随从下个回合能攻击几次 -/
def futS (p : Phase) (m : Minion) : Nat := if p.fut then m.maxAttacks else 0

/-- 能攻击英雄的次数：这回合加下个回合 -/
def slots (p : Phase) (m : Minion) : Nat := nowS p m + futS p m

/-- 下个回合有的话，一个衍生物能攻击一次 -/
def one (p : Phase) : Nat := if p.fut then 1 else 0

/-! ## 每个随从带来的影响 -/

/-- 一个随从带来的各种影响，每一种是一个数；场上所有随从加起来，就是概括出来的局面里的分量 -/
inductive Rate where
  /-- 这回合还能攻击英雄的次数 -/
  | sn
  /-- 突袭随从这回合还能攻击随从的次数 -/
  | sr
  /-- 下个回合能攻击的次数（包括它的亡语、复生等将来召唤出来的随从） -/
  | sf
  /-- 它自己下个回合能攻击的次数 -/
  | fu
  /-- 每有一个角色受到治疗，将来的伤害增加多少 -/
  | hl
  /-- 给其他随从加的攻击力（光环，和给友方随从加攻的亡语） -/
  | au
  /-- 法术伤害 -/
  | sd
  /-- 每施放一个法术，将来的伤害增加多少 -/
  | gC
  /-- 同上，下个回合才有的部分（临时攻击力） -/
  | gF
  /-- 每有一个友方随从受伤，将来的伤害最多增加多少 -/
  | gD
  /-- 每召唤一个随从，将来的伤害增加多少 -/
  | gS
  /-- 每有一个友方随从受伤，最多抽几张牌 -/
  | dD
  /-- 将来还会发生几次英雄受到治疗（吸血、亡语、回合结束） -/
  | ph
  /-- 亡语会不会对友方随从造成伤害 -/
  | px
  /-- 法术减费 -/
  | d
  /-- 「在你施放一个法术之后，对所有随从造成伤害」 -/
  | P
  /-- 「在你打出一张随从牌之后，对所有随从造成伤害」 -/
  | Q
  /-- 将来还会召唤几个随从 -/
  | pend
  /-- 将来还会抽几张牌（亡语、回合结束） -/
  | kap
  /-- 自己这回合和下个回合攻击的伤害（不算光环） -/
  | w
  /-- 其他会打到敌方英雄的伤害 -/
  | face
  /-- 会不会让自己的英雄受伤 -/
  | hurt
  /-- 会不会给对手召唤有攻击力的随从 -/
  | bite
  /-- 没有考虑到的效果 -/
  | bad
  deriving DecidableEq, Repr

/-- 我方衍生物的样子：没有风怒和吸血，生命值大于 0 -/
def plainTok (t : Token) : Bool := !t.windfury && !t.lifesteal && decide (0 < t.hp)

/-- 复生回来的随从的样子：除了身材和嘲讽、圣盾之类，什么也没有 -/
def plainSpec (r : MinionSpec) : Bool :=
  !r.windfury && !r.lifesteal && !r.charge && !r.rush && r.spellDamage == 0 &&
    r.trigger.isNone && r.aura.isNone && r.deathrattle.isNone && !r.reborn &&
    decide (r.printedAtk ≤ r.atk) && decide (0 < r.printedHp) && decide (r.printedHp ≤ r.hp)

/-- 亡语里对一组角色做的一件事 -/
def hitRate (g : Group) : Hit → Rate → Nat
  | .damage n, r => match r with
    | .face => if g.enemyHero then n else 0
    | .hurt => if g.myHero then 1 else 0
    | .px => if g.myMinions then 1 else 0
    | _ => 0
  | .heal _, r => match r with
    | .ph => (if g.enemyHero then 1 else 0) + (if g.myHero then 1 else 0)
    | .bad => if g.myMinions || g.enemyMinions then 1 else 0
    | _ => 0
  | .buff x _, r => match r with
    | .au => if g.myMinions then x else 0
    | .bad => if g.enemyMinions then 1 else 0
    | _ => 0
  | .silence, _ => 0
  | .freeze, _ => 0
  | _, r => match r with
    | .bad => 1
    | _ => 0

/-- 亡语带来的影响 -/
def drRate (p : Phase) : Effect → Rate → Nat
  | .all g [h], r => hitRate g h r
  | .draw n, r => match r with
    | .kap => n
    | .hurt => 1
    | _ => 0
  | .gainArmor _, _ => 0
  | .summon n t false, r => match r with
    | .sf => n * one p
    | .pend => n
    | .face => n * t.atk * one p
    | .bad => if plainTok t then 0 else 1
    | _ => 0
  | .summon _ t true, r => match r with
    | .bite => if t.atk = 0 then 0 else 1
    | .bad => if t.lifesteal then 1 else 0
    | _ => 0
  | _, r => match r with
    | .bad => 1
    | _ => 0

/-- 触发器带来的影响。`s`：能攻击英雄的次数；`a`：能攻击的总次数；`nw`、`ft`：这回合、下个回合的次数 -/
def trigRate (p : Phase) (nw ft rs : Nat) : Event → Reaction → Rate → Nat
  | .characterHealed, .gain x _, .hl => (nw + ft) * x
  | .characterHealed, .gain _ _, _ => 0
  | .castSpell, .gain x _, .gC => (nw + ft) * x
  | .castSpell, .gain _ _, _ => 0
  | .castSpell, .gainTemp x, .gC => nw * x
  | .castSpell, .gainTemp x, .gF => ft * x
  | .castSpell, .gainTemp _, _ => 0
  | .afterSpell, .area g [.damage _], .P => if g.myMinions then 1 else 0
  | .afterSpell, .area g [.damage _], .bad => if g.enemyHero || g.myHero then 1 else 0
  | .afterSpell, .area _ [.damage _], _ => 0
  | .played, .area g [.damage _], .Q => if g.myMinions then 1 else 0
  | .played, .area g [.damage _], .bad => if g.enemyHero || g.myHero then 1 else 0
  | .played, .area _ [.damage _], _ => 0
  | .selfDamaged, .gain x _, .gD => (nw + ft) * x
  | .selfDamaged, .gain _ _, _ => 0
  | .selfDamaged, .draw n, .dD => n
  | .selfDamaged, .draw _, .hurt => 1
  | .selfDamaged, .draw _, _ => 0
  | .selfDamaged, .summon _ t, r => match r with
    -- 小鬼首领：受伤几次就召唤几个，次数没有上界；只在最后一个回合允许
    | .pend => 20
    | .bad => if plainTok t && !p.fut then 0 else 1
    | _ => 0
  | .summoned, .gain x _, .gS => (nw + ft) * x
  | .summoned, .gain _ _, _ => 0
  | .summoned, .hero true [.damage _], .hurt => 1
  | .summoned, .hero true [.damage _], _ => 0
  | .heroAttacks, .gain x _, .face => (nw + ft) * x * p.hero
  | .heroAttacks, .gain _ _, _ => 0
  | .heroAttacks, .summon c t, r => match r with
    | .sf => c * p.hero * one p
    | .pend => c * p.hero
    | .face => c * p.hero * t.atk * one p
    | .bad => if plainTok t then 0 else 1
    | _ => 0
  | .heroAttacks, .area g [.damage n], .face => if g.enemyHero then n * p.hero else 0
  | .heroAttacks, .area g [.damage _], .bad => if g.myMinions || g.myHero then 1 else 0
  | .heroAttacks, .area _ [.damage _], _ => 0
  | .attacks, .hero false [.damage n], .face => (nw + rs + ft) * n
  | .attacks, .hero false [.damage _], _ => 0
  | .attacks, .hero true [.damage _], .hurt => 1
  | .attacks, .hero true [.damage _], _ => 0
  | .endOfTurn, .area g [.damage n], .face => if g.enemyHero then n * p.ends else 0
  | .endOfTurn, .area g [.damage _], .bad => if g.myMinions || g.myHero then 1 else 0
  | .endOfTurn, .area _ [.damage _], _ => 0
  | .endOfTurn, .area g [.heal _], .ph => ((if g.enemyHero then 1 else 0) + (if g.myHero then 1 else 0)) * p.ends
  | .endOfTurn, .area g [.heal _], .bad => if g.myMinions || g.enemyMinions then 1 else 0
  | .endOfTurn, .area _ [.heal _], _ => 0
  | .endOfTurn, .hero false [.damage n], .face => n * p.ends
  | .endOfTurn, .hero false [.damage _], _ => 0
  | .endOfTurn, .hero true [.damage _], .hurt => 1
  | .endOfTurn, .hero true [.damage _], _ => 0
  | .endOfTurn, .hero true [.heal _], .ph => p.ends
  | .endOfTurn, .hero true [.heal _], _ => 0
  | .endOfTurn, .draw n, .kap => n * p.ends
  | .endOfTurn, .draw _, .hurt => 1
  | .endOfTurn, .draw _, _ => 0
  | .endOfTurn, .summon c t, r => match r with
    | .sf => c * (p.ends - 1)
    | .pend => c * p.ends
    | .face => c * t.atk * (p.ends - 1)
    | .bad => if plainTok t then 0 else 1
    | _ => 0
  | _, .gainArmor _, _ => 0
  | _, .gain x _, .bad => if (nw + rs + ft) * x = 0 then 0 else 1
  | _, .gain _ _, _ => 0
  | _, _, .bad => 1
  | _, _, _ => 0

/-- 光环带来的影响。不看站位和种族：都当作给所有其他随从加攻 -/
def auraRate : Aura → Rate → Nat
  | .adjacentAtk n, .au | .othersAtk n, .au | .tribeAtk _ n, .au => n
  | .spellCost n _, .d => n
  | _, _ => 0

/-- 复生带来的影响 -/
def rebornRate (p : Phase) (s : MinionSpec) : Rate → Nat
  | .sf => one p
  | .pend => 1
  | .face => s.atk * one p
  | .bad => if plainSpec s then 0 else 1
  | _ => 0

/-- 随从自己（不算触发器、光环、亡语和复生）的影响 -/
def bodyRate (p : Phase) (m : Minion) : Rate → Nat
  | .sn => nowS p m
  | .sr => rushS p m
  | .sf => futS p m
  | .fu => futS p m
  | .sd => m.spellDamage
  | .ph => if m.lifesteal then nowS p m + rushS p m + futS p m else 0
  | .w => nowS p m * m.atk + futS p m * (m.atk - m.tempAtk)
  | _ => 0

/-- 一个随从带来的影响 -/
def rate (p : Phase) (r : Rate) (m : Minion) : Nat :=
  bodyRate p m r
    + (match m.trigger with | some t => trigRate p (nowS p m) (futS p m) (rushS p m) t.event t.reaction r | none => 0)
    + (match m.aura with | some a => auraRate a r | none => 0)
    + (match m.deathrattle with | some e => drRate p e r | none => 0)
    + (match m.reborn with | some s => rebornRate p s r | none => 0)

/-! ## 概括出来的局面 -/

/-- 概括出来的局面。每个分量都是上界 -/
structure Abs where
  /-- 是不是第二个回合 -/
  two : Bool := false
  /-- 已经造成的伤害，加上场上的东西将来会造成的伤害 -/
  T : Nat := 0
  /-- 这回合剩下的法力 -/
  mana : Nat := 1
  /-- 手牌数，加上已经确定将来会抽到的 -/
  k : Nat := 0
  /-- 幸运币，和两张 0 费等特别的牌，手牌和牌库里一共还有几张 -/
  c0 : Nat := 0
  c1 : Nat := 0
  c2 : Nat := 0
  sn : Nat := 0
  sr : Nat := 0
  sf : Nat := 0
  hl : Nat := 0
  au : Nat := 0
  sd : Nat := 0
  gC : Nat := 0
  gF : Nat := 0
  gD : Nat := 0
  gS : Nat := 0
  dD : Nat := 0
  ph : Nat := 0
  px : Nat := 0
  d : Nat := 0
  P : Nat := 0
  Q : Nat := 0
  /-- 场上的随从数，加上已经确定将来会召唤的；20 表示不知道有多少 -/
  n : Nat := 0
  /-- 场上缺血的随从数 -/
  X : Nat := 0
  /-- 单个随从这回合、下个回合最多能攻击几次 -/
  un : Nat := 0
  uf : Nat := 0
  /-- 自己的英雄可能缺血；对手场上可能有攻击力大于 0 的随从；武器被摧毁时会消灭所有随从 -/
  hurt : Nat := 0
  bite : Nat := 0
  wd : Nat := 0
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace Abs

/-- 打出牌、攻击时所处的阶段 -/
def phase (a : Abs) : Phase := if a.two then ⟨true, false, 1, 1⟩ else ⟨true, true, 2, 2⟩

def bad (a : Abs) (x : Nat) : Abs := { a with T := a.T + 1000 * x }

/-- 有友方随从受伤或者死亡之后：会对友方随从造成伤害的亡语可能触发 -/
def pay (a : Abs) : Abs :=
  if a.px = 0 then a else { a with T := a.T + a.gD * a.px, k := a.k + a.dD * a.px, X := min 7 a.n }

/-- 一个友方随从受到伤害 -/
def hit1 (a : Abs) : Abs :=
  { a with T := a.T + a.gD, k := a.k + a.dD, X := min (min 7 a.n) (a.X + 1) }.pay

/-- 所有友方随从受到伤害 -/
def hitAll (a : Abs) : Abs := { a with T := a.T + a.gD, k := a.k + a.dD, X := min 7 a.n }.pay

/-- 一个友方随从被消灭 -/
def kill1 (a : Abs) : Abs := { a with X := min (min 7 a.n) (a.X + 1) }.pay

/-- 所有随从被消灭 -/
def killAll (a : Abs) : Abs := { a with X := min 7 a.n }.pay

/-- 我方召唤 `c` 个攻击力为 `atk` 的衍生物。会伤到友方随从的亡语可能已经触发，它也会伤到新来的 -/
def bodies (a : Abs) (c atk : Nat) : Abs :=
  let s := c * one a.phase
  { a with
    T := a.T + s * (atk + a.au) + c * a.gS + 1000 * (if 20 ≤ a.n + c then a.gS else 0)
    sf := a.sf + s
    n := a.n + c
    X := if a.px = 0 then a.X else max a.X (min 7 (a.n + c))
    uf := max a.uf (if s = 0 then 0 else 1) }

/-- 目标是哪一类角色 -/
inductive Tgt where
  | no | mine | foe | myH | foeH
  deriving DecidableEq, Repr

/-- 对一个目标做一件事。`b` 是法术伤害 -/
def hitT (b : Nat) (t : Tgt) (a : Abs) : Hit → Abs
  | .damage d => match t with
    | .mine => a.hit1
    | .myH => { a with hurt := 1 }
    | .foeH => { a with T := a.T + (d + b) }
    | _ => a
  | .heal _ => match t with
    | .no => a
    | _ => { a with T := a.T + a.hl }
  | .buff x _ => match t with
    | .mine => { a with T := a.T + x * (a.un + a.uf) }
    | .foe => { a with bite := 1, hurt := 1 }
    | _ => a
  | .tempAtk x => match t with
    | .mine => { a with T := a.T + x * a.un }
    | .foe => { a with bite := 1, hurt := 1 }
    | .myH => { a with T := a.T + x }
    | _ => a
  | .destroy => match t with
    | .mine => a.kill1
    | _ => a
  | _ => a

/-- 对所有友方随从做一件事 -/
def hitMine (a : Abs) : Hit → Abs
  | .damage _ => a.hitAll
  | .heal _ => { a with T := a.T + a.hl * a.X }
  | .buff x _ => { a with T := a.T + x * (a.sn + a.sf) }
  | .tempAtk x => { a with T := a.T + x * a.sn }
  | .destroy => a.killAll
  | _ => a

/-- 对所有敌方随从做一件事 -/
def hitFoes (a : Abs) : Hit → Abs
  | .heal _ => a.bad 1
  | .buff _ _ | .tempAtk _ => a.bad 1
  | _ => a

/-- 对自己的英雄做一件事（整体效果里，知道英雄缺不缺血） -/
def hitMe (a : Abs) : Hit → Abs
  | .damage _ => { a with hurt := 1 }
  | .heal _ => { a with T := a.T + a.hl * a.hurt }
  | .tempAtk x => { a with T := a.T + x }
  | _ => a

/-- 结算一个效果，目标是 `t` 这一类 -/
def eff (b : Nat) (t : Tgt) : Effect → Abs → Abs
  | .target _ hs, a => hs.foldl (hitT b t) a
  | .all g hs, a =>
    let a := if g.myHero then hs.foldl hitMe a else a
    let a := if g.myMinions then hs.foldl hitMine a else a
    let a := if g.enemyHero then hs.foldl (hitT b .foeH) a else a
    if g.enemyMinions then hs.foldl hitFoes a else a
  | .draw n, a => { a with k := a.k + n, hurt := 1 }
  | .gainArmor _, a => a
  | .summon n t opp, a =>
    if opp then (if t.lifesteal then a.bad 1 else if t.atk = 0 then a else { a with bite := 1, hurt := 1 })
    else if plainTok t then a.bodies n t.atk else a.bad 1
  | .gainMana n, a => { a with mana := a.mana + n }
  | .both x y, a => eff b t y (eff b t x a)

def scopeT : Scope → List Tgt
  | .character => [.mine, .foe, .myH, .foeH]
  | .enemyCharacter => [.foe, .foeH]
  | .minion => [.mine, .foe]
  | .friendlyMinion => [.mine]
  | .enemyMinion => [.foe]
  | .such b _ => scopeT b

/-- 一个效果的目标可能是哪几类 -/
def effT : Effect → List Tgt
  | .target sc _ => scopeT sc
  | .both x y => if x.needsTarget then effT x else effT y
  | _ => [.no]

/-- 一个随从上场（`C r` 是它带来的影响） -/
def arrive (a : Abs) (C : Rate → Nat) : Abs :=
  let s := C .sn + C .sf
  { a with
    T := a.T + C .w + C .face + a.au * s + C .au * (a.sn + a.sf + s) + a.hl * C .ph + C .hl * (a.ph + C .ph)
          + a.gS * (1 + C .pend) + C .gS * (a.n + C .pend)
          + 1000 * (C .bad + (if 20 ≤ a.n + C .pend then C .gS + a.gS else 0))
    k := a.k + C .kap
    sn := a.sn + C .sn
    sr := a.sr + C .sr
    sf := a.sf + C .sf
    hl := a.hl + C .hl
    au := a.au + C .au
    sd := a.sd + C .sd
    gC := a.gC + C .gC
    gF := a.gF + C .gF
    gD := a.gD + C .gD
    gS := a.gS + C .gS
    dD := a.dD + C .dD
    ph := a.ph + C .ph
    px := a.px + C .px
    d := a.d + C .d
    P := a.P + C .P
    Q := a.Q + C .Q
    n := a.n + 1 + C .pend
    un := max a.un (C .sn)
    uf := max a.uf (max (C .fu) (min 1 (C .sf)))
    hurt := max a.hurt (min 1 (C .hurt + C .bite))
    bite := max a.bite (min 1 (C .bite)) }

/-- `n` 次「对所有随从造成伤害」 -/
def ticks : Nat → Abs → Abs
  | 0, a => a
  | n + 1, a => ticks n a.hitAll

/-- 施放一个法术 -/
def cast (a : Abs) (body : Abs → Abs) : Abs :=
  let b := body { a with T := a.T + a.gC }
  ticks b.P b

/-- 换上一把武器 -/
def equip (a : Abs) (w : Weapon) : Abs :=
  let a := if a.wd = 0 then a else a.killAll
  let h := if a.two then 1 else 2
  { a with
    T := a.T + w.atk * h + (if w.lifesteal then a.hl * h else 0) + (if w.windfury then 1000 else 0)
    ph := a.ph + (if w.lifesteal then h else 0)
    wd := match w.deathrattle with | none => 0 | some _ => 1 }
    |>.bad (match w.deathrattle with | none | some (.all ⟨false, true, false, true⟩ [.destroy]) => 0 | _ => 1)

/-- 按一种打法打出一张牌，可能的结果 -/
def playKind (a : Abs) (name : String) : CardKind → List Abs
  | .spell e => (effT e).map fun t => a.cast (eff a.sd t e)
  | .randomSpell (.missiles m) => [a.cast fun a => { a with T := a.T + (m + a.sd) }]
  | .secret _ => [a.cast id]
  | .minion m =>
    let b := a.arrive fun r => rate a.phase r (Minion.ofSpec name m)
    match m.battlecry with
    | none => [ticks b.Q b]
    | some e => (effT e).map fun t => ticks b.Q (eff 0 t e b)
  | .weapon w =>
    match w.battlecry with
    | none => [a.equip (Weapon.ofSpec name w)]
    | some e => (effT e).map fun t => (eff 0 t e a).equip (Weapon.ofSpec name w)
  | _ => [a.bad 1]

def kinds : CardKind → List CardKind
  | .combo a b => [a, b]
  | .choose a b => [a, b]
  | k => [k]

/-- 一张牌至少要花多少法力 -/
def costOf (a : Abs) (c : Card) : Nat := if c.kind.isSpell then c.cost - a.d else c.cost

end Abs

/-- 每个职业要数张数的牌（0 费的强力牌）；幸运币另外数 -/
structure Lim where
  l1 : String := ""
  l2 : String := ""
  deriving DecidableEq, Repr

def coinName : String := "幸运币"

/-- 幸运币 -/
def coin : Card := { name := coinName, cost := 0, kind := .spell (.gainMana 1) }

namespace Abs

/-- 用掉一张要数张数的牌；一张都没有了就打不出来 -/
def useLim (l : Lim) (a : Abs) (c : Card) : Option Abs :=
  if c.name = coinName then (if a.c0 = 0 then none else some { a with c0 := a.c0 - 1 })
  else if c.name = l.l1 then (if a.c1 = 0 then none else some { a with c1 := a.c1 - 1 })
  else if c.name = l.l2 then (if a.c2 = 0 then none else some { a with c2 := a.c2 - 1 })
  else some a

/-- 发现一张牌 -/
def disc (l : Lim) (pool : List Card) (a : Abs) (d : Discover) : Abs :=
  let has (n : String) : Nat := if d.source ≠ .deck ∧ pool.any (fun c => c.name == n && d.filter.ok c && c.discover.isNone) then 1 else 0
  { a with k := a.k + 1, c1 := a.c1 + has l.l1, c2 := a.c2 + has l.l2, hurt := if d.source = .deck then 1 else a.hurt }

/-- 打出一张牌，可能的结果 -/
def play (l : Lim) (pool : List Card) (a : Abs) (c : Card) : List Abs :=
  if a.k = 0 || a.mana < a.costOf c then [] else
  match useLim l { a with k := a.k - 1, mana := a.mana - a.costOf c } c with
  | none => []
  | some b =>
    let r := (kinds c.kind).flatMap (b.playKind c.name)
    match c.discover with
    | none => r
    | some d => r.map (disc l pool · d)

/-- 使用英雄技能，可能的结果 -/
def power (a : Abs) : Option HeroPower → List Abs
  | none => []
  | some p => if a.mana < p.cost then [] else
    let b := { a with mana := a.mana - p.cost }
    let b := match p.equip with | some w => b.equip w | none => b
    match p.effect with | some e => (effT e).map fun t => eff 0 t e b | none => [b]

/-- 攻击。攻击敌方英雄的伤害已经算在 `T` 里；这里只管攻击敌方随从（自己会受伤），和英雄攻击后武器被摧毁 -/
def attacks (a : Abs) : List Abs :=
  (if a.bite = 0 then [] else
    (if a.sn = 0 then [] else [hit1 { a with sn := a.sn - 1 }]) ++
    (if a.sr = 0 then [] else [hit1 { a with sr := a.sr - 1 }])) ++
  (if a.wd = 0 then [] else [a.killAll])

/-- 第一个回合结束，到第二个回合开始 -/
def endT1 (a : Abs) : Abs :=
  { a with
    two := true, mana := 2, k := a.k + 1, sn := a.sf, sr := 0, sf := 0, un := a.uf, uf := 0,
    gC := a.gC + a.gF, gF := 0 }

/-- 逐个分量比较：`b` 的估计比 `a` 更坏 -/
def le (a b : Abs) : Bool :=
  (a.two == b.two) && Nat.ble a.T b.T && Nat.ble a.mana b.mana && Nat.ble a.k b.k
  && Nat.ble a.c0 b.c0 && Nat.ble a.c1 b.c1 && Nat.ble a.c2 b.c2
  && Nat.ble a.sn b.sn && Nat.ble a.sr b.sr && Nat.ble a.sf b.sf && Nat.ble a.hl b.hl && Nat.ble a.au b.au
  && Nat.ble a.sd b.sd && Nat.ble a.gC b.gC && Nat.ble a.gF b.gF && Nat.ble a.gD b.gD && Nat.ble a.gS b.gS
  && Nat.ble a.dD b.dD && Nat.ble a.ph b.ph && Nat.ble a.px b.px && Nat.ble a.d b.d && Nat.ble a.P b.P
  && Nat.ble a.Q b.Q && (Nat.ble a.n b.n || Nat.ble 20 b.n) && Nat.ble a.X b.X && Nat.ble a.un b.un && Nat.ble a.uf b.uf
  && Nat.ble a.hurt b.hurt && Nat.ble a.bite b.bite && Nat.ble a.wd b.wd

end Abs

/-- 每个职业要数张数的牌 -/
def HeroClass.lim : HeroClass → Lim
  | .shaman => { l1 := "瓶装闪电", l2 := "静电震击" }
  | .warlock => { l1 := "牺牲契约" }
  | .mage => { l1 := "符文宝珠" }
  | _ => {}

end Hearthstone.EarlyKill
