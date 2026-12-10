import Hearthstone.Basic

/-!
# 规则（操作语义）

这个文件给出「一个动作做了什么」的唯一定义：`State.step`。

目前实现的规则：
* 出牌：扣法力（先用**临时的法力水晶**，比如幸运币给的）、离开手牌；法术直接结算；
  **随从放在玩家选的位置**（默认最右边），然后结算战吼；
  武器先结算战吼，再替换掉原来的武器（原来的武器这时才被摧毁，结算它的亡语）；
* **连击**：这回合之前已经打出过牌时，按连击的效果打出；**抉择**：打出时选择两种效果之一；
* 目标：需要目标的效果必须指定合法目标；战吼在没有合法目标时可以不指定目标直接打出；
  敌方的**潜行**和**免疫**角色不能被选中；**扰魔**随从不能被法术和英雄技能选中；
  目标可以带**条件**：受伤的、未受伤的、攻击力不超过或者至少为 N（算上光环）、某个**种族**；
* 效果：伤害、治疗（不超过生命值上限）、+X/+Y、本回合 +X 攻击力、本回合免疫、冻结、**消灭**
  （生命值直接变成 0，不算伤害，圣盾和免疫挡不住）、抽牌、获得护甲、获得临时的法力水晶，
  可以作用于一个目标或者一组角色；召唤衍生物（放在最右边，场上最多 7 个）；
* **法术伤害**：你的法术造成的伤害加上你场上随从的法术伤害之和（随机飞弹则多发射几枚）；
* **沉默**：移除随从的所有关键词、亡语、复生、触发器、光环、法术伤害、冻结和增益，身材回到牌面数值；
  受到的伤害保留（生命值上限降低时，当前生命值只在超过新的上限时才降低）。
  光环不写进随从的数据，所以沉默被光环加成的随从不影响光环，沉默光环的来源则光环消失；
* **过载**：打出过载的牌（被反制的法术除外）之后，下个回合开始时锁住这么多个法力水晶；
* **光环**：相邻的随从、其他随从或者其他某个种族的随从 +X 攻击力、法术减费。
  光环不写进随从的数据，需要时现算，所以光环的来源死亡或者位置变化之后，加成自动更新；
* **种族**：随从可以有一两个种族，「全部」算作每个种族；沉默不移除种族；
* **奥秘**：打出后在自己的回合不触发，回合结束时生效；之后在对手的回合满足条件时触发一次，然后消失。
  同名的奥秘只能有一个，最多 5 个。实现的条件：对手施放法术时（**反制**：法术没有效果，
  法力和这张牌照样消耗）、对手施放法术之后、对手打出随从之后（战吼之后）、受到攻击时
  （攻击者被消灭就取消这次攻击；召唤一个随从作为新的攻击目标；按原来的攻击目标决定哪些奥秘触发）、
  英雄受到致命伤害时（**寒冰屏障**：阻止伤害，英雄本回合免疫）、对手一回合打出第三张牌之后。
  需要召唤随从的奥秘在场上满了时不触发（留着），对「它」做事的奥秘在它已经死亡时不触发。
  奥秘是法术，它造成的伤害加上奥秘拥有者的法术伤害。
  对手的奥秘总是先于我方随从的同类触发器结算（真实游戏按打出顺序；这里没有记录打出顺序）；
* 随从攻击：召唤失调（**冲锋**可以攻击任何目标，**突袭**可以攻击随从）、每回合一次（**风怒**两次）、
  攻击力为 0 或者被**冻结**时不能攻击、**嘲讽**（潜行的嘲讽随从不算）、不能攻击潜行和免疫的角色、
  双方同时互相造成伤害；攻击后失去潜行。宣告攻击后先结算对手的奥秘和由此引起的受伤触发器，
  攻击者还活着才结算它的攻击触发器，攻击者和目标都还活着才进行战斗；
* **英雄攻击**：英雄的攻击力是武器的攻击力加上本回合获得的攻击力；每回合一次（风怒武器两次）；
  攻击随从时受到它的反击（武器「攻击时免疫」时不受伤害）；攻击之后武器失去 1 点耐久度，耗尽时被摧毁；
* **英雄技能**：每回合一次，支付法力后结算（法术伤害不加在英雄技能上）；
* **吸血**：随从（或者武器）造成伤害时为自己的英雄恢复等量生命值（被圣盾挡住的伤害不算）；
* **剧毒**：随从（或者武器）对随从造成伤害（没被圣盾挡住）时直接消灭它；
* **免疫**：不会受到伤害；
* 伤害：圣盾抵挡一次伤害；英雄的护甲先于生命值扣除；
* 触发器：
  - 动作类：「在你的回合结束时」「每当你施放一个法术」（法术结算之前）「在你施放一个法术之后」
    「每当这个随从攻击」（战斗伤害之前）「在你打出一张随从牌之后」「在你的英雄攻击之后」。
    动作类触发器可以对一组角色造成伤害（比如「在你施放一个法术后，对所有随从造成 1 点伤害」）；
  - 计数类：「每当一个随从受到伤害」「每当一个随从（角色）受到治疗」「每当你召唤一个随从」
    「每当一个随从死亡」。造成这些事件的效果（一个法术、一次战斗、一轮亡语）结算完之后，
    依次结算受伤、治疗、召唤触发器（每个事件触发一次，按站位从左到右，先我方后敌方），然后进行死亡结算。
    治疗、召唤和死亡触发器只结算「安静的」效果（不治疗、不召唤，`Reaction.quiet`），
    计数类触发器不结算对一组角色做事的效果（`Reaction.counted`），所以不会无限循环；
* 死亡结算：每个动作结束后，同时移除所有生命值为 0 的随从，再结算死亡触发器、亡语，
  然后有**复生**的随从以 1 点生命值回到场上，再结算受伤、治疗、召唤触发器；
  亡语可能杀死更多随从，于是重复这个过程，直到没有随从死亡（`Theorems.lean` 证明了它一定会结束）；
* 抽牌：手牌满了爆牌，牌库空了受到递增的疲劳伤害；
* 回合结束：先结算「在你的回合结束时」的触发器（它们可能完成斩杀，见 `State.wins`），
  然后本回合的临时攻击力、免疫和临时的法力水晶失效，这回合没攻击过的随从和英雄解除冻结，这回合打出的奥秘生效；
  新回合法力上限 +1（最多 10）、回满法力（再减去过载锁住的）、随从解除召唤失调、英雄技能可以再用、抽一张牌。

刻意省略的（后续可以逐步加入）：其他触发器（回合开始时、抽牌、英雄受到伤害……）、
改变生命值和关键词的光环、只在某个种族上生效的光环、其他奥秘（复活、回手、变形、随机……）、
武器的触发器、英雄牌、召唤和复生的位置（衍生物和复生的随从总是放在最右边，
真实游戏里放在原来随从的位置）、对一组满足条件的随从做事（「消灭所有攻击力小于或等于 3 的随从」）。

随机法术和带**发现**的牌不在这里结算：`canPlay` 对它们总是返回 `false`，所以确定性引擎只考虑
「不靠运气」的打法。它们的概率语义见 `Random.lean`。

同时死亡的随从，亡语的结算顺序是：先当前玩家的随从（从左到右），再对手的随从（从左到右）。
（真实游戏里按随从的打出顺序结算；这里没有记录打出顺序。）
-/

namespace Hearthstone

/-! ## 伤害、治疗与增益 -/

/-- 随从受到 `n` 点伤害：0 点伤害或者免疫时无事发生；有圣盾则只移除圣盾。
真的受到伤害时记一次「受伤」，留给受伤触发器结算。 -/
def Minion.takeDamage (m : Minion) (n : Nat) : Minion :=
  if n = 0 then m
  else if m.immune then m
  else if m.divineShield then { m with divineShield := false }
  else { m with hp := m.hp - n, damaged := m.damaged + 1 }

/-- 随从在战斗中受到 `n` 点伤害。`poisonous` 为真（剧毒）时，只要伤害没被圣盾挡住，生命值直接变成 0 -/
def Minion.strike (m : Minion) (n : Nat) (poisonous : Bool) : Minion :=
  if n = 0 then m
  else if m.immune then m
  else if m.divineShield then { m with divineShield := false }
  else { m with hp := if poisonous then 0 else m.hp - n, damaged := m.damaged + 1 }

/-- 对随从造成 `n` 点伤害时实际造成的伤害：被圣盾挡住或者免疫就是 0。吸血按它恢复生命值。 -/
def Minion.damageDealt (m : Minion) (n : Nat) : Nat := if m.divineShield || m.immune then 0 else n

/-- 英雄受到 `n` 点伤害：免疫时无事发生；否则先扣护甲，再扣生命值 -/
def Hero.takeDamage (h : Hero) (n : Nat) : Hero :=
  if h.immune then h else { h with armor := h.armor - n, hp := h.hp - (n - h.armor) }

/-- 这 `n` 点伤害对英雄是不是致命的：英雄没有免疫，扣完护甲之后生命值会归零 -/
def Hero.fatal (h : Hero) (n : Nat) : Bool := !h.immune && decide (0 < n) && decide (h.hp + h.armor ≤ n)

/-- 寒冰屏障类的奥秘：受到致命伤害时阻止伤害 -/
def Secret.blocksFatal (x : Secret) : Bool := x.trigger == .fatalDamage && x.action == .preventFatal

/-- 一方的英雄受到 `n` 点伤害。伤害致命、并且这一方有生效中的寒冰屏障类奥秘时，
第一个这样的奥秘触发：阻止这次伤害，英雄本回合免疫。 -/
def Player.damageHero (p : Player) (n : Nat) : Player :=
  if p.hero.fatal n then
    match p.secrets.find? Secret.blocksFatal with
    | some x => { p with secrets := p.secrets.erase x, hero := { p.hero with immune := true } }
    | none => { p with hero := p.hero.takeDamage n }
  else { p with hero := p.hero.takeDamage n }

/-- 英雄恢复 `n` 点生命值，不超过上限。生命值真的增加了，才算受到治疗。 -/
def Hero.heal (h : Hero) (n : Nat) : Hero :=
  if 0 < n ∧ h.hp < h.maxHp then { h with hp := min (h.hp + n) h.maxHp, healed := h.healed + 1 }
  else h

/-- 随从恢复 `n` 点生命值，不超过上限。生命值真的增加了，才算受到治疗。 -/
def Minion.heal (m : Minion) (n : Nat) : Minion :=
  if 0 < n ∧ m.hp < m.maxHp then { m with hp := min (m.hp + n) m.maxHp, healed := m.healed + 1 }
  else m

def Minion.buff (m : Minion) (a h : Nat) : Minion :=
  { m with atk := m.atk + a, hp := m.hp + h, maxHp := m.maxHp + h }

/-- 沉默：只留下名字、牌面身材、受到的伤害、本回合的攻击次数和召唤失调。
生命值上限回到牌面数值，当前生命值只在超过新的上限时才降低（降低的部分不算受到伤害）。
冲锋和突袭也被移除，所以刚上场的随从沉默之后不能再攻击。 -/
def Minion.silence (m : Minion) : Minion :=
  { m with
      atk := m.baseAtk, maxHp := m.baseHp, hp := min m.hp m.baseHp,
      taunt := false, divineShield := false, charge := false, rush := false, windfury := false,
      lifesteal := false, poisonous := false, stealth := false, elusive := false, spellDamage := 0,
      frozen := false, tempAtk := 0, immune := false,
      reborn := none, deathrattle := none, trigger := none, aura := none }

/-- 一件事对随从的作用 -/
def Hit.onMinion : Hit → Minion → Minion
  | .damage n, m => m.takeDamage n
  | .heal n, m => m.heal n
  | .buff a h, m => m.buff a h
  | .freeze, m => { m with frozen := true }
  | .tempAtk n, m => { m with atk := m.atk + n, tempAtk := m.tempAtk + n }
  | .immune, m => { m with immune := true }
  | .silence, m => m.silence
  | .destroy, m => { m with hp := 0 }

/-- 一件事对英雄的作用。+X/+Y、沉默和消灭对英雄没有作用。 -/
def Hit.onHero : Hit → Hero → Hero
  | .damage n, h => h.takeDamage n
  | .heal n, h => h.heal n
  | .buff _ _, h => h
  | .freeze, h => { h with frozen := true }
  | .tempAtk n, h => { h with tempAtk := h.tempAtk + n }
  | .immune, h => { h with immune := true }
  | .silence, h => h
  | .destroy, h => h

/-- 依次对随从做几件事 -/
def Hit.onMinionAll (hits : List Hit) (m : Minion) : Minion := hits.foldl (fun m x => x.onMinion m) m

/-- 一件事对一方英雄的作用。伤害走 `Player.damageHero`（可能触发寒冰屏障）。 -/
def Hit.onPlayer : Hit → Player → Player
  | .damage n, p => p.damageHero n
  | x, p => { p with hero := x.onHero p.hero }

/-- 依次对一方的英雄做几件事 -/
def Hit.onPlayerAll (hits : List Hit) (p : Player) : Player := hits.foldl (fun p x => x.onPlayer p) p

/-! ## 抽牌 -/

def Player.drawOne (p : Player) : Player :=
  match p.deck with
  | [] => { p with fatigue := p.fatigue + 1 }.damageHero (p.fatigue + 1)
  | c :: rest =>
    if p.hand.length < maxHand then { p with deck := rest, hand := p.hand ++ [c] }
    else { p with deck := rest }

def Player.drawN (p : Player) : Nat → Player
  | 0 => p
  | n + 1 => p.drawOne.drawN n

/-! ## 召唤 -/

/-- 召唤一个衍生物到场上最右边；场上已经有 7 个随从时什么也不做 -/
def Player.summonToken (p : Player) (t : Token) : Player :=
  if p.board.length < maxBoard then { p with board := p.board ++ [Minion.ofToken t] } else p

/-- 召唤 `n` 个衍生物 -/
def Player.summonTokens (p : Player) (t : Token) : Nat → Player
  | 0 => p
  | n + 1 => (p.summonToken t).summonTokens t n

/-! ## 攻击力光环 -/

/-- 第 `j` 个位置上的光环给第 `i` 个随从（种族为 `tr`）的攻击力加成 -/
def Aura.atkBonus (a : Aura) (j i : Nat) (tr : List Tribe) : Nat :=
  match a with
  | .adjacentAtk n => if j + 1 = i ∨ i + 1 = j then n else 0
  | .othersAtk n => if i = j then 0 else n
  | .spellCost _ _ => 0
  | .tribeAtk t n => if i = j then 0 else if t.within tr then n else 0

/-- 从第 `j` 个位置开始的随从的光环，给第 `i` 个随从（种族为 `tr`）的攻击力加成之和 -/
def auraAtkFrom (i : Nat) (tr : List Tribe) : Nat → List Minion → Nat
  | _, [] => 0
  | j, m :: ms => (match m.aura with
      | some a => a.atkBonus j i tr
      | none => 0) + auraAtkFrom i tr (j + 1) ms

/-- 场上第 `i` 个随从（种族为 `tr`）从光环得到的攻击力加成 -/
def Player.auraAtk (p : Player) (i : Nat) (tr : List Tribe) : Nat := auraAtkFrom i tr 0 p.board

/-- 场上第 `i` 个随从 `m` 算上光环的样子：攻击力加上光环的加成 -/
def Player.boosted (p : Player) (i : Nat) (m : Minion) : Minion :=
  { m with atk := m.atk + p.auraAtk i m.tribes }

/-! ## 目标 -/

/-- 局面中存在的所有角色 -/
def State.allTargets (s : State) : List Target :=
  [Target.hero .friendly, Target.hero .enemy]
    ++ (List.range s.me.board.length).map (Target.minion .friendly)
    ++ (List.range s.opp.board.length).map (Target.minion .enemy)

/-- 目标是否存在于局面中 -/
def Target.valid (t : Target) (s : State) : Bool :=
  match t with
  | .hero _ => true
  | .minion side i => decide (i < (s.player side).board.length)

/-- 条件 `c` 对随从 `m`（已经算上光环）成不成立 -/
def Cond.ok : Cond → Minion → Bool
  | .damaged, m => decide (m.hp < m.maxHp)
  | .undamaged, m => decide (m.maxHp ≤ m.hp)
  | .atkAtMost n, m => decide (m.atk ≤ n)
  | .atkAtLeast n, m => decide (n ≤ m.atk)
  | .tribe t, m => t.within m.tribes

/-- 目标 `t` 满不满足条件 `c`：只有随从可能满足，攻击力算上光环 -/
def Cond.holds (c : Cond) (s : State) : Target → Bool
  | .hero _ => false
  | .minion side i =>
    match (s.player side).board[i]? with
    | some m => c.ok ((s.player side).boosted i m)
    | none => false

/-- 这一类目标是否包含 `t`：看是英雄还是随从、属于哪一方，以及附加的条件 -/
def Scope.accepts : Scope → State → Target → Bool
  | .character, _, _ => true
  | .enemyCharacter, _, .hero .enemy => true
  | .enemyCharacter, _, .minion .enemy _ => true
  | .minion, _, .minion _ _ => true
  | .friendlyMinion, _, .minion .friendly _ => true
  | .enemyMinion, _, .minion .enemy _ => true
  | .such b c, s, t => b.accepts s t && c.holds s t
  | _, _, _ => false

def Effect.needsTarget : Effect → Bool
  | .target _ _ => true
  | .both e₁ e₂ => e₁.needsTarget || e₂.needsTarget
  | _ => false

/-- 该效果的目标范围是否包含 `t` -/
def Effect.accepts : Effect → State → Target → Bool
  | .target sc _, s, t => sc.accepts s t
  | .both e₁ e₂, s, t => (!e₁.needsTarget || e₁.accepts s t) && (!e₂.needsTarget || e₂.accepts s t)
  | _, _, _ => true

def Side.isEnemy : Side → Bool
  | .enemy => true
  | .friendly => false

/-- 能否选中这个目标：敌方的潜行随从和免疫角色不能被选中；
`bySpell` 为真时（法术、英雄技能），扰魔随从不能被选中 -/
def Target.selectable (t : Target) (s : State) (bySpell : Bool) : Bool :=
  match t with
  | .hero side => !(side.isEnemy && (s.player side).hero.immune)
  | .minion side i =>
    match (s.player side).board[i]? with
    | none => false
    | some m => !(side.isEnemy && (m.stealth || m.immune)) && !(bySpell && m.elusive)

def Effect.validTargets (e : Effect) (bySpell : Bool) (s : State) : List Target :=
  if e.needsTarget then s.allTargets.filter (fun t => e.accepts s t && t.selectable s bySpell)
  else []

/-- 出牌时的目标选择是否合法。`isBattlecry` 为真时，若没有合法目标，可以不指定目标。 -/
def Effect.targetOk (e : Effect) (isBattlecry : Bool) (s : State) : Option Target → Bool
  | none => !e.needsTarget || (isBattlecry && (e.validTargets false s).isEmpty)
  | some t => decide (t ∈ e.validTargets (!isBattlecry) s)

/-! ## 效果的含义 -/

def State.dealDamage (s : State) (t : Target) (n : Nat) : State :=
  match t with
  | .hero side => s.modifyPlayer side fun p => p.damageHero n
  | .minion side i => s.modifyPlayer side fun p =>
      { p with board := updateAt (fun m : Minion => m.takeDamage n) p.board i }

/-- 对一个目标依次做几件事 -/
def State.hitTarget (s : State) (t : Target) (hits : List Hit) : State :=
  match t with
  | .hero side => s.modifyPlayer side (Hit.onPlayerAll hits)
  | .minion side i => s.modifyPlayer side fun p =>
      { p with board := updateAt (Hit.onMinionAll hits) p.board i }

/-- 对一方的英雄（`hero` 为真时）和所有随从（`minions` 为真时）依次做几件事 -/
def Player.hitAll (p : Player) (hero minions : Bool) (hits : List Hit) : Player :=
  let q := if hero then Hit.onPlayerAll hits p else p
  { q with board := if minions then q.board.map (Hit.onMinionAll hits) else q.board }

/-- 对一组角色依次做几件事 -/
def State.hitGroup (s : State) (g : Group) (hits : List Hit) : State :=
  { me := s.me.hitAll g.myHero g.myMinions hits,
    opp := s.opp.hitAll g.enemyHero g.enemyMinions hits }

/-- 效果 DSL 的解释函数：一个效果、一个（可选）目标，把局面变成新局面 -/
def Effect.apply : Effect → Option Target → State → State
  | .target _ hits, t, s =>
    (match t with
     | some tgt => s.hitTarget tgt hits
     | none => s)
  | .all g hits, _, s => s.hitGroup g hits
  | .draw n, _, s => { s with me := s.me.drawN n }
  | .gainArmor n, _, s =>
    { s with me := { s.me with hero := { s.me.hero with armor := s.me.hero.armor + n } } }
  | .summon n tk opp, _, s =>
    if opp then { s with opp := s.opp.summonTokens tk n } else { s with me := s.me.summonTokens tk n }
  | .gainMana n, _, s => { s with me := { s.me with bonus := s.me.bonus + n } }
  | .both e₁ e₂, t, s => e₂.apply t (e₁.apply t s)

/-- 以某一方的视角结算一个不指定目标的效果（亡语、触发器）。
敌方的亡语先交换视角，结算后再换回来：比如敌方亡语「对所有敌方随从造成伤害」打的是我方随从。 -/
def Effect.applyAs (side : Side) (e : Effect) (s : State) : State :=
  match side with
  | .friendly => e.apply none s
  | .enemy => (e.apply none s.swap).swap

/-! ## 触发器 -/

/-- 结算 `side` 一方第 `i` 个随从的触发器效果（以它所属一方的视角） -/
def State.react (s : State) (side : Side) (i : Nat) : Reaction → State
  | .gain a h => s.modifyPlayer side fun p =>
      { p with board := updateAt (fun m : Minion => m.buff a h) p.board i }
  | .gainTemp a => s.modifyPlayer side fun p =>
      { p with board := updateAt (Hit.onMinion (.tempAtk a)) p.board i }
  | .draw n => (Effect.draw n).applyAs side s
  | .gainArmor n => (Effect.gainArmor n).applyAs side s
  | .hero mine hits => (Effect.all (if mine then .myHeroOnly else .enemyHeroOnly) hits).applyAs side s
  | .summon n t => (Effect.summon n t false).applyAs side s
  | .area g hits => (Effect.all g hits).applyAs side s

/-- 结算 `k` 次 -/
def State.reactN (s : State) (side : Side) (i : Nat) (r : Reaction) : Nat → State
  | 0 => s
  | k + 1 => (s.react side i r).reactN side i r k

/-! ### 动作类事件：每个动作最多发生一次 -/

/-- 如果 `side` 一方第 `i` 个随从有监听事件 `ev` 的触发器，而且它还活着，就结算它。
动作类事件都发生在一个阶段结束之后（法术结算完、战吼结算完、英雄攻击完……），真实游戏在阶段之间进行死亡结算，
所以这时生命值已经是 0 的随从不会触发（比如被法术打死的狂野炎术师不会再触发，
见 [Wild Pyromancer](https://hearthstone.wiki.gg/wiki/Wild_Pyromancer)） -/
def State.fireAt (s : State) (side : Side) (ev : Event) (i : Nat) : State :=
  match (s.player side).board[i]? with
  | some m =>
    match m.trigger with
    | some tr => if tr.event = ev ∧ 0 < m.hp then s.react side i tr.reaction else s
    | none => s
  | none => s

/-- 发生事件 `ev`：`side` 一方最左边的 `n` 个随从从左到右依次结算监听它的触发器 -/
def State.fireEventN (s : State) (side : Side) (ev : Event) (n : Nat) : State :=
  (List.range n).foldl (fun x i => x.fireAt side ev i) s

/-- 发生事件 `ev`：`side` 一方最左边的 `n + 1` 个随从中，除了第 `p` 个之外，
从左到右依次结算监听它的触发器（打出的随从放在第 `p` 个位置时，「在你打出一张随从牌之后」不包括它自己） -/
def State.fireEventExcept (s : State) (side : Side) (ev : Event) (p n : Nat) : State :=
  ((List.range (n + 1)).filter (fun i => i != p)).foldl (fun x i => x.fireAt side ev i) s

/-- 发生事件 `ev`：`side` 一方的随从从左到右依次结算监听它的触发器 -/
def State.fireEvent (s : State) (side : Side) (ev : Event) : State :=
  s.fireEventN side ev (s.player side).board.length

/-! ### 计数类事件：先记下次数，效果结算完之后再结算 -/

/-- 一列随从还没结算的受伤次数之和 -/
def dmgCount (l : List Minion) : Nat := (l.map Minion.damaged).sum

/-- 一列随从还没结算的受到治疗的次数之和 -/
def healCount (l : List Minion) : Nat := (l.map Minion.healed).sum

/-- 一列随从里刚被召唤的个数 -/
def freshCount (l : List Minion) : Nat := (l.filter Minion.fresh).length

/-- 结算 `side` 一方第 `i` 个随从的计数类触发器：在 `s₀` 里找到这个随从 `m`，
它监听的事件 `ev` 发生了 `count m ev` 次，就结算那么多次。
`quiet` 为真时只结算安静的效果（不治疗、不召唤）。对一组角色做事的效果（`Reaction.area`）不结算。 -/
def State.fireCountAt (s₀ : State) (side : Side) (count : Minion → Event → Nat) (quiet : Bool)
    (s : State) (i : Nat) : State :=
  match (s₀.player side).board[i]? with
  | some m =>
    match m.trigger with
    | some tr =>
      if tr.reaction.counted && (!quiet || tr.reaction.quiet) then s.reactN side i tr.reaction (count m tr.event)
      else s
    | none => s
  | none => s

/-- 双方的随从（先我方后敌方，从左到右）依次结算计数类触发器 -/
def State.fireCounted (s : State) (count : Side → Minion → Event → Nat) (quiet : Bool) : State :=
  (List.range s.opp.board.length).foldl (s.fireCountAt .enemy (count .enemy) quiet)
    ((List.range s.me.board.length).foldl (s.fireCountAt .friendly (count .friendly) quiet) s)

/-- 受伤触发器结算的次数 -/
def State.damageCount (s : State) (side : Side) (m : Minion) : Event → Nat
  | .selfDamaged => m.damaged
  | .friendlyDamaged => dmgCount (s.player side).board
  | .anyDamaged => dmgCount s.me.board + dmgCount s.opp.board
  | _ => 0

def Player.clearDamage (p : Player) : Player :=
  { p with board := p.board.map fun m => { m with damaged := 0 } }

/-- 结算所有受伤触发器，然后把受伤次数清零。
触发器不对随从造成伤害，所以这一步不会产生新的受伤次数。没有随从受过伤时什么也不做。 -/
def State.fireDamage (s : State) : State :=
  if dmgCount s.me.board + dmgCount s.opp.board = 0 then s else
  let s' := s.fireCounted s.damageCount false
  { me := s'.me.clearDamage, opp := s'.opp.clearDamage }

/-- 双方受到治疗的次数：随从的，以及随从和英雄合起来的 -/
def State.minionHeals (s : State) : Nat := healCount s.me.board + healCount s.opp.board
def State.characterHeals (s : State) : Nat := s.minionHeals + s.me.hero.healed + s.opp.hero.healed

def State.healCountFor (s : State) (_ : Side) (_ : Minion) : Event → Nat
  | .minionHealed => s.minionHeals
  | .characterHealed => s.characterHeals
  | _ => 0

def Player.clearHeal (p : Player) : Player :=
  { p with hero := { p.hero with healed := 0 }, board := p.board.map fun m => { m with healed := 0 } }

/-- 结算所有治疗触发器（只结算安静的效果，所以不会产生新的治疗），然后把治疗次数清零 -/
def State.fireHeal (s : State) : State :=
  if s.characterHeals = 0 then s else
  let s' := s.fireCounted s.healCountFor true
  { me := s'.me.clearHeal, opp := s'.opp.clearHeal }

/-- 召唤触发器结算的次数：同一方新召唤的随从个数，不算自己 -/
def State.summonCountFor (s : State) (side : Side) (m : Minion) : Event → Nat
  | .summoned => freshCount (s.player side).board - (if m.fresh then 1 else 0)
  | _ => 0

def Player.clearFresh (p : Player) : Player :=
  { p with board := p.board.map fun m => { m with fresh := false } }

/-- 结算所有召唤触发器（只结算安静的效果，所以不会召唤新的随从），然后清除「刚被召唤」的标记 -/
def State.fireSummon (s : State) : State :=
  if freshCount s.me.board + freshCount s.opp.board = 0 then s else
  let s' := s.fireCounted s.summonCountFor true
  { me := s'.me.clearFresh, opp := s'.opp.clearFresh }

/-- 一个效果结算完之后：依次结算受伤、治疗、召唤触发器。
受伤触发器可能治疗英雄、召唤随从，所以排在前面；后两类只结算安静的效果，不会再引发别的事件。 -/
def State.firePending (s : State) : State := s.fireDamage.fireHeal.fireSummon

/-- 死亡触发器结算的次数：`nm`、`no` 是这一轮我方、敌方死亡的随从数 -/
def State.deathCountFor (nm no : Nat) (side : Side) (_ : Minion) : Event → Nat
  | .friendlyDies => match side with
    | .friendly => nm
    | .enemy => no
  | .anyDies => nm + no
  | _ => 0

/-- 结算死亡触发器（只结算安静的效果） -/
def State.fireDeaths (s : State) (nm no : Nat) : State := s.fireCounted (State.deathCountFor nm no) true

/-! ## 法术伤害 -/

/-- 一方场上随从的法术伤害之和 -/
def Player.spellDamage (p : Player) : Nat := (p.board.map Minion.spellDamage).sum

def Hit.boost (k : Nat) : Hit → Hit
  | .damage n => .damage (n + k)
  | h => h

/-- 法术伤害 +`k`：效果里的每一处伤害都增加 `k` -/
def Effect.boost (k : Nat) : Effect → Effect
  | .target sc hits => .target sc (hits.map (Hit.boost k))
  | .all g hits => .all g (hits.map (Hit.boost k))
  | .both e₁ e₂ => .both (e₁.boost k) (e₂.boost k)
  | e => e

/-- 法术伤害 +`k`：飞弹多发射 `k` 枚 -/
def RandomEffect.boost (k : Nat) : RandomEffect → RandomEffect
  | .missiles n => .missiles (n + k)

/-! ## 光环 -/

def Aura.spellDiscount : Aura → Nat
  | .spellCost n _ => n
  | _ => 0

def Aura.floorOne : Aura → Bool
  | .spellCost _ b => b
  | _ => false

/-- 场上法术减费光环减少的费用之和 -/
def Player.spellDiscount (p : Player) : Nat := (p.board.map fun m => (m.aura.map Aura.spellDiscount).getD 0).sum

/-- 场上有没有「不少于 1 点」的法术减费光环 -/
def Player.spellFloor (p : Player) : Bool := p.board.any fun m => (m.aura.map Aura.floorOne).getD false

/-- 一张牌现在的法力值消耗（算上光环）。有「不少于 1 点」的光环时，减完不少于 1 点
（本来就是 0 费的牌还是 0 费）。 -/
def Player.costOf (p : Player) (c : Card) : Nat :=
  if c.kind.isSpell then
    if p.spellFloor && decide (1 ≤ c.cost) then max 1 (c.cost - p.spellDiscount) else c.cost - p.spellDiscount
  else c.cost

/-! ## 死亡结算 -/

def Minion.isDead (m : Minion) : Bool := m.hp == 0

def Player.removeDead (p : Player) : Player :=
  { p with board := p.board.filter (fun m => decide (0 < m.hp)) }

/-- 场上是否有生命值为 0 的随从 -/
def State.hasDead (s : State) : Bool :=
  s.me.board.any Minion.isDead || s.opp.board.any Minion.isDead

/-- 双方场上的随从总数 -/
def State.minionCount (s : State) : Nat := s.me.board.length + s.opp.board.length

/-- 结算一个死亡随从的亡语（`side` 是它原来所属的一方） -/
def State.fireDeathrattle (s : State) (side : Side) (m : Minion) : State :=
  match m.deathrattle with
  | some e => e.applyAs side s
  | none => s

/-- 依次结算一组死亡随从的亡语 -/
def State.fireAll (s : State) (side : Side) : List Minion → State
  | [] => s
  | m :: ms => (s.fireDeathrattle side m).fireAll side ms

/-- 复生的随从回来的样子：1 点生命值，不再有复生 -/
def Minion.reborned (m : Minion) (spec : MinionSpec) : Minion :=
  { Minion.ofSpec m.name spec with hp := 1, reborn := none }

/-- 复生：死亡的随从 `m` 有复生时，回到场上最右边（场上满了就回不来） -/
def Player.rebornOne (p : Player) (m : Minion) : Player :=
  match m.reborn with
  | some spec =>
    if p.board.length < maxBoard then { p with board := p.board ++ [m.reborned spec] } else p
  | none => p

/-- 一组死亡的随从依次复生 -/
def State.rebornAll (s : State) (side : Side) (l : List Minion) : State :=
  s.modifyPlayer side fun p => l.foldl Player.rebornOne p

/-- 一轮死亡结算：同时移除所有死亡随从，结算死亡触发器，然后先结算我方、再结算敌方的亡语，
有复生的随从回到场上，最后结算这一轮的受伤、治疗、召唤触发器 -/
def State.deathRound (s : State) : State :=
  let dm := s.me.board.filter Minion.isDead
  let dop := s.opp.board.filter Minion.isDead
  (((((({ me := s.me.removeDead, opp := s.opp.removeDead } : State).fireDeaths dm.length dop.length
    ).fireAll .friendly dm).fireAll .enemy dop).rebornAll .friendly dm).rebornAll .enemy dop).firePending

/-- 反复进行死亡结算，直到没有随从死亡；`fuel` 是最多进行的轮数 -/
def State.resolveDeaths : Nat → State → State
  | 0, s => s
  | n + 1, s => if s.hasDead then s.deathRound.resolveDeaths n else s

/-- 一个随从「死后还能引发多少事」：有亡语算 1，有复生算 2 -/
def Minion.lives (m : Minion) : Nat :=
  (if m.deathrattle.isSome then 1 else 0) + (if m.reborn.isSome then 2 else 0)

def livesCount (l : List Minion) : Nat := (l.map Minion.lives).sum

/--
死亡结算的轮数上界：`15 × (亡语数 + 2 × 复生数 + 没结算的受伤次数) + 随从总数`。

每一轮死亡结算都让它严格减少（`Theorems.lean` 的 `State.deathRound_measure_lt`）：
* 死亡的随从里有亡语或者复生：第一项至少减 15（复生回来的随从没有复生，至多带着亡语），
  而这一轮召唤的随从最多 14 个（双方各 7 个），召唤出来的衍生物又没有亡语和复生；
* 有还没结算的受伤次数：结算后清零，同样至少减 15；
* 都没有：死亡触发器、治疗触发器、召唤触发器只结算安静的效果，什么也不会被召唤，随从总数严格减少。
-/
def State.deathMeasure (s : State) : Nat :=
  (2 * maxBoard + 1) * (livesCount s.me.board + livesCount s.opp.board +
    dmgCount s.me.board + dmgCount s.opp.board) + s.minionCount

/-- 完整的死亡结算（`Theorems.lean` 的 `State.cleanup_noDead` 证明了轮数足够） -/
def State.cleanup (s : State) : State := s.resolveDeaths s.deathMeasure

/-- 一个动作的效果结算完之后：先结算受伤、治疗、召唤触发器，再进行死亡结算 -/
def State.settle (s : State) : State := s.firePending.cleanup

/-! ## 奥秘 -/

/-- 目标还活着：英雄生命值大于 0；随从还在场上，生命值大于 0 -/
def Target.alive (t : Target) (s : State) : Bool :=
  match t with
  | .hero side => decide (0 < (s.player side).hero.hp)
  | .minion side i =>
    match (s.player side).board[i]? with
    | some m => decide (0 < m.hp)
    | none => false

/-- 效果里有没有召唤 -/
def Effect.summons : Effect → Bool
  | .summon _ _ _ => true
  | .both e₁ e₂ => e₁.summons || e₂.summons
  | _ => false

/-- 对手的奥秘 `x` 现在能不能触发（`it` 是触发它的随从）：对它做事的奥秘要求它还活着；
召唤随从的奥秘要求对手场上有空位。反制和寒冰屏障在别处单独处理。 -/
def State.secretReady (s : State) (x : Secret) (it : Option Target) : Bool :=
  match x.action with
  | .destroyIt | .damageIt _ =>
    (match it with
     | some t => t.alive s
     | none => false)
  | .redirect _ => decide (s.opp.board.length < maxBoard)
  | .effect e => !e.summons || decide (s.opp.board.length < maxBoard)
  | .counter | .preventFatal => false

/-- 消灭一个随从：生命值直接变成 0（不算受到伤害，圣盾和免疫挡不住） -/
def State.destroy (s : State) : Target → State
  | .minion side i => s.modifyPlayer side fun p =>
      { p with board := updateAt (fun m : Minion => { m with hp := 0 }) p.board i }
  | .hero _ => s

/-- 对手的奥秘效果 `a` 的结算。`it` 是触发它的随从，`d` 是当前的攻击目标；
返回新局面和（可能被改变的）攻击目标。奥秘是法术：它造成的伤害加上奥秘拥有者（对手）的法术伤害。 -/
def State.secretEffect (s : State) (a : SecretAction) (it : Option Target) (d : Target) : State × Target :=
  match a, it with
  | .redirect tk, _ => ({ s with opp := s.opp.summonToken tk }, .minion .enemy s.opp.board.length)
  | .destroyIt, some t => (s.destroy t, d)
  | .damageIt n, some t => (s.dealDamage t (n + s.opp.spellDamage), d)
  | .effect e, _ => ((e.boost s.opp.spellDamage).applyAs .enemy s, d)
  | _, _ => (s, d)

/-- 对手的奥秘 `x` 触发：先把它移出生效中的奥秘，再结算它的效果 -/
def State.springSecret (s : State) (x : Secret) (it : Option Target) (d : Target) : State × Target :=
  State.secretEffect { s with opp := { s.opp with secrets := s.opp.secrets.erase x } } x.action it d

/-- 对手满足条件 `f` 的奥秘按打出的顺序依次触发（轮到它时还要能触发）。
哪些奥秘满足条件，按触发前的局面决定（攻击目标被改变了也不影响）。 -/
def State.fireSecrets (s : State) (f : Secret → Bool) (it : Option Target) (d : Target) : State × Target :=
  (s.opp.secrets.filter f).foldl (fun acc x =>
    if acc.1.opp.secrets.contains x && acc.1.secretReady x it then acc.1.springSecret x it acc.2 else acc)
    (s, d)

/-- 对手条件为 `tr` 的奥秘依次触发（不是攻击） -/
def State.fireSecretsOn (s : State) (tr : SecretTrigger) (it : Option Target) : State :=
  (s.fireSecrets (fun x => x.trigger == tr) it (.hero .enemy)).1

/-- 攻击 `d` 时，条件为 `tr` 的奥秘是否触发（`byMinion`：攻击者是不是随从） -/
def SecretTrigger.onAttack (tr : SecretTrigger) (byMinion : Bool) : Target → Bool
  | .hero _ =>
    (match tr with
     | .attacked | .heroAttacked => true
     | .minionAttacksHero => byMinion
     | _ => false)
  | .minion _ _ =>
    (match tr with
     | .attacked | .minionAttacked => true
     | _ => false)

/-- 攻击 `d` 时对手的奥秘依次触发；返回新局面和新的攻击目标 -/
def State.attackSecrets (s : State) (attacker d : Target) (byMinion : Bool) : State × Target :=
  s.fireSecrets (fun x => x.trigger.onAttack byMinion d) (some attacker) d

/-- 反制奥秘：交给 `Secret.counters` 判断 -/
def Secret.counters (x : Secret) : Bool := x.trigger == .spellCast && x.action == .counter

/-- 施放法术时，对手生效中的第一个反制奥秘触发：返回移除了它之后的局面；没有反制奥秘时返回 `none` -/
def State.counterspell (s : State) : Option State :=
  match s.opp.secrets.find? Secret.counters with
  | some x => some { s with opp := { s.opp with secrets := s.opp.secrets.erase x } }
  | none => none

/-- 法术结算之前：对手「当你的对手施放一个法术时」的奥秘，然后我方「每当你施放一个法术」的触发器 -/
def State.beforeSpell (s : State) : State := (s.fireSecretsOn .spellCast none).fireEvent .friendly .castSpell

/-- 法术结算之后：对手「在你的对手施放一个法术之后」的奥秘，然后我方「在你施放一个法术之后」的触发器 -/
def State.afterSpell (s : State) : State := (s.fireSecretsOn .afterSpell none).fireEvent .friendly .afterSpell

/-- 施放一个法术，法术本身的效果是 `body`。被反制时什么也不发生（触发器也不触发）。 -/
def State.cast (s : State) (body : State → State) : State :=
  match s.counterspell with
  | some s' => s'
  | none => (body s.beforeSpell).afterSpell

/-- 能不能再放一个奥秘 `x`：同名的奥秘只能有一个，最多 5 个 -/
def Player.canAddSecret (p : Player) (x : Secret) : Bool :=
  !(p.secrets ++ p.dormant).any (fun y => y.name == x.name) && decide ((p.secrets ++ p.dormant).length < 5)

/-! ## 武器 -/

/-- 结算一个可能没有的效果 -/
def Effect.applyOpt (b : Option Effect) (t : Option Target) (s : State) : State :=
  match b with
  | none => s
  | some e => e.apply t s

/-- 摧毁我方的武器，结算它的亡语 -/
def State.destroyWeapon (s : State) : State :=
  match s.me.weapon with
  | some w => Effect.applyOpt w.deathrattle none { s with me := { s.me with weapon := none } }
  | none => s

/-- 装备一把武器：原来的武器被摧毁 -/
def State.equip (s : State) (w : Weapon) : State :=
  let s' := s.destroyWeapon
  { s' with me := { s'.me with weapon := some w } }

/-! ## 出牌 -/

/-- 本回合能用的法力：剩余法力加上临时的法力水晶 -/
def Player.avail (p : Player) : Nat := p.mana + p.bonus

/-- 支付 `n` 点法力：先用临时的法力水晶，不够的部分再用法力 -/
def Player.pay (p : Player) (n : Nat) : Player :=
  { p with bonus := p.bonus - n, mana := p.mana - (n - p.bonus) }

/-- 支付费用（算上光环），把第 `idx` 张牌移出手牌，本回合打出的牌数 +1 -/
def State.spend (s : State) (idx : Nat) (c : Card) : State :=
  { s with
      me := { s.me.pay (s.me.costOf c) with
        hand := s.me.hand.eraseIdx idx
        cardsPlayed := s.me.cardsPlayed + 1 } }

/-- 把随从放到我方场上第 `p` 个位置：原来第 `p` 个及以后的随从右移一格（`p` 等于随从数时放在最右边） -/
def State.summonAt (s : State) (p : Nat) (m : Minion) : State :=
  { s with me := { s.me with board := s.me.board.take p ++ m :: s.me.board.drop p } }

/-- 在我方第 `p` 个位置放下一个随从之后，原来的目标 `t` 现在在哪里：我方第 `p` 个及以后的随从右移一格 -/
def Target.shift (p : Nat) : Target → Target
  | .minion .friendly j => .minion .friendly (if p ≤ j then j + 1 else j)
  | t => t

/-- 战吼的目标是否合法：没有战吼时不能指定目标 -/
def Effect.battlecryOk (b : Option Effect) (s : State) (t : Option Target) : Bool :=
  match b with
  | none => t.isNone
  | some e => e.targetOk true s t

/-- 连击是否生效：这回合之前已经打出过牌 -/
def Player.comboActive (p : Player) : Bool := p.cardsPlayed != 0

/-- 这张牌实际按哪一种打出（`choice`：抉择牌选第二种） -/
def State.kindOf (s : State) (c : Card) (choice : Bool) : CardKind :=
  c.kind.select s.me.comboActive choice

/-- 不看发现时，这张牌能否以目标 `t` 打出：法力够（算上光环）、只有抉择牌能选第二种、目标合法、
随从有空位、奥秘不重复且不超过 5 个。
随机法术在确定性引擎里不能打出（见 `Random.lean`）；嵌套的连击、抉择牌打不出来。 -/
def State.canPlayAs (s : State) (c : Card) (t : Option Target) (choice : Bool) : Bool :=
  decide (s.me.costOf c ≤ s.me.avail) && (!choice || c.kind.isChoose) &&
    (match s.kindOf c choice with
     | .spell e => e.targetOk false s t
     | .minion spec => decide (s.me.board.length < maxBoard) && Effect.battlecryOk spec.battlecry s t
     | .weapon spec => Effect.battlecryOk spec.battlecry s t
     | .secret x => t.isNone && s.me.canAddSecret x
     | _ => false)

/-- 确定性引擎能否打出这张牌：带发现的牌结果是随机的，交给 `Random.lean` -/
def State.canPlay (s : State) (c : Card) (t : Option Target) (choice : Bool) : Bool :=
  c.discover.isNone && s.canPlayAs c t choice

/-- 过载：下个回合再锁住 `n` 个法力水晶 -/
def State.owe (s : State) (n : Nat) : State := { s with me := { s.me with overload := s.me.overload + n } }

/-- 按 `k` 打出一张名叫 `name`、过载 `ov` 的牌的效果（不检查合法性）：
* 法术：先看对手的反制奥秘；没被反制时，结算「施放法术时」的奥秘和触发器，再加上法术伤害后结算，
  最后结算「施放法术之后」的奥秘和触发器；
* 随从：放到场上第 `p` 个位置，结算战吼（目标按放下之前的站位指定，所以要随之右移），
  然后对手「打出随从之后」的奥秘触发，再由场上原有的随从结算「在你打出一张随从牌之后」的触发器；
* 武器：结算战吼，然后装备（原来的武器这时被摧毁，结算它的亡语）；
* 奥秘：作为法术施放（可能被反制），放进还不能触发的奥秘里。
被反制的法术不会过载，其他情况记下过载。 -/
def State.resolveCard (s : State) (name : String) (k : CardKind) (t : Option Target) (ov p : Nat) : State :=
  match k with
  | .spell e => s.cast fun x => ((e.boost s.me.spellDamage).apply t x).owe ov
  | .minion spec =>
    (((Effect.applyOpt spec.battlecry (t.map (Target.shift p)) (s.summonAt p (Minion.ofSpec name spec))
      ).fireSecretsOn .minionPlayed (some (.minion .friendly p))
      ).fireEventExcept .friendly .played p s.me.board.length).owe ov
  | .weapon spec => ((Effect.applyOpt spec.battlecry t s).equip (Weapon.ofSpec name spec)).owe ov
  | .secret x => s.cast fun y => ({ y with me := { y.me with dormant := y.me.dormant ++ [x] } }).owe ov
  | _ => s

/-- 打出一张牌之后：如果这是本回合的第三张牌，对手「打出三张牌」的奥秘触发 -/
def State.afterPlay (s : State) : State :=
  if s.me.cardsPlayed = 3 then s.fireSecretsOn .thirdCard none else s

/-- 站位是否合法：`some k` 只能用于按随从打出的牌，而且 `k` 小于场上随从数 -/
def State.slotOk (s : State) (k : CardKind) : Option Nat → Bool
  | none => true
  | some j => k.placesMinion && decide (j < s.me.board.length)

/-- 随从放在第几个位置：`some k` 是第 `k` 个，`none` 是最右边 -/
def State.slotPos (s : State) (slot : Option Nat) : Nat := slot.getD s.me.board.length

/-- 打出手牌中第 `idx` 张牌（尚未进行死亡结算）。
合法性按出牌前的局面判断（包括连击是否生效），然后支付费用、结算效果。 -/
def State.play (s : State) (idx : Nat) (t : Option Target) (choice : Bool) (slot : Option Nat) : Option State :=
  match s.me.hand[idx]? with
  | none => none
  | some c =>
    if s.canPlay c t choice && s.slotOk (s.kindOf c choice) slot then
      some (((s.spend idx c).resolveCard c.name (s.kindOf c choice) t c.overload (s.slotPos slot)).afterPlay)
    else none

/-! ## 随从攻击 -/

/-- 每回合最多攻击几次 -/
def Minion.maxAttacks (m : Minion) : Nat := if m.windfury then 2 else 1

/-- 这个随从现在能否发起攻击（`toHero`：目标是不是英雄）。
被冻结、攻击力为 0、本回合的攻击次数用完时不能攻击；
刚上场的随从，冲锋可以攻击任何目标，突袭只能攻击随从，其他的不能攻击。 -/
def Minion.canAttack (m : Minion) (toHero : Bool) : Bool :=
  !m.frozen && m.atk != 0 && decide (m.attacks < m.maxAttacks) &&
    (!m.sick || m.charge || (m.rush && !toHero))

/-- 有没有起作用的嘲讽：潜行的嘲讽随从不算 -/
def Player.hasTaunt (p : Player) : Bool := p.board.any (fun m => m.taunt && !m.stealth)

/-- 我方第 `i` 个随从发起了一次攻击：攻击次数 +1，失去潜行 -/
def State.markAttacked (s : State) (i : Nat) : State :=
  { s with me := { s.me with
      board := updateAt (fun m : Minion => { m with attacks := m.attacks + 1, stealth := false })
        s.me.board i } }

/-- 某一方的第 `i` 个随从在战斗中受到伤害 -/
def State.strikeMinion (s : State) (side : Side) (i n : Nat) (poisonous : Bool) : State :=
  s.modifyPlayer side fun p => { p with board := updateAt (fun m : Minion => m.strike n poisonous) p.board i }

/-- 吸血：`has` 为真时，为某一方的英雄恢复 `n` 点生命值 -/
def State.lifesteal (s : State) (side : Side) (has : Bool) (n : Nat) : State :=
  if has then s.modifyPlayer side fun p => { p with hero := p.hero.heal n } else s

/-- 攻击者能否攻击 `d`（`canAttack toHero`：攻击者自己能不能攻击这一类目标）：
不能攻击潜行随从和免疫的角色；对面有起作用的嘲讽时只能攻击嘲讽随从；只能攻击敌方角色 -/
def State.targetOk (s : State) (canAttack : Bool → Bool) : Target → Bool
  | .hero .enemy => canAttack true && !s.opp.hasTaunt && !s.opp.hero.immune
  | .minion .enemy j =>
    (match s.opp.board[j]? with
     | none => false
     | some e => canAttack false && !e.stealth && !e.immune && (!s.opp.hasTaunt || e.taunt))
  | _ => false

/-- 我方随从 `m` 能否攻击 `d` -/
def State.attackOk (s : State) (m : Minion) (d : Target) : Bool := s.targetOk m.canAttack d

/-- 战斗的伤害部分：我方第 `ai` 个随从 `m` 和 `d` 互相造成伤害，再结算吸血 -/
def State.combat (s : State) (m : Minion) (ai : Nat) : Target → State
  | .minion .enemy j =>
    (match s.opp.board[j]? with
     | none => s
     | some e₀ =>
       let e := s.opp.boosted j e₀
       ((((s.strikeMinion .enemy j m.atk m.poisonous).strikeMinion .friendly ai e.atk e.poisonous
         ).lifesteal .friendly m.lifesteal (e.damageDealt m.atk)
         ).lifesteal .enemy e.lifesteal (m.damageDealt e.atk)))
  | _ => (s.dealDamage (.hero .enemy) m.atk).lifesteal .friendly m.lifesteal m.atk

/-- 攻击的结算：标记攻击者；对手的奥秘触发（可能改变攻击目标），结算由此引起的受伤等触发器；
攻击者还活着时，结算它的攻击触发器，然后（目标也还活着时）战斗。
战斗用的是这时攻击者的属性，算上光环（`m` 只在找不到攻击者时备用，实际不会发生）。 -/
def State.doAttack (s : State) (m : Minion) (ai : Nat) (d : Target) : State :=
  let r := (s.markAttacked ai).attackSecrets (.minion .friendly ai) d true
  let s₁ := r.1.firePending
  if (Target.minion .friendly ai).alive s₁ then
    let s₂ := s₁.fireAt .friendly .attacks ai
    if r.2.alive s₂ then s₂.combat (s₂.me.boosted ai ((s₂.me.board[ai]?).getD m)) ai r.2 else s₂
  else s₁

/-- 我方第 `ai` 个随从攻击 `d`（尚未进行死亡结算）。能不能攻击按算上光环的攻击力判断。 -/
def State.attack (s : State) (ai : Nat) (d : Target) : Option State :=
  match s.me.board[ai]? with
  | none => none
  | some m => if s.attackOk (s.me.boosted ai m) d then some (s.doAttack m ai d) else none

/-! ## 英雄攻击 -/

/-- 武器的一个属性（没有武器时为假） -/
def Player.weaponHas (p : Player) (f : Weapon → Bool) : Bool := (p.weapon.map f).getD false

/-- 英雄的攻击力：本回合获得的攻击力加上武器的攻击力 -/
def Player.heroAtk (p : Player) : Nat := p.hero.tempAtk + (p.weapon.map Weapon.atk).getD 0

/-- 英雄每回合最多攻击几次：装备风怒武器时两次 -/
def Player.heroMaxAttacks (p : Player) : Nat := if p.weaponHas Weapon.windfury then 2 else 1

/-- 英雄现在能否发起攻击：没被冻结、攻击力不为 0、本回合的攻击次数没用完 -/
def Player.heroCanAttack (p : Player) : Bool :=
  !p.hero.frozen && p.heroAtk != 0 && decide (p.heroAttacks < p.heroMaxAttacks)

/-- 英雄攻击的伤害部分：英雄和 `d` 互相造成伤害，再结算吸血 -/
def State.heroCombat (s : State) : Target → State
  | .minion .enemy j =>
    (match s.opp.board[j]? with
     | none => s
     | some e₀ =>
       let e := s.opp.boosted j e₀
       let a := s.me.heroAtk
       let taken := if s.me.weaponHas Weapon.immuneAttacking || s.me.hero.immune then 0 else e.atk
       ((((s.strikeMinion .enemy j a (s.me.weaponHas Weapon.poisonous)).dealDamage (.hero .friendly) taken
         ).lifesteal .friendly (s.me.weaponHas Weapon.lifesteal) (e.damageDealt a)
         ).lifesteal .enemy e.lifesteal taken))
  | _ => (s.dealDamage (.hero .enemy) s.me.heroAtk).lifesteal .friendly
      (s.me.weaponHas Weapon.lifesteal) s.me.heroAtk

/-- 英雄攻击之后，武器失去 1 点耐久度；耗尽时被摧毁（结算它的亡语） -/
def State.wearWeapon (s : State) : State :=
  match s.me.weapon with
  | some w =>
    if w.durability ≤ 1 then s.destroyWeapon
    else { s with me := { s.me with weapon := some { w with durability := w.durability - 1 } } }
  | none => s

def State.markHeroAttacked (s : State) : State :=
  { s with me := { s.me with heroAttacks := s.me.heroAttacks + 1 } }

/-- 我方英雄能否攻击 `d` -/
def State.heroAttackOk (s : State) (d : Target) : Bool := s.targetOk (fun _ => s.me.heroCanAttack) d

/-- 英雄攻击的结算：对手的奥秘触发（可能改变攻击目标）；英雄和目标都还活着时，
战斗，武器失去耐久度，然后结算「在你的英雄攻击之后」的触发器 -/
def State.doHeroAttack (s : State) (d : Target) : State :=
  let r := s.attackSecrets (.hero .friendly) d false
  let s₁ := r.1.firePending
  if (Target.hero .friendly).alive s₁ && r.2.alive s₁ then
    ((s₁.heroCombat r.2).wearWeapon).fireEvent .friendly .heroAttacks
  else s₁

/-- 我方英雄攻击 `d`（尚未进行死亡结算） -/
def State.heroAttack (s : State) (d : Target) : Option State :=
  if s.heroAttackOk d then some (s.markHeroAttacked.doHeroAttack d) else none

/-! ## 英雄技能 -/

/-- 英雄技能能否以目标 `t` 使用：本回合没用过、法力够、目标合法 -/
def State.heroPowerOk (s : State) (hp : HeroPower) (t : Option Target) : Bool :=
  !s.me.heroPowerUsed && decide (hp.cost ≤ s.me.avail) &&
    (match hp.effect with
     | some e => e.targetOk false s t
     | none => t.isNone)

/-- 使用英雄技能（不检查合法性）：支付法力，装备武器（如果有），结算效果（如果有） -/
def State.useHeroPower (s : State) (hp : HeroPower) (t : Option Target) : State :=
  let s₁ := { s with me := { s.me.pay hp.cost with heroPowerUsed := true } }
  Effect.applyOpt hp.effect t (match hp.equip with
    | some w => s₁.equip w
    | none => s₁)

/-- 使用英雄技能（尚未进行死亡结算） -/
def State.heroPower (s : State) (t : Option Target) : Option State :=
  match s.me.heroPower with
  | none => none
  | some hp => if s.heroPowerOk hp t then some (s.useHeroPower hp t) else none

/-! ## 一步与多步 -/

/-- 动作是否「形式良好」：引用的手牌、随从、目标都真实存在 -/
def State.wellFormed (s : State) : Action → Bool
  | .play i t _ _ => decide (i < s.me.hand.length) &&
      (match t with
       | none => true
       | some t => t.valid s)
  | .attack i d => decide (i < s.me.board.length) && d.valid s
  | .heroAttack d => d.valid s
  | .heroPower t =>
      (match t with
       | none => true
       | some t => t.valid s)

def State.stepCore (s : State) : Action → Option State
  | .play i t c sl => s.play i t c sl
  | .attack i d => s.attack i d
  | .heroAttack d => s.heroAttack d
  | .heroPower t => s.heroPower t

/-- 执行一个动作：游戏已结束或动作不合法时返回 `none`；否则结算，再结算触发器和死亡 -/
def State.step (s : State) (a : Action) : Option State :=
  if s.gameOver || !s.wellFormed a then none
  else (s.stepCore a).map State.settle

/-- 依次执行一串动作；任何一步不合法则整体为 `none` -/
def State.run (s : State) : List Action → Option State
  | [] => some s
  | a :: as =>
    match s.step a with
    | some s' => s'.run as
    | none => none

/-- 结束回合时先发生的事：结算「在你的回合结束时」的触发器。游戏已经结束时什么也不做。 -/
def State.finishTurn (s : State) : State :=
  if s.gameOver then s else (s.fireEvent .friendly .endOfTurn).settle

/-- 当前玩家获胜：对手已经死了，或者结束回合时的触发器打死了对手（自己都没死） -/
def State.wins (s : State) : Bool := s.finishTurn.won

/-- 这串动作合法，并且执行完之后（算上回合结束时的触发器）当前玩家获胜：这是一个斩杀 -/
def State.isLethal (s : State) (as : List Action) : Bool :=
  match s.run as with
  | some s' => s'.wins
  | none => false

/-! ## 回合切换 -/

/-- 结束回合：这回合没有攻击过的随从和英雄解除冻结（攻击之后才被冻结的，要再等一个回合） -/
def Player.endTurn (p : Player) : Player :=
  { p with
      board := p.board.map fun m => if m.attacks = 0 then { m with frozen := false } else m
      hero := if p.heroAttacks = 0 then { p.hero with frozen := false } else p.hero }

/-- 回合开始：法力上限 +1（最多 10），回满法力，再锁住上回合过载的法力水晶；
随从解除召唤失调，英雄技能可以再用，抽一张牌。过载超过法力上限的部分不会留到之后的回合。 -/
def Player.startTurn (p : Player) : Player :=
  ({ p with
      maxMana := min (p.maxMana + 1) maxManaCap,
      mana := min (p.maxMana + 1) maxManaCap - p.overload,
      overload := 0,
      locked := p.overload,
      board := p.board.map (fun m : Minion => { m with sick := false, attacks := 0 }),
      heroAttacks := 0,
      heroPowerUsed := false,
      cardsPlayed := 0 }).drawOne

/-- 本回合的临时攻击力、免疫和临时的法力水晶失效 -/
def Player.clearTemp (p : Player) : Player :=
  { p with
      bonus := 0
      board := p.board.map fun m => { m with atk := m.atk - m.tempAtk, tempAtk := 0, immune := false }
      hero := { p.hero with tempAtk := 0, immune := false } }

/-- 回合结束时，这回合打出的奥秘生效 -/
def Player.armSecrets (p : Player) : Player := { p with secrets := p.secrets ++ p.dormant, dormant := [] }

/-- 回合开始时，自己的奥秘在自己的回合不触发（所以寒冰屏障挡不住自己回合的疲劳伤害） -/
def Player.disarmSecrets (p : Player) : Player := { p with secrets := [], dormant := p.secrets ++ p.dormant }

/-- 结束回合：结算回合结束时的触发器，临时攻击力和免疫失效，这回合打出的奥秘生效，
然后交换双方，新的当前玩家开始回合 -/
def State.endTurn (s : State) : State :=
  let s' := s.finishTurn
  { me := s'.opp.clearTemp.disarmSecrets.startTurn, opp := s'.me.clearTemp.endTurn.armSecrets }

end Hearthstone
