/-!
# 游戏王：基本数据结构

和炉石那边一样，一个回合被建模成一个**状态机**：

* `State`：某一时刻的完整局面；
* `Action`：回合玩家能做的一个动作（通常召唤、盖放、发动魔法、改变表示形式、进入下一阶段、攻击）；
* `State.step`（见 `Rules.lean`）：执行一个动作，得到新局面，非法动作返回 `none`。

`State` 从**回合玩家**的视角来写：`me` 是回合玩家，`opp` 是对手。

## 这一阶段建模了什么

只建模回合玩家的**一个回合**，从主要阶段 1 开始，经过战斗阶段，到主要阶段 2；
**对手不能响应**：没有连锁、陷阱、手坑，也没有诱发效果。这和炉石那边一开始的做法一样：
先把「我这回合能不能斩杀」这类单人问题做严格，再逐步加入双方互动。

规则（见 `Rules.lean`）：

* 通常召唤和盖放（每回合一次；5～6 星要解放 1 只，7 星以上要解放 2 只）；
* 改变表示形式和反转召唤（每只怪兽每回合一次；这回合召唤、盖放的怪兽和攻击过的怪兽不行）；
* 发动魔法卡（通常魔法只能在主要阶段发动，速攻魔法在战斗阶段也能发动）；
* 战斗：攻击表示的怪兽攻击对方怪兽或直接攻击，攻击里侧守备表示的怪兽时先把它翻开，
  按攻击力和攻击力（或守备力）计算战斗伤害、破坏怪兽；
* 先攻玩家的第一个回合不能进行战斗阶段；
* 一方的基本分（LP）变成 0 就输了。

卡牌：通常怪兽、只有贯穿 / 直接攻击 / 两次攻击这几种能力的效果怪兽，
以及效果能用 `Effect` 精确表示的魔法卡（见 `RealCards.lean`）。

## 简化（和真实游戏的差别）

* 怪兽区只记录怪兽的顺序，不记录在第几格（这一阶段没有和格子、纵列有关的效果）；
  魔法与陷阱区不建模：魔法卡发动后直接送去墓地（这一阶段没有永续魔法、装备魔法和盖放）。
* 「死者苏生」特殊召唤的怪兽总是攻击表示。
* 局面是公开信息：里侧表示的怪兽、对手的手牌和双方卡组的顺序都写在局面里。
-/

namespace YuGiOh

/-- 怪兽区最多 5 只怪兽（不考虑额外怪兽区） -/
def maxMonsters : Nat := 5

/-- 哪一方：回合玩家（`mine`）或对手（`opp`） -/
inductive Side where
  | mine
  | opp
  deriving Repr, DecidableEq

def Side.other : Side → Side
  | .mine => .opp
  | .opp => .mine

/-- 怪兽卡的数值和能力 -/
structure MonsterSpec where
  /-- 等级 -/
  level : Nat
  /-- 攻击力（原本攻击力） -/
  atk : Nat
  /-- 守备力 -/
  dfn : Nat
  /-- 贯穿：攻击守备表示怪兽时，攻击力超过守备力的数值给与对方战斗伤害 -/
  piercing : Bool := false
  /-- 可以直接攻击（即使对方场上有怪兽） -/
  directAttack : Bool := false
  /-- 每次战斗阶段可以攻击两次 -/
  doubleAttack : Bool := false
  deriving Repr, DecidableEq

/--
魔法卡的效果：一个很小的领域专用语言。和炉石那边一样，效果是**数据**，
它的含义只由 `Rules.lean` 里的 `State.resolve` 给出。
-/
inductive Effect where
  /-- 自己从卡组抽 `n` 张（卡组不足 `n` 张时不能发动）。强欲之壶 -/
  | draw (n : Nat)
  /-- 自己基本分回复 `n`。红色药剂 -/
  | gainLP (n : Nat)
  /-- 给与对方 `toOpp` 伤害，给与自己 `toMe` 伤害。火球（500, 0）、火炎地狱（1000, 500） -/
  | damage (toOpp toMe : Nat)
  /-- 破坏自己场上（`mine`）和 / 或对方场上（`opp`）的全部怪兽。黑洞、雷击。
  范围内没有怪兽时不能发动。 -/
  | destroyMonsters (mine opp : Bool)
  /-- 以场上 1 只表侧表示怪兽为对象，攻击力上升 `n` 直到回合结束。突进 -/
  | pump (n : Nat)
  /-- 以场上 1 只表侧表示怪兽为对象，变成里侧守备表示。月之书 -/
  | toFaceDown
  /-- 以对方场上 1 只守备表示怪兽为对象，变成攻击表示（里侧的翻成表侧）。 -/
  | toAttack
  /-- 以双方墓地 1 只怪兽为对象，在自己场上特殊召唤（攻击表示）。死者苏生 -/
  | reborn
  deriving Repr, DecidableEq

/-- 卡的种类 -/
inductive CardKind where
  /-- 怪兽卡 -/
  | monster (spec : MonsterSpec)
  /-- 魔法卡：`quick` 为真是速攻魔法，否则是通常魔法 -/
  | spell (quick : Bool) (effect : Effect)
  deriving Repr, DecidableEq

/-- 一张卡（在手卡、卡组或墓地里） -/
structure Card where
  name : String
  kind : CardKind
  deriving Repr, DecidableEq

/-- 表示形式 -/
inductive Position where
  /-- 表侧攻击表示 -/
  | attack
  /-- 表侧守备表示 -/
  | defense
  /-- 里侧守备表示 -/
  | faceDown
  deriving Repr, DecidableEq

/-- 场上的一只怪兽 -/
structure Monster where
  name : String
  spec : MonsterSpec
  pos : Position := .attack
  /-- 直到回合结束的攻击力上升（突进） -/
  atkBonus : Nat := 0
  /-- 这回合已经宣言攻击的次数 -/
  attacks : Nat := 0
  /-- 这回合召唤、盖放或特殊召唤的：不能手动改变表示形式 -/
  summoned : Bool := false
  /-- 这回合已经手动改变过表示形式（包括反转召唤） -/
  posChanged : Bool := false
  /-- 这只怪兽的持有者是控制者的对手（比如用死者苏生从对方墓地特殊召唤的）。
  离场时回到持有者的墓地。 -/
  foreign : Bool := false
  deriving Repr, DecidableEq

/-- 一名玩家 -/
structure Player where
  /-- 基本分 -/
  lp : Nat := 8000
  hand : List Card := []
  /-- 卡组，从上往下（抽卡从列表开头抽） -/
  deck : List Card := []
  /-- 怪兽区，从左往右 -/
  monsters : List Monster := []
  /-- 墓地，按送去的顺序 -/
  grave : List Card := []
  /-- 这回合已经通常召唤或盖放过 -/
  normalSummoned : Bool := false
  deriving Repr, DecidableEq

/-- 回合中的阶段。抽卡阶段和准备阶段这一阶段没有可做的选择，从主要阶段 1 开始。 -/
inductive Phase where
  | main1
  | battle
  | main2
  deriving Repr, DecidableEq

/-- 一个局面 -/
structure State where
  me : Player
  opp : Player
  phase : Phase := .main1
  /-- 这是先攻玩家的第一个回合：不能进行战斗阶段 -/
  firstTurn : Bool := false
  deriving Repr, DecidableEq

/-- 效果的对象 -/
inductive Target where
  /-- `side` 一方怪兽区的第 `idx` 只怪兽（从 0 开始） -/
  | monster (side : Side) (idx : Nat)
  /-- `side` 一方墓地的第 `idx` 张卡 -/
  | grave (side : Side) (idx : Nat)
  deriving Repr, DecidableEq

/-- 回合玩家的一个动作 -/
inductive Action where
  /-- 通常召唤第 `idx` 张手卡，解放自己怪兽区的 `tributes` 这几只怪兽（编号从小到大） -/
  | summon (idx : Nat) (tributes : List Nat)
  /-- 把第 `idx` 张手卡里侧守备表示盖放，解放 `tributes` -/
  | set (idx : Nat) (tributes : List Nat)
  /-- 发动第 `idx` 张手卡（魔法卡），对象是 `target` -/
  | activate (idx : Nat) (target : Option Target)
  /-- 改变自己第 `idx` 只怪兽的表示形式（里侧守备表示的是反转召唤） -/
  | changePosition (idx : Nat)
  /-- 从主要阶段 1 进入战斗阶段 -/
  | toBattle
  /-- 结束战斗阶段，进入主要阶段 2 -/
  | toMain2
  /-- 自己第 `idx` 只怪兽攻击对方第 `target` 只怪兽；`none` 是直接攻击 -/
  | attack (idx : Nat) (target : Option Nat)
  deriving Repr, DecidableEq

/-! ## 小工具 -/

def State.player (s : State) : Side → Player
  | .mine => s.me
  | .opp => s.opp

def State.modifyPlayer (s : State) (side : Side) (f : Player → Player) : State :=
  match side with
  | .mine => { s with me := f s.me }
  | .opp => { s with opp := f s.opp }

/-- 把列表第 `i` 个元素换成 `f` 作用后的结果（越界时不变） -/
def updateAt {α : Type} (f : α → α) : List α → Nat → List α
  | [], _ => []
  | x :: xs, 0 => f x :: xs
  | x :: xs, n + 1 => x :: updateAt f xs n

/-- 列表里编号在 `idxs` 中的元素（`base` 是第一个元素的编号） -/
def pickIdxs {α : Type} (idxs : List Nat) : List α → (base : Nat := 0) → List α
  | [], _ => []
  | x :: xs, i => if i ∈ idxs then x :: pickIdxs idxs xs (i + 1) else pickIdxs idxs xs (i + 1)

/-- 去掉编号在 `idxs` 中的元素后剩下的列表 -/
def dropIdxs {α : Type} (idxs : List Nat) : List α → (base : Nat := 0) → List α
  | [], _ => []
  | x :: xs, i => if i ∈ idxs then dropIdxs idxs xs (i + 1) else x :: dropIdxs idxs xs (i + 1)

/-- 严格递增 -/
def strictlyIncreasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a < b && strictlyIncreasing (b :: rest)

/-- 通常召唤这只怪兽要解放几只：4 星以下 0 只，5～6 星 1 只，7 星以上 2 只 -/
def tributesFor (level : Nat) : Nat :=
  if level ≤ 4 then 0 else if level ≤ 6 then 1 else 2

def MonsterSpec.maxAttacks (m : MonsterSpec) : Nat := if m.doubleAttack then 2 else 1

/-- 现在的攻击力 -/
def Monster.atk (m : Monster) : Nat := m.spec.atk + m.atkBonus

def Monster.dfn (m : Monster) : Nat := m.spec.dfn

/-- 离场时变成的卡 -/
def Monster.toCard (m : Monster) : Card := { name := m.name, kind := .monster m.spec }

/-- 从卡摆出一只怪兽（摆残局用；不是这回合召唤的） -/
def Card.toMonster (c : Card) (pos : Position := .attack) : Monster :=
  match c.kind with
  | .monster spec => { name := c.name, spec, pos }
  | .spell _ _ => { name := c.name, spec := { level := 0, atk := 0, dfn := 0 }, pos }

def Card.isMonster (c : Card) : Bool :=
  match c.kind with
  | .monster _ => true
  | .spell _ _ => false

def Player.lost (p : Player) : Bool := p.lp == 0

/-- 有一方的基本分已经是 0，决斗结束 -/
def State.gameOver (s : State) : Bool := s.me.lost || s.opp.lost

/-- 回合玩家赢了：对手的基本分是 0，自己的不是 -/
def State.wins (s : State) : Bool := s.opp.lost && !s.me.lost

def State.isMain (s : State) : Bool := s.phase == .main1 || s.phase == .main2

end YuGiOh
