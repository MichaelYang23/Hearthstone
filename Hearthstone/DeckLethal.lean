import Hearthstone.Deck
import Hearthstone.TurnBound
import Hearthstone.RealCards

/-!
# 组牌与斩杀：这套牌第 `t` 回合有斩杀的概率

`Deck.lean` 回答「多大概率摸到想要的牌」，`TurnBound.lean` 回答「这手牌这回合有没有斩杀」。
这里把两者接起来：**第 `t` 回合开始时（抽完这回合的牌），手里的牌能不能在这回合斩杀对手**，
它的精确概率是多少；换牌也按这个目标取最优。

模型：
* 一套牌按类计数（`Deck.Counts`）。每一类是一张具体的牌（`some c`），或者是「和斩杀无关的牌」（`none`），
  后者不放进手牌（所以算出来的是「只靠关键牌斩杀」的概率）；
* 第 `t` 回合我方有 `min t 10` 个法力水晶，后手手里还有一张幸运币；
* 场面、双方英雄、英雄技能、对手的生命值（「斩杀线」）由场景给出（`Scenario.base`），
  不考虑之前的回合在场上留下了什么。适合分析「直伤」「一回合组合技」这类从手牌打出的斩杀。

主要结论：
* `Scenario.goal_iff`：判定程序 `goal` 恰好是「存在斩杀序列」（由搜索器的可靠性和完备性）；
* `Scenario.lethalProbWith_eq`：先把每一种关键牌组合有没有斩杀算好放进表里，再查表算概率，结果不变；
* `Scenario.keep_le_best`：最优换牌不劣于不换牌。

抽牌、起手、换牌的规则见 `Deck.lean`（先手起手 3 张、后手 4 张，之后每回合开始抽一张，
所以第 `t` 回合先手见过 `3 + t` 张牌、后手见过 `4 + t` 张）。
-/

namespace Hearthstone.DeckLethal

open Hearthstone Hearthstone.Deck Hearthstone.RealCards

/-- 幸运币：后手在第一回合之前得到（0 费，在本回合中获得一个法力水晶）。
它不是可收藏卡牌，不在数据快照里；效果和可收藏的伪造的幸运币相同
（[The Coin](https://hearthstone.wiki.gg/wiki/The_Coin)）。 -/
def theCoin : Card := { counterfeitCoin with name := "幸运币" }

/-- 一套牌：第 `i` 类牌是 `kinds[i]`（`none` 表示和斩杀无关的牌），有 `counts[i]` 张 -/
structure Build where
  kinds : List (Option Card)
  counts : Counts

/-- 手牌（按类计数）里的关键牌：第 `i` 类有 `n` 张就放 `n` 张，无关的牌不放 -/
def cardsOf : List (Option Card) → Counts → List Card
  | some c :: ks, n :: ns => List.replicate n c ++ cardsOf ks ns
  | none :: ks, _ :: ns => cardsOf ks ns
  | _, _ => []

/-- 只保留关键牌的计数（无关的牌记作 0） -/
def keyPart : List (Option Card) → Counts → Counts
  | some _ :: ks, n :: ns => n :: keyPart ks ns
  | none :: ks, _ :: ns => 0 :: keyPart ks ns
  | _, _ => []

theorem cardsOf_keyPart : ∀ (ks : List (Option Card)) (hand : Counts),
    cardsOf ks (keyPart ks hand) = cardsOf ks hand
  | some _ :: ks, _ :: ns => by simp [keyPart, cardsOf, cardsOf_keyPart ks ns]
  | none :: ks, _ :: ns => by simp [keyPart, cardsOf, cardsOf_keyPart ks ns]
  | [], _ => rfl
  | some _ :: _, [] => rfl
  | none :: _, [] => rfl

/-- 所有可能的关键牌组合：每类关键牌 0 张到 `counts[i]` 张，无关的牌记作 0 -/
def keyHands : List (Option Card) → Counts → List Counts
  | some _ :: ks, n :: ns => (List.range (n + 1)).flatMap fun a => (keyHands ks ns).map (a :: ·)
  | none :: ks, _ :: ns => (keyHands ks ns).map (0 :: ·)
  | _, _ => [[]]

/-- 斩杀的场景：一套牌，以及除了手牌和法力以外的局面 -/
structure Scenario where
  build : Build
  base : State

namespace Scenario

/-- 第 `t` 回合的局面：`min t 10` 个法力水晶，手牌是抽到的关键牌（后手再加一张幸运币） -/
def turnState (sc : Scenario) (first : Bool) (t : Nat) (hand : Counts) : State :=
  { sc.base with
    me := { sc.base.me with
      mana := min t 10, maxMana := min t 10
      hand := cardsOf sc.build.kinds hand ++ (if first then [] else [theCoin]) } }

/-- 这手牌第 `t` 回合有没有斩杀（`hasLethal`：搜索深度取回合内动作数的上界） -/
def goal (sc : Scenario) (first : Bool) (t : Nat) (hand : Counts) : Bool :=
  (sc.turnState first t hand).hasLethal

/-- `goal` 恰好判定「这回合存在斩杀序列」 -/
theorem goal_iff (sc : Scenario) (first : Bool) (t : Nat) (hand : Counts) :
    sc.goal first t hand = true ↔ ∃ as, (sc.turnState first t hand).isLethal as = true :=
  State.hasLethal_iff _

/-- 有没有斩杀只取决于关键牌 -/
theorem goal_keyPart (sc : Scenario) (first : Bool) (t : Nat) (hand : Counts) :
    sc.goal first t (keyPart sc.build.kinds hand) = sc.goal first t hand := by
  simp only [goal, turnState, cardsOf_keyPart]

/-- 第 `t` 回合有斩杀的概率（按这个目标最优换牌） -/
def lethalProb (sc : Scenario) (first : Bool) (t : Nat) : Rat :=
  bestProb sc.build.counts first (byTurn t (sc.goal first t))

/-- 第 `t` 回合有斩杀的概率（不换牌） -/
def lethalProbKeep (sc : Scenario) (first : Bool) (t : Nat) : Rat :=
  keepProb sc.build.counts first (byTurn t (sc.goal first t))

/-- 最优换牌不劣于不换牌 -/
theorem keep_le_best (sc : Scenario) (first : Bool) (t : Nat) :
    sc.lethalProbKeep first t ≤ sc.lethalProb first t :=
  keepProb_le_bestProb _ _ _

/-! ## 查表

同一种关键牌组合会在很多抽牌结果里出现。先把每一种组合有没有斩杀算一次放进表里，之后查表。
表里查不到时就直接搜索，所以只要表是对的，查表就不改变结果。 -/

/-- 斩杀表：每一种关键牌组合，和它有没有斩杀 -/
abbrev Table := List (Counts × Bool)

/-- 所有关键牌组合的斩杀表 -/
def table (sc : Scenario) (first : Bool) (t : Nat) : Table :=
  (keyHands sc.build.kinds sc.build.counts).map fun h => (h, sc.goal first t h)

/-- 查表：按关键牌组合找；找不到就直接搜索 -/
def lookupGoal (sc : Scenario) (first : Bool) (t : Nat) (tbl : Table) (hand : Counts) : Bool :=
  match tbl.find? (fun p => p.1 == keyPart sc.build.kinds hand) with
  | some p => p.2
  | none => sc.goal first t hand

/-- 表里的每一项都对，查表就等于直接搜索 -/
theorem lookupGoal_eq (sc : Scenario) (first : Bool) (t : Nat) (tbl : Table)
    (htbl : ∀ p ∈ tbl, sc.goal first t p.1 = p.2) :
    sc.lookupGoal first t tbl = sc.goal first t := by
  funext hand
  unfold lookupGoal
  split
  · rename_i p hp
    have hmem := List.mem_of_find?_eq_some hp
    have hkey : p.1 = keyPart sc.build.kinds hand := by
      simpa using List.find?_some hp
    rw [← htbl p hmem, hkey, goal_keyPart]
  · rfl

/-- `table` 的每一项都对（它就是这样定义的） -/
theorem table_ok (sc : Scenario) (first : Bool) (t : Nat) :
    ∀ p ∈ sc.table first t, sc.goal first t p.1 = p.2 := by
  intro p hp
  obtain ⟨h, -, rfl⟩ := List.mem_map.mp hp
  rfl

/-- 用斩杀表和查表的换牌算法（`bestProbFast`）算第 `t` 回合有斩杀的概率 -/
def lethalProbFast (sc : Scenario) (first : Bool) (t : Nat) : Rat :=
  bestProbFast sc.build.counts first (byTurn t (sc.lookupGoal first t (sc.table first t)))

theorem lethalProbFast_eq (sc : Scenario) (first : Bool) (t : Nat) :
    sc.lethalProbFast first t = sc.lethalProb first t := by
  rw [lethalProbFast, lookupGoal_eq _ _ _ _ (table_ok sc first t), bestProbFast_eq]
  rfl

def lethalProbKeepFast (sc : Scenario) (first : Bool) (t : Nat) : Rat :=
  strategyProbFast sc.build.counts first (byTurn t (sc.lookupGoal first t (sc.table first t)))
    (fun hand => hand.map fun _ => 0)

theorem lethalProbKeepFast_eq (sc : Scenario) (first : Bool) (t : Nat) :
    sc.lethalProbKeepFast first t = sc.lethalProbKeep first t := by
  rw [lethalProbKeepFast, lookupGoal_eq _ _ _ _ (table_ok sc first t), strategyProbFast_eq]
  rfl

end Scenario

/-! ## 例子一：火车王加两张冷血

对手 14 血，双方场上都没有随从。潜行者的套牌里有 1 张火车王里诺艾（5 费 6/2 冲锋，
战吼：为你的对手召唤两条 1/1 的雏龙）、2 张冷血（1 费，使一个随从获得 +2 攻击力；连击：改为 +4），
其余 27 张和斩杀无关；英雄技能是匕首精通（2 费，装备一把 1/2 的匕首）。

火车王加两张冷血一共 7 费：火车王先打出，两张冷血都有连击，6 + 4 + 4 = 14。
匕首只有 1 点攻击力，替代不了一张冷血。所以只有「三张都在手里」才能斩杀（`rogue_table_7`），
先手最早第 7 回合，后手有幸运币，第 6 回合就够了。

不换牌时，先手第 7 回合和后手第 6 回合见过的牌一样多（3 + 7 = 4 + 6 = 10 张），
十张里三张关键牌都在的概率都是 `C(27, 7) / C(30, 10) = 6/203`（约 3.0%）。
按这个目标最优换牌（只留火车王和冷血），先手升到约 5.3%，后手升到约 6.4%。
-/

def rogue : Scenario where
  build := { kinds := [some leeroyJenkins, some coldBlood, none], counts := [1, 2, 27] }
  base := { me := { heroPower := some HeroPowers.daggerMastery }, opp := { hero := { hp := 14 } } }

/-- 第 7 回合（先手）只有「火车王 + 两张冷血」这一种关键牌组合能斩杀 -/
theorem rogue_table_7 : (rogue.table true 7).filter (·.2) = [([1, 2, 0], true)] := by decide +kernel

/-- 先手第 6 回合：法力不够，概率是 0 -/
theorem rogue_first_6 : rogue.lethalProb true 6 = 0 := by
  rw [← Scenario.lethalProbFast_eq]; decide +kernel

theorem rogue_first_7 : rogue.lethalProb true 7 = 31207 / 593775 := by
  rw [← Scenario.lethalProbFast_eq]; decide +kernel

/-- 后手有幸运币，第 6 回合就可以 -/
theorem rogue_second_6 : rogue.lethalProb false 6 = 8469 / 131950 := by
  rw [← Scenario.lethalProbFast_eq]; decide +kernel

theorem rogue_second_7 : rogue.lethalProb false 7 = 212187 / 2639000 := by
  rw [← Scenario.lethalProbFast_eq]; decide +kernel

/-- 不换牌：先手第 7 回合和后手第 6 回合都是 6/203 -/
theorem rogue_keep : rogue.lethalProbKeep true 7 = 6 / 203 ∧ rogue.lethalProbKeep false 6 = 6 / 203 := by
  rw [← Scenario.lethalProbKeepFast_eq, ← Scenario.lethalProbKeepFast_eq]; decide +kernel

/-! ## 例子二：第二张寒冰箭，还是炎爆术？

法师的直伤：火球术（4 费 6 点）、寒冰箭（2 费 3 点）、炎爆术（10 费 10 点），英雄技能火焰冲击（2 费 1 点）。
套牌 A 是 2 张火球术 + 2 张寒冰箭，套牌 B 把一张寒冰箭换成炎爆术，其余 26 张都和斩杀无关；先手，双方场上没有随从。

* 对手 12 血时，第 8 回合能斩杀的组合是「两张火球」或「火球 + 两张寒冰箭」（`mageA_table_8`）；
  炎爆术加英雄技能要 12 费，第 10 回合之前都用不上。A 在每个回合都更好：
  第 8 回合约 26.0% 对 17.8%，第 10 回合约 34.9% 对 23.4%。第 8 回合不换牌只有约 18.4%。
* 对手 10 血时，炎爆术第 10 回合自己就够了：第 9 回合 A 更好（约 57.1% 对 44.1%），
  第 10 回合 B 更好（约 62.0% 对 75.2%）。

所以「第二张寒冰箭还是炎爆术」没有统一的答案，取决于斩杀线和想在第几回合斩杀。
-/

def mageA : Scenario where
  build := { kinds := [some fireball, some frostbolt, none], counts := [2, 2, 26] }
  base := { me := { heroPower := some HeroPowers.fireblast }, opp := { hero := { hp := 12 } } }

def mageB : Scenario where
  build := { kinds := [some fireball, some pyroblast, some frostbolt, none], counts := [2, 1, 1, 26] }
  base := { me := { heroPower := some HeroPowers.fireblast }, opp := { hero := { hp := 12 } } }

/-- 对手 10 血的版本 -/
def mageA10 : Scenario := { mageA with base := { mageA.base with opp := { hero := { hp := 10 } } } }
def mageB10 : Scenario := { mageB with base := { mageB.base with opp := { hero := { hp := 10 } } } }

theorem mageA_table_8 :
    (mageA.table true 8).filter (·.2) =
      [([1, 2, 0], true), ([2, 0, 0], true), ([2, 1, 0], true), ([2, 2, 0], true)] := by
  decide +kernel

theorem mageA_first_7 : mageA.lethalProb true 7 = 0 := by
  rw [← Scenario.lethalProbFast_eq]; decide +kernel

theorem mageA_first_8 : mageA.lethalProb true 8 = 1987013 / 7634250 := by
  rw [← Scenario.lethalProbFast_eq]; decide +kernel

theorem mageA_keep_first_8 : mageA.lethalProbKeep true 8 = 671 / 3654 := by
  rw [← Scenario.lethalProbKeepFast_eq]; decide +kernel

theorem mageB_first_8 : mageB.lethalProb true 8 = 9076 / 50895 := by
  rw [← Scenario.lethalProbFast_eq]; decide +kernel

theorem mageA_first_10 : mageA.lethalProb true 10 = 578159 / 1658475 := by
  rw [← Scenario.lethalProbFast_eq]; decide +kernel

theorem mageB_first_10 : mageB.lethalProb true 10 = 11914 / 50895 := by
  rw [← Scenario.lethalProbFast_eq]; decide +kernel

theorem mageA10_first_9 : mageA10.lethalProb true 9 = 5088493 / 8906625 := by
  rw [← Scenario.lethalProbFast_eq]; decide +kernel

theorem mageB10_first_9 : mageB10.lethalProb true 9 = 436139 / 989625 := by
  rw [← Scenario.lethalProbFast_eq]; decide +kernel

theorem mageA10_first_10 : mageA10.lethalProb true 10 = 3311183 / 5343975 := by
  rw [← Scenario.lethalProbFast_eq]; decide +kernel

theorem mageB10_first_10 : mageB10.lethalProb true 10 = 2411873 / 3206385 := by
  rw [← Scenario.lethalProbFast_eq]; decide +kernel

/-- 对手 12 血：A 在第 8、10 回合都更好；对手 10 血：第 9 回合 A 更好，第 10 回合 B 更好 -/
theorem frostbolt_or_pyroblast :
    mageB.lethalProb true 8 < mageA.lethalProb true 8 ∧
    mageB.lethalProb true 10 < mageA.lethalProb true 10 ∧
    mageB10.lethalProb true 9 < mageA10.lethalProb true 9 ∧
    mageA10.lethalProb true 10 < mageB10.lethalProb true 10 := by
  rw [mageA_first_8, mageB_first_8, mageA_first_10, mageB_first_10,
    mageA10_first_9, mageB10_first_9, mageA10_first_10, mageB10_first_10]
  decide +kernel

end Hearthstone.DeckLethal
