import Hearthstone.RealCards
import Hearthstone.Solver
import Hearthstone.TurnBound

/-!
# 斩杀谜题（续）：临时法力、对一组随从的触发器、按条件选目标、种族、消灭、站位

和 `Puzzles.lean` 一样，卡牌都是游戏里的真实卡牌，每道题给出局面、斩杀序列（`by decide` 检查），
以及「怎么打都不行」的结论（`decide +kernel`，由搜索器的完备性保证，不限步数）。

* 谜题二十九：激活（临时的法力水晶）和狂野炎术师（施法后对**所有**随从造成 1 点伤害）；
* 谜题三十到三十二：按条件选目标。「攻击力不超过 3」「攻击力至少 7」「受过伤」「没受过伤」，
  条件看的是算上光环的攻击力，所以光环可以让一个目标变得能选，也可以让它变得不能选；
* 谜题三十三：站位。火舌图腾给相邻的随从加攻击力，放在哪里决定能不能斩杀；
* 谜题三十四：种族。鱼人领军只给鱼人加攻击力；
* 谜题三十五：消灭不是伤害，圣盾挡不住。

站位是动作的一部分：`Action.play i t ch slot`，`slot = some k` 表示放在第 `k` 个随从的左边，
`none` 表示放在最右边。搜索器会试所有站位，所以「怎么打都不行」也包括「怎么摆都不行」。
-/

namespace Hearthstone.Puzzles2

open Hearthstone Hearthstone.RealCards

/-! ## 谜题二十九：激活与狂野炎术师

对手 6 血，场上一个霜狼步兵（2/2 嘲讽）。我方 **0 费**，场上一个可以攻击的冰风雪人（4/5）
和一个刚放下的狂野炎术师（3/2，在你施放一个法术后，对所有随从造成 1 点伤害）；
手牌：激活（0 费，在本回合中获得一个法力水晶）、奥术射击（1 费，造成 2 点伤害）。

0 费本来打不出奥术射击。先打激活：多出一个**临时的**法力水晶，炎术师触发一次，
霜狼步兵剩 1 血；再用奥术射击打脸（6 → 4），炎术师再触发一次，打死霜狼步兵（炎术师自己也死了）。
嘲讽没了，雪人打脸 4 点。用奥术射击直接打霜狼步兵的话，雪人打脸只剩 4 点，不够。
-/

def puzzle29 : State where
  me :=
    { mana := 0, maxMana := 1
      hand := [innervate, arcaneShot]
      board := [chillwindYeti.toMinion, wildPyromancer.toMinion false] }
  opp :=
    { hero := { hp := 6 }
      board := [frostwolfGrunt.toMinion] }

def solution29 : List Action :=
  [ .play 0 none,                    -- 激活：临时 +1 费；炎术师：霜狼步兵 2/1
    .play 0 (some (.hero .enemy)),   -- 奥术射击打脸 6 → 4；炎术师：霜狼步兵死亡
    .attack 0 (.hero .enemy) ]       -- 雪人打脸 4 → 0

theorem puzzle29_lethal : puzzle29.isLethal solution29 = true := by decide

/-- 奥术射击打嘲讽：之后无论怎么打都斩杀不了 -/
theorem puzzle29_shot_taunt_fails :
    ∀ as, puzzle29.isLethal ([.play 0 none, .play 0 (some (.minion .enemy 0))] ++ as) = false :=
  State.no_lethal_after (pre := [.play 0 none, .play 0 (some (.minion .enemy 0))]) (by decide +kernel)

/-- 没有激活就没有斩杀：0 费打不出奥术射击 -/
def puzzle29NoInnervate : State :=
  { puzzle29 with me := { puzzle29.me with hand := [arcaneShot] } }

theorem puzzle29NoInnervate_no_lethal : ∀ as, puzzle29NoInnervate.isLethal as = false :=
  State.no_lethal (by decide +kernel)

/-- 激活给的法力水晶是临时的：打出激活后可用 1 费，回合结束就没了 -/
theorem puzzle29_innervate_temporary :
    (puzzle29.run [.play 0 none]).map (fun s => (s.me.avail, s.endTurn.opp.bonus)) = some (1, 0) := by
  decide

/-! ## 谜题三十：光环让目标不能选

对手 4 血，场上森金持盾卫士（3/5 嘲讽）和它右边的恐狼前锋（2/2，相邻的随从获得 +1 攻击力）。
我方 2 费，场上一个可以攻击的冰风雪人（4/5）；手牌：暗言术：痛（2 费，消灭一个攻击力小于或等于 3 的随从）、
两张月火术（0 费，造成 1 点伤害）。

持盾卫士挨着恐狼前锋，攻击力是 4，暗言术：痛选不了它。先用两张月火术打死恐狼前锋，
持盾卫士的攻击力回到 3，再用暗言术：痛消灭它，雪人打脸。
用暗言术：痛消灭恐狼前锋（它的攻击力是 2）也可以，但这样就没有法力再消灭持盾卫士了。
-/

def puzzle30 : State where
  me :=
    { mana := 2, maxMana := 2
      hand := [shadowWordPain, moonfire, moonfire]
      board := [chillwindYeti.toMinion] }
  opp :=
    { hero := { hp := 4 }
      board := [senjinShieldmasta.toMinion, direWolfAlpha.toMinion] }

def solution30 : List Action :=
  [ .play 1 (some (.minion .enemy 1)),   -- 月火术打恐狼前锋 2/1
    .play 1 (some (.minion .enemy 1)),   -- 月火术打死恐狼前锋
    .play 0 (some (.minion .enemy 0)),   -- 暗言术：痛消灭持盾卫士（攻击力回到 3）
    .attack 0 (.hero .enemy) ]           -- 雪人打脸 4 → 0

theorem puzzle30_lethal : puzzle30.isLethal solution30 = true := by decide

/-- 一开始暗言术：痛选不了持盾卫士：光环让它的攻击力变成 4 -/
theorem puzzle30_pain_blocked : puzzle30.step (.play 0 (some (.minion .enemy 0))) = none := by decide

/-- 用暗言术：痛消灭恐狼前锋：之后无论怎么打都斩杀不了 -/
theorem puzzle30_pain_wolf_fails :
    ∀ as, puzzle30.isLethal ([.play 0 (some (.minion .enemy 1))] ++ as) = false :=
  State.no_lethal_after (pre := [.play 0 (some (.minion .enemy 1))]) (by decide +kernel)

/-! ## 谜题三十一：受伤与没受伤

对手 5 血，场上一个竞技场主宰（6/5 嘲讽）。我方 1 费，场上可以攻击的冰风雪人（4/5）和小精灵（1/1）；
手牌：斩杀（1 费，消灭一个受伤的敌方随从）、背刺（0 费，对一个未受伤的随从造成 2 点伤害）。

竞技场主宰没受过伤，斩杀选不了它；先背刺它（背刺只能选没受伤的随从），它受了伤，
再用斩杀消灭它。顺序反过来就不行。
-/

def puzzle31 : State where
  me :=
    { mana := 1, maxMana := 1
      hand := [execute, backstab]
      board := [chillwindYeti.toMinion, wisp.toMinion] }
  opp :=
    { hero := { hp := 5 }
      board := [lordOfTheArena.toMinion] }

def solution31 : List Action :=
  [ .play 1 (some (.minion .enemy 0)),   -- 背刺：竞技场主宰受伤
    .play 0 (some (.minion .enemy 0)),   -- 斩杀：消灭受伤的竞技场主宰
    .attack 0 (.hero .enemy),            -- 雪人打脸 5 → 1
    .attack 1 (.hero .enemy) ]           -- 小精灵打脸 1 → 0

theorem puzzle31_lethal : puzzle31.isLethal solution31 = true := by decide

/-- 一开始斩杀选不了竞技场主宰：它没受过伤 -/
theorem puzzle31_execute_blocked : puzzle31.step (.play 0 (some (.minion .enemy 0))) = none := by decide

/-- 背刺不能打脸：条件只对随从成立（`Scope.such_hero`） -/
theorem puzzle31_backstab_not_face :
    puzzle31.step (.play 1 (some (.hero .enemy))) = none := by decide

/-- 没有背刺就没有斩杀 -/
def puzzle31NoBackstab : State :=
  { puzzle31 with me := { puzzle31.me with hand := [execute] } }

theorem puzzle31NoBackstab_no_lethal : ∀ as, puzzle31NoBackstab.isLethal as = false :=
  State.no_lethal (by decide +kernel)

/-! ## 谜题三十二：光环让目标能选

对手 7 血，场上恐狼前锋（2/2）和它右边的竞技场主宰（6/5 嘲讽）。我方 3 费，
场上可以攻击的冰风雪人（4/5）和血沼迅猛龙（3/2）；手牌：王牌猎人（3 费 4/2，战吼：消灭一个攻击力大于或等于 7 的随从）。

竞技场主宰本身只有 6 点攻击力，挨着恐狼前锋才有 7。所以要**先**用王牌猎人消灭它，
雪人和迅猛龙打脸 4 + 3 = 7。先用迅猛龙撞死恐狼前锋，竞技场主宰的攻击力回到 6，王牌猎人就选不了它了。
-/

def puzzle32 : State where
  me :=
    { mana := 3, maxMana := 3
      hand := [bigGameHunter]
      board := [chillwindYeti.toMinion, bloodfenRaptor.toMinion] }
  opp :=
    { hero := { hp := 7 }
      board := [direWolfAlpha.toMinion, lordOfTheArena.toMinion] }

def solution32 : List Action :=
  [ .play 0 (some (.minion .enemy 1)),   -- 王牌猎人消灭竞技场主宰（7 攻）
    .attack 0 (.hero .enemy),            -- 雪人打脸 7 → 3
    .attack 1 (.hero .enemy) ]           -- 迅猛龙打脸 3 → 0

theorem puzzle32_lethal : puzzle32.isLethal solution32 = true := by decide

/-- 先用迅猛龙撞死恐狼前锋：之后无论怎么打都斩杀不了 -/
theorem puzzle32_trade_first_fails :
    ∀ as, puzzle32.isLethal ([.attack 1 (.minion .enemy 0)] ++ as) = false :=
  State.no_lethal_after (pre := [.attack 1 (.minion .enemy 0)]) (by decide +kernel)

/-- 没有恐狼前锋，竞技场主宰只有 6 攻，王牌猎人选不了它，也就没有斩杀 -/
def puzzle32NoWolf : State :=
  { puzzle32 with opp := { puzzle32.opp with board := [lordOfTheArena.toMinion] } }

theorem puzzle32NoWolf_no_lethal : ∀ as, puzzle32NoWolf.isLethal as = false :=
  State.no_lethal (by decide +kernel)

/-! ## 谜题三十三：站位

对手 11 血，对手场上没有随从。我方 2 费，场上从左到右是冰风雪人（4/5）和血沼迅猛龙（3/2），
都可以攻击；手牌：火舌图腾（2 费 0/3，相邻的随从获得 +2 攻击力）。

火舌图腾要放在雪人和迅猛龙**中间**（`slot := some 1`，第 1 个随从的左边），两边都加 2：
6 + 5 = 11。放在最右边或最左边，只有一个随从挨着它：4 + 5 或 6 + 3，都是 9。
-/

def puzzle33 : State where
  me :=
    { mana := 2, maxMana := 2
      hand := [flametongueTotem]
      board := [chillwindYeti.toMinion, bloodfenRaptor.toMinion] }
  opp := { hero := { hp := 11 } }

def solution33 : List Action :=
  [ .play 0 none false (some 1),   -- 火舌图腾放在雪人和迅猛龙中间
    .attack 0 (.hero .enemy),      -- 雪人（6 攻）打脸 11 → 5
    .attack 2 (.hero .enemy) ]     -- 迅猛龙（5 攻）打脸 5 → 0

theorem puzzle33_lethal : puzzle33.isLethal solution33 = true := by decide

/-- 放在最右边：之后无论怎么打都斩杀不了 -/
theorem puzzle33_right_fails :
    ∀ as, puzzle33.isLethal ([.play 0 none] ++ as) = false :=
  State.no_lethal_after (pre := [.play 0 none]) (by decide +kernel)

/-- 放在最左边：之后无论怎么打都斩杀不了 -/
theorem puzzle33_left_fails :
    ∀ as, puzzle33.isLethal ([.play 0 none false (some 0)] ++ as) = false :=
  State.no_lethal_after (pre := [.play 0 none false (some 0)]) (by decide +kernel)

/-! ## 谜题三十四：种族

对手 10 血，对手场上没有随从。我方 3 费，场上从左到右是鱼人袭击者（2/1 鱼人）、
淡水鳄（2/3 野兽）、暗鳞先知（1/1 鱼人，你的其他鱼人获得 +1 攻击力），都可以攻击；
手牌：鱼人领军（3 费 3/3 鱼人，你的其他鱼人获得 +2 攻击力）、狼骑兵（3 费 3/1 冲锋）。

打出鱼人领军：鱼人袭击者 2 + 1 + 2 = 5，暗鳞先知 1 + 2 = 3，淡水鳄不是鱼人，还是 2，一共 10。
打狼骑兵只有 3 + 2 + 2 + 1 = 8。
-/

def puzzle34 : State where
  me :=
    { mana := 3, maxMana := 3
      hand := [murlocWarleader, wolfrider]
      board := [murlocRaider.toMinion, riverCrocolisk.toMinion, grimscaleOracle.toMinion] }
  opp := { hero := { hp := 10 } }

def solution34 : List Action :=
  [ .play 0 none,                -- 鱼人领军
    .attack 0 (.hero .enemy),    -- 鱼人袭击者 5
    .attack 1 (.hero .enemy),    -- 淡水鳄 2
    .attack 2 (.hero .enemy) ]   -- 暗鳞先知 3

theorem puzzle34_lethal : puzzle34.isLethal solution34 = true := by decide

/-- 打出鱼人领军之后，四个随从的攻击力（算上光环）：淡水鳄不加，鱼人领军自己只吃暗鳞先知的 +1 -/
theorem puzzle34_attack_values :
    (puzzle34.run [.play 0 none]).map (fun s =>
      (List.range s.me.board.length).filterMap fun i => s.me.board[i]?.map fun m => (s.me.boosted i m).atk) =
      some [5, 2, 3, 4] := by
  decide

/-- 打狼骑兵：之后无论怎么打都斩杀不了 -/
theorem puzzle34_wolfrider_fails :
    ∀ as, puzzle34.isLethal ([.play 1 none] ++ as) = false :=
  State.no_lethal_after (pre := [.play 1 none]) (by decide +kernel)

/-! ## 谜题三十五：消灭不是伤害

对手 3 血，场上一个吵吵机器人（1/2 嘲讽、圣盾）。我方 4 费，场上一个可以攻击的血沼迅猛龙（3/2）；
手牌：刺杀（4 费，消灭一个敌方随从）、奥术射击（1 费，造成 2 点伤害）。

奥术射击打吵吵机器人只能打掉圣盾，迅猛龙还得去撞它。刺杀是**消灭**，不是伤害，圣盾挡不住。
-/

def puzzle35 : State where
  me :=
    { mana := 4, maxMana := 4
      hand := [assassinate, arcaneShot]
      board := [bloodfenRaptor.toMinion] }
  opp :=
    { hero := { hp := 3 }
      board := [annoyOTron.toMinion] }

def solution35 : List Action :=
  [ .play 0 (some (.minion .enemy 0)),   -- 刺杀吵吵机器人
    .attack 0 (.hero .enemy) ]           -- 迅猛龙打脸 3 → 0

theorem puzzle35_lethal : puzzle35.isLethal solution35 = true := by decide

/-- 奥术射击只打掉圣盾：吵吵机器人还是 2 血，圣盾没了 -/
theorem puzzle35_shot_pops_shield :
    (puzzle35.run [.play 1 (some (.minion .enemy 0))]).map
      (fun s => s.opp.board.map fun m => (m.hp, m.divineShield)) = some [(2, false)] := by
  decide

/-- 先用奥术射击打吵吵机器人：之后无论怎么打都斩杀不了 -/
theorem puzzle35_shot_first_fails :
    ∀ as, puzzle35.isLethal ([.play 1 (some (.minion .enemy 0))] ++ as) = false :=
  State.no_lethal_after (pre := [.play 1 (some (.minion .enemy 0))]) (by decide +kernel)

/-! ## 规则细节

**战吼的目标按打出前的位置选。** 场上是小精灵、冰风雪人，把破碎残阳祭司（战吼：使一个友方随从获得 +1/+1）
放在最左边，目标选「第 1 个友方随从」，指的是打出前的第 1 个，也就是雪人；放下之后雪人变成了第 2 个，
引擎会把目标跟着右移（`Target.shift`）。
-/

theorem cleric_target_shift :
    (({ me := { mana := 3, maxMana := 3, hand := [shatteredSunCleric],
                board := [wisp.toMinion, chillwindYeti.toMinion] }, opp := {} } : State).run
      [.play 0 (some (.minion .friendly 1)) false (some 0)]).map
      (fun s => s.me.board.map fun m => (m.atk, m.hp)) = some [(3, 2), (1, 1), (5, 6)] := by
  decide

/-! **两个狂野炎术师。** 施放一个法术，两个炎术师各触发一次，所有随从受到 2 点伤害。
炎术师造成的伤害不是法术，不会再触发炎术师（`State.fireCountAt_area`），所以不会无限循环。
这里两个炎术师都死了，对手的雪人 5 → 3。
-/

theorem two_pyromancers :
    (({ me := { mana := 1, maxMana := 1, hand := [moonfire],
                board := [wildPyromancer.toMinion, wildPyromancer.toMinion] },
        opp := { board := [chillwindYeti.toMinion] } } : State).run [.play 0 (some (.hero .enemy))]).map
      (fun s => (s.me.board.length, s.opp.board.map (·.hp), s.opp.hero.hp)) = some (0, [3], 29) := by
  decide

/-! **被法术打死的炎术师不触发。** 用奥术射击打死自己的狂野炎术师（3/2）：「在你施放一个法术之后」
在法术结算完之后才结算，真实游戏在这之前先进行死亡结算，炎术师已经不在了，对手的雪人不受伤
（[Wild Pyromancer](https://hearthstone.wiki.gg/wiki/Wild_Pyromancer)）。
引擎里生命值为 0 的随从不结算动作类事件的触发器（`State.fireAt`）。
-/

theorem dead_pyromancer_silent :
    (({ me := { mana := 1, maxMana := 1, hand := [arcaneShot], board := [wildPyromancer.toMinion] },
        opp := { board := [chillwindYeti.toMinion] } } : State).run [.play 0 (some (.minion .friendly 0))]).map
      (fun s => (s.me.board.length, s.opp.board.map (·.hp))) = some (0, [5]) := by
  decide

/-! **临时的法力水晶可以超过 10 个。** 10 费时打出激活，这回合可以用 11 费
（2024 年 3 月 11 日的补丁之后如此，见 [Mana](https://hearthstone.wiki.gg/wiki/Mana)）。 -/

theorem innervate_above_ten :
    (({ me := { mana := 10, maxMana := 10, hand := [innervate] }, opp := {} } : State).run
      [.play 0 none]).map (·.me.avail) = some 11 := by
  decide

end Hearthstone.Puzzles2
