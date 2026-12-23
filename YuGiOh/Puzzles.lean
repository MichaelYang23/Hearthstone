import YuGiOh.Zones
import YuGiOh.RealCards
import YuGiOh.PuzzlesHeavy

/-!
# 游戏王：用真实卡牌出的残局

每个残局都是「这回合能不能赢」的问题，卡全部来自 `RealCards.lean`（由真实卡牌数据生成）。
对手可以用盖放的陷阱卡、速攻魔法和手卡里的手坑响应，所以「能赢」的意思是 `State.Wins`：
**无论对手怎么应对**，回合玩家都有办法让对手的基本分变成 0。

结论都用 `decide +kernel` 证明：Lean 的内核把博弈树搜索（`State.hasWin`）完整地算一遍。
搜索的可靠性和完备性都已经证明过（`State.hasWin_iff`），所以

* `p.Wins` 的意思是「有必胜的打法」，
* `¬ p.Wins` 的意思是「**无论回合玩家怎么打，对手都有办法不输**」，不是「我们试过的打法都不行」。

动作里的编号都从 0 开始：`.summon 0 []` 是通常召唤第 0 张手卡、不解放；
`.activate 1 (some (.monster .mine 0))` 是发动第 1 张手卡，对象是自己的第 0 只怪兽；
`.activateSet 0 none` 是发动魔法与陷阱区里的第 0 张卡。注意每用掉一张卡，后面的编号都会往前移一位。
一串动作里双方的动作写在一起：每打开一个响应窗口，双方都要表态，不连锁就写 `.pass`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! # 第一部分：对手没有可以响应的卡

第一阶段的六个残局。对手什么都没有，但每个响应窗口里双方仍然要轮流放弃。 -/

/-! ## 残局 1：两次攻击 + 突进

对手 3400 基本分，场上没有怪兽。手卡是隼骑士（1000 攻，可以攻击两次）和突进。
通常召唤隼骑士，用突进让它的攻击力变成 1700，进入战斗阶段攻击两次，1700 × 2 = 3400。 -/

def puzzle1 : State := State.setup { hand := [hayabusaKnight, rushRecklessly] } { lp := 3400 }

/-- 一条完整的打法：召唤成功、发动突进、进入战斗阶段、每次攻击宣言和伤害计算前，双方都放弃连锁 -/
theorem puzzle1_line :
    puzzle1.isLethal [.summon 0 [], .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle1_wins : puzzle1.Wins := by decide +kernel

/-! ## 残局 2：黑洞 + 死者苏生

对手场上有一只青眼白龙（3000 攻）。手卡是黑洞、死者苏生、紫翠玉龙（4 星，2000 攻）。
黑洞把双方的怪兽全部破坏，死者苏生把对手墓地的青眼白龙特殊召唤到自己场上，再通常召唤紫翠玉龙，
两只怪兽直接攻击，3000 + 2000 = 5000。对手多 100 基本分就赢不了了。 -/

def puzzle2 (lp : Nat) : State :=
  State.setup { hand := [darkHole, monsterReborn, alexandriteDragon] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle2_wins : (puzzle2 5000).Wins := by decide +kernel

theorem puzzle2_plus100 : ¬ (puzzle2 5100).Wins := by decide +kernel

/-! ## 残局 3：先攻的第一个回合

先攻玩家的第一个回合不能进行战斗阶段。自己场上有青眼白龙，手卡是昼夜的大火灾（800 伤害）和火星（200 伤害）。 -/

def puzzle3 (lp : Nat) : State :=
  State.setup { hand := [ookazi, sparks], monsters := [blueEyesWhiteDragon.toMonster] } { lp }
    (firstTurn := true)

theorem puzzle3_wins : (puzzle3 1000).Wins := by decide +kernel

theorem puzzle3_no_win : ¬ (puzzle3 1100).Wins := by decide +kernel

/-! ## 残局 4：贯穿 + 『守备』封禁

对手 1300 基本分，场上有一只里侧守备表示的岩石巨兵（1300 攻 / 2000 守）。
自己场上有元素英雄 金刃侠（2600 攻，贯穿）。直接攻击里侧的岩石巨兵，贯穿伤害只有 2600 - 2000 = 600；
先用『守备』封禁把它变成攻击表示，再攻击：2600 - 1300 = 1300。 -/

def puzzle4 (hand : List Card) : State :=
  State.setup { hand, monsters := [elementalHEROBladedge.toMonster] }
    { lp := 1300, monsters := [giantSoldierOfStone.toMonster .faceDown] }

theorem puzzle4_wins : (puzzle4 [stopDefense]).Wins := by decide +kernel

theorem puzzle4_without_spell : ¬ (puzzle4 []).Wins := by decide +kernel

/-! ## 残局 5：强欲之壶

局面是公开信息，卡组的顺序也是已知的。对手 1300 基本分。手卡只有强欲之壶，
卡组最上面两张是火球（500 伤害）和昼夜的大火灾（800 伤害）。 -/

def puzzle5 : State :=
  State.setup { hand := [potOfGreed], deck := [hinotama, ookazi, blueEyesWhiteDragon] } { lp := 1300 }

theorem puzzle5_wins : puzzle5.Wins := by decide +kernel

/-! ## 残局 6：解放召唤

自己场上有魔法灯（400 攻）和百足虫（300 攻），手卡是青眼白龙（8 星）。
两只小怪兽直接攻击只有 700 伤害；把它们解放掉上级召唤青眼白龙，直接攻击 3000。 -/

def puzzle6 : State :=
  State.setup { hand := [blueEyesWhiteDragon], monsters := [mysticLamp.toMonster, leghul.toMonster] }
    { lp := 3000 }

theorem puzzle6_wins : puzzle6.Wins := by decide +kernel

/-- 解放的数量必须正好：8 星怪兽只解放 1 只是不合法的 -/
theorem puzzle6_one_tribute : puzzle6.step (.summon 0 [0]) = none := by decide

/-! # 第二部分：对手会响应 -/

/-! ## 残局 7：先拆陷阱，再攻击

对手 3000 基本分，盖放着神圣防护罩 -反射镜力-（对方怪兽宣言攻击时，破坏对方场上全部攻击表示怪兽）。
自己场上有青眼白龙，手卡是旋风。

神圣防护罩只能在宣言攻击时发动，所以在主要阶段发动旋风时，对手没有办法连锁它，只能看着它被破坏。
先攻击的话，对手发动神圣防护罩，青眼白龙被破坏，旋风也救不了它。 -/

def puzzle7 (hand : List Card) : State :=
  State.setup { hand, monsters := [blueEyesWhiteDragon.toMonster] }
    { lp := 3000, spellTraps := [mirrorForce.toSet] }

/-- 一条打法：旋风破坏神圣防护罩（对手不能连锁），然后直接攻击 -/
theorem puzzle7_line :
    (puzzle7 [mysticalSpaceTyphoon]).isLethal [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle7_wins : (puzzle7 [mysticalSpaceTyphoon]).Wins := by decide +kernel

theorem puzzle7_without_mst : ¬ (puzzle7 []).Wins := by decide +kernel

/-- 先攻击就晚了：宣言攻击之后，无论怎么打，对手都有办法不输 -/
theorem puzzle7_attack_first :
    ∀ t, (puzzle7 [mysticalSpaceTyphoon]).run [.toBattle, .pass, .pass, .attack 0 none] = some t →
      ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-- 对手的应对：发动神圣防护罩，青眼白龙被破坏 -/
theorem puzzle7_mirror_force :
    ((puzzle7 [mysticalSpaceTyphoon]).run [.toBattle, .pass, .pass, .attack 0 none,
      .pass, .activateSet 0 none, .pass, .pass]).map (·.me.monsters.length) = some 0 := by decide

/-! ## 残局 8：栗子球

对手 3000 基本分，手卡里有栗子球（伤害计算时丢弃，这次战斗不受伤害）。
自己场上有青眼白龙（3000 攻）和黑魔导（2500 攻），手卡是突进（速攻魔法，攻击力上升 700）。

栗子球只能挡一次攻击。没有突进的话，对手用栗子球挡下青眼白龙，黑魔导的 2500 不够；
有突进的话，被栗子球挡下的是哪一只，另一只都能造成 3000 以上的伤害。 -/

def puzzle8 (hand : List Card) : State :=
  State.setup { hand, monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster] }
    { lp := 3000, hand := [kuriboh] }

theorem puzzle8_wins : (puzzle8 [rushRecklessly]).Wins := by decide +kernel

theorem puzzle8_without_rush : ¬ (puzzle8 []).Wins := by decide +kernel

/-! ## 残局 9：盗贼的七道具对魔法筒

对手 3000 基本分，盖放着魔法筒（攻击无效，给与攻击怪兽攻击力数值的伤害）。
自己场上有青眼白龙，魔法与陷阱区盖放着盗贼的七道具（反击陷阱：支付 1000 基本分，无效陷阱卡的发动）。

青眼白龙攻击时对手发动魔法筒，自己连锁盗贼的七道具把它无效，攻击继续，3000 伤害。
但如果自己只剩 1000 基本分：支付代价之后基本分是 0，自己先输了。 -/

def puzzle9 (lp : Nat) : State :=
  State.setup { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [sevenToolsOfTheBandit.toSet] }
    { lp := 3000, spellTraps := [magicCylinder.toSet] }

theorem puzzle9_wins : (puzzle9 3000).Wins := by decide +kernel

theorem puzzle9_lp1000 : ¬ (puzzle9 1000).Wins := by decide +kernel

theorem puzzle9_lp1001 : (puzzle9 1001).Wins := by decide +kernel

/-! ## 残局 10：拆不掉的威吓之咆哮

对手 3000 基本分，盖放着威吓之咆哮（这回合对方不能宣言攻击）。自己场上有青眼白龙，手卡是旋风。

和残局 7 不同，威吓之咆哮没有发动时点的限制：对旋风连锁发动就行。旋风最后结算时，它已经不在场上了。
要赢，得用盗贼的七道具无效它的发动。 -/

def puzzle10 (sets : List SetCard) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [mysticalSpaceTyphoon], spellTraps := sets }
    { lp := 3000, spellTraps := [threateningRoar.toSet] }

/-- 对手的应对：对旋风连锁发动威吓之咆哮。连锁结算之后，自己这回合不能宣言攻击 -/
theorem puzzle10_roar :
    ((puzzle10 []).run [.activate 0 (some (.spellTrap .opp 0)), .activateSet 0 none, .pass, .pass]).map
      (·.me.cannotAttack) = some true := by decide +kernel

theorem puzzle10_no_win : ¬ (puzzle10 []).Wins := by decide +kernel

theorem puzzle10_seven_tools : (puzzle10 [sevenToolsOfTheBandit.toSet]).Wins := by decide +kernel

/-! ## 残局 11：落穴管不了特殊召唤

对手盖放着落穴（对方通常召唤、反转召唤攻击力 1000 以上的怪兽时，破坏它）。
自己的墓地里有青眼白龙，手卡是变形斗士·狼人（4 星，1900 攻）和死者苏生。

通常召唤的狼人会被落穴破坏，死者苏生特殊召唤的青眼白龙不会。对手 3000 基本分的话，青眼白龙直接攻击就够了；
4900 基本分需要两只怪兽都打到，落穴不会放过狼人。 -/

def puzzle11 (lp : Nat) : State :=
  State.setup { hand := [geneWarpedWarwolf, monsterReborn], grave := [blueEyesWhiteDragon] }
    { lp, spellTraps := [trapHole.toSet] }

theorem puzzle11_wins : (puzzle11 3000).Wins := by decide +kernel

theorem puzzle11_no_win : ¬ (puzzle11 4900).Wins := by decide +kernel

/-! ## 残局 12：魔宫的贿赂

对手盖放着魔宫的贿赂（反击陷阱：对方发动魔法、陷阱卡时，无效那次发动，对方抽 1 张）。
手卡是昼夜的大火灾（800）、火球（500）、火星（200），卡组最上面是另一张火球。

手卡的伤害一共 1500。对手 1300 基本分时，对手无效昼夜的大火灾，只剩 700，再抽到的火球也只到 1200；
对手 1200 基本分时，正好够：被无效哪一张都不怕，**贿赂让自己抽的那张卡**补上了差额。
卡组是空的话，对手反而不能发动魔宫的贿赂（要让自己抽 1 张，官方的补充说明），手卡的 1500 全部打得出去。 -/

def puzzle12 (lp : Nat) (deck : List Card) : State :=
  State.setup { hand := [ookazi, hinotama, sparks], deck } { lp, spellTraps := [darkBribe.toSet] }

theorem puzzle12_wins : (puzzle12 1200 [hinotama]).Wins := by decide +kernel

theorem puzzle12_no_win : ¬ (puzzle12 1300 [hinotama]).Wins := by decide +kernel

theorem puzzle12_empty_deck : (puzzle12 1500 []).Wins ∧ ¬ (puzzle12 1501 []).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! # 第三部分：留在场上的卡

永续魔法、装备魔法、场地魔法、永续陷阱结算之后表侧表示留在场上，它们的持续效果一直生效，
直到它们离场。攻击力、守备力都按伤害计算时场上的卡来算（`State.atkOf`）。 -/

/-- 表侧表示放在魔法与陷阱区的卡 -/
def faceUp (c : Card) : SetCard := { c.toSet with faceUp := true }

/-! ## 残局 13：装备魔法

自己场上有精灵剑士（4 星战士族，1400 攻），手卡是传说之剑（装备魔法：装备的战士族怪兽攻击力、守备力上升 300）。
装备之后是 1700 攻：对手 1700 基本分的话直接攻击正好赢，1701 就不够。
如果对手盖放着旋风，宣言攻击之后对手破坏传说之剑，攻击力回到 1400。 -/

def puzzle13 (lp : Nat) (opp : List SetCard) : State :=
  State.setup { hand := [legendarySword], monsters := [celticGuardian.toMonster] } { lp, spellTraps := opp }

/-- 传说之剑结算之后表侧表示留在场上，装备着精灵剑士，攻击力 1700 -/
theorem puzzle13_equip :
    ((puzzle13 1700 []).run [.activate 0 (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => (s.me.spellTraps.map (·.attached), s.me.monsters.head?.map (s.atkOf .mine))) =
      some ([some 0], some 1700) := by decide

theorem puzzle13_wins : (puzzle13 1700 []).Wins := by decide +kernel

theorem puzzle13_lp1701 : ¬ (puzzle13 1701 []).Wins := by decide +kernel

theorem puzzle13_opp_mst : ¬ (puzzle13 1700 [mysticalSpaceTyphoon.toSet]).Wins := by decide +kernel

/-! ## 残局 14：两张场地魔法

对手场上有表侧表示的酸雨（场地魔法：地属性怪兽攻击力下降 500、守备力上升 400），对手 1400 基本分。
自己场上有精灵剑士（地属性，1400 攻），被酸雨减到 900。

双方各自可以有一张场地魔法，两张同时生效：发动大地力量（地属性怪兽攻击力上升 500、守备力下降 400），
攻击力回到 1400；用旋风破坏酸雨也是 1400。草原（战士族攻击力、守备力上升 200）只到 1100，不够。 -/

def puzzle14 (hand : List Card) : State :=
  State.setup { hand, monsters := [celticGuardian.toMonster] } { lp := 1400, spellTraps := [faceUp acidicDownpour] }

theorem puzzle14_no_win : ¬ (puzzle14 []).Wins := by decide +kernel

theorem puzzle14_gaia_power : (puzzle14 [gaiaPower]).Wins := by decide +kernel

theorem puzzle14_mst : (puzzle14 [mysticalSpaceTyphoon]).Wins := by decide +kernel

theorem puzzle14_sogen : ¬ (puzzle14 [sogen]).Wins := by decide +kernel

/-! ## 残局 15：超重力网逃不过旋风

对手 3000 基本分，盖放着超重力网（永续陷阱：4 星以上的怪兽不能攻击）。自己场上有青眼白龙（8 星），手卡是旋风。

对手可以对旋风连锁发动超重力网：它先结算，表侧表示留在场上；然后旋风结算，照样把它破坏。
和残局 10 的威吓之咆哮（通常陷阱，结算之后就送去墓地）不同，永续陷阱连锁之后还在场上，逃不过旋风。 -/

def puzzle15 (hand : List Card) : State :=
  State.setup { hand, monsters := [blueEyesWhiteDragon.toMonster] } { lp := 3000, spellTraps := [gravityBind.toSet] }

/-- 对手对旋风连锁发动超重力网：连锁结算完，超重力网在墓地里 -/
theorem puzzle15_chain :
    ((puzzle15 [mysticalSpaceTyphoon]).run [.activate 0 (some (.spellTrap .opp 0)), .activateSet 0 none,
      .pass, .pass]).map (fun s => (s.opp.spellTraps.length, s.opp.grave.map Card.name)) =
      some (0, ["超重力网"]) := by decide +kernel

theorem puzzle15_wins : (puzzle15 [mysticalSpaceTyphoon]).Wins := by decide +kernel

theorem puzzle15_no_mst : ¬ (puzzle15 []).Wins := by decide +kernel

/-! ## 残局 16：活死人的呼声

对手场上有用活死人的呼声特殊召唤的青眼白龙（3000 攻），对手 1400 基本分。
自己场上有精灵剑士（1400 攻），手卡是旋风。

活死人的呼声离场时，它特殊召唤的怪兽被破坏：用旋风破坏活死人的呼声，青眼白龙也跟着被破坏，
精灵剑士就能直接攻击。 -/

def puzzle16 (hand : List Card) : State :=
  State.setup { hand, monsters := [celticGuardian.toMonster] }
    { lp := 1400, monsters := [{ blueEyesWhiteDragon.toMonster with id := 1 }],
      spellTraps := [{ faceUp callOfTheHaunted with attached := some 1 }] }

/-- 旋风破坏活死人的呼声，青眼白龙也被破坏，两张卡都进了墓地 -/
theorem puzzle16_line :
    ((puzzle16 [mysticalSpaceTyphoon]).run [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.grave.map Card.name)) =
      some (0, ["活死人的呼声", "青眼白龙"]) := by decide +kernel

theorem puzzle16_wins : (puzzle16 [mysticalSpaceTyphoon]).Wins := by decide +kernel

theorem puzzle16_no_mst : ¬ (puzzle16 []).Wins := by decide +kernel

/-! ## 残局 17：自己的和平使者

自己场上有青眼白龙（3000 攻）和精灵剑士（1400 攻），魔法与陷阱区有表侧表示的和平使者
（永续魔法：攻击力 1500 以上的怪兽不能宣言攻击）。和平使者对双方都有效，挡住的是自己的青眼白龙：
只有精灵剑士能攻击，对手 1400 基本分赢得了，1401 就不行。
手卡有旋风的话，破坏自己的和平使者，两只都能攻击，4400 正好。 -/

def puzzle17 (hand : List Card) (lp : Nat) : State :=
  State.setup { hand, monsters := [blueEyesWhiteDragon.toMonster, celticGuardian.toMonster],
                spellTraps := [faceUp messengerOfPeace] } { lp }

theorem puzzle17_wins : (puzzle17 [] 1400).Wins := by decide +kernel

theorem puzzle17_lp1401 : ¬ (puzzle17 [] 1401).Wins := by decide +kernel

theorem puzzle17_mst : (puzzle17 [mysticalSpaceTyphoon] 4400).Wins := by decide +kernel

theorem puzzle17_mst_lp4401 : ¬ (puzzle17 [mysticalSpaceTyphoon] 4401).Wins := by decide +kernel

/-! ## 残局 18：六芒星之咒缚

对手 3000 基本分，盖放着六芒星之咒缚（永续陷阱：以对方 1 只怪兽为对象发动，那只怪兽不能攻击，
也不能改变表示形式）。自己场上有青眼白龙，手卡是旋风。

没有旋风的话，对手会在进入战斗阶段时把青眼白龙束缚起来。用旋风破坏六芒星之咒缚：
对手连锁发动它束缚青眼白龙，但旋风随后把它破坏，束缚也就解除了。 -/

def puzzle18 (hand : List Card) : State :=
  State.setup { hand, monsters := [blueEyesWhiteDragon.toMonster] }
    { lp := 3000, spellTraps := [spellbindingCircle.toSet] }

/-- 对手对旋风连锁发动六芒星之咒缚：连锁结算完，六芒星之咒缚被破坏，青眼白龙又能攻击了 -/
theorem puzzle18_chain :
    ((puzzle18 [mysticalSpaceTyphoon]).run [.activate 0 (some (.spellTrap .opp 0)),
      .activateSet 0 (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => (s.opp.spellTraps.length, s.me.monsters.head?.map (s.attackBlocked .mine))) =
      some (0, some false) := by decide +kernel

theorem puzzle18_wins : (puzzle18 [mysticalSpaceTyphoon]).Wins := by decide +kernel

theorem puzzle18_no_mst : ¬ (puzzle18 []).Wins := by decide +kernel

/-! # 第四部分：诱发效果

怪兽的诱发效果诱发之后，先由它的控制者发动（`.trigger 第几个 对象`）或者不发动（`.pass`，只能用于选发效果，
或者现在没法发动的必发效果），然后双方才能连锁。同时诱发的同一类效果，控制者可以按任意顺序发动
（`.trigger 1 …` 先发动排在第 1 个的效果）。

检索、从卡组（手卡）特殊召唤的效果发动时不选卡（对象是 `none`），连锁结算到它的时候停下来，
由它的控制者选（`.choose 对象`）：`.deck 0 false` 是卡组的第 0 张（特殊召唤时 `true` 是守备表示），
`.hand 0 false` 是手卡的第 0 张。 -/

/-! ## 残局 19：食人虫

自己场上有上一回合盖放的食人虫（反转：以场上 1 只怪兽为对象，破坏它）和紫翠玉龙（2000 攻），
对手场上有青眼白龙（3000 攻），对手 2450 基本分。

反转召唤食人虫，它的效果破坏青眼白龙，两只怪兽直接攻击：2000 + 450 = 2450。
食人虫的效果是必发效果：反转之后一定要发动，场上只剩自己的怪兽的话也得破坏一只。 -/

def puzzle19 (lp : Nat) : State :=
  State.setup { monsters := [manEaterBug.toMonster .faceDown, alexandriteDragon.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 反转召唤（`changePosition`）之后先处理食人虫的效果，以对手的第 0 只怪兽为对象 -/
theorem puzzle19_line :
    (puzzle19 2450).isLethal [.changePosition 0, .trigger 0 (some (.monster .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

/-- 食人虫的效果不能不发动 -/
theorem puzzle19_mandatory : (puzzle19 2450).run [.changePosition 0, .pass] = none := by decide

theorem puzzle19_wins : (puzzle19 2450).Wins := by decide +kernel

theorem puzzle19_lp2451 : ¬ (puzzle19 2451).Wins := by decide +kernel

/-! ## 残局 20：杀人番茄

自己场上有两只杀人番茄（1400 攻；被战斗破坏送去墓地时，可以从卡组把 1 只攻击力 1500 以下的暗属性怪兽
攻击表示特殊召唤），卡组是人造人7号（500 攻）和魔法灯（400 攻），都可以直接攻击。
对手场上有青眼白龙（3000 攻）。

让两只杀人番茄去撞青眼白龙，换来两只能直接攻击的怪兽：500 + 400 = 900。
特殊召唤的怪兽这回合还没有攻击过，可以马上攻击。
对手手卡有栗子球的话，会挡住人造人7号的攻击，只剩 400。 -/

def puzzle20 (oppHand : List Card) (lp : Nat) : State :=
  State.setup { monsters := [mysticTomato.toMonster, mysticTomato.toMonster], deck := [jinzo7, mysticLamp] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], hand := oppHand }

/-- 每只杀人番茄被战斗破坏之后，效果结算时从卡组特殊召唤卡组最上面的怪兽 -/
theorem puzzle20_line :
    (puzzle20 [] 900).isLethal [.toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle20_wins : (puzzle20 [] 900).Wins := by decide +kernel

theorem puzzle20_lp901 : ¬ (puzzle20 [] 901).Wins := by decide +kernel

theorem puzzle20_kuriboh : (puzzle20 [kuriboh] 400).Wins := by decide +kernel

theorem puzzle20_kuriboh_lp401 : ¬ (puzzle20 [kuriboh] 401).Wins := by decide +kernel

/-! ## 残局 21：三眼怪的限制

对手 3000 基本分，场上有三眼怪（从场上送去墓地的场合：从卡组把 1 只攻击力 1500 以下的怪兽加入手卡，
这回合不能发动这个卡名的卡和效果），手卡有栗子球，卡组只有另一张栗子球。自己场上有青眼白龙，手卡是雷击。

用雷击破坏三眼怪：三眼怪的效果是必发效果，卡组里能检索的只有栗子球，对手只能把它加入手卡，
于是这回合不能发动「栗子球」，手卡原来的那张栗子球也用不了了。青眼白龙直接攻击 3000。

对手卡组里还有速攻稻草人的话，对手会检索速攻稻草人，栗子球就还能用。
不用雷击、直接攻击三眼怪的话，对手用栗子球挡住这次攻击，之后检索的栗子球虽然不能用，但已经没有怪兽能攻击了。 -/

def puzzle21 (hand oppDeck : List Card) : State :=
  State.setup { hand, monsters := [blueEyesWhiteDragon.toMonster] }
    { lp := 3000, monsters := [sangan.toMonster], hand := [kuriboh], deck := oppDeck }

/-- 雷击结算之后，对手处理三眼怪的效果：检索栗子球，这回合不能再发动「栗子球」 -/
theorem puzzle21_search :
    ((puzzle21 [raigeki] [kuriboh]).run [.activate 0 none, .pass, .pass, .trigger 0 none,
      .pass, .pass, .choose (some (.deck 0 false))]).map (fun s => (s.opp.hand.length, s.opp.locked)) = some (2, ["栗子球"]) := by decide

theorem puzzle21_line :
    (puzzle21 [raigeki] [kuriboh]).isLethal [.activate 0 none, .pass, .pass, .trigger 0 none,
      .pass, .pass, .choose (some (.deck 0 false)), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle21_wins : (puzzle21 [raigeki] [kuriboh]).Wins := by decide +kernel

theorem puzzle21_scarecrow : ¬ (puzzle21 [raigeki] [kuriboh, swiftScarecrow]).Wins := by decide +kernel

theorem puzzle21_no_raigeki : ¬ (puzzle21 [] [kuriboh]).Wins := by decide +kernel

/-! ## 残局 22：三叉戟战士和落穴

手卡是三叉戟战士（1800 攻；通常召唤成功时，可以从手卡特殊召唤 1 只 3 星怪兽）和隼骑士（3 星，1000 攻，
可以攻击两次），对手场上什么都没有。

通常召唤三叉戟战士，用它的效果特殊召唤隼骑士：1800 + 1000 × 2 = 3800。
对手盖放着落穴的话，会对三叉戟战士的效果连锁发动落穴把它破坏，但三叉戟战士的效果照样结算，
隼骑士还是能特殊召唤（落穴只能响应通常召唤、反转召唤），剩下 2000。 -/

def puzzle22 (oppSet : List SetCard) (lp : Nat) : State :=
  State.setup { hand := [tridentWarrior, hayabusaKnight] } { lp, spellTraps := oppSet }

/-- 三叉戟战士的效果是连锁 1，对手的落穴是连锁 2；落穴先结算，之后三叉戟战士的效果结算时才选隼骑士 -/
theorem puzzle22_line :
    (puzzle22 [trapHole.toSet] 2000).isLethal [.summon 0 [], .trigger 0 none,
      .activateSet 0 none, .pass, .pass, .choose (some (.hand 0 false)),
      .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle22_wins : (puzzle22 [] 3800).Wins := by decide +kernel

theorem puzzle22_lp3801 : ¬ (puzzle22 [] 3801).Wins := by decide +kernel

theorem puzzle22_trap_hole : (puzzle22 [trapHole.toSet] 2000).Wins := by decide +kernel

theorem puzzle22_trap_hole_lp2001 : ¬ (puzzle22 [trapHole.toSet] 2001).Wins := by decide +kernel

/-! ## 残局 23：自己的三眼怪

自己场上有三眼怪，手卡是黑洞，卡组里有隼骑士；对手场上有青眼白龙，2000 基本分。

黑洞破坏双方的怪兽，三眼怪的效果检索隼骑士。「不能发动这个卡名的卡和效果」不妨碍通常召唤：
召唤隼骑士攻击两次，1000 × 2 = 2000。 -/

def puzzle23 (deck : List Card) (lp : Nat) : State :=
  State.setup { monsters := [sangan.toMonster], hand := [darkHole], deck }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle23_wins : (puzzle23 [hayabusaKnight] 2000).Wins := by decide +kernel

theorem puzzle23_lp2001 : ¬ (puzzle23 [hayabusaKnight] 2001).Wins := by decide +kernel

/-- 卡组里还有人造人7号也一样：检索哪一张由自己选 -/
theorem puzzle23_choice : (puzzle23 [jinzo7, hayabusaKnight] 2000).Wins := by decide +kernel

/-! ## 残局 24：三眼怪和黑森林的魔女同时检索

对手 3000 基本分，场上有三眼怪（检索攻击力 1500 以下的怪兽）和黑森林的魔女（检索守备力 1500 以下的怪兽），
两只都是「从场上送去墓地的场合」的必发效果，检索的卡这回合不能发动；对手手卡有栗子球，卡组是栗子球和速攻稻草人。
自己场上有青眼白龙，手卡是雷击。

雷击同时破坏两只：对手必须发动两个效果（同一类的两个效果，顺序由对手决定），结算时各检索一张。
卡组里只有两张卡，第一个结算的效果拿走速攻稻草人之后，第二个效果**必须**检索栗子球，
于是「栗子球」被锁住，手卡里原来的那张也用不了了。青眼白龙直接攻击 3000。

检索的卡要是在发动时就选好，对手可以让两个效果都选速攻稻草人：后结算的那个找不到卡、什么也不做，
栗子球就躲过去了。真实规则是结算时才选，有可以选的卡就必须选，躲不掉。
对手卡组里再多一张速攻稻草人的话，两个效果都检索速攻稻草人，栗子球挡住攻击。 -/

def puzzle24 (oppDeck : List Card) (lp : Nat) : State :=
  State.setup { hand := [raigeki], monsters := [blueEyesWhiteDragon.toMonster] }
    { lp, monsters := [sangan.toMonster, witchOfTheBlackForest.toMonster], hand := [kuriboh], deck := oppDeck }

/-- 两个效果的顺序由对手决定：可以先发动黑森林的魔女（排在第 1 个）的效果，三眼怪的效果还在等着 -/
theorem puzzle24_order :
    ((puzzle24 [kuriboh, swiftScarecrow] 3000).run [.activate 0 none, .pass, .pass, .trigger 1 none]).map
      (fun s => s.pending.map (·.name)) = some ["三眼怪"] := by decide

/-- 都是必发效果，不能不发动 -/
theorem puzzle24_mandatory :
    (puzzle24 [kuriboh, swiftScarecrow] 3000).run [.activate 0 none, .pass, .pass, .pass] = none := by decide

/-- 第一个结算的效果拿走速攻稻草人之后，连锁停在第二个效果上，由对手选；「不选」不合法 -/
theorem puzzle24_forced :
    ((puzzle24 [kuriboh, swiftScarecrow] 3000).run [.activate 0 none, .pass, .pass, .trigger 0 none,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false))]).map
      (fun s => (s.actor, (s.step (.choose none)).isNone)) = some (.opp, true) := by decide

theorem puzzle24_line :
    (puzzle24 [kuriboh, swiftScarecrow] 3000).isLethal [.activate 0 none, .pass, .pass, .trigger 0 none,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false)), .choose (some (.deck 0 false)),
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle24_wins : (puzzle24 [kuriboh, swiftScarecrow] 3000).Wins := by decide +kernel

theorem puzzle24_lp3001 : ¬ (puzzle24 [kuriboh, swiftScarecrow] 3001).Wins := by decide +kernel

theorem puzzle24_two_scarecrows :
    ¬ (puzzle24 [kuriboh, swiftScarecrow, swiftScarecrow] 3000).Wins := by decide +kernel

/-! # 第五部分：起动效果和错过时点

起动效果在自己的主要阶段、开放状态下发动（`.ignite 第几只怪兽 解放 对象`）：`.ignite 0 [1] none` 是发动自己第 0 只
怪兽的效果，解放第 1 只怪兽（作为代价，发动时就送去墓地）；有对象的效果，对象的编号是**支付代价之后**的场上的位置。
起动效果是连锁 1，咒文速度 1，发动之后对方先得到优先权。

**错过时点**：「……时，可以……」的选发效果诱发之后又发生了别的事（解放召唤：解放之后才召唤；
作为发动的代价送去墓地：之后才发动；连锁的一环结算之后还要结算下一环），就不能发动了。
「……的场合」的效果和必发效果不会错过时点；作为代价送去墓地时诱发的这些效果在连锁结算之后才处理。 -/

/-! ## 残局 25：加农炮兵

先攻的第一个回合（不能战斗），自己场上有加农炮兵（解放 1 只怪兽：给与对方 500 伤害，可以发动任意次，
也可以解放自己）和另一只怪兽，卡组只有彩虹花（2 星，400 攻）。

另一只是三眼怪的话：解放三眼怪发动加农炮兵，三眼怪「从场上送去墓地的场合」的效果在连锁结算之后发动，
检索彩虹花；通常召唤彩虹花，再解放它，最后解放加农炮兵自己：500 × 3 = 1500。
另一只是植物少女（「从场上送去墓地时，可以」检索 1 只守备力 1000 以下的植物族怪兽）的话，
它作为代价送去墓地之后才发动加农炮兵的效果，**错过时点**，检索不到彩虹花，只有 500 × 2 = 1000。 -/

def puzzle25 (fodder : Card) (lp : Nat) : State :=
  State.setup { monsters := [cannonSoldier.toMonster, fodder.toMonster], deck := [rainbowFlower] } { lp }
    (firstTurn := true)

/-- 三眼怪作为代价送去墓地：它的效果记在加农炮兵的那一环上，连锁结算之后加入待处理的队列，由自己发动 -/
theorem puzzle25_sangan_after :
    ((puzzle25 sangan 1500).run [.ignite 0 [1] none]).map (fun s => s.chain.map (·.after.map (·.name))) =
      some [["三眼怪"]] := by decide

theorem puzzle25_sangan_pending :
    ((puzzle25 sangan 1500).run [.ignite 0 [1] none, .pass, .pass]).map (fun s => s.pending.map (·.name)) =
      some ["三眼怪"] := by decide

/-- 植物少女错过时点：连锁结算之后没有要处理的效果 -/
theorem puzzle25_botanical_misses :
    ((puzzle25 botanicalGirl 1500).run [.ignite 0 [1] none, .pass, .pass]).map (fun s => s.pending.length) =
      some 0 := by decide

theorem puzzle25_line :
    (puzzle25 sangan 1500).isLethal [.ignite 0 [1] none, .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .summon 0 [], .pass, .pass, .ignite 0 [1] none, .pass, .pass,
      .ignite 0 [0] none, .pass, .pass] = true := by decide

theorem puzzle25_wins : (puzzle25 sangan 1500).Wins := by decide +kernel

theorem puzzle25_lp1501 : ¬ (puzzle25 sangan 1501).Wins := by decide +kernel

theorem puzzle25_botanical : (puzzle25 botanicalGirl 1000).Wins := by decide +kernel

theorem puzzle25_botanical_lp1001 : ¬ (puzzle25 botanicalGirl 1001).Wins := by decide +kernel

/-- 亚马逊射手同时解放三眼怪和植物少女：只有三眼怪的效果留下来 -/
theorem puzzle25_archer :
    ((State.setup { monsters := [amazonessArcher.toMonster, sangan.toMonster, botanicalGirl.toMonster] } {}
      (firstTurn := true)).run [.ignite 0 [1, 2] none, .pass, .pass]).map (fun s => s.pending.map (·.name)) =
      some ["三眼怪"] := by decide

/-- 解放召唤也一样：解放植物少女上级召唤弹射龟，植物少女错过时点；解放三眼怪的话，三眼怪的效果照样发动 -/
theorem puzzle25_tribute_summon :
    ((State.setup { monsters := [botanicalGirl.toMonster], hand := [catapultTurtle] } {}).run
      [.summon 0 [0]]).map (fun s => s.pending.length) = some 0 ∧
    ((State.setup { monsters := [sangan.toMonster], hand := [catapultTurtle] } {}).run
      [.summon 0 [0]]).map (fun s => s.pending.map (·.name)) = some ["三眼怪"] := by decide

/-! ## 残局 26：弹射龟的「1 回合 1 次」

先攻的第一个回合，自己场上有弹射龟（1 回合 1 次：解放 1 只怪兽，给与对方那只怪兽攻击力一半的伤害）
和两只青眼白龙（3000 攻）。

弹射龟这回合只能发动一次：解放一只青眼白龙，1500。
手卡有月之书的话：先解放一只青眼白龙（1500），再用月之书把弹射龟变成里侧守备表示，
反转召唤之后它是一张「新的」卡，又可以发动一次：再解放另一只青眼白龙，一共 3000。 -/

def puzzle26 (hand : List Card) (lp : Nat) : State :=
  State.setup { hand, monsters := [catapultTurtle.toMonster, blueEyesWhiteDragon.toMonster,
    blueEyesWhiteDragon.toMonster] } { lp } (firstTurn := true)

/-- 发动过一次之后，这回合不能再发动 -/
theorem puzzle26_once :
    (puzzle26 [] 1500).run [.ignite 0 [1] none, .pass, .pass, .ignite 0 [1] none] = none := by decide

theorem puzzle26_wins : (puzzle26 [] 1500).Wins := by decide +kernel

theorem puzzle26_lp1501 : ¬ (puzzle26 [] 1501).Wins := by decide +kernel

theorem puzzle26_book_line :
    (puzzle26 [bookOfMoon] 3000).isLethal [.ignite 0 [1] none, .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .changePosition 0, .pass, .pass,
      .ignite 0 [1] none, .pass, .pass] = true := by decide +kernel

theorem puzzle26_book : (puzzle26 [bookOfMoon] 3000).Wins := by decide +kernel

theorem puzzle26_book_lp3001 : ¬ (puzzle26 [bookOfMoon] 3001).Wins := by decide +kernel

/-! ## 残局 27：流氓佣兵部队破坏自己的植物少女

自己场上有流氓佣兵部队（解放这张卡，以场上 1 只怪兽为对象，破坏）和植物少女，卡组只有彩虹花（400 攻，可以直接攻击）；
对手场上有两只青眼白龙。

用流氓佣兵部队破坏一只青眼白龙的话，另一只还挡着，植物少女打不出伤害。
破坏**自己的**植物少女：它是连锁上唯一的一环，破坏是最后发生的事，植物少女**不会**错过时点，检索彩虹花；
通常召唤彩虹花直接攻击，400。流氓佣兵部队解放自己作为代价之后才选对象，所以不能以自己为对象。 -/

def puzzle27 (lp : Nat) : State :=
  State.setup { monsters := [exiledForce.toMonster, botanicalGirl.toMonster], deck := [rainbowFlower] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, blueEyesWhiteDragon.toMonster] }

/-- 对象的编号是支付代价之后的位置：解放了流氓佣兵部队之后，自己场上只剩植物少女（第 0 只） -/
theorem puzzle27_no_self_target :
    ((puzzle27 400).step (.ignite 0 [0] (some (.monster .mine 1)))).isNone = true := by decide

theorem puzzle27_trigger :
    ((puzzle27 400).run [.ignite 0 [0] (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => (s.pending.map (·.name), s.me.monsters.length)) = some (["植物少女"], 0) := by decide

theorem puzzle27_line :
    (puzzle27 400).isLethal [.ignite 0 [0] (some (.monster .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle27_wins : (puzzle27 400).Wins := by decide +kernel

theorem puzzle27_lp401 : ¬ (puzzle27 401).Wins := by decide +kernel

/-! # 第六部分：诱发即时效果

怪兽的诱发即时效果（咒文速度 2）由有优先权的一方从场上表侧表示的怪兽发动（`.quick 第几只怪兽 对象`）：
对手的诱发即时效果也写在动作里，轮到对手表态的时候 `.quick 0 none` 是对手发动自己第 0 只怪兽的效果。
开放状态下只有回合玩家能发动；有对象的效果，对象的编号是**支付代价之后**的场上的位置。
代价是解放这张卡的效果（零点守卫士、陷阱处理班 A组、魔力吸收球体），对手随时都能连锁，破坏它也来不及；
「1 回合 1 次」的效果（雷魔神-桑迦）这回合只能发动一次。 -/

/-! ## 残局 28：零点守卫士

对手场上有零点守卫士（0 攻。解放这张卡：这个回合自己的怪兽不会被战斗破坏，自己不受战斗伤害，对方回合也能发动）。
自己场上有青眼白龙，手卡是雷击（破坏对方场上全部怪兽）和昼夜的大火灾（800 伤害）。

零点守卫士表侧表示的话，雷击发动之后对手连锁解放它（代价，雷击什么也破坏不了），这回合对手不受战斗伤害，
只剩昼夜的大火灾的 800。零点守卫士里侧守备表示的话不能发动效果：雷击破坏它，青眼白龙直接攻击，3000 + 800。 -/

def puzzle28 (pos : Position) (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [raigeki, ookazi] }
    { lp, monsters := [zeroGardna.toMonster pos] }

/-- 对手连锁雷击解放零点守卫士：雷击结算时对手场上已经没有怪兽，这回合对手不受战斗伤害 -/
theorem puzzle28_response :
    ((puzzle28 .attack 800).run [.activate 0 none, .quick 0 none, .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.grave.map Card.name, s.opp.noBattleDamage)) =
      some (0, ["零点守卫士"], true) := by decide

theorem puzzle28_line : (puzzle28 .attack 800).isLethal [.activate 1 none, .pass, .pass] = true := by decide

theorem puzzle28_wins : (puzzle28 .attack 800).Wins := by decide +kernel

theorem puzzle28_lp801 : ¬ (puzzle28 .attack 801).Wins := by decide +kernel

/-- 里侧表示的零点守卫士不能发动效果 -/
theorem puzzle28_face_down :
    ((puzzle28 .faceDown 3800).run [.activate 0 none, .quick 0 none]).isNone = true := by decide

theorem puzzle28_face_down_line :
    (puzzle28 .faceDown 3800).isLethal [.activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle28_face_down_wins : (puzzle28 .faceDown 3800).Wins := by decide +kernel

theorem puzzle28_face_down_lp3801 : ¬ (puzzle28 .faceDown 3801).Wins := by decide +kernel

/-! ## 残局 29：陷阱处理班 A组

对手 3000 基本分，盖放着神圣防护罩 -反射镜力-。自己场上有陷阱处理班 A组（300 攻。对方发动陷阱卡时，
解放这张卡：那次发动无效并破坏，对方回合也能发动）和青眼白龙。

青眼白龙攻击，对手发动神圣防护罩，连锁解放陷阱处理班 A组，神圣防护罩无效，3000。
先用陷阱处理班 A组攻击的话，对手对它发动神圣防护罩，解放它之后这次攻击就停止了，还是只有青眼白龙的 3000。
陷阱处理班 A组换成精灵剑士（1400 攻）的话，神圣防护罩把两只都破坏，一点伤害也打不出。 -/

def puzzle29 (mine : Card) (lp : Nat) : State :=
  State.setup { monsters := [mine.toMonster, blueEyesWhiteDragon.toMonster] }
    { lp, spellTraps := [mirrorForce.toSet] }

/-- 神圣防护罩无效并破坏，陷阱处理班 A组作为代价送去墓地，青眼白龙留在场上 -/
theorem puzzle29_negate :
    ((puzzle29 aTeamTrapDisposalUnit 3000).run [.toBattle, .pass, .pass, .attack 1 none, .pass,
      .activateSet 0 none, .quick 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (["青眼白龙"], ["陷阱处理班 A组"], ["神圣防护罩 -反射镜力-"]) := by decide

theorem puzzle29_line :
    (puzzle29 aTeamTrapDisposalUnit 3000).isLethal [.toBattle, .pass, .pass, .attack 1 none, .pass,
      .activateSet 0 none, .quick 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle29_wins : (puzzle29 aTeamTrapDisposalUnit 3000).Wins := by decide +kernel

theorem puzzle29_lp3001 : ¬ (puzzle29 aTeamTrapDisposalUnit 3001).Wins := by decide +kernel

theorem puzzle29_without : ¬ (puzzle29 celticGuardian 1).Wins := by decide +kernel

/-! ## 残局 30：魔力吸收球体

对手场上有魔力吸收球体（900 攻。对方回合，对方发动魔法卡时，解放这张卡：那次发动无效并破坏）和青眼白龙。
自己场上有青眼白龙，手卡是雷击。

先发动雷击的话，对手解放魔力吸收球体让雷击无效，两只青眼白龙同归于尽，打不出伤害。
不发动雷击，用青眼白龙攻击魔力吸收球体：3000 − 900 = 2100。 -/

def puzzle30 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [raigeki] }
    { lp, monsters := [maryokutai.toMonster, blueEyesWhiteDragon.toMonster] }

/-- 雷击无效：对手只失去了魔力吸收球体，青眼白龙还在 -/
theorem puzzle30_negate :
    ((puzzle30 2100).run [.activate 0 none, .quick 0 none, .pass, .pass]).map
      (fun s => (s.opp.monsters.map (·.name), s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (["青眼白龙"], ["雷击"], ["魔力吸收球体"]) := by decide

theorem puzzle30_line :
    (puzzle30 2100).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle30_wins : (puzzle30 2100).Wins := by decide +kernel

theorem puzzle30_lp2101 : ¬ (puzzle30 2101).Wins := by decide +kernel

/-- 「对方回合才能发动」：自己的魔力吸收球体在自己的回合不能发动 -/
theorem puzzle30_own_turn :
    ((State.setup { monsters := [maryokutai.toMonster], hand := [raigeki] }
      { monsters := [blueEyesWhiteDragon.toMonster] }).run [.activate 0 none, .pass, .quick 0 none]).isNone = true := by
  decide

/-! ## 残局 31：雷魔神-桑迦

对手场上有雷魔神-桑迦（2600 攻。这张卡被攻击的伤害计算时，以攻击的怪兽为对象：那只怪兽的攻击力只在这次伤害计算时
变成 0；表侧表示在场上只能使用 1 次），自己场上有两只青眼白龙。

第一只青眼白龙攻击，伤害计算时对手发动雷魔神-桑迦，青眼白龙攻击力变成 0 被反杀（自己受到 2600 伤害）；
第二只攻击，桑迦的效果已经用过了，3000 − 2600 = 400。
手卡有突进（攻击力上升 700）的话，要留给第二只攻击的青眼白龙：3700 − 2600 = 1100。 -/

def puzzle31 (hand : List Card) (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, blueEyesWhiteDragon.toMonster], hand }
    { lp, monsters := [sangaOfTheThunder.toMonster] }

/-- 第一次攻击：自己的青眼白龙被战斗破坏，自己受到 2600 伤害，对手没有受到伤害 -/
theorem puzzle31_first :
    ((puzzle31 [] 400).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .quick 0 none,
      .pass, .pass]).map (fun s => (s.me.lp, s.me.monsters.length, s.opp.lp)) = some (5400, 1, 400) := by decide

/-- 第二次攻击时不能再发动 -/
theorem puzzle31_once :
    ((puzzle31 [] 400).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .quick 0 none,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .quick 0 none]).isNone = true := by decide

theorem puzzle31_wins : (puzzle31 [] 400).Wins := by decide +kernel

theorem puzzle31_lp401 : ¬ (puzzle31 [] 401).Wins := by decide +kernel

theorem puzzle31_rush_line :
    (puzzle31 [rushRecklessly] 1100).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .quick 0 none, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle31_rush : (puzzle31 [rushRecklessly] 1100).Wins := by decide +kernel

theorem puzzle31_rush_lp1101 : ¬ (puzzle31 [rushRecklessly] 1101).Wins := by decide +kernel

/-! # 第七部分：怪兽效果的发动无效

「怪兽的效果发动时」（死灵骑士、核成守护者、无偿交换）：连锁上最后一环是怪兽的效果的时候才能发动，
包括手坑、诱发效果、起动效果和诱发即时效果。发动无效的话，那一环不再处理；在场上发动的效果，
「那只怪兽破坏」（还表侧表示在场上的话：变成里侧表示的怪兽是另一张卡了）。
死灵骑士的效果是**必发**的（卡的文本是「発動する」，没有「できる」）：能发动的时候必须发动，不能放弃，
也不能先发动别的卡（`State.must_quick`）。无偿交换让对方抽 1 张，对方卡组没有卡的话不能发动。 -/

/-! ## 残局 32：死灵骑士和栗子球

自己场上有死灵骑士（1900 攻。怪兽的效果发动时，解放这张卡：那次发动无效，那只怪兽破坏。不能特殊召唤）
和青眼白龙；对手 3000 基本分，场上没有怪兽，手卡有栗子球。

青眼白龙直接攻击，伤害计算时对手丢弃栗子球，死灵骑士必须连锁（必发），解放自己，栗子球的效果无效：3000。
两只都攻击的话，对手对第一次攻击用栗子球；第一只是死灵骑士的话，无效栗子球要解放攻击中的死灵骑士，
这次攻击就没有了，所以最多 3000。死灵骑士换成精灵剑士（1400 攻）的话，栗子球挡住青眼白龙，只有 1400。 -/

def puzzle32 (mine : Card) (lp : Nat) : State :=
  State.setup { monsters := [mine.toMonster, blueEyesWhiteDragon.toMonster] } { lp, hand := [kuriboh] }

theorem puzzle32_line :
    (puzzle32 doomcaliberKnight 3000).isLethal [.toBattle, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .activate 0 none, .quick 0 none, .pass, .pass] = true := by decide

theorem puzzle32_wins : (puzzle32 doomcaliberKnight 3000).Wins := by decide +kernel

theorem puzzle32_lp3001 : ¬ (puzzle32 doomcaliberKnight 3001).Wins := by decide +kernel

theorem puzzle32_without : (puzzle32 celticGuardian 1400).Wins ∧ ¬ (puzzle32 celticGuardian 1401).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- 死灵骑士的效果是必发的：对手发动栗子球之后，自己不能放弃 -/
theorem puzzle32_forced :
    ((puzzle32 doomcaliberKnight 3000).run [.toBattle, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .activate 0 none, .pass]).isNone = true := by decide

/-- 「不能特殊召唤」：死者苏生不能以墓地里的死灵骑士为对象 -/
theorem puzzle32_no_reborn :
    ((State.setup { hand := [monsterReborn] } { grave := [doomcaliberKnight] }).step
      (.activate 0 (some (.grave .opp 0)))).isNone = true := by decide

/-! ## 残局 33：对手的死灵骑士和食人虫

自己场上有里侧守备表示的食人虫（反转：以场上 1 只怪兽为对象破坏）和青眼白龙；对手场上有死灵骑士。

反转召唤食人虫，以死灵骑士为对象发动效果，对手必须连锁解放死灵骑士（必发）：食人虫的效果无效，食人虫被破坏。
不过对手场上也空了，青眼白龙直接攻击，3000 正好。 -/

def puzzle33 (lp : Nat) : State :=
  State.setup { monsters := [manEaterBug.toMonster .faceDown, blueEyesWhiteDragon.toMonster] }
    { lp, monsters := [doomcaliberKnight.toMonster] }

/-- 食人虫的效果无效，食人虫被破坏；死灵骑士作为代价送去墓地 -/
theorem puzzle33_negate :
    ((puzzle33 3000).run [.changePosition 0, .trigger 0 (some (.monster .opp 0)), .quick 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.monsters.length, s.me.grave.map Card.name,
        s.opp.grave.map Card.name)) =
      some (["青眼白龙"], 0, ["食人虫"], ["死灵骑士"]) := by decide

theorem puzzle33_line :
    (puzzle33 3000).isLethal [.changePosition 0, .trigger 0 (some (.monster .opp 0)), .quick 0 none, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle33_wins : (puzzle33 3000).Wins := by decide +kernel

theorem puzzle33_lp3001 : ¬ (puzzle33 3001).Wins := by decide +kernel

/-! ## 残局 34：无偿交换

先攻的第一个回合，自己场上有加农炮兵和两只精灵剑士，卡组只有昼夜的大火灾（800 伤害）；对手盖放着无偿交换
（反击陷阱。对方发动怪兽的效果时：对方抽 1 张，那次发动无效，那只怪兽破坏）。

加农炮兵的效果被无偿交换无效，加农炮兵被破坏，一点伤害也没有；但是无偿交换让自己抽到了昼夜的大火灾：
800 正好。卡组是空的话，对手反而不能发动无偿交换（要让自己抽 1 张，官方的补充说明）：
加农炮兵解放两只精灵剑士再解放自己，1500。 -/

def puzzle34 (deck : List Card) (lp : Nat) : State :=
  State.setup { monsters := [cannonSoldier.toMonster, celticGuardian.toMonster, celticGuardian.toMonster], deck }
    { lp, spellTraps := [recallCard.toSet] } (firstTurn := true)

/-- 加农炮兵被破坏，解放的精灵剑士也回不来了；自己抽到昼夜的大火灾 -/
theorem puzzle34_negate :
    ((puzzle34 [ookazi] 800).run [.ignite 0 [1] none, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.me.hand.map Card.name, s.me.grave.map Card.name)) =
      some (["精灵剑士"], ["昼夜的大火灾"], ["精灵剑士", "加农炮兵"]) := by decide

theorem puzzle34_line :
    (puzzle34 [ookazi] 800).isLethal [.ignite 0 [1] none, .activateSet 0 none, .pass, .pass,
      .activate 0 none, .pass, .pass] = true := by decide

theorem puzzle34_wins : (puzzle34 [ookazi] 800).Wins := by decide +kernel

theorem puzzle34_lp801 : ¬ (puzzle34 [ookazi] 801).Wins := by decide +kernel

theorem puzzle34_empty_deck : (puzzle34 [] 1500).Wins ∧ ¬ (puzzle34 [] 1501).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## 残局 35：月之书和死灵骑士

先攻的第一个回合，自己场上有加农炮兵和两只精灵剑士，手卡是月之书；对手场上有死灵骑士。

先发动月之书，把死灵骑士变成里侧守备表示：月之书是魔法卡，死灵骑士不能无效它；里侧表示的怪兽不能发动效果。
然后加农炮兵解放两只精灵剑士，再解放自己：500 × 3 = 1500 正好。没有月之书的话，1 点伤害也打不出。

加农炮兵的效果被死灵骑士连锁（必发）之后，再对加农炮兵自己发动月之书的话：加农炮兵变成里侧表示，是另一张卡了，
**不会**被死灵骑士破坏；反转召唤之后还能发动两次，但只有 1000。 -/

def puzzle35 (hand : List Card) (lp : Nat) : State :=
  State.setup { monsters := [cannonSoldier.toMonster, celticGuardian.toMonster, celticGuardian.toMonster], hand }
    { lp, monsters := [doomcaliberKnight.toMonster] } (firstTurn := true)

theorem puzzle35_line :
    (puzzle35 [bookOfMoon] 1500).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass,
      .ignite 0 [1] none, .pass, .pass, .ignite 0 [1] none, .pass, .pass, .ignite 0 [0] none, .pass, .pass] = true := by
  decide +kernel

theorem puzzle35_wins : (puzzle35 [bookOfMoon] 1500).Wins := by decide +kernel

theorem puzzle35_lp1501 : ¬ (puzzle35 [bookOfMoon] 1501).Wins := by decide +kernel

theorem puzzle35_without : ¬ (puzzle35 [] 1).Wins := by decide +kernel

/-- 被无效的加农炮兵变成了里侧表示，没有被破坏；不用月之书的话被破坏 -/
theorem puzzle35_face_down :
    ((puzzle35 [bookOfMoon] 1500).run [.ignite 0 [1] none, .quick 0 none, .activate 0 (some (.monster .mine 0)),
      .pass, .pass]).map (fun s => s.me.monsters.map fun m => (m.name, m.pos)) =
      some [("加农炮兵", .faceDown), ("精灵剑士", .attack)] ∧
    ((puzzle35 [bookOfMoon] 1500).run [.ignite 0 [1] none, .quick 0 none, .pass, .pass]).map
      (fun s => s.me.monsters.map (·.name)) = some ["精灵剑士"] := by decide +kernel

theorem puzzle35_save_line :
    (puzzle35 [bookOfMoon] 1000).isLethal [.ignite 0 [1] none, .quick 0 none, .activate 0 (some (.monster .mine 0)),
      .pass, .pass, .changePosition 0, .pass, .pass, .ignite 0 [1] none, .pass, .pass,
      .ignite 0 [0] none, .pass, .pass] = true := by decide +kernel

/-- 这样打的话，对手 1001 基本分就赢不了了 -/
theorem puzzle35_save_lp1001 :
    ∀ t, (puzzle35 [bookOfMoon] 1001).run [.ignite 0 [1] none, .quick 0 none,
      .activate 0 (some (.monster .mine 0)), .pass, .pass] = some t → ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-! # 第八部分：丢弃手卡的代价和叠返

天罚（怪兽的效果发动时，丢弃 1 张手卡：那次发动无效，那只怪兽破坏）、魔法干扰阵（魔法卡发动时，丢弃 1 张手卡：
那次发动无效，那张卡破坏）：发动时选丢弃哪一张手卡，没有手卡就不能发动。
叠返（通常召唤时发动的怪兽效果发动时：那次发动无效，那只怪兽破坏）：反转召唤时的效果不能无效。 -/

/-! ## 残局 36：天罚和栗子球

自己场上有加农炮兵（解放 1 只怪兽：给与对方 500 伤害）和青眼白龙；对手场上没有怪兽，盖着天罚，手卡是栗子球。

天罚要丢弃 1 张手卡，对手唯一的手卡是栗子球：两张只能用一张。先在主要阶段 1 发动加农炮兵的话，
解放青眼白龙就被天罚无效（加农炮兵也被破坏），解放自己的话对手不管它，留着栗子球挡青眼白龙，只有 500。
所以先进入战斗阶段：加农炮兵直接攻击 1400，青眼白龙被栗子球挡住；主要阶段 2 对手没有手卡了，天罚发动不了，
加农炮兵解放青眼白龙、再解放自己：1400 + 500 + 500 = 2400 正好。
对手手卡还有一张精灵剑士的话，丢弃它发动天罚，只有 1400；对手没有手卡的话，天罚发动不了：3000 + 1400 + 500 + 500 = 5400。 -/

def puzzle36 (hand : List Card) (lp : Nat) : State :=
  State.setup { monsters := [cannonSoldier.toMonster, blueEyesWhiteDragon.toMonster] }
    { lp, hand, spellTraps := [divineWrath.toSet] }

theorem puzzle36_line :
    (puzzle36 [kuriboh] 2400).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .activate 0 none, .pass, .pass, .toMain2, .ignite 0 [1] none, .pass, .pass,
      .ignite 0 [0] none, .pass, .pass] = true := by decide

theorem puzzle36_wins : (puzzle36 [kuriboh] 2400).Wins := by decide +kernel

theorem puzzle36_lp2401 : ¬ (puzzle36 [kuriboh] 2401).Wins := by decide +kernel

theorem puzzle36_two_cards : (puzzle36 [kuriboh, celticGuardian] 1400).Wins ∧
    ¬ (puzzle36 [kuriboh, celticGuardian] 1401).Wins := ⟨by decide +kernel, by decide +kernel⟩

theorem puzzle36_no_hand : (puzzle36 [] 5400).Wins ∧ ¬ (puzzle36 [] 5401).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- 栗子球用掉之后，对手没有手卡可以丢弃，天罚发动不了 -/
theorem puzzle36_no_wrath :
    ((puzzle36 [kuriboh] 2400).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .activate 0 none, .pass, .pass, .toMain2, .ignite 0 [1] none]).map
      (fun s => (s.opp.hand.length, (s.step (.activateSet 0 none [0])).isSome,
        (s.step (.activateSet 0 none [])).isSome)) = some (0, false, false) := by decide

/-! ## 残局 37：魔法干扰阵和月之书

自己场上有青眼白龙，盖着魔法干扰阵，手卡是昼夜的大火灾（800 伤害）；对手 3000 基本分，盖着月之书。

先发动昼夜的大火灾的话，对手连锁月之书把青眼白龙变成里侧表示，手卡空了，魔法干扰阵发动不了：只有 800。
所以留着昼夜的大火灾：青眼白龙攻击，对手发动月之书，丢弃昼夜的大火灾发动魔法干扰阵，3000 正好。
没有手卡的话 1 点伤害也打不出。 -/

def puzzle37 (hand : List Card) (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand, spellTraps := [magicJammer.toSet] }
    { lp, spellTraps := [bookOfMoon.toSet] }

theorem puzzle37_line :
    (puzzle37 [ookazi] 3000).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 (some (.monster .mine 0)), .activateSet 0 none [0], .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle37_wins : (puzzle37 [ookazi] 3000).Wins := by decide +kernel

theorem puzzle37_lp3001 : ¬ (puzzle37 [ookazi] 3001).Wins := by decide +kernel

theorem puzzle37_without : ¬ (puzzle37 [] 1).Wins := by decide +kernel

/-- 先发动昼夜的大火灾、对手连锁月之书的话，手卡空了，魔法干扰阵发动不了；
留着的话，丢弃它发动魔法干扰阵，昼夜的大火灾送去墓地 -/
theorem puzzle37_discard :
    ((puzzle37 [ookazi] 3000).run [.activate 0 none, .activateSet 0 (some (.monster .mine 0)),
      .activateSet 0 none [0]]).isNone ∧
    ((puzzle37 [ookazi] 3000).run [.toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 (some (.monster .mine 0)), .activateSet 0 none [0]]).map
      (fun s => (s.me.hand.length, s.me.grave.map Card.name)) = some (0, ["昼夜的大火灾"]) := by decide

/-! ## 残局 38：叠返

先攻的第一个回合，自己场上有里侧守备表示的热辣辣弓手（召唤·反转召唤成功时给与对方 500 伤害），
手卡也是热辣辣弓手；对手盖着叠返。

通常召唤的热辣辣弓手的效果会被叠返无效（热辣辣弓手被破坏）；反转召唤的热辣辣弓手的效果叠返无效不了：
只有 500，正好。 -/

def puzzle38 (lp : Nat) : State :=
  State.setup { monsters := [achachaArcher.toMonster .faceDown], hand := [achachaArcher] }
    { lp, spellTraps := [pullingTheRug.toSet] } (firstTurn := true)

theorem puzzle38_line : (puzzle38 500).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass] = true := by
  decide

theorem puzzle38_wins : (puzzle38 500).Wins := by decide +kernel

theorem puzzle38_lp501 : ¬ (puzzle38 501).Wins := by decide +kernel

/-- 反转召唤时的效果，叠返不能发动；通常召唤时的效果被叠返无效，那只热辣辣弓手被破坏 -/
theorem puzzle38_rug :
    ((puzzle38 500).run [.changePosition 0, .trigger 0 none, .activateSet 0 none]).isNone ∧
    ((puzzle38 500).run [.summon 0 [], .trigger 0 none, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.pos), s.me.grave.map Card.name, s.opp.lp)) =
      some ([.faceDown], ["热辣辣弓手"], 500) := by decide

/-! # 第九部分：检索和特殊召唤的魔法卡

星球改造（从卡组把 1 张场地魔法加入手卡）、增援、化石调查、召唤师的技艺（从卡组把 1 只满足条件的怪兽加入手卡）、
古之规则、磁力召唤圆 LV2、假种子、光子引导（从手卡把 1 只满足条件的怪兽特殊召唤）：
加入手卡、特殊召唤的是哪一张，效果结算时才选（`.choose`），不满足条件的卡选不了。
效果特殊召唤不占用通常召唤的次数，落穴也不能响应。 -/

/-! ## 残局 39：星球改造

自己场上有精灵剑士（地属性战士族，1400 攻）和魔法剑士 尼奥（光属性魔法师族，1700 攻），手卡是星球改造；
卡组里有大地力量（地属性怪兽攻击力上升 500）、草原（战士族、兽战士族攻击力上升 200）、
暗黑地带（暗属性怪兽攻击力上升 500）和光芒冲击（光属性怪兽攻击力上升 500）。
对手场上有攻击表示的破坏的石人（地属性岩石族，1500 攻）。

场地魔法对双方的怪兽都有效：拿大地力量的话，精灵剑士变成 1900，破坏的石人也变成 2000，谁都打不过它。
拿光芒冲击：尼奥变成 2200，打倒破坏的石人（700），精灵剑士直接攻击（1400），2100 正好。
卡组里只有大地力量的话，干脆不发动它：尼奥打倒破坏的石人（200），精灵剑士直接攻击，1600；只有草原的话 1800。 -/

/-- 卡组里的 4 张场地魔法 -/
def fieldSpells : List Card := [gaiaPower, sogen, mysticPlasmaZone, luminousSpark]

def puzzle39 (deck : List Card) (lp : Nat) : State :=
  State.setup { hand := [terraforming], deck, monsters := [celticGuardian.toMonster, neoTheMagicSwordsman.toMonster] }
    { lp, monsters := [destroyerGolem.toMonster] }

/-- 星球改造结算时选卡组的第 3 张（光芒冲击），发动它，尼奥攻击破坏的石人，精灵剑士直接攻击 -/
theorem puzzle39_line :
    (puzzle39 fieldSpells 2100).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 3 false)),
      .activate 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle39_wins : (puzzle39 fieldSpells 2100).Wins := by decide +kernel

theorem puzzle39_lp2101 : ¬ (puzzle39 fieldSpells 2101).Wins := by decide +kernel

theorem puzzle39_gaia_power : (puzzle39 [gaiaPower] 1600).Wins ∧ ¬ (puzzle39 [gaiaPower] 1601).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem puzzle39_sogen : (puzzle39 [sogen] 1800).Wins ∧ ¬ (puzzle39 [sogen] 1801).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- 星球改造只能拿场地魔法，拿不了怪兽 -/
theorem puzzle39_no_monster :
    ((puzzle39 (alexandriteDragon :: fieldSpells) 2100).run
      [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false))]).isNone := by decide

/-! ## 残局 40：光子引导和神圣防护罩

自己场上有精灵剑士（1400 攻），手卡是光子引导（速攻魔法：从手卡把 1 只 4 星以下的光属性怪兽攻击表示特殊召唤）
和紫翠玉龙（光属性，2000 攻）；对手盖着神圣防护罩 -反射镜力-。

在主要阶段把紫翠玉龙召唤出来的话，神圣防护罩会把两只一起破坏。光子引导是速攻魔法，战斗阶段也能发动：
先用精灵剑士攻击，对手发动神圣防护罩的话，再用光子引导特殊召唤紫翠玉龙攻击（2000）；
对手不发动的话，精灵剑士打进 1400，紫翠玉龙攻击时对手才发动。对手会选少的那个：1400 正好。
没有光子引导的话 1 点伤害也打不出。 -/

def puzzle40 (hand : List Card) (lp : Nat) : State :=
  State.setup { hand, monsters := [celticGuardian.toMonster] } { lp, spellTraps := [mirrorForce.toSet] }

/-- 对手对精灵剑士的攻击发动神圣防护罩的话：战斗阶段发动光子引导，特殊召唤紫翠玉龙攻击 -/
theorem puzzle40_line :
    (puzzle40 [photonLead, alexandriteDragon] 2000).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 none, .pass, .pass, .activate 0 none, .pass, .pass, .choose (some (.hand 0 false)),
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle40_wins : (puzzle40 [photonLead, alexandriteDragon] 1400).Wins := by decide +kernel

theorem puzzle40_lp1401 : ¬ (puzzle40 [photonLead, alexandriteDragon] 1401).Wins := by decide +kernel

theorem puzzle40_without : ¬ (puzzle40 [alexandriteDragon] 1).Wins := by decide +kernel

/-! ## 残局 41：召唤师的技艺、古之规则和落穴

手卡是召唤师的技艺（从卡组把 1 只 5 星以上的通常怪兽加入手卡）、古之规则（从手卡把 1 只 5 星以上的通常怪兽特殊召唤）
和紫翠玉龙（4 星，2000 攻）；卡组里有超传导恐兽（8 星，3300 攻，效果怪兽）和青眼白龙（8 星，3000 攻，通常怪兽）。
对手盖着落穴（对方通常召唤、反转召唤攻击力 1000 以上的怪兽时，把它破坏）。

召唤师的技艺只能拿青眼白龙（超传导恐兽是效果怪兽），古之规则把它特殊召唤出来，落穴不能响应特殊召唤；
通常召唤的紫翠玉龙会被落穴破坏：3000 正好。对手没有落穴的话 5000。 -/

def puzzle41 (oppSet : List SetCard) (lp : Nat) : State :=
  State.setup
    { hand := [summonersArt, ancientRules, alexandriteDragon], deck := [superConductorTyranno, blueEyesWhiteDragon] }
    { lp, spellTraps := oppSet }

/-- 召唤师的技艺拿卡组的第 1 张（青眼白龙），古之规则特殊召唤手卡的第 1 张（青眼白龙） -/
theorem puzzle41_line :
    (puzzle41 [trapHole.toSet] 3000).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false)),
      .activate 0 none, .pass, .pass, .choose (some (.hand 1 false)), .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle41_wins : (puzzle41 [trapHole.toSet] 3000).Wins := by decide +kernel

theorem puzzle41_lp3001 : ¬ (puzzle41 [trapHole.toSet] 3001).Wins := by decide +kernel

theorem puzzle41_no_trap : (puzzle41 [] 5000).Wins ∧ ¬ (puzzle41 [] 5001).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- 召唤师的技艺拿不了超传导恐兽（效果怪兽），古之规则特殊召唤不了紫翠玉龙（4 星） -/
theorem puzzle41_filters :
    ((puzzle41 [trapHole.toSet] 3000).run [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false))]).isNone ∧
    ((puzzle41 [trapHole.toSet] 3000).run [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false)),
      .activate 0 none, .pass, .pass, .choose (some (.hand 0 false))]).isNone := by decide

/-! # 第十部分：按系列检索和特殊召唤

「从卡组把 1 只「元素英雄」怪兽加入手卡」（E-紧急呼唤）这样按系列（字段）选卡的效果，选的卡必须属于那个系列
（`Card.series`，按卡牌数据填）。宝石犰狳属于「宝石」系列，但不是「宝石骑士」。 -/

/-! ## 残局 42：E-紧急呼唤和古之规则

在 `PuzzlesHeavy.lean` 里：「2401 赢不了」那一条（`puzzle42_lp2401`）一次检查整个局面的话内核要约 11 GB 内存，
单独放一个文件先编译，不和这里的残局同时证明（现在按第一步分开检查，`State.no_win_split`，峰值约 5.4 GB）。 -/

/-! ## 残局 43：守墓的侦察者

自己场上有里侧守备表示的守墓的侦察者（1200 攻。反转：从卡组把 1 只攻击力 1500 以下的「守墓」怪兽特殊召唤），
卡组里有守墓的侦察者、青眼白龙和守墓的长枪兵（1500 攻，贯穿）；对手场上有里侧守备表示的埴轮（守备力 500）。

反转召唤守墓的侦察者，效果特殊召唤守墓的长枪兵；长枪兵攻击埴轮，贯穿 1000，侦察者直接攻击 1200：2200 正好。
反过来让侦察者打倒埴轮、长枪兵直接攻击的话只有 1500。卡组里只有守墓的侦察者的话 1200。 -/

def puzzle43 (deck : List Card) (lp : Nat) : State :=
  State.setup { deck, monsters := [gravekeepersSpy.toMonster .faceDown] } { lp, monsters := [haniwa.toMonster .faceDown] }

/-- 卡组：守墓的侦察者、青眼白龙、守墓的长枪兵 -/
def gravekeeperDeck : List Card := [gravekeepersSpy, blueEyesWhiteDragon, gravekeepersSpearSoldier]

/-- 反转召唤，效果特殊召唤卡组的第 2 张（长枪兵）；长枪兵攻击埴轮，侦察者直接攻击 -/
theorem puzzle43_line :
    (puzzle43 gravekeeperDeck 2200).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 2 false)), .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle43_wins : (puzzle43 gravekeeperDeck 2200).Wins := by decide +kernel

theorem puzzle43_lp2201 : ¬ (puzzle43 gravekeeperDeck 2201).Wins := by decide +kernel

theorem puzzle43_spy_only : (puzzle43 [gravekeepersSpy] 1200).Wins ∧ ¬ (puzzle43 [gravekeepersSpy] 1201).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## 残局 44：宝石犰狳、落穴和叠返

手卡是宝石犰狳（1700 攻；通常召唤成功时，可以从卡组把 1 只「宝石骑士」怪兽加入手卡）和古之规则，
卡组里有宝石犰狳、宝石骑士·红榴（4 星，1900 攻）和宝石骑士·白晶（7 星，2450 攻，通常怪兽）。

对手什么都没有的话：宝石犰狳拿白晶，古之规则特殊召唤它，1700 + 2450 = 4150。宝石犰狳不是「宝石骑士」，拿不了另一张宝石犰狳。
对手盖着落穴：落穴破坏宝石犰狳，但宝石犰狳的效果照样结算，拿来的白晶照样能特殊召唤：2450。
对手盖着叠返：发动效果的话，叠返让它无效并破坏宝石犰狳，什么都拿不到；所以干脆不发动，宝石犰狳直接攻击：1700。 -/

def puzzle44 (oppSet : List SetCard) (lp : Nat) : State :=
  State.setup { hand := [gemArmadillo, ancientRules], deck := [gemArmadillo, gemKnightGarnet, gemKnightCrystal] }
    { lp, spellTraps := oppSet }

/-- 对手对宝石犰狳的效果连锁落穴；效果结算时拿卡组的第 2 张（白晶），古之规则特殊召唤它 -/
theorem puzzle44_line :
    (puzzle44 [trapHole.toSet] 2450).isLethal [.summon 0 [], .trigger 0 none, .activateSet 0 none, .pass, .pass,
      .choose (some (.deck 2 false)), .activate 0 none, .pass, .pass, .choose (some (.hand 0 false)),
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle44_trap_hole : (puzzle44 [trapHole.toSet] 2450).Wins ∧ ¬ (puzzle44 [trapHole.toSet] 2451).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem puzzle44_no_trap : (puzzle44 [] 4150).Wins ∧ ¬ (puzzle44 [] 4151).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem puzzle44_rug : (puzzle44 [pullingTheRug.toSet] 1700).Wins ∧ ¬ (puzzle44 [pullingTheRug.toSet] 1701).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- 宝石犰狳拿不了另一张宝石犰狳；对手用叠返的话，宝石犰狳被破坏，什么都没拿到 -/
theorem puzzle44_filters :
    ((puzzle44 [] 4150).run [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]).isNone ∧
    ((puzzle44 [pullingTheRug.toSet] 1700).run [.summon 0 [], .trigger 0 none, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.hand.map Card.name, s.me.grave.map Card.name)) =
      some (0, ["古之规则"], ["宝石犰狳"]) := by decide


/-! # 第十一部分：按系列选卡，包括魔法陷阱卡

「从卡组把 1 张「卡通」卡加入手卡」（卡通目录）这样的效果，选的不只是怪兽：这个系列的魔法卡、陷阱卡也可以
（`CardSort.any`）；「1 张装备魔法卡」（名工 虎铁）、「1 张场地魔法卡」（惑星探查车）只选这种魔法卡（`CardSort.spell`），
「1 张「宝玉」魔法·陷阱卡」（虹之桥梁）只选这个系列的魔法卡和陷阱卡（`CardSort.spellTrap`）。
系列记在卡上（`Card.series`），魔法陷阱卡也有。 -/

/-! ## 残局 45：卡通目录

手卡是卡通目录（从卡组把 1 张「卡通」卡加入手卡）和强欲之壶，卡组从上到下是卡通鳄鱼（4 星，800 攻，通常怪兽）、
卡通目录、昼夜的大火灾、昼夜的大火灾（给与对手 800 伤害）。对手什么都没有。

卡通目录本身也是「卡通」卡：先用卡通目录拿另一张卡通目录，再用它拿卡通鳄鱼，卡组只剩两张昼夜的大火灾，
强欲之壶正好把它们抽上来：800 + 800，再加上卡通鳄鱼直接攻击 800，2400 正好。
先拿卡通鳄鱼的话，强欲之壶抽到的是卡通目录和一张昼夜的大火灾，卡组里再没有「卡通」卡，抽到的卡通目录发动不了。 -/

/-- 卡组：卡通鳄鱼、卡通目录、昼夜的大火灾、昼夜的大火灾 -/
def toonDeck : List Card := [toonAlligator, toonTableOfContents, ookazi, ookazi]

def puzzle45 (lp : Nat) : State :=
  State.setup { hand := [toonTableOfContents, potOfGreed], deck := toonDeck } { lp }

/-- 卡通目录拿卡组的第 1 张（卡通目录），它再拿第 0 张（卡通鳄鱼）；强欲之壶抽两张昼夜的大火灾 -/
theorem puzzle45_line :
    (puzzle45 2400).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false)),
      .activate 1 none, .pass, .pass, .choose (some (.deck 0 false)), .activate 0 none, .pass, .pass,
      .activate 1 none, .pass, .pass, .activate 1 none, .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle45_wins : (puzzle45 2400).Wins := by decide +kernel

theorem puzzle45_lp2401 : ¬ (puzzle45 2401).Wins := by decide +kernel

/-- 卡通目录拿到的卡通目录在手卡里（魔法卡也能拿）；昼夜的大火灾不是「卡通」卡，拿不了 -/
theorem puzzle45_filters :
    ((puzzle45 2400).run [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false))]).map
      (fun s => (s.me.hand.map Card.name, s.me.deck.map Card.name)) =
      some (["强欲之壶", "卡通目录"], ["卡通鳄鱼", "昼夜的大火灾", "昼夜的大火灾"]) ∧
    ((puzzle45 2400).run [.activate 0 none, .pass, .pass, .choose (some (.deck 2 false))]).isNone := by decide

/-! ## 残局 46：名工 虎铁

自己场上有里侧守备表示的名工 虎铁（炎属性兽战士族，500 攻。反转：从卡组把 1 张装备魔法卡加入手卡）和精灵剑士
（地属性战士族，1400 攻）。卡组里有传说之剑（战士族，攻击力上升 300）、魔性之月（兽战士族，攻击力上升 300）、
昼夜的大火灾和灼热之枪（炎属性，攻击力上升 400）。对手什么都没有。

反转召唤名工 虎铁，拿灼热之枪装备给它：900 + 1400 = 2300 正好。传说之剑装备精灵剑士、魔性之月装备虎铁都只有 2200；
昼夜的大火灾不是装备魔法，拿不了。 -/

/-- 卡组：传说之剑、魔性之月、昼夜的大火灾、灼热之枪 -/
def equipDeck : List Card := [legendarySword, mysticalMoon, ookazi, burningSpear]

def puzzle46 (deck : List Card) (lp : Nat) : State :=
  State.setup { deck, monsters := [ironBlacksmithKotetsu.toMonster .faceDown, celticGuardian.toMonster] } { lp }

/-- 反转召唤，效果拿卡组的第 3 张（灼热之枪），装备给名工 虎铁，两只怪兽直接攻击 -/
theorem puzzle46_line :
    (puzzle46 equipDeck 2300).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 3 false)), .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle46_wins : (puzzle46 equipDeck 2300).Wins := by decide +kernel

theorem puzzle46_lp2301 : ¬ (puzzle46 equipDeck 2301).Wins := by decide +kernel

/-- 没有灼热之枪的话 2200 -/
theorem puzzle46_no_spear :
    (puzzle46 [legendarySword, mysticalMoon, ookazi] 2200).Wins ∧
      ¬ (puzzle46 [legendarySword, mysticalMoon, ookazi] 2201).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- 名工 虎铁拿不了昼夜的大火灾（通常魔法，不是装备魔法） -/
theorem puzzle46_not_equip :
    ((puzzle46 equipDeck 2300).run [.changePosition 0, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 2 false))]).isNone := by decide

/-! ## 残局 47：惑星探查车

自己场上有惑星探查车（地属性机械族，1000 攻。起动效果：把这张卡解放，从卡组把 1 张场地魔法卡加入手卡）
和两只魔法剑士 尼奥（光属性，1700 攻），对手场上有攻击表示的双生精灵（地属性，1900 攻）。
卡组里有大地力量（地属性攻击力上升 500）、酸雨（地属性攻击力下降 500）、昼夜的大火灾和光芒冲击（光属性攻击力上升 500）。

不发动效果的话谁也打不过双生精灵。惑星探查车自己是地属性，但大地力量也让双生精灵变成 2400；
酸雨让双生精灵变成 1400：300 + 1700 = 2000；光芒冲击让两只魔法剑士 尼奥变成 2200：300 + 2200 = 2500 正好。 -/

/-- 卡组：大地力量、酸雨、昼夜的大火灾、光芒冲击 -/
def fieldDeck : List Card := [gaiaPower, acidicDownpour, ookazi, luminousSpark]

def puzzle47 (deck : List Card) (lp : Nat) : State :=
  State.setup { deck, monsters := [planetPathfinder.toMonster, neoTheMagicSwordsman.toMonster,
    neoTheMagicSwordsman.toMonster] } { lp, monsters := [geminiElf.toMonster] }

/-- 解放惑星探查车（代价是解放自己：`.ignite 0 [0] none`），拿卡组的第 3 张（光芒冲击）发动；
一只魔法剑士 尼奥攻击双生精灵，另一只直接攻击 -/
theorem puzzle47_line :
    (puzzle47 fieldDeck 2500).isLethal [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 3 false)),
      .activate 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle47_wins : (puzzle47 fieldDeck 2500).Wins := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- 按第一步分开检查（`State.no_win_split`），每次内核检查的内存少很多 -/
theorem puzzle47_lp2501 : ¬ (puzzle47 fieldDeck 2501).Wins := by
  refine State.no_win_split
    [.changePosition 0, .changePosition 1, .changePosition 2, .toBattle, .ignite 0 [0] none] ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxHeartbeats 400000 in
/-- 没有光芒冲击的话，酸雨最好：2000；只有大地力量的话一点伤害也给不了 -/
theorem puzzle47_no_spark :
    (puzzle47 [gaiaPower, acidicDownpour, ookazi] 2000).Wins ∧
      ¬ (puzzle47 [gaiaPower, acidicDownpour, ookazi] 2001).Wins ∧ ¬ (puzzle47 [gaiaPower, ookazi] 1).Wins :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 惑星探查车拿不了昼夜的大火灾（不是场地魔法） -/
theorem puzzle47_not_field :
    ((puzzle47 fieldDeck 2500).run [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 2 false))]).isNone := by
  decide

/-- **虹之桥梁**（从卡组把 1 张「宝玉」魔法·陷阱卡加入手卡）：卡组里的卡通目录、灼热之枪是魔法卡但不是「宝玉」，
青眼白龙是怪兽，都拿不了，所以发动不了 -/
theorem rainbowBridge_needs_crystal :
    ((State.setup { hand := [rainbowBridge], deck := [toonTableOfContents, burningSpear, blueEyesWhiteDragon] } {}).run
      [.activate 0 none]).isNone := by decide


/-! # 第十二部分：「除了……以外」和按陷阱卡的种类选卡

「从卡组把「子狸 当当」以外的 1 只兽族·2 星怪兽特殊召唤」这样的效果，写在「除了……以外」里的卡名不能选
（`CardFilter.except`）。「1 张反击陷阱」这样的条件只选这种陷阱卡（`CardSort.trap`）。 -/

/-! ## 残局 48：子狸 当当

自己场上有里侧守备表示的子狸 当当（兽族 2 星，0 攻。反转：从卡组把「子狸 当当」以外的 1 只兽族·2 星怪兽特殊召唤），
手卡是青眼白龙；卡组里有子狸 当当和巴比伦（兽族 2 星，700 攻）。对手什么都没有。

反转召唤子狸 当当，效果特殊召唤巴比伦，解放它们两只上级召唤青眼白龙：3000 正好。
效果不能特殊召唤另一只子狸 当当；卡组里只有子狸 当当的话，效果什么也叫不出来，一点伤害也给不了。 -/

def puzzle48 (deck : List Card) (lp : Nat) : State :=
  State.setup { hand := [blueEyesWhiteDragon], deck, monsters := [babyRaccoonTantan.toMonster .faceDown] } { lp }

/-- 反转召唤，效果特殊召唤卡组的第 1 张（巴比伦）；解放两只上级召唤青眼白龙，直接攻击 -/
theorem puzzle48_line :
    (puzzle48 [babyRaccoonTantan, meotoko] 3000).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 1 false)), .summon 0 [0, 1], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle48_wins : (puzzle48 [babyRaccoonTantan, meotoko] 3000).Wins := by decide +kernel

theorem puzzle48_lp3001 : ¬ (puzzle48 [babyRaccoonTantan, meotoko] 3001).Wins := by decide +kernel

/-- 效果特殊召唤不了另一只子狸 当当；卡组里只有子狸 当当的话一点伤害也给不了 -/
theorem puzzle48_except :
    ((puzzle48 [babyRaccoonTantan, meotoko] 3000).run [.changePosition 0, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false))]).isNone ∧ ¬ (puzzle48 [babyRaccoonTantan] 1).Wins :=
  ⟨by decide, by decide +kernel⟩

/-! ## 残局 49：武器召唤师

自己场上有里侧守备表示的武器召唤师（1600 攻。反转：从卡组把 1 张「守护者」卡加入手卡，
除了精灵剑士、守城的翼龙、翼龙、冥界的番人、可靠的守护者），手卡是光子引导（从手卡把 1 只光属性 4 星以下的怪兽
攻击表示特殊召唤）和精灵剑士（1400 攻）；卡组里有精灵剑士、核成守护者（地属性 4 星，1900 攻）、
金属守护者（5 星，1150 攻）和王室前的守护者（光属性 4 星，1650 攻）。对手什么都没有。

反转召唤武器召唤师，拿王室前的守护者，用光子引导特殊召唤它，再通常召唤手卡的精灵剑士：1600 + 1650 + 1400 = 4650 正好。
拿攻击力更高的核成守护者的话，只能通常召唤它或者精灵剑士其中一只：3500。卡组里的精灵剑士不能拿。 -/

/-- 卡组：精灵剑士、核成守护者、金属守护者、王室前的守护者 -/
def guardianDeck : List Card := [celticGuardian, koakiMeiruGuardian, metalGuardian, guardianOfTheThroneRoom]

def puzzle49 (lp : Nat) : State :=
  State.setup { hand := [photonLead, celticGuardian], monsters := [arsenalSummoner.toMonster .faceDown], deck := guardianDeck }
    { lp }

/-- 反转召唤，效果拿卡组的第 3 张（王室前的守护者），光子引导特殊召唤它，通常召唤精灵剑士，三只直接攻击 -/
theorem puzzle49_line :
    (puzzle49 4650).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.deck 3 false)),
      .activate 0 none, .pass, .pass, .choose (some (.hand 1 false)), .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle49_wins : (puzzle49 4650).Wins := by decide +kernel

theorem puzzle49_lp4651 : ¬ (puzzle49 4651).Wins := by decide +kernel

/-- 武器召唤师拿不了卡组里的精灵剑士 -/
theorem puzzle49_except :
    ((puzzle49 4650).run [.changePosition 0, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false))]).isNone := by decide

/-- **雷电哥哥**（光属性雷族 4 星。通常召唤成功时，可以从卡组把「雷电哥哥」以外的 1 只雷族·光属性·4 星怪兽加入手卡）：
卡组里只有另一只雷电哥哥和王室前的守护者（光属性 4 星，但是机械族）的话，效果发动不了 -/
theorem brohunder_except :
    ((State.setup { hand := [brohunder], deck := [brohunder, guardianOfTheThroneRoom] } {}).run
      [.summon 0 [], .trigger 0 none]).isNone := by decide

/-- **按陷阱卡的种类选卡**：「1 张反击陷阱」的条件选得到魔法干扰阵和叠返（反击陷阱），
选不到神圣防护罩 -反射镜力-（通常陷阱）和活死人的呼声（永续陷阱） -/
theorem counterTrap_filter :
    [mirrorForce, magicJammer, pullingTheRug, callOfTheHaunted].map ({ sort := .trap (some .counter) } : CardFilter).matches =
      [false, true, true, false] := by decide

/-! # 第十三部分：「这个卡名的卡 1 回合只能发动 1 张」

篝火（从卡组把 1 只 4 星以下的炎族怪兽加入手卡）这样的卡，发动过一张，这回合就不能再发动同名卡了
（`Card.once`）。不过发动被无效的话这次不算，还能再发动同名卡（`State.resolveBody_negated_once`）：
ygopro 也是这样处理的（`EFFECT_COUNT_CODE_OATH`），官方 Q&A 对「限制魔法・陷阱卡发动次数的效果」也是这样裁定的
（fid 11730：发动被无效的那一回合还能再发动一次）。怪兽效果的「1 回合只能使用 1 次」不一样，被无效也算用过（`State.used`）。 -/

/-! ## 残局 50：两张篝火

手卡是两张篝火（或者篝火和增援：从卡组把 1 只 4 星以下的战士族怪兽加入手卡）；卡组里有火炎木人18（炎族 4 星，1850 攻）
和暗魔界的战士 暗黑之剑（战士族 4 星，1800 攻）。对手盖着魔法干扰阵（魔法卡发动时，丢弃 1 张手卡发动，
那个发动无效并破坏），手卡是青眼白龙。

两张篝火是两次机会：第一张被魔法干扰阵无效的话，这次发动不算，第二张照样能发动，拿到火炎木人18：1850 正好。
对手不无效第一张的话，第一张就拿到了火炎木人18（这时第二张不能发动了）。
篝火和增援反而差一些：对手无效篝火，增援只能拿暗黑之剑，1800。 -/

def puzzle50 (hand : List Card) (lp : Nat) : State :=
  State.setup { hand, deck := [blazingInpachi, darkBlade] }
    { lp, hand := [blueEyesWhiteDragon], spellTraps := [magicJammer.toSet] }

/-- 发动篝火，对手丢弃青眼白龙发动魔法干扰阵无效它；再发动另一张篝火拿火炎木人18，通常召唤，直接攻击 -/
theorem puzzle50_line :
    (puzzle50 [bonfire, bonfire] 1850).isLethal [.activate 0 none, .activateSet 0 none [0], .pass, .pass,
      .activate 0 none, .pass, .pass, .choose (some (.deck 0 false)), .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle50_wins : (puzzle50 [bonfire, bonfire] 1850).Wins := by decide +kernel

theorem puzzle50_lp1851 : ¬ (puzzle50 [bonfire, bonfire] 1851).Wins := by decide +kernel

/-- 第一张篝火被无效之后，记下的卡名去掉了，第二张篝火可以发动 -/
theorem puzzle50_negated :
    ((puzzle50 [bonfire, bonfire] 1850).run [.activate 0 none, .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.me.locked, s.me.hand.map Card.name, (s.step (.activate 0 none)).isSome)) =
      some ([], ["篝火"], true) := by decide

/-- 第一张篝火结算了（拿到火炎木人18）的话，篝火这个卡名记着，第二张篝火这回合不能发动 -/
theorem puzzle50_resolved :
    ((puzzle50 [bonfire, bonfire] 1850).run [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.locked, s.me.hand.map Card.name, (s.step (.activate 0 none)).isSome)) =
      some (["篝火"], ["篝火", "火炎木人18"], false) := by decide

/-- 篝火和增援只能打出 1800：对手无效篝火，增援拿暗黑之剑 -/
theorem puzzle50_reinforcement :
    (puzzle50 [bonfire, reinforcementOfTheArmy] 1800).Wins ∧ ¬ (puzzle50 [bonfire, reinforcementOfTheArmy] 1801).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## 残局 51：篝火和月之书

手卡是两张篝火，盖着魔法干扰阵；卡组里有火炎木人18（1850 攻）。对手盖着月之书（以场上 1 只表侧表示怪兽为对象，
那只怪兽变成里侧守备表示）。

发动篝火拿火炎木人18，通常召唤；对手发动月之书的话，丢弃第二张篝火发动魔法干扰阵：1850 正好。
第二张篝火这回合不能发动，但还能作为魔法干扰阵的代价丢弃。只有一张篝火的话，召唤之后手卡空了，
魔法干扰阵发动不了，1 点伤害也打不出。 -/

def puzzle51 (hand : List Card) (lp : Nat) : State :=
  State.setup { hand, deck := [blazingInpachi], spellTraps := [magicJammer.toSet] }
    { lp, spellTraps := [bookOfMoon.toSet] }

/-- 篝火拿火炎木人18，通常召唤；对手发动月之书，丢弃篝火发动魔法干扰阵；直接攻击 -/
theorem puzzle51_line :
    (puzzle51 [bonfire, bonfire] 1850).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .summon 1 [], .pass, .activateSet 0 (some (.monster .mine 0)), .activateSet 0 none [0], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle51_wins : (puzzle51 [bonfire, bonfire] 1850).Wins := by decide +kernel

theorem puzzle51_lp1851 : ¬ (puzzle51 [bonfire, bonfire] 1851).Wins := by decide +kernel

theorem puzzle51_one : ¬ (puzzle51 [bonfire] 1).Wins := by decide +kernel

/-! # 第十四部分：按卡名计算的「1 回合 1 次」

「这个卡名的效果 1 回合只能使用 1 次」按卡名记：同名的另一只怪兽、离场之后再回来的这一只，这回合都不能再用这个效果
（诱发效果是 `TrigAbility.once`，起动效果和诱发即时效果是 `nameOnce`）。只写「1 回合 1 次」的起动效果记在怪兽上，
离场之后再回来又能发动。 -/

/-! ## 残局 52：两只游击风筝

自己场上有两只游击风筝（恶魔族 4 星，1600 攻。这张卡从场上送去墓地的场合，给与对方 500 伤害。
「游击风筝」的效果 1 回合只能使用 1 次），手卡是青眼白龙。对手什么都没有。

两只游击风筝先直接攻击（3200），到主要阶段 2 再解放它们两只上级召唤青眼白龙：两只同时送去墓地，效果只有一只能发动，
500，一共 3700 正好。主要阶段 1 就上级召唤的话，青眼白龙攻击加上 500 只有 3500。
如果游击风筝没有这个限制，两只的效果都能发动，能打出 4200。 -/

def puzzle52 (kite : Card) (lp : Nat) : State :=
  State.setup { hand := [blueEyesWhiteDragon], monsters := [kite.toMonster, kite.toMonster] } { lp }

/-- 两只游击风筝直接攻击；主要阶段 2 解放它们上级召唤青眼白龙，发动其中一只的效果，另一只的效果跳过 -/
theorem puzzle52_line :
    (puzzle52 guerillaKite 3700).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .toMain2, .summon 0 [0, 1], .trigger 0 none, .pass, .pass,
      .pass] = true := by decide

theorem puzzle52_wins : (puzzle52 guerillaKite 3700).Wins := by decide +kernel

theorem puzzle52_lp3701 : ¬ (puzzle52 guerillaKite 3701).Wins := by decide +kernel

/-- 第一只游击风筝的效果发动之后，第二只的效果不能发动 -/
theorem puzzle52_second :
    ((puzzle52 guerillaKite 3700).run [.summon 0 [0, 1], .trigger 0 none]).map
      (fun s => (s.pending.length, (s.step (.trigger 0 none)).isSome)) = some (1, false) := by decide

/-- 没有这个限制的话（假想的卡），两只的效果都能发动，能打出 4200 -/
def unlimitedKite : Card :=
  { guerillaKite with
    kind := .monster { level := 4, atk := 1600, dfn := 200, race := .fiend, attr := .fire,
                       trigger := some { when := .toGrave, effect := .damage 500 0 } } }

theorem puzzle52_unlimited : (puzzle52 unlimitedKite 4200).Wins := by decide +kernel

/-! ## 光子蜥蜴

光子蜥蜴（光属性 3 星。把这张卡解放才能发动。从卡组把 1 只 4 星以下的名字带有「光子」的怪兽加入手卡。
「光子蜥蜴」的效果 1 回合只能使用 1 次）：自己场上的两只光子蜥蜴只有一只能发动效果；
用死者苏生把解放了的那只特殊召唤回来，它是一张新的卡（没有用过「1 回合 1 次」），但是效果照样不能发动。
如果只写「1 回合 1 次」（假想的卡），第二只就能发动。 -/

/-- 自己场上两只光子蜥蜴，手卡是死者苏生，卡组里两只光子蜥蜴 -/
def lizardField : List Monster := [photonLizard.toMonster, photonLizard.toMonster]

def lizards : State := State.setup { hand := [monsterReborn], monsters := lizardField, deck := [photonLizard, photonLizard] } {}

/-- 第一只光子蜥蜴解放自己检索之后，卡名记了下来，另一只的效果不能发动 -/
theorem photonLizard_twice :
    (lizards.run [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.hand.map Card.name, s.used, (s.step (.ignite 0 [0] none)).isSome)) =
      some (["死者苏生", "光子蜥蜴"], [(.mine, "光子蜥蜴", .ignition)], false) := by decide

/-- 用死者苏生把解放了的光子蜥蜴特殊召唤回来：它没有用过「1 回合 1 次」，但是效果照样不能发动 -/
theorem photonLizard_reborn :
    (lizards.run [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 false)),
      .activate 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.monsters.map Monster.onceUsed, (s.step (.ignite 1 [1] none)).isSome)) =
      some (["光子蜥蜴", "光子蜥蜴"], [false, false], false) := by decide

/-- 只写「1 回合 1 次」的假想的光子蜥蜴：第二只还能发动 -/
def softLizard : Card :=
  { photonLizard with
    kind := .monster { level := 3, atk := 900, dfn := 1200, race := .dragon, attr := .light,
                       ignition := some { effect := .trig (.search { series := some "Photon", maxLevel := 4 } false),
                                          cost := .self, once := true } } }

theorem softLizard_twice :
    ((State.setup { monsters := [softLizard.toMonster, softLizard.toMonster], deck := [photonLizard, photonLizard] } {}).run
      [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.step (.ignite 0 [0] none)).isSome) = some true := by decide

/-! # 第十五部分：融合、同调、超量、连接召唤

额外卡组（`Player.extra`）的怪兽不能通常召唤，要用各自的方法特殊召唤：

* **融合召唤**：用融合（自己的手卡·场上的怪兽作为融合素材）这样的魔法卡，把融合怪兽卡写着的素材送去墓地，
  从额外卡组融合召唤。素材在结算时选（`.choose (some (.fusion i hs fs d))`：额外卡组的第 `i` 张，
  第 `hs` 张手卡和第 `fs` 只自己的怪兽作为素材，`d` 为真时守备表示）。
* **同调召唤**：自己场上表侧表示的 1 只调整和调整以外的怪兽，等级合计等于同调怪兽的等级，送去墓地。
* **超量召唤**：自己场上表侧表示的、等级相同的怪兽，重叠起来放在超量怪兽下面作为超量素材（不送去墓地）。
  超量怪兽离场的话，超量素材送去墓地。
* **连接召唤**：自己场上表侧表示的怪兽送去墓地；连接怪兽可以算作和它的连接标记一样多的素材。连接怪兽总是攻击表示。

同调、超量、连接召唤是 `.extraSummon i ts d z`：额外卡组的第 `i` 张，素材是自己的第 `ts` 只怪兽（编号从小到大），
放在 `z`（不写的话是主要怪兽区 `.main`；连接怪兽要放在额外怪兽区 `.emz r` 或者有连接标记指着的一格 `.col c`，
见第十六部分），只能在自己的主要阶段、开放状态下进行，召唤成功之后打开响应窗口。 -/

/-! ## 残局 53：青眼究极龙

手卡是融合和两只青眼白龙，场上有一只青眼白龙（3000 攻），额外卡组是青眼究极龙
（光属性龙族 12 星，4500 攻。「青眼白龙」＋「青眼白龙」＋「青眼白龙」）。对手 4500 基本分，场上没有怪兽。

场上的青眼白龙直接攻击只有 3000；融合手卡的两只和场上的一只，青眼究极龙直接攻击：4500 正好。 -/

def puzzle53 (lp : Nat) : State :=
  State.setup { hand := [polymerization, blueEyesWhiteDragon, blueEyesWhiteDragon],
                monsters := [blueEyesWhiteDragon.toMonster], extra := [blueEyesUltimateDragon] } { lp }

/-- 发动融合；结算时选额外卡组的青眼究极龙，素材是第 0、1 张手卡和自己的第 0 只怪兽，攻击表示；直接攻击 -/
theorem puzzle53_line :
    (puzzle53 4500).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [0] false)),
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle53_wins : (puzzle53 4500).Wins := by decide +kernel

theorem puzzle53_lp4501 : ¬ (puzzle53 4501).Wins := by decide +kernel

/-- 融合召唤之后：三只青眼白龙和融合都在墓地 -/
theorem puzzle53_grave :
    ((puzzle53 4500).run [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [0] false))]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.grave.map Card.name, s.me.extra.length)) =
      some (["青眼究极龙"], ["青眼白龙", "青眼白龙", "青眼白龙", "融合"], 0) := by decide

/-! ## 残局 54：瞬间融合

自己场上有暗黑骑士 盖亚（2300 攻）和诅咒之龙（2000 攻），手卡是瞬间融合（速攻魔法。从自己场上把融合怪兽卡决定的
融合素材怪兽送去墓地，把那 1 只融合怪兽从额外卡组融合召唤），额外卡组是龙骑士 盖亚
（2600 攻。「暗黑骑士 盖亚」＋「诅咒之龙」）。对手 6900 基本分，场上没有怪兽。

两只怪兽先直接攻击（4300），然后在战斗阶段发动瞬间融合：已经攻击过的两只作为素材，龙骑士 盖亚还没有攻击过，
再直接攻击 2600：6900 正好。融合是通常魔法，战斗阶段发动不了，最多只有 4300。
（瞬间融合融合召唤的怪兽在结束阶段破坏，不在这个回合的模型里。） -/

def puzzle54 (spell : Card) (lp : Nat) : State :=
  State.setup { hand := [spell], monsters := [gaiaTheFierceKnight.toMonster, curseOfDragon.toMonster],
                extra := [gaiaTheDragonChampion] } { lp }

/-- 两只怪兽直接攻击；在战斗阶段发动瞬间融合，素材是自己的第 0、1 只怪兽；龙骑士 盖亚直接攻击 -/
theorem puzzle54_line :
    (puzzle54 flashFusion 6900).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .activate 0 none, .pass, .pass,
      .choose (some (.fusion 0 [] [0, 1] false)), .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle54_wins : (puzzle54 flashFusion 6900).Wins := by decide +kernel

theorem puzzle54_lp6901 : ¬ (puzzle54 flashFusion 6901).Wins := by decide +kernel

/-- 换成融合的话只有 4300 -/
theorem puzzle54_polymerization : (puzzle54 polymerization 4300).Wins ∧ ¬ (puzzle54 polymerization 4301).Wins := by
  decide +kernel

/-- 手卡是融合魔法和诅咒之龙，场上是暗黑骑士 盖亚 -/
def curseInHand (spell : Card) : State :=
  State.setup { hand := [spell, curseOfDragon], monsters := [gaiaTheFierceKnight.toMonster],
                extra := [gaiaTheDragonChampion] } {}

/-- 瞬间融合只能用场上的怪兽作为素材：诅咒之龙在手卡的话，瞬间融合发动不了（融合可以） -/
theorem flashFusion_field_only :
    ((curseInHand flashFusion).step (.activate 0 none)).isNone ∧
    ((curseInHand polymerization).step (.activate 0 none)).isSome := by decide

/-- **宝石骑士·仿钻**（「宝石骑士」怪兽＋岩石族怪兽）：素材要一张对一个地满足条件。
宝石骑士·红榴（炎族）和宝石骑士·小琉（岩石族）可以；红榴和宝石骑士·青玉（水族）不行，两个都是「宝石骑士」但都不是岩石族；
两只小琉可以；宝石骑士·白晶和岩石巨兵（岩石族）也可以 -/
theorem zirconia_materials :
    [[gemKnightGarnet, gemKnightLapis], [gemKnightGarnet, gemKnightSapphire], [gemKnightLapis, gemKnightLapis],
      [gemKnightCrystal, giantSoldierOfStone]].map (matchMats [{ series := some "Gem-Knight" }, { races := [.rock] }]) =
      [true, false, true, true] := by decide

/-! ## 残局 55：废铁死亡恶魔

自己场上有游击风筝（调整，4 星，1600 攻。从场上送去墓地的场合，给与对方 500 伤害）和格斗战士 阿提米特（3 星，700 攻），
额外卡组是废铁死亡恶魔（7 星同调怪兽，2700 攻。调整＋调整以外的怪兽 1 只以上）。对手 3200 基本分，场上没有怪兽。

4 + 3 = 7，同调召唤废铁死亡恶魔：同调素材送去墓地，游击风筝的效果给与 500 伤害，废铁死亡恶魔直接攻击 2700：3200 正好。
两只先直接攻击（2300）再到主要阶段 2 同调召唤的话，只有 2800。 -/

def puzzle55 (lp : Nat) : State :=
  State.setup { monsters := [guerillaKite.toMonster, battleWarrior.toMonster], extra := [scrapArchfiend] } { lp }

/-- 同调召唤废铁死亡恶魔，发动游击风筝的效果；直接攻击 -/
theorem puzzle55_line :
    (puzzle55 3200).isLethal [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle55_wins : (puzzle55 3200).Wins := by decide +kernel

theorem puzzle55_lp3201 : ¬ (puzzle55 3201).Wins := by decide +kernel

/-- 同调召唤的条件：两只都是调整（游击风筝和调整战士，4 + 3 = 7）不行；调整以外的怪兽里侧表示不行；
等级合计 7 不能同调召唤 6 星的大地之骑士 盖亚骑士；连接怪兽（LAN喙嘴龙）没有等级，不能作为同调素材 -/
theorem synchro_conditions :
    ((State.setup { monsters := [guerillaKite.toMonster, tuneWarrior.toMonster], extra := [scrapArchfiend] } {}).step
      (.extraSummon 0 [0, 1] false)).isNone ∧
    ((State.setup { monsters := [guerillaKite.toMonster, battleWarrior.toMonster .faceDown], extra := [scrapArchfiend] } {}).step
      (.extraSummon 0 [0, 1] false)).isNone ∧
    ((State.setup { monsters := [guerillaKite.toMonster, battleWarrior.toMonster], extra := [gaiaKnightTheForceOfEarth] } {}).step
      (.extraSummon 0 [0, 1] false)).isNone ∧
    ((State.setup { monsters := [lANphorhynchus.toMonster, guerillaKite.toMonster], extra := [scrapArchfiend] } {}).step
      (.extraSummon 0 [0, 1] false)).isNone := by decide

/-! ## 残局 56：宝石骑士·珍珠

自己场上有两只暗魔界的战士 暗黑之剑（4 星，1800 攻），手卡还有一只；额外卡组是宝石骑士·珍珠（阶级 4，2600 攻。4 星怪兽 × 2）。
对手 1900 基本分，场上有攻击表示的黑魔术师（2500 攻）。

暗黑之剑打不过黑魔术师。场上的两只超量召唤宝石骑士·珍珠，再通常召唤手卡的暗黑之剑：珍珠战斗破坏黑魔术师（100），
暗黑之剑直接攻击（1800）：1900 正好。（珍珠可以放在主要怪兽区或者任意一个额外怪兽区，求解器每种都要试。） -/

def puzzle56 (lp : Nat) : State :=
  State.setup { hand := [darkBlade], monsters := [darkBlade.toMonster, darkBlade.toMonster],
                extra := [gemKnightPearl] }
    { lp, monsters := [darkMagician.toMonster] }

/-- 超量召唤宝石骑士·珍珠，通常召唤暗黑之剑；珍珠攻击黑魔术师，暗黑之剑直接攻击 -/
theorem puzzle56_line :
    (puzzle56 1900).isLethal [.extraSummon 0 [0, 1] false, .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle56_wins : (puzzle56 1900).Wins := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- 按第一步分开检查（`State.no_win_split`），每次内核检查的内存少很多 -/
theorem puzzle56_lp1901 : ¬ (puzzle56 1901).Wins := by
  refine State.no_win_split [.summon 0 [], .set 0 [], .changePosition 0, .changePosition 1, .toBattle] ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- 超量素材放在宝石骑士·珍珠下面，不送去墓地；珍珠被黑洞破坏的话，两个超量素材也送去墓地 -/
theorem xyz_overlay :
    let s := State.setup { hand := [darkHole], monsters := [darkBlade.toMonster, darkBlade.toMonster],
                           extra := [gemKnightPearl] } {}
    (s.run [.extraSummon 0 [0, 1] false, .pass, .pass]).map
        (fun s => (s.me.monsters.map Monster.name, s.me.monsters.map (·.xyzMats.length), s.me.grave.length)) =
      some (["宝石骑士·珍珠"], [2], 0) ∧
    (s.run [.extraSummon 0 [0, 1] false, .pass, .pass, .activate 0 none, .pass, .pass]).map
        (fun s => (s.me.monsters.length, s.me.grave.map Card.name)) =
      some (0, ["宝石骑士·珍珠", "暗魔界的战士 暗黑之剑", "暗魔界的战士 暗黑之剑", "黑洞"]) := by decide

/-! ## 残局 57：电影之骑士 盖亚剑士

自己场上有 LAN喙嘴龙（连接 2，1200 攻，在左边的额外怪兽区）和游击风筝（1600 攻），额外卡组是电影之骑士 盖亚剑士
（连接 3，2600 攻。怪兽 2 只以上）。对手 3300 基本分，场上没有怪兽。

两只怪兽只能算作 2 个素材，但 LAN喙嘴龙可以算作 2 个：LAN喙嘴龙和游击风筝正好能连接召唤盖亚剑士。
主要阶段 1 连接召唤的话 2600 + 500 = 3100；两只先直接攻击（2800），到主要阶段 2 再连接召唤，游击风筝送去墓地，500：
3300 正好。（LAN喙嘴龙作为素材离场，左边的额外怪兽区空出来，盖亚剑士放在那里。） -/

def puzzle57 (lp : Nat) : State :=
  State.setup { monsters := [lANphorhynchus.toMonster (zone := .emz false), guerillaKite.toMonster],
                extra := [gaiaSaberTheLightningShadow] } { lp }

/-- 两只怪兽直接攻击；主要阶段 2 用它们连接召唤盖亚剑士（放在左边的额外怪兽区），发动游击风筝的效果 -/
theorem puzzle57_line :
    (puzzle57 3300).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .toMain2, .extraSummon 0 [0, 1] false (.emz false),
      .trigger 0 none, .pass, .pass] = true := by decide

theorem puzzle57_wins : (puzzle57 3300).Wins := by decide +kernel

theorem puzzle57_lp3301 : ¬ (puzzle57 3301).Wins := by decide +kernel

/-- 连接召唤的条件：连接怪兽不能守备表示；两只不是连接怪兽的怪兽（格斗战士 阿提米特和游击风筝）只能算作 2 个素材，
连接召唤不了连接 3；连接怪兽没有等级，不能作为超量素材；连接怪兽不能改变表示形式 -/
theorem link_conditions :
    ((puzzle57 3300).step (.extraSummon 0 [0, 1] true (.emz false))).isNone ∧
    ((State.setup { monsters := [battleWarrior.toMonster, guerillaKite.toMonster], extra := [gaiaSaberTheLightningShadow] } {}).step
      (.extraSummon 0 [0, 1] false (.emz false))).isNone ∧
    ((State.setup { monsters := [lANphorhynchus.toMonster, darkBlade.toMonster], extra := [gemKnightPearl] } {}).step
      (.extraSummon 0 [0, 1] false)).isNone ∧
    ((State.setup { monsters := [lANphorhynchus.toMonster] } {}).step (.changePosition 0)).isNone := by decide

/-! # 第十六部分：额外怪兽区和连接标记

每一方有 5 个主要怪兽区；两方之间有两个额外怪兽区（`Zone.emz r`：`r` 为假是左边的，为真是右边的，都从回合玩家看。
左边的在回合玩家的第 1 格、对手的第 3 格的上面，从 0 数起）。

* 从额外卡组特殊召唤的怪兽放在额外怪兽区，或者主要怪兽区：同调、超量、融合怪兽放在主要怪兽区的哪一格都可以，
  **连接怪兽只能放在有连接标记指着的一格**（`.col c`）；
* 每一方最多用 1 个额外怪兽区，对方在用的那个不能用；
* 连接标记（`Arrow`）：主要怪兽区的连接怪兽的左右的连接标记指着旁边的格，额外怪兽区的连接怪兽的左下、下、右下的
  连接标记指着自己下面的三格，左上、上、右上的指着对方那边的三格（`linkedCols`）；
* 从墓地特殊召唤的怪兽放在主要怪兽区（连接怪兽也是，不用有连接标记指着）。

（简化：不是连接怪兽的怪兽在主要怪兽区不记格子，相当于事后再定它在哪一格；见 `Basic.lean` 开头。） -/

/-- **连接标记指着哪里**（从各自的控制者看，主要怪兽区从左往右是第 0～4 格）：
盖亚剑士（⬅⬇➡）在主要怪兽区第 2 格，指着第 1、3 格；在第 0 格只指着第 1 格；
LAN喙嘴龙（↙↘）在左边的额外怪兽区，指着回合玩家的第 0、2 格；
流量幽灵（↙⬇↘）在右边的额外怪兽区，指着回合玩家的第 2、3、4 格；对手的流量幽灵在左边的额外怪兽区，
从对手看那是第 3 格的上面，指着对手的第 2、3、4 格，不指着回合玩家的格 -/
theorem link_arrows :
    linkedCols .mine [gaiaSaberTheLightningShadow.toMonster (zone := .col 2)] [] = [1, 3] ∧
    linkedCols .mine [gaiaSaberTheLightningShadow.toMonster (zone := .col 0)] [] = [1] ∧
    linkedCols .mine [lANphorhynchus.toMonster (zone := .emz false)] [] = [0, 2] ∧
    linkedCols .mine [trafficGhost.toMonster (zone := .emz true)] [] = [2, 3, 4] ∧
    linkedCols .opp [trafficGhost.toMonster (zone := .emz false)] [] = [2, 3, 4] ∧
    linkedCols .mine [] [trafficGhost.toMonster (zone := .emz false)] = [] := by decide

/-! ## 残局 58：流量幽灵的连接标记

自己场上有流量幽灵（连接 3，1800 攻，↙⬇↘，在左边的额外怪兽区）和游击风筝（1600 攻。从场上送去墓地的场合，
给与对方 500 伤害），还有这回合特殊召唤的格斗战士 阿提米特和比特机灵（守备表示，这回合不能改变表示形式）。
额外卡组是电影之骑士 盖亚剑士（连接 3，2600 攻。怪兽 2 只以上）。对手 4900 基本分，场上没有怪兽。

自己已经在用额外怪兽区了，但流量幽灵指着自己的第 0、1、2 格：用主要怪兽区的三只连接召唤盖亚剑士，放在其中一格，
游击风筝的效果 500，流量幽灵和盖亚剑士直接攻击 4400：4900 正好。
两只直接攻击只有 3400，到主要阶段 2 再连接召唤也只有 3900；用流量幽灵作为素材的话，盖亚剑士可以放在
额外怪兽区，但流量幽灵就不能攻击了，最多 4200。 -/

/-- 这回合特殊召唤的守备表示的怪兽（不能攻击，这回合不能改变表示形式） -/
def thisTurnDefense (c : Card) : Monster := { c.toMonster .defense with summoned := true }

def puzzle58 (lp : Nat) : State :=
  State.setup { monsters := [trafficGhost.toMonster (zone := .emz false), guerillaKite.toMonster,
                             thisTurnDefense battleWarrior, thisTurnDefense bitron],
                extra := [gaiaSaberTheLightningShadow] } { lp }

/-- 用第 1、2、3 只怪兽连接召唤盖亚剑士，放在流量幽灵指着的第 0 格，发动游击风筝的效果；两只直接攻击 -/
theorem puzzle58_line :
    (puzzle58 4900).isLethal [.extraSummon 0 [1, 2, 3] false (.col 0), .trigger 0 none, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle58_wins : (puzzle58 4900).Wins := by decide +kernel

theorem puzzle58_lp4901 : ¬ (puzzle58 4901).Wins := by decide +kernel

/-- 盖亚剑士能放在哪里：流量幽灵指着的第 0、1、2 格可以；第 3、4 格没有连接标记指着，不行；
左边的额外怪兽区有流量幽灵，自己已经在用额外怪兽区了，右边的也不能用 -/
theorem puzzle58_zones :
    [Zone.col 0, .col 1, .col 2, .col 3, .col 4, .emz false, .emz true].map
      (fun z => ((puzzle58 4900).step (.extraSummon 0 [1, 2, 3] false z)).isSome) =
      [true, true, true, false, false, false, false] := by decide

/-- 用流量幽灵作为素材的话，它的连接标记就不算了：盖亚剑士只能放在空出来的额外怪兽区 -/
theorem puzzle58_material_arrows :
    [Zone.col 0, .col 1, .col 2, .emz false, .emz true].map
      (fun z => ((puzzle58 4900).step (.extraSummon 0 [0, 1, 2] false z)).isSome) =
      [false, false, false, true, true] := by decide

/-! ## 残局 59：第 6 只怪兽

这回合已经通常召唤过了，自己的主要怪兽区放满了 5 只这回合特殊召唤的岩石巨兵（守备表示，这回合不能改变表示形式）。
手卡是融合、暗黑骑士 盖亚和诅咒之龙，额外卡组是龙骑士 盖亚（2600 攻。「暗黑骑士 盖亚」＋「诅咒之龙」）。
对手 2600 基本分，场上没有怪兽。

主要怪兽区满了，但从额外卡组特殊召唤的怪兽可以放在额外怪兽区：用手卡的两只融合召唤龙骑士 盖亚，直接攻击。 -/

/-- 这回合特殊召唤的守备表示的岩石巨兵 -/
def stoneThisTurn : Monster := thisTurnDefense giantSoldierOfStone

/-- 主要怪兽区是 5 只这回合特殊召唤的岩石巨兵（再加上 `more`），手卡是融合、暗黑骑士 盖亚和诅咒之龙 -/
def fullField (more : List Monster) (opp : Player) : State :=
  State.setup { hand := [polymerization, gaiaTheFierceKnight, curseOfDragon],
                monsters := [stoneThisTurn, stoneThisTurn, stoneThisTurn, stoneThisTurn, stoneThisTurn] ++ more,
                extra := [gaiaTheDragonChampion], normalSummoned := true } opp

def puzzle59 (lp : Nat) : State := fullField [] { lp }

/-- 发动融合；结算时选龙骑士 盖亚，素材是第 0、1 张手卡，放在左边的额外怪兽区；直接攻击 -/
theorem puzzle59_line :
    (puzzle59 2600).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false (.emz false))),
      .toBattle, .pass, .pass, .attack 5 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle59_wins : (puzzle59 2600).Wins := by decide +kernel

theorem puzzle59_lp2601 : ¬ (puzzle59 2601).Wins := by decide +kernel

/-- 融合召唤的位置：主要怪兽区满了，不行；左右两个额外怪兽区都可以 -/
theorem puzzle59_zones :
    [Zone.main, .emz false, .emz true].map (fun z =>
      ((puzzle59 2600).run [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false z))]).isSome) =
      [false, true, true] := by decide +kernel

/-- **每一方最多用 1 个额外怪兽区**：右边的额外怪兽区已经有一只自己的怪兽（LAN喙嘴龙）的话，主要怪兽区满了就不能再
融合召唤（融合发动不了）；对方在用左边的额外怪兽区的话，只能放在右边的 -/
theorem emz_limits :
    ((fullField [lANphorhynchus.toMonster (zone := .emz true)] {}).step (.activate 0 none)).isNone ∧
    [Zone.emz false, .emz true].map (fun z =>
      ((fullField [] { monsters := [lANphorhynchus.toMonster (zone := .emz false)] }).run
        [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false z))]).isSome) =
      [false, true] := by decide +kernel

/-! # 第十七部分：取除超量素材

超量怪兽的效果的代价常常是「把这张卡 n 个超量素材取除」（`IgnCost.detach`、`QuickAbility.detach`）：
超量素材不够就不能发动；取除哪几个由发动的一方选（`.ignite 第几只怪兽 [第几个素材] 对象`，
诱发即时效果是 `.quick 第几只怪兽 对象 [第几个素材]`）；取除的素材送去持有者的墓地，这不是「从场上送去墓地」，
什么都不诱发。没有「1 回合 1 次」的（手甲射手）只要还有素材就可以一直发动。 -/

/-! ## 残局 60：手甲射手

自己场上有两只恶魔召唤（6 星，2500 攻），额外卡组是手甲射手（阶级 6，2400 攻。6 星怪兽 × 2。
把这张卡 1 个超量素材取除，选择对方场上 1 只怪兽才能发动：那只怪兽破坏）。
对手 2400 基本分，场上有攻击表示的青眼白龙（3000 攻）和黑魔术师（2500 攻）。

恶魔召唤打不过青眼白龙，和黑魔术师同归于尽。超量召唤手甲射手，取除 1 个素材破坏青眼白龙，再取除 1 个破坏黑魔术师
（手甲射手的效果没有「1 回合 1 次」），直接攻击 2400。两个素材都取除之后就不能再发动了。 -/

def puzzle60 (more : List Monster) (lp : Nat) : State :=
  State.setup { monsters := [summonedSkull.toMonster, summonedSkull.toMonster], extra := [gauntletLauncher] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster] ++ more }

/-- 超量召唤手甲射手；取除 1 个素材破坏青眼白龙，再取除 1 个破坏黑魔术师；直接攻击 -/
theorem puzzle60_line :
    (puzzle60 [] 2400).isLethal [.extraSummon 0 [0, 1] false, .pass, .pass,
      .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle60_wins : (puzzle60 [] 2400).Wins := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- 按第一步分开检查（`State.no_win_split`），每次内核检查的内存少很多 -/
theorem puzzle60_lp2401 : ¬ (puzzle60 [] 2401).Wins := by
  refine State.no_win_split [.changePosition 0, .changePosition 1, .toBattle] ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> decide +kernel

/-- 取除的超量素材（恶魔召唤）送去自己的墓地，手甲射手留在场上，少了一个素材；两个都取除之后，
素材没有了，不能再发动 -/
theorem puzzle60_detach :
    let s := puzzle60 [giantSoldierOfStone.toMonster .defense] 2400
    (s.run [.extraSummon 0 [0, 1] false, .pass, .pass, .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass]).map
        (fun s => (s.me.monsters.map fun m => (m.name, m.xyzMats.length), s.me.grave.map Card.name,
          s.opp.monsters.map Monster.name)) =
      some ([("手甲射手", 1)], ["恶魔召唤"], ["黑魔术师", "岩石巨兵"]) ∧
    ((s.run [.extraSummon 0 [0, 1] false, .pass, .pass, .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass,
        .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .ignite 0 [0] (some (.monster .opp 0))])).isNone := by
  decide

/-! ## 残局 61：取除哪一个

自己场上有恶魔召唤（2500 攻）和机械巨兵（6 星，1750 攻），手卡是死者苏生，额外卡组是手甲射手。
对手 4900 基本分，场上有守备表示的岩石巨兵（1300 攻，2000 守）。

超量召唤手甲射手，**取除恶魔召唤**破坏岩石巨兵，再用死者苏生把墓地的恶魔召唤特殊召唤：2400 + 2500 = 4900。
取除机械巨兵的话，苏生它（或者岩石巨兵）不够；不超量召唤的话，恶魔召唤破坏岩石巨兵，只有机械巨兵的 1750。 -/

def puzzle61 (lp : Nat) : State :=
  State.setup { hand := [monsterReborn], monsters := [summonedSkull.toMonster, giantMechSoldier.toMonster],
                extra := [gauntletLauncher] }
    { lp, monsters := [giantSoldierOfStone.toMonster .defense] }

/-- 超量召唤手甲射手（素材是恶魔召唤、机械巨兵）；取除第 0 个素材（恶魔召唤）破坏岩石巨兵；死者苏生恶魔召唤；
两只直接攻击 -/
theorem puzzle61_line :
    (puzzle61 4900).isLethal [.extraSummon 0 [0, 1] false, .pass, .pass,
      .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle61_wins : (puzzle61 4900).Wins := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- 按第一步分开检查（`State.no_win_split`），每次内核检查的内存少很多 -/
theorem puzzle61_lp4901 : ¬ (puzzle61 4901).Wins := by
  refine State.no_win_split [.changePosition 0, .changePosition 1, .toBattle] ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> decide +kernel

/-- 取除第 1 个素材（机械巨兵）的话，就赢不了了 -/
theorem puzzle61_wrong_material :
    ∀ t, (puzzle61 4900).run [.extraSummon 0 [0, 1] false, .pass, .pass,
      .ignite 0 [1] (some (.monster .opp 0)), .pass, .pass] = some t → ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-! ## 残局 62：风纪宫司 祝词

对手场上有风纪宫司 祝词（阶级 6，2700 攻。1 回合 1 次，对方把魔法·陷阱卡发动时，把这张卡 1 个超量素材取除才能发动：
那个发动无效并破坏），下面有 `n` 个超量素材。自己场上有恶魔召唤（2500 攻），手卡是 `k` 张突进（速攻魔法：
1 只怪兽的攻击力上升 700）。对手 500 基本分。

恶魔召唤要 + 700 才打得过祝词（3200 - 2700 = 500）。祝词的效果 1 回合 1 次：两张突进的话，第一张被无效，
第二张就过去了；只有一张的话被无效，赢不了；祝词没有超量素材的话不能发动，一张就够。 -/

def puzzle62 (k n : Nat) : State :=
  State.setup { hand := List.replicate k rushRecklessly, monsters := [summonedSkull.toMonster] }
    { lp := 500, monsters := [{ noritoTheMoralLeader.toMonster with
        xyzMats := List.replicate n (darkMagician, false) }] }

theorem puzzle62_wins : (puzzle62 2 1).Wins := by decide +kernel

theorem puzzle62_one : ¬ (puzzle62 1 1).Wins := by decide +kernel

theorem puzzle62_no_mats : (puzzle62 1 0).Wins := by decide +kernel

/-- 对手用祝词无效第一张突进：取除的超量素材送去对手的墓地，突进被破坏；之后第二张突进祝词不能再无效了 -/
theorem puzzle62_negate :
    let s := puzzle62 2 1
    (s.run [.activate 0 (some (.monster .mine 0)), .quick 0 none [0], .pass, .pass]).map
        (fun s => (s.opp.monsters.map (·.xyzMats.length), s.opp.grave.map Card.name, s.me.grave.map Card.name,
          s.me.monsters.map (s.atkOf .mine))) =
      some ([0], ["黑魔术师"], ["突进"], [2500]) ∧
    ((s.run [.activate 0 (some (.monster .mine 0)), .quick 0 none [0], .pass, .pass,
        .activate 0 (some (.monster .mine 0)), .quick 0 none [0]])).isNone := by decide

/-! # 第十八部分：从手卡或卡组特殊召唤

「从手卡或卡组特殊召唤」的效果（`SummonFrom.handOrDeck`）结算时才选拿哪一张：手卡的（`.choose (some (.hand 第几张 守备表示))`）
和卡组的（`.choose (some (.deck 第几张 守备表示))`）都可以，有可以选的卡就必须选（`State.canChoose_handOrDeck`）。
只「从手卡」的效果（光子引导）选不到卡组的卡，只「从卡组」的（巨大老鼠）选不到手卡（`State.choiceRef_wrong_zone`）。 -/

/-! ## 残局 63：光子帝王

自己场上有两只念力河童（2 星，400 攻），手卡是光子帝王（8 星，2000 攻。这张卡召唤·反转召唤成功时，
可以从自己的手卡·卡组把 1 只「光子帝王」特殊召唤），另一张光子帝王在手卡或者卡组里。对手 4000 基本分，场上什么都没有。

两只念力河童直接攻击只有 800。解放它们上级召唤光子帝王，效果把另一张光子帝王特殊召唤：2000 + 2000 = 4000。
另一张在手卡、在卡组都行。 -/

def puzzle63 (hand deck : List Card) (lp : Nat) : State :=
  State.setup { hand := photonCaesar :: hand, deck, monsters := [psychicKappa.toMonster, psychicKappa.toMonster] }
    { lp }

/-- 解放两只念力河童上级召唤光子帝王；发动效果，从卡组特殊召唤另一张；两只直接攻击 -/
theorem puzzle63_line :
    (puzzle63 [] [photonCaesar] 4000).isLethal [.summon 0 [0, 1], .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle63_deck : (puzzle63 [] [photonCaesar] 4000).Wins := by decide +kernel

theorem puzzle63_hand : (puzzle63 [photonCaesar] [] 4000).Wins := by decide +kernel

/-- 手卡、卡组各有一张也只能多特殊召唤一只（效果只有通常召唤·反转召唤成功时才诱发） -/
theorem puzzle63_lp4001 : ¬ (puzzle63 [photonCaesar] [photonCaesar] 4001).Wins := by decide +kernel

/-- 手卡、卡组各有一张时，选手卡的那张，卡组的留着；选卡组的那张，手卡的留着。有可以选的卡时不能不选 -/
theorem puzzle63_from :
    let s := puzzle63 [photonCaesar] [photonCaesar] 4000
    let pre : List Action := [.summon 0 [0, 1], .trigger 0 none, .pass, .pass]
    let view := fun (t : State) => (t.me.hand.map Card.name, t.me.deck.map Card.name, t.me.monsters.map Monster.name)
    (s.run (pre ++ [.choose (some (.hand 0 false))])).map view = some ([], ["光子帝王"], ["光子帝王", "光子帝王"]) ∧
    (s.run (pre ++ [.choose (some (.deck 0 true))])).map view = some (["光子帝王"], [], ["光子帝王", "光子帝王"]) ∧
    (s.run (pre ++ [.choose none])).isNone := by decide

/-! ## 残局 64：网络小龙拿哪一张

手卡是网络小龙（3 星，1400 攻。这张卡召唤成功时才能发动：从手卡·卡组把 1 只 2 星以下的通常怪兽守备表示特殊召唤）、
光子引导（速攻魔法：从手卡把 1 只 4 星以下的光属性怪兽攻击表示特殊召唤）和神圣球体（光属性 2 星通常怪兽，500 攻），
卡组里还有一张神圣球体，额外卡组是电影之骑士 盖亚剑士（LINK-3，2600 攻，怪兽 2 只以上）。对手 2600 基本分，场上什么都没有。

要凑齐 3 只怪兽连接召唤盖亚剑士。通常召唤网络小龙，效果**从卡组**拿神圣球体，光子引导再把手卡的神圣球体特殊召唤，
三只作为素材连接召唤盖亚剑士，直接攻击 2600。网络小龙拿了手卡的神圣球体的话，光子引导就没有可以特殊召唤的怪兽了：
只有两只怪兽，守备表示的神圣球体不能攻击，最多 1400。卡组里没有神圣球体的话，网络小龙的效果没有可以选的卡，
同样只有两只（1400 + 500）。 -/

def puzzle64 (deck : List Card) (lp : Nat) : State :=
  State.setup { hand := [draconnet, photonLead, mysticalShineBall], deck,
                extra := [gaiaSaberTheLightningShadow] }
    { lp }

/-- 通常召唤网络小龙；发动效果，从卡组把神圣球体守备表示特殊召唤；光子引导把手卡的神圣球体攻击表示特殊召唤；
连接召唤盖亚剑士（放在左边的额外怪兽区）；直接攻击 -/
theorem puzzle64_line :
    (puzzle64 [mysticalShineBall] 2600).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 true)), .activate 0 none, .pass, .pass, .choose (some (.hand 0 false)),
      .extraSummon 0 [0, 1, 2] false (.emz false), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle64_wins : (puzzle64 [mysticalShineBall] 2600).Wins := by decide +kernel

theorem puzzle64_lp2601 : ¬ (puzzle64 [mysticalShineBall] 2601).Wins := by decide +kernel

theorem puzzle64_empty_deck : ¬ (puzzle64 [] 2600).Wins := by decide +kernel

/-- 网络小龙拿了手卡的神圣球体：卡组的那张还在，可是光子引导不能发动了（它只能从手卡特殊召唤） -/
theorem puzzle64_wrong_choice_state :
    ((puzzle64 [mysticalShineBall] 2600).run [.summon 0 [], .trigger 0 none, .pass, .pass,
      .choose (some (.hand 1 true))]).map (fun t => (t.me.hand.map Card.name, t.me.deck.map Card.name,
        t.me.monsters.map Monster.name, (t.step (.activate 0 none)).isNone)) =
      some (["光子引导"], ["神圣球体"], ["网络小龙", "神圣球体"], true) := by decide

/-- 这样就赢不了了 -/
theorem puzzle64_wrong_choice :
    ∀ t, (puzzle64 [mysticalShineBall] 2600).run [.summon 0 [], .trigger 0 none, .pass, .pass,
      .choose (some (.hand 1 true))] = some t → ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-! ## 残局 65：紧急瞬间移动

自己场上有黑魔术师（2500 攻），手卡是紧急瞬间移动（速攻魔法：从手卡·卡组把 1 只 3 星以下的念动力族怪兽特殊召唤，
结束阶段除外），卡组（或者手卡）里有被星杯所选中者（念动力族 3 星通常怪兽，1600 攻）。
对手 1600 基本分，盖着神圣防护罩 -反射镜力-（对方怪兽攻击宣言时：对方场上攻击表示的怪兽全部破坏）。

主要阶段就特殊召唤的话，第一次攻击宣言时反射镜力把两只一起破坏。先用黑魔术师攻击：对手用反射镜力的话，
**战斗阶段**再发动紧急瞬间移动（速攻魔法），特殊召唤的被星杯所选中者还没有攻击过，直接攻击 1600；
对手不用的话黑魔术师就造成 2500。 -/

def puzzle65 (hand deck : List Card) (lp : Nat) : State :=
  State.setup { hand := emergencyTeleport :: hand, deck, monsters := [darkMagician.toMonster] }
    { lp, spellTraps := [mirrorForce.toSet] }

/-- 黑魔术师攻击宣言；对手发动反射镜力，黑魔术师被破坏；战斗阶段发动紧急瞬间移动，
从卡组特殊召唤被星杯所选中者；直接攻击 -/
theorem puzzle65_line :
    (puzzle65 [] [chosenByTheWorldChalice] 1600).isLethal [.toBattle, .pass, .pass, .attack 0 none,
      .pass, .activateSet 0 none, .pass, .pass,
      .activate 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle65_deck : (puzzle65 [] [chosenByTheWorldChalice] 1600).Wins := by decide +kernel

theorem puzzle65_hand : (puzzle65 [chosenByTheWorldChalice] [] 1600).Wins := by decide +kernel

theorem puzzle65_lp1601 : ¬ (puzzle65 [] [chosenByTheWorldChalice] 1601).Wins := by decide +kernel

/-- 主要阶段就发动紧急瞬间移动的话赢不了 -/
theorem puzzle65_main_phase :
    ∀ t, (puzzle65 [] [chosenByTheWorldChalice] 1600).run [.activate 0 none, .pass, .pass,
      .choose (some (.deck 0 false))] = some t → ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-! # 第十九部分：从卡组或墓地、手卡或墓地特殊召唤

「从卡组或墓地」（`SummonFrom.deckOrGrave`）、「从手卡或墓地」（`SummonFrom.handOrGrave`）特殊召唤的效果
结算时还可以选自己墓地的怪兽（`.choose (some (.gy 第几张 守备表示))`，`State.choiceRef_gy`），选的是**那时**墓地里的卡；
没写「墓地」的效果选不到墓地的卡，「从卡组或墓地」选不到手卡，「从手卡或墓地」选不到卡组（`State.choiceRef_grave_zone`）。
墓地的卡不算在回合长度的预算里，所以会从墓地特殊召唤的诱发效果只收录「这张卡通常召唤成功时」的
（`State.fires_grave_normalSummon`）：一回合只能通常召唤一次，特殊召唤的同名怪兽不会再诱发。 -/

/-! ## 残局 66：迅捷河狸留一只给死者苏生

手卡是迅捷河狸（2 星，400 攻。这张卡召唤成功时才能发动：从自己的卡组·墓地选 1 只 3 星以下的「迅捷」怪兽特殊召唤）
和死者苏生，卡组和墓地里各有一只迅捷河狸。对手 1200 基本分，场上什么都没有。

要三只迅捷河狸一起直接攻击。通常召唤迅捷河狸，效果**从卡组**拿另一只，墓地的那只留给死者苏生。
效果拿了墓地的那只的话，死者苏生就没有对象了（对手的墓地也是空的），只有两只（800）。
第二只迅捷河狸在手卡的话也不行：效果不能从手卡特殊召唤。 -/

def puzzle66 (hand deck grave : List Card) (lp : Nat) : State :=
  State.setup { hand := nimbleBeaver :: hand, deck, grave } { lp }

/-- 通常召唤迅捷河狸；发动效果，从卡组特殊召唤另一只；死者苏生把墓地的那只特殊召唤；三只直接攻击 -/
theorem puzzle66_line :
    (puzzle66 [monsterReborn] [nimbleBeaver] [nimbleBeaver] 1200).isLethal [.summon 0 [], .trigger 0 none,
      .pass, .pass, .choose (some (.deck 0 false)), .activate 0 (some (.grave .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle66_wins : (puzzle66 [monsterReborn] [nimbleBeaver] [nimbleBeaver] 1200).Wins := by decide +kernel

theorem puzzle66_lp1201 : ¬ (puzzle66 [monsterReborn] [nimbleBeaver] [nimbleBeaver] 1201).Wins := by
  decide +kernel

/-- 第二只在手卡的话赢不了：效果只能从卡组、墓地特殊召唤 -/
theorem puzzle66_not_hand : ¬ (puzzle66 [monsterReborn, nimbleBeaver] [] [nimbleBeaver] 1200).Wins := by
  decide +kernel

/-- 效果拿了墓地的那只：卡组的那只还在，可是死者苏生没有对象了 -/
theorem puzzle66_wrong_choice_state :
    ((puzzle66 [monsterReborn] [nimbleBeaver] [nimbleBeaver] 1200).run [.summon 0 [], .trigger 0 none, .pass, .pass,
      .choose (some (.gy 0 false))]).map (fun t => (t.me.deck.map Card.name, t.me.grave.map Card.name,
        t.me.monsters.map Monster.name, (t.step (.activate 0 (some (.grave .mine 0)))).isNone)) =
      some (["迅捷河狸"], [], ["迅捷河狸", "迅捷河狸"], true) := by decide

/-- 这样就赢不了了 -/
theorem puzzle66_wrong_choice :
    ∀ t, (puzzle66 [monsterReborn] [nimbleBeaver] [nimbleBeaver] 1200).run [.summon 0 [], .trigger 0 none,
      .pass, .pass, .choose (some (.gy 0 false))] = some t → ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-! ## 残局 67：黑魔术的帷幕

手卡是黑魔术的帷幕（通常魔法：支付 1000 基本分才能发动。从自己的手卡·墓地选 1 只魔法师族·暗属性怪兽特殊召唤）
和黑魔族的幕帘（暗属性魔法师族 2 星通常怪兽，600 攻），墓地里有青眼白龙和黑魔术师（2500 攻）。
对手 3100 基本分，场上什么都没有。

帷幕从**墓地**叫出黑魔术师，手卡的黑魔族的幕帘留着通常召唤：2500 + 600 = 3100。
帷幕叫了手卡的幕帘的话只有 600。墓地的青眼白龙是光属性龙族，帷幕选不到。 -/

def puzzle67 (lp : Nat) : State :=
  State.setup { hand := [darkMagicVeil, curtainOfTheDarkOnes], grave := [blueEyesWhiteDragon, darkMagician] }
    { lp }

/-- 发动黑魔术的帷幕，从墓地把黑魔术师特殊召唤；通常召唤黑魔族的幕帘；两只直接攻击 -/
theorem puzzle67_line :
    (puzzle67 3100).isLethal [.activate 0 none, .pass, .pass, .choose (some (.gy 1 false)), .summon 0 [],
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle67_wins : (puzzle67 3100).Wins := by decide +kernel

theorem puzzle67_lp3101 : ¬ (puzzle67 3101).Wins := by decide +kernel

/-- 发动时支付 1000 基本分；墓地的青眼白龙选不到；选了黑魔术师的话它离开墓地，帷幕结算之后才送去墓地 -/
theorem puzzle67_choices :
    let pre : List Action := [.activate 0 none, .pass, .pass]
    ((puzzle67 3100).run pre).map (fun t => t.me.lp) = some 7000 ∧
    ((puzzle67 3100).run (pre ++ [.choose (some (.gy 0 false))])).isNone ∧
    ((puzzle67 3100).run (pre ++ [.choose (some (.gy 1 false))])).map
      (fun t => (t.me.hand.map Card.name, t.me.grave.map Card.name, t.me.monsters.map Monster.name)) =
      some (["黑魔族的幕帘"], ["青眼白龙", "黑魔术的帷幕"], ["黑魔术师"]) := by decide

/-- 帷幕叫了手卡的幕帘的话赢不了 -/
theorem puzzle67_wrong_choice :
    ∀ t, (puzzle67 3100).run [.activate 0 none, .pass, .pass, .choose (some (.hand 0 false))] = some t →
      ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-! ## 残局 68：加把劲枪兵凑连接素材

自己场上有两只念力河童（2 星，400 攻），手卡是加把劲枪兵（5 星，1000 攻。这张卡召唤成功时，
可以从自己的手卡·墓地选 1 只「加把劲枪兵」表侧守备表示特殊召唤），另一只加把劲枪兵在墓地（或者手卡）里，
额外卡组是电影之骑士 盖亚剑士（LINK-3，2600 攻，怪兽 2 只以上）。对手 2600 基本分，场上什么都没有。

解放一只念力河童上级召唤加把劲枪兵，效果把另一只守备表示特殊召唤（只能守备表示），
三只怪兽作为素材连接召唤盖亚剑士，直接攻击 2600。不用效果的话最多 1000 + 400。
另一只在墓地、在手卡都行，在卡组的话叫不出来。 -/

def puzzle68 (hand deck grave : List Card) (lp : Nat) : State :=
  State.setup { hand := ganbaraLancer :: hand, deck, grave, monsters := [psychicKappa.toMonster, psychicKappa.toMonster],
                extra := [gaiaSaberTheLightningShadow] }
    { lp }

/-- 解放一只念力河童上级召唤加把劲枪兵；发动效果，从墓地把另一只守备表示特殊召唤；三只怪兽连接召唤盖亚剑士；直接攻击 -/
theorem puzzle68_line :
    (puzzle68 [] [] [ganbaraLancer] 2600).isLethal [.summon 0 [0], .trigger 0 none, .pass, .pass,
      .choose (some (.gy 0 true)), .extraSummon 0 [0, 1, 2] false (.emz false), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle68_grave : (puzzle68 [] [] [ganbaraLancer] 2600).Wins := by decide +kernel

theorem puzzle68_hand : (puzzle68 [ganbaraLancer] [] [] 2600).Wins := by decide +kernel

/-- 另一只在卡组的话赢不了：效果只能从手卡、墓地特殊召唤 -/
theorem puzzle68_deck : ¬ (puzzle68 [] [ganbaraLancer] [] 2600).Wins := by decide +kernel

theorem puzzle68_lp2601 : ¬ (puzzle68 [] [] [ganbaraLancer] 2601).Wins := by decide +kernel

/-- 效果只能守备表示特殊召唤 -/
theorem puzzle68_defense :
    ((puzzle68 [] [] [ganbaraLancer] 2600).run [.summon 0 [0], .trigger 0 none, .pass, .pass,
      .choose (some (.gy 0 false))]).isNone := by decide

/-! # 第二十部分：从卡组或墓地检索，破坏之剑士

「从卡组或墓地加入手卡」的检索（龙破坏之证：`Effect.search` 的 `fromGrave`）结算时还可以选自己墓地的卡
（`.choose (some (.gy 第几张 false))`，`State.choiceRef_search_gy`），不过墓地里只能选怪兽卡：
墓地的卡不算在回合长度的预算里，从墓地加入手卡会让预算增加，魔法陷阱卡在手卡里比怪兽卡多算 4，
发动魔法卡减少的预算才够付这一环（见 `TurnBound.lean`）。

破坏之剑士（7 星，2600 攻）：对方场上表侧表示的和对方墓地里的龙族怪兽每有 1 只，攻击力上升 500
（`MonsterSpec.atkPer`，`State.atkOf_atkPer`）。攻击里侧表示的怪兽时先翻开再计算伤害，
翻开的是龙族怪兽的话，伤害计算时它已经算进去了。 -/

/-! ## 残局 69：龙破坏之证该拿哪一只

手卡是龙破坏之证（通常魔法：从自己的卡组·墓地选 1 只「破坏之剑士」加入手卡）和死者苏生，
卡组和墓地里各有一只破坏之剑士。自己场上有两只这回合特殊召唤的念力河童（守备表示，不能攻击，也不能改变表示形式）。
对手 7200 基本分，场上什么都没有，墓地里有两只青眼白龙。

龙破坏之证**从卡组**拿破坏之剑士，解放两只念力河童上级召唤；死者苏生把墓地的那只特殊召唤。
对手墓地里有两只龙族怪兽，两只破坏之剑士都是 3600：7200。
龙破坏之证拿了墓地的那只的话，死者苏生只能叫对手的青眼白龙（3000），对手墓地只剩一只龙族怪兽，
破坏之剑士只有 3100：6100。两只都在墓地也行（龙破坏之证拿一只，死者苏生叫另一只）；两只都在卡组就不行。 -/

def puzzle69 (deck grave : List Card) (lp : Nat) : State :=
  let kappa : Monster := { psychicKappa.toMonster .defense with summoned := true }
  State.setup { hand := [emblemOfDragonDestroyer, monsterReborn], deck, grave, monsters := [kappa, kappa] }
    { lp, grave := [blueEyesWhiteDragon, blueEyesWhiteDragon] }

/-- 发动龙破坏之证，从卡组拿破坏之剑士；死者苏生把墓地的破坏之剑士特殊召唤；解放两只念力河童上级召唤手卡的那只；
两只直接攻击 -/
theorem puzzle69_line :
    (puzzle69 [busterBlader] [busterBlader] 7200).isLethal [.activate 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .activate 0 (some (.grave .mine 0)), .pass, .pass, .summon 0 [0, 1],
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

/-- 两只破坏之剑士都是 2600 + 2 × 500 -/
theorem puzzle69_atk :
    ((puzzle69 [busterBlader] [busterBlader] 7200).run [.activate 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .activate 0 (some (.grave .mine 0)), .pass, .pass, .summon 0 [0, 1],
      .pass, .pass]).map (fun t => t.me.monsters.map (t.atkOf .mine)) = some [3600, 3600] := by decide

theorem puzzle69_wins : (puzzle69 [busterBlader] [busterBlader] 7200).Wins := by decide +kernel

theorem puzzle69_lp7201 : ¬ (puzzle69 [busterBlader] [busterBlader] 7201).Wins := by decide +kernel

/-- 两只都在墓地也行：龙破坏之证从墓地拿一只 -/
theorem puzzle69_both_grave : (puzzle69 [] [busterBlader, busterBlader] 7200).Wins := by decide +kernel

/-- 两只都在卡组就不行：死者苏生没有破坏之剑士可以叫 -/
theorem puzzle69_both_deck : ¬ (puzzle69 [busterBlader, busterBlader] [] 7200).Wins := by decide +kernel

/-- 龙破坏之证拿了墓地的那只，死者苏生叫对手的青眼白龙：青眼白龙 3000，破坏之剑士只有 3100 -/
theorem puzzle69_wrong_state :
    ((puzzle69 [busterBlader] [busterBlader] 7200).run [.activate 0 none, .pass, .pass,
      .choose (some (.gy 0 false)), .activate 0 (some (.grave .opp 0)), .pass, .pass, .summon 0 [0, 1],
      .pass, .pass]).map (fun t => (t.me.monsters.map Monster.name, t.me.monsters.map (t.atkOf .mine))) =
      some (["青眼白龙", "破坏之剑士"], [3000, 3100]) := by decide

/-- 龙破坏之证拿了墓地的那只就赢不了了 -/
theorem puzzle69_wrong_choice :
    ∀ t, (puzzle69 [busterBlader] [busterBlader] 7200).run [.activate 0 none, .pass, .pass,
      .choose (some (.gy 0 false))] = some t → ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-- 墓地里的魔法卡（另一张死者苏生）选不到，只能选怪兽卡 -/
theorem puzzle69_no_spell :
    ((puzzle69 [] [monsterReborn, busterBlader] 7200).run [.activate 0 none, .pass, .pass,
      .choose (some (.gy 0 false))]).isNone ∧
    ((puzzle69 [] [monsterReborn, busterBlader] 7200).run [.activate 0 none, .pass, .pass,
      .choose (some (.gy 1 false))]).map (fun t => (t.me.hand.map Card.name, t.me.grave.map Card.name)) =
      some (["死者苏生", "破坏之剑士"], ["死者苏生", "龙破坏之证"]) := by decide

/-! ## 残局 70：破坏之剑士打里侧的龙

自己场上有破坏之剑士和念力河童（400 攻），对手场上有一只里侧守备表示的钻石龙（7 星龙族，守备力 2800），400 基本分。

破坏之剑士攻击里侧的钻石龙：先翻开，这时它是对方场上表侧表示的龙族怪兽，破坏之剑士 3100，钻石龙被破坏；
对手场上没有怪兽了，念力河童直接攻击 400。念力河童先攻击的话被弹回来（自己受到 2400 的伤害），
破坏之剑士再破坏钻石龙也没有用了。 -/

def puzzle70 (lp : Nat) : State :=
  State.setup { monsters := [busterBlader.toMonster, psychicKappa.toMonster] }
    { lp, monsters := [hyozanryu.toMonster .faceDown] }

/-- 破坏之剑士攻击钻石龙；念力河童直接攻击 -/
theorem puzzle70_line :
    (puzzle70 400).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

/-- 翻开之后才算龙族怪兽：破坏之剑士 3100，钻石龙被破坏、送去墓地（在墓地里也算），自己不受伤害 -/
theorem puzzle70_flip :
    ((puzzle70 400).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun t => (t.me.lp, t.opp.monsters.length, t.opp.grave.map Card.name, t.me.monsters.map (t.atkOf .mine))) =
      some (8000, 0, ["钻石龙"], [3100, 400]) := by decide

theorem puzzle70_wins : (puzzle70 400).Wins := by decide +kernel

theorem puzzle70_lp401 : ¬ (puzzle70 401).Wins := by decide +kernel

/-- 念力河童先攻击就赢不了了 -/
theorem puzzle70_wrong_order :
    ∀ t, (puzzle70 400).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass] = some t →
      ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-! # 第二十一部分：以墓地的卡为对象加入手卡（魔法石采掘、魔法再生）

「以自己墓地 1 张……为对象，加入手卡」（`Effect.recover`）：发动时选对象（`.activate 第几张 (some (.grave .mine 第几张))`），
结算时那张卡还在墓地里的话加入手卡（`State.resolve_recover`）。魔法石采掘「丢弃 2 张手卡，然后以自己墓地 1 张魔法卡为对象」、
魔法再生「从手卡把 2 张魔法卡送去墓地，然后……」**先支付代价再选对象**（`State.targetState_recover`）：
作为代价丢弃的卡已经在墓地里了（接在原来的墓地后面），可以选它们；不过支付代价之前墓地里就要有可以选的卡
（官方的补充说明，`State.recover_needs_target`）。丢弃的手卡在动作里写成编号的列表
（发动的卡离开手卡之后的编号，从小到大：`.activate 0 t [0, 1]`）。

墓地的卡不算在回合长度的预算里，把魔法陷阱卡加入手卡会让预算增加 30，比发动一张魔法卡减少的还多：
所以能把魔法陷阱卡从墓地加入手卡的卡都要有丢弃手卡的代价（`CardKind.effect?`、`Card.effect?_recover_cost`），
不然两张这样的卡可以互相加入手卡，一回合永远不结束（见 `TurnBound.lean`）。这里收录的魔法石采掘、魔法再生都有。
只能选怪兽卡的（死者转生、战士生还）和以前从墓地加入手卡的效果一样（+26）。 -/

/-! ## 残局 71：先丢弃，再选对象

手卡是魔法石采掘、死者苏生和青眼白龙，墓地里只有一张火球（500 伤害）。对手 3000 基本分，场上什么都没有。

青眼白龙（8 星）没有祭品不能通常召唤，死者苏生没有能叫的怪兽；魔法石采掘以火球为对象的话只有 500。
但是魔法石采掘先丢弃 2 张手卡：把死者苏生和青眼白龙丢弃，**然后**再选对象，可以选刚丢弃的死者苏生；
死者苏生把墓地的青眼白龙特殊召唤，直接攻击 3000。

火球不能少：支付代价之前墓地里就要有魔法卡（官方的补充说明）。墓地是空的话魔法石采掘不能发动，
1 点伤害也打不出。 -/

def puzzle71 (grave hand : List Card) (lp : Nat) : State :=
  State.setup { hand := magicalStoneExcavation :: hand, grave } { lp }

/-- 魔法石采掘丢弃死者苏生和青眼白龙，以墓地第 1 张（死者苏生）为对象；死者苏生叫青眼白龙；直接攻击 -/
theorem puzzle71_line :
    (puzzle71 [hinotama] [monsterReborn, blueEyesWhiteDragon] 3000).isLethal
      [.activate 0 (some (.grave .mine 1)) [0, 1], .pass, .pass, .activate 0 (some (.grave .mine 1)), .pass, .pass,
        .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

/-- 发动之前墓地里只有火球；支付代价之后丢弃的两张卡接在后面，选得到死者苏生。结算之后死者苏生回到手卡，
魔法石采掘送去墓地 -/
theorem puzzle71_cost_first :
    ((puzzle71 [hinotama] [monsterReborn, blueEyesWhiteDragon] 3000).run
      [.activate 0 (some (.grave .mine 1)) [0, 1]]).map
      (fun t => (t.me.hand.map Card.name, t.me.grave.map Card.name)) = some ([], ["火球", "死者苏生", "青眼白龙"]) ∧
    ((puzzle71 [hinotama] [monsterReborn, blueEyesWhiteDragon] 3000).run
      [.activate 0 (some (.grave .mine 1)) [0, 1], .pass, .pass]).map
      (fun t => (t.me.hand.map Card.name, t.me.grave.map Card.name)) =
      some (["死者苏生"], ["火球", "青眼白龙", "魔法石采掘"]) := by decide

/-- 只能选魔法卡：以墓地的青眼白龙为对象不行 -/
theorem puzzle71_spell_only :
    ((puzzle71 [hinotama] [monsterReborn, blueEyesWhiteDragon] 3000).run
      [.activate 0 (some (.grave .mine 2)) [0, 1]]).isNone := by
  decide

theorem puzzle71_wins : (puzzle71 [hinotama] [monsterReborn, blueEyesWhiteDragon] 3000).Wins := by decide +kernel

theorem puzzle71_lp3001 : ¬ (puzzle71 [hinotama] [monsterReborn, blueEyesWhiteDragon] 3001).Wins := by
  decide +kernel

/-- 墓地是空的话，魔法石采掘不能发动（支付代价之后才有的死者苏生不算），1 点伤害也打不出 -/
theorem puzzle71_empty_grave :
    ((puzzle71 [] [monsterReborn, blueEyesWhiteDragon] 3000).run [.activate 0 (some (.grave .mine 0)) [0, 1]]).isNone ∧
    ¬ (puzzle71 [] [monsterReborn, blueEyesWhiteDragon] 1).Wins := by
  refine ⟨by decide, by decide +kernel⟩

/-- 手卡不够 2 张丢弃的话，魔法石采掘不能发动 -/
theorem puzzle71_one_card :
    ((puzzle71 [hinotama] [monsterReborn] 3000).run [.activate 0 (some (.grave .mine 0)) [0]]).isNone ∧
    ¬ (puzzle71 [hinotama] [monsterReborn] 3000).Wins := by
  refine ⟨by decide, by decide +kernel⟩

/-! ## 残局 72：先让魔法干扰阵用掉

手卡是死者苏生、魔法再生和两张强欲之壶（卡组是空的，强欲之壶不能发动），墓地里有青眼白龙。
对手 3000 基本分，场上盖放着魔法干扰阵（魔法卡发动时，丢弃 1 张手卡，那次发动无效并破坏），手卡有一张黑魔术师。

先发动死者苏生：对手不无效的话青眼白龙直接攻击就赢了，所以对手要用魔法干扰阵无效它，死者苏生被破坏、送去墓地。
然后魔法再生把两张强欲之壶送去墓地，以墓地的死者苏生为对象加入手卡，再发动一次。
先发动魔法再生是不行的：墓地里还没有魔法卡，不能发动（送去墓地的强欲之壶是支付代价之后才有的）。 -/

def puzzle72 (junk : List Card) (lp : Nat) : State :=
  State.setup { hand := [monsterReborn, spellReproduction] ++ junk, grave := [blueEyesWhiteDragon] }
    { lp, hand := [darkMagician], spellTraps := [magicJammer.toSet] }

/-- 死者苏生被魔法干扰阵无效；魔法再生把它拿回来；再发动死者苏生；直接攻击 -/
theorem puzzle72_line :
    (puzzle72 [potOfGreed, potOfGreed] 3000).isLethal [.activate 0 (some (.grave .mine 0)),
      .activateSet 0 none [0], .pass, .pass, .activate 0 (some (.grave .mine 1)) [0, 1], .pass, .pass,
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass] = true := by decide

/-- 被无效的死者苏生被破坏、送去墓地（对手丢弃了黑魔术师）；魔法再生发动时两张强欲之壶送去墓地，
对象是墓地第 1 张的死者苏生 -/
theorem puzzle72_negated :
    ((puzzle72 [potOfGreed, potOfGreed] 3000).run [.activate 0 (some (.grave .mine 0)),
      .activateSet 0 none [0], .pass, .pass]).map
      (fun t => (t.me.hand.map Card.name, t.me.grave.map Card.name, t.opp.grave.map Card.name)) =
      some (["魔法再生", "强欲之壶", "强欲之壶"], ["青眼白龙", "死者苏生"], ["黑魔术师", "魔法干扰阵"]) ∧
    ((puzzle72 [potOfGreed, potOfGreed] 3000).run [.activate 0 (some (.grave .mine 0)),
      .activateSet 0 none [0], .pass, .pass, .activate 0 (some (.grave .mine 1)) [0, 1]]).map
      (fun t => (t.me.hand.map Card.name, t.me.grave.map Card.name)) =
      some ([], ["青眼白龙", "死者苏生", "强欲之壶", "强欲之壶"]) := by decide

theorem puzzle72_wins : (puzzle72 [potOfGreed, potOfGreed] 3000).Wins := by decide +kernel

theorem puzzle72_lp3001 : ¬ (puzzle72 [potOfGreed, potOfGreed] 3001).Wins := by decide +kernel

/-- 魔法再生送去墓地的要是魔法卡：手卡是强欲之壶和青眼白龙的话不能发动，赢不了 -/
theorem puzzle72_spells_only : ¬ (puzzle72 [potOfGreed, blueEyesWhiteDragon] 3000).Wins := by decide +kernel

/-- 先发动魔法再生不行：墓地里只有青眼白龙，不能以送去墓地的强欲之壶为对象 -/
theorem puzzle72_wrong_order :
    ((puzzle72 [potOfGreed, potOfGreed] 3000).run [.activate 1 (some (.grave .mine 1)) [1, 2]]).isNone := by
  decide

/-! # 第二十二部分：「发动的回合，自己不能……」

黑羽之宝札（从手卡把 1 只「黑羽」怪兽除外发动。抽 2 张卡。这张卡发动的回合，自己不能把怪兽特殊召唤）、
休战增援（从卡组把 1 只 2 星以下的战士族怪兽特殊召唤。这张卡发动的回合，自己不能进行战斗阶段）
这样的限制（`Card.oath`）有两面：

* 这回合**已经**特殊召唤过（进入过战斗阶段）的话，这张卡不能发动（`State.oath_no_activate`）；
* 发动之后，这回合不能再特殊召唤（进入战斗阶段）（`State.activateFrom_swear`、`State.reborn_oath`、
  `State.extraSummon_maySpecial`、`State.toBattle_noBattle`）。

发动被无效的话，这个限制也不算（`State.resolveBody_negated_oath`）。对手在自己的回合发动休战增援不受影响：
不能进行战斗阶段的是发动的玩家「自己」的回合。 -/

/-! ## 残局 73：先抽卡，还是先苏生

手卡是黑羽之宝札、黑羽-东云之东风（暗属性鸟兽族 4 星调整，700 攻）和死者苏生；墓地里有多隆（900 攻），
卡组从上往下是火炎地狱（给对手 1000 伤害，自己受到 500 伤害）和另一只黑羽-东云之东风。对手 1700 基本分，场上什么都没有。

死者苏生叫多隆、通常召唤黑羽-东云之东风，一共只有 900 + 700 = 1600；苏生之后黑羽之宝札就不能发动了。
先发动黑羽之宝札：除外手卡的黑羽-东云之东风，抽到火炎地狱和另一只，1000 + 700 = 1700。这之后死者苏生不能发动。
没有这个限制的话（假想的卡）可以全都用上，打出 2600。 -/

/-- 黑羽-东云之东风（Blackwing - Kochi the Daybreak）· 调整·效果怪兽 · 密码 41902352

特殊召唤的这张卡不能作为同调素材。

导入不了（模型没有这种限制），这里照着它的数值写：残局 73 里没有同调召唤，用不到它的效果。
差分测试把它当作真卡（`DiffTest.standIns`）。 -/
def kochiTheDaybreak : Card :=
  { name := "黑羽-东云之东风",
    kind := .monster { level := 4, atk := 700, dfn := 1500, race := .wingedBeast, attr := .dark, tuner := true },
    series := ["Blackwing"] }

def puzzle73 (feathers : Card) (lp : Nat) (oppST : List SetCard := []) (oppHand : List Card := []) : State :=
  State.setup { hand := [feathers, kochiTheDaybreak, monsterReborn], grave := [doron],
                deck := [tremendousFire, kochiTheDaybreak] }
    { lp, spellTraps := oppST, hand := oppHand }

/-- 黑羽之宝札除外黑羽-东云之东风，抽 2 张；火炎地狱；通常召唤抽到的另一只，直接攻击 -/
theorem puzzle73_line :
    (puzzle73 cardsForBlackFeathers 1700).isLethal [.activate 0 none [0], .pass, .pass, .activate 1 none, .pass, .pass,
      .summon 1 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle73_wins : (puzzle73 cardsForBlackFeathers 1700).Wins := by decide +kernel

theorem puzzle73_lp1701 : ¬ (puzzle73 cardsForBlackFeathers 1701).Wins := by decide +kernel

/-- 黑羽之宝札结算之后：黑羽-东云之东风除外了，记下了限制，死者苏生不能发动 -/
theorem puzzle73_after :
    ((puzzle73 cardsForBlackFeathers 1700).run [.activate 0 none [0], .pass, .pass]).map
      (fun s => (s.me.hand.map Card.name, s.me.banished.map Card.name, s.me.oaths,
        (s.step (.activate 0 (some (.grave .mine 0)))).isSome)) =
      some (["死者苏生", "火炎地狱", "黑羽-东云之东风"], ["黑羽-东云之东风"], [{ noSpecial := true }], false) := by decide

/-- 先用死者苏生特殊召唤的话，黑羽之宝札不能发动 -/
theorem puzzle73_reborn_first :
    ((puzzle73 cardsForBlackFeathers 1700).run [.activate 2 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.specialSummoned, (s.step (.activate 0 none [0])).isSome)) =
      some (["多隆"], true, false) := by decide

/-- 没有「不能特殊召唤」的假想的黑羽之宝札：抽卡之后还能苏生，1000 + 900 + 700 = 2600 -/
theorem puzzle73_no_oath : (puzzle73 { cardsForBlackFeathers with oath := {} } 2600).Wins := by decide +kernel

/-- 对手用魔法干扰阵把黑羽之宝札无效的话（作为代价除外的黑羽-东云之东风回不来），限制不算，死者苏生可以发动 -/
theorem puzzle73_negated :
    ((puzzle73 cardsForBlackFeathers 1700 [magicJammer.toSet] [doron]).run
      [.activate 0 none [0], .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.me.banished.map Card.name, s.me.oaths, s.me.locked,
        (s.step (.activate 0 (some (.grave .mine 0)))).isSome)) =
      some (["黑羽-东云之东风"], [], [], true) := by decide

/-! ## 残局 74：休战增援的代价

自己场上有加农炮兵（1400 攻。解放自己 1 只怪兽才能发动：给对手 500 伤害），盖着休战增援；
卡组里有暗影战士（战士族 2 星，800 攻）。对手 1900 基本分，场上什么都没有。

休战增援能多叫一只怪兽，但是发动的回合不能进行战斗阶段：只能解放两只给 1000 伤害。
不发动它：加农炮兵直接攻击 1400，主要阶段 2 解放自己 500，一共 1900。战斗阶段之后休战增援就不能发动了。
没有这个限制的话（假想的卡）：两只直接攻击 2200，再解放两只 1000，一共 3200。 -/

def puzzle74 (truth : Card) (lp : Nat) : State :=
  State.setup { monsters := [cannonSoldier.toMonster], spellTraps := [truth.toSet], deck := [kageningen] } { lp }

/-- 加农炮兵直接攻击；主要阶段 2 解放自己，给 500 伤害 -/
theorem puzzle74_line :
    (puzzle74 reinforceTruth 1900).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .toMain2, .ignite 0 [0] none, .pass, .pass] = true := by decide

theorem puzzle74_wins : (puzzle74 reinforceTruth 1900).Wins := by decide +kernel

theorem puzzle74_lp1901 : ¬ (puzzle74 reinforceTruth 1901).Wins := by decide +kernel

/-- 休战增援叫出暗影战士之后，不能进入战斗阶段 -/
theorem puzzle74_no_battle :
    ((puzzle74 reinforceTruth 1900).run [.activateSet 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.oaths, (s.step .toBattle).isSome)) =
      some (["加农炮兵", "暗影战士"], [{ noBattle := true }], false) := by decide

/-- 进入过战斗阶段的话，主要阶段 2 不能发动休战增援 -/
theorem puzzle74_after_battle :
    ((puzzle74 reinforceTruth 1900).run [.toBattle, .pass, .pass, .toMain2]).map
      (fun s => (s.step (.activateSet 0 none)).isSome) = some false := by decide

/-- 没有「不能进行战斗阶段」的假想的休战增援：1400 + 800 + 500 + 500 = 3200 -/
theorem puzzle74_no_oath : (puzzle74 { reinforceTruth with oath := {} } 3200).Wins := by decide +kernel

/-! # 第二十三部分：「除了……以外不能特殊召唤」

幻奏的音姬 天才之莫扎特（1 回合 1 次，从手卡把 1 只光属性天使族怪兽特殊召唤。这个效果发动的回合，
自己不是光属性怪兽不能特殊召唤）、独奏的第1乐章（自己场上没有怪兽的场合才能发动。从手卡·卡组把 1 只
4 星以下的「幻奏」怪兽特殊召唤。这张卡发动的回合，自己不是「幻奏」怪兽不能特殊召唤）这样的限制带着例外
（`Oath.spExcept`）：

* 例外的怪兽不受限制：发动之后还能特殊召唤它们（`Oath.forbids_except`、`State.reborn_oath`）；
* 只有不是例外的特殊召唤才挡住发动：这回合特殊召唤过的怪兽全都是例外的话，照样能发动
  （`State.oathOk_except`）。ygopro 里这是只数不符合例外的特殊召唤的计数器（`GetCustomActivityCount`）。

怪兽的起动效果也可以带这种限制（`IgnAbility.oath`）：效果发动的时候记下（`State.ignite_swear`），
这回合已经有过不允许的特殊召唤的话不能发动（`State.ignite_oath`）；效果的发动被无效的话限制不算
（`State.resolveBody_negated_oath_effect`）。

「自己场上没有怪兽的场合才能发动」（`Card.ifNoMonsters`）只在发动的时候看（`State.activateFrom_cond`）：
叫出来的怪兽不影响结算。 -/

/-! ## 残局 75：莫扎特的回合

自己场上有幻奏的音姬 天才之莫扎特（2600 攻）；手卡是织翼者（光属性天使族 7 星，2750 攻）和死者苏生，
墓地里有真红眼黑龙（暗属性，2400 攻）和北风与太阳（光属性天使族，1000 攻）。对手 6350 基本分，场上什么都没有。

莫扎特的效果叫出织翼者之后，死者苏生不能叫真红眼黑龙，只能叫北风与太阳：2600 + 2750 + 1000 = 6350。
先用死者苏生叫真红眼黑龙的话，莫扎特的效果就不能发动了；先叫北风与太阳（光属性）不影响。
没有这个限制的话（假想的卡）：2600 + 2750 + 2400 = 7750。 -/

def puzzle75 (maestra : Card) (lp : Nat) (oppST : List SetCard := []) (oppHand : List Card := []) : State :=
  State.setup { monsters := [maestra.toMonster], hand := [wingweaver, monsterReborn],
                grave := [redEyesBlackDragon, rayTemperature] }
    { lp, spellTraps := oppST, hand := oppHand }

/-- 没有「不是光属性怪兽不能特殊召唤」的假想的莫扎特 -/
def mozartaNoOath : Card :=
  { mozartaTheMelodiousMaestra with
    kind := .monster { level := 8, atk := 2600, dfn := 2000, race := .fairy, attr := .light,
                       ignition := some { effect := .trig (.summonCard .hand { attrs := [.light], races := [.fairy] } none),
                                          once := true } } }

/-- 莫扎特叫出织翼者；死者苏生叫北风与太阳；三只直接攻击 -/
theorem puzzle75_line :
    (puzzle75 mozartaTheMelodiousMaestra 6350).isLethal [.ignite 0 [] none, .pass, .pass, .choose (some (.hand 0 false)),
      .activate 0 (some (.grave .mine 1)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle75_wins : (puzzle75 mozartaTheMelodiousMaestra 6350).Wins := by decide +kernel

theorem puzzle75_lp6351 : ¬ (puzzle75 mozartaTheMelodiousMaestra 6351).Wins := by decide +kernel

/-- 莫扎特的效果结算之后：记下了带例外的限制，死者苏生能叫北风与太阳，不能叫真红眼黑龙 -/
theorem puzzle75_after :
    ((puzzle75 mozartaTheMelodiousMaestra 6350).run [.ignite 0 [] none, .pass, .pass, .choose (some (.hand 0 false))]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.oaths,
        (s.step (.activate 0 (some (.grave .mine 0)))).isSome, (s.step (.activate 0 (some (.grave .mine 1)))).isSome)) =
      some (["幻奏的音姬 天才之莫扎特", "织翼者"], [{ noSpecial := true, spExcept := some { attrs := [.light] } }],
        false, true) := by decide

/-- 先用死者苏生叫真红眼黑龙的话，莫扎特的效果不能发动 -/
theorem puzzle75_dark_first :
    ((puzzle75 mozartaTheMelodiousMaestra 6350).run [.activate 1 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, (s.step (.ignite 0 [] none)).isSome)) =
      some (["幻奏的音姬 天才之莫扎特", "真红眼黑龙"], false) := by decide

/-- 先叫光属性的北风与太阳不影响：莫扎特的效果照样能发动 -/
theorem puzzle75_light_first :
    ((puzzle75 mozartaTheMelodiousMaestra 6350).run [.activate 1 (some (.grave .mine 1)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, (s.step (.ignite 0 [] none)).isSome)) =
      some (["幻奏的音姬 天才之莫扎特", "北风与太阳"], true) := by decide

/-- 没有限制的假想的莫扎特：2600 + 2750 + 2400 = 7750 -/
theorem puzzle75_no_oath : (puzzle75 mozartaNoOath 7750).Wins := by decide +kernel

/-- 对手用天罚（丢弃 1 张手卡）把莫扎特的效果的发动无效并破坏的话，限制不算：死者苏生能叫真红眼黑龙 -/
theorem puzzle75_negated :
    ((puzzle75 mozartaTheMelodiousMaestra 6350 [divineWrath.toSet] [doron]).run
      [.ignite 0 [] none, .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.grave.map Card.name, s.me.oaths,
        (s.step (.activate 1 (some (.grave .mine 0)))).isSome)) =
      some ([], ["真红眼黑龙", "北风与太阳", "幻奏的音姬 天才之莫扎特"], [], true) := by decide

/-! ## 残局 76：独奏的第1乐章

手卡是独奏的第1乐章和死者苏生，卡组里有幻奏的音女 阿莉娅（4 星，1600 攻）；墓地里有幻奏的音姬 天才之莫扎特
（2600 攻）和青眼白龙（3000 攻）。自己场上什么都没有，对手 4200 基本分，场上也什么都没有。

独奏的第1乐章叫出阿莉娅之后，死者苏生不能叫青眼白龙，只能叫莫扎特（「幻奏」怪兽）：1600 + 2600 = 4200。
先用死者苏生的话场上就有怪兽了，独奏的第1乐章不能发动。
没有「不能特殊召唤」的限制的话（假想的卡）：1600 + 3000 = 4600。 -/

/-- 幻奏的音女 阿莉娅（Aria the Melodious Diva）· 效果怪兽 · 密码 40502912

只要特殊召唤的这张卡在怪兽区域存在，自己场上的「幻奏」怪兽不会成为效果的对象，不会被战斗破坏。

导入不了（模型没有这种效果），这里照着它的数值写：残局 76 里对手什么都没有，用不到它的效果。
差分测试把它当作真卡（`DiffTest.standIns`）。 -/
def ariaTheMelodiousDiva : Card :=
  { name := "幻奏的音女 阿莉娅",
    kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .fairy, attr := .light },
    series := ["Melodious"] }

def puzzle76 (solo : Card) (lp : Nat) : State :=
  State.setup { hand := [solo, monsterReborn], deck := [ariaTheMelodiousDiva],
                grave := [mozartaTheMelodiousMaestra, blueEyesWhiteDragon] } { lp }

/-- 独奏的第1乐章叫出阿莉娅；死者苏生叫莫扎特；两只直接攻击 -/
theorem puzzle76_line :
    (puzzle76 c1stMovementSolo 4200).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle76_wins : (puzzle76 c1stMovementSolo 4200).Wins := by decide +kernel

theorem puzzle76_lp4201 : ¬ (puzzle76 c1stMovementSolo 4201).Wins := by decide +kernel

/-- 独奏的第1乐章结算之后：死者苏生能叫莫扎特，不能叫青眼白龙 -/
theorem puzzle76_after :
    ((puzzle76 c1stMovementSolo 4200).run [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.oaths,
        (s.step (.activate 0 (some (.grave .mine 0)))).isSome, (s.step (.activate 0 (some (.grave .mine 1)))).isSome)) =
      some (["幻奏的音女 阿莉娅"], [{ noSpecial := true, spExcept := some { series := some "Melodious" } }],
        true, false) := by decide

/-- 先用死者苏生叫莫扎特的话，特殊召唤的是「幻奏」怪兽，限制挡不住；但是场上有怪兽了，独奏的第1乐章不能发动 -/
theorem puzzle76_reborn_first :
    ((puzzle76 c1stMovementSolo 4200).run [.activate 1 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.oathOk .mine c1stMovementSolo.oath,
        (s.step (.activate 0 none)).isSome)) =
      some (["幻奏的音姬 天才之莫扎特"], true, false) := by decide

/-- 没有「不能特殊召唤」的假想的独奏的第1乐章：1600 + 3000 = 4600 -/
theorem puzzle76_no_oath : (puzzle76 { c1stMovementSolo with oath := {} } 4600).Wins := by decide +kernel

/-! # 第二十四部分：按召唤方法算的例外

我我我学园的紧急联络网（只有对方场上才有怪兽存在的场合才能发动。从卡组把 1 只「我我我」怪兽特殊召唤。
这张卡发动的回合，自己不能作超量召唤以外的特殊召唤）这样的限制，例外按**召唤方法**算（`Oath.spHows`）：

* 超量召唤不受限制（`Oath.forbids_how`）；这回合的特殊召唤都是超量召唤的话，照样能发动（`State.oathOk_hows`）；
* 这张卡自己的效果的特殊召唤也不受限制（「其他的怪兽」「这张卡的效果以外」，`Oath.spSelf`）：结算的时候暂时去掉
  这一次发动记下的限制（`State.lift_maySpecial`），另一次发动记下的同样的限制照样算（`State.lift_other_copy`）。
  ygopro 里限制是发动时登记的一个效果，比较的是特殊召唤它的效果是不是这次发动的效果；
  发动之前的条件不管这个例外：这回合效果的特殊召唤，哪张卡的效果都算（`State.oathOk_hows`）；
* 「不能从额外卡组特殊召唤」只限制融合、同调、超量、连接召唤（`Oath.spExtra`、`Oath.forbids_effect`、
  `State.oathOk_extra`）；「除了从额外卡组以外」反过来，例外是这四种方法。

所以这回合的每一次特殊召唤都记着方法（`Special`）：效果从卡组、手卡、墓地特殊召唤是 `.effect`，
融合召唤（融合魔法的效果）是 `.fusion`，同调、超量、连接召唤各是自己的方法（`ExtraKind.spHow`）。

「只有对方场上才有怪兽存在的场合」：对方场上有怪兽，自己场上没有怪兽（`Card.ifNoMonsters` 加上
`Card.ifOppMonsters`，`State.cond_no_activate_opp`）。和「自己场上没有怪兽」一样只在发动的时候看。 -/

/-! ## 残局 77：紧急联络网

对手场上有暗魔界的战士 暗黑之剑（1800 攻）。自己场上什么都没有；手卡是我我我学园的紧急联络网、死者苏生和
磁石战士α（4 星，1400 攻），卡组里有我我我守卫者（4 星，1500 攻），墓地里有北风与太阳（3 星，1000 攻），
额外卡组是宝石骑士·珍珠（4 阶，2 只 4 星怪兽，2600 攻）。对手 800 基本分。

自己的怪兽谁都打不过暗黑之剑，只有超量召唤的宝石骑士·珍珠可以：2600 − 1800 = 800。
紧急联络网要在自己场上没有怪兽的时候发动，所以必须最先发动；叫出我我我守卫者（这张卡自己的效果，不受限制），
通常召唤磁石战士α，两只超量召唤宝石骑士·珍珠（超量召唤，不受限制）。死者苏生这之后不能发动。
先用死者苏生的话，自己场上有了怪兽，这回合也有了超量召唤以外的特殊召唤，紧急联络网不能发动。
没有这个限制的话（假想的卡）：超量召唤之后再苏生北风与太阳直接攻击，800 + 1000 = 1800。 -/

/-- 我我我守卫者（Gagaga Gardna）· 地属性 · 战士族 · 4 星 · 攻 1500 / 守 2000 · 效果怪兽 · 密码 12423762

对方怪兽的直接攻击宣言时，这张卡可以从手卡特殊召唤。此外，这张卡被选择作为攻击对象时，可以丢弃1张手卡，
这张卡不会被那次战斗破坏。

导入不了（模型没有这种效果），这里照着它的数值写：残局 77 里它从卡组出来当超量素材，对手不攻击，用不到它的效果。
差分测试把它当作真卡（`DiffTest.standIns`）。 -/
def gagagaGardna : Card :=
  { name := "我我我守卫者",
    kind := .monster { level := 4, atk := 1500, dfn := 2000, race := .warrior, attr := .earth },
    series := ["Gagaga"] }

def puzzle77 (network : Card) (lp : Nat) (oppST : List SetCard := []) (oppHand : List Card := []) : State :=
  State.setup { hand := [network, monsterReborn, alphaTheMagnetWarrior], deck := [gagagaGardna],
                grave := [rayTemperature], extra := [gemKnightPearl] }
    { lp, monsters := [darkBlade.toMonster], spellTraps := oppST, hand := oppHand }

/-- 紧急联络网叫出我我我守卫者；通常召唤磁石战士α；超量召唤宝石骑士·珍珠，攻击暗黑之剑 -/
theorem puzzle77_line :
    (puzzle77 gagagaAcademyEmergencyNetwork 800).isLethal [.activate 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .summon 1 [], .pass, .pass, .extraSummon 0 [0, 1] false, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle77_wins : (puzzle77 gagagaAcademyEmergencyNetwork 800).Wins := by decide +kernel

theorem puzzle77_lp801 : ¬ (puzzle77 gagagaAcademyEmergencyNetwork 801).Wins := by decide +kernel

/-- 紧急联络网结算之后：自己的效果叫出了我我我守卫者（记作效果的特殊召唤），记下了限制；
死者苏生不能发动，通常召唤照样可以 -/
theorem puzzle77_after :
    ((puzzle77 gagagaAcademyEmergencyNetwork 800).run [.activate 0 none, .pass, .pass,
      .choose (some (.deck 0 false))]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.specials.map Special.how, s.me.oaths,
        (s.step (.activate 0 (some (.grave .mine 0)))).isSome, (s.step (.summon 1 [])).isSome)) =
      some (["我我我守卫者"], [.effect], [{ noSpecial := true, spHows := [.xyz], spSelf := true }], false, true) := by
  decide

/-- 超量召唤不受限制：宝石骑士·珍珠记作超量召唤；死者苏生还是不能发动 -/
theorem puzzle77_xyz :
    ((puzzle77 gagagaAcademyEmergencyNetwork 800).run [.activate 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .summon 1 [], .pass, .pass, .extraSummon 0 [0, 1] false, .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.specials.map Special.how,
        (s.step (.activate 0 (some (.grave .mine 0)))).isSome)) =
      some (["宝石骑士·珍珠"], [.effect, .xyz], false) := by decide

/-- 先用死者苏生叫北风与太阳的话：自己场上有怪兽，这回合也有了超量召唤以外的特殊召唤，紧急联络网不能发动 -/
theorem puzzle77_reborn_first :
    ((puzzle77 gagagaAcademyEmergencyNetwork 800).run [.activate 1 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.condOk .mine gagagaAcademyEmergencyNetwork,
        s.oathOk .mine gagagaAcademyEmergencyNetwork.oath, (s.step (.activate 0 none)).isSome)) =
      some (["北风与太阳"], false, false, false) := by decide

/-- 没有「这张卡的效果以外」的话（假想的卡），这张卡发动时记下的限制会挡住它自己的效果：什么也叫不出来 -/
theorem puzzle77_no_self :
    ((puzzle77 { gagagaAcademyEmergencyNetwork with oath := { noSpecial := true, spHows := [.xyz] } } 800).run
      [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.deck.map Card.name)) =
      some ([], ["我我我守卫者"]) := by decide

/-- 对方场上没有怪兽的话不能发动 -/
theorem puzzle77_opp_empty :
    ((State.setup { hand := [gagagaAcademyEmergencyNetwork], deck := [gagagaGardna] } { lp := 800 }).step
      (.activate 0 none)).isSome = false := by decide

/-- 没有限制的假想的紧急联络网：超量召唤之后再苏生北风与太阳，800 + 1000 = 1800 -/
theorem puzzle77_no_oath : (puzzle77 { gagagaAcademyEmergencyNetwork with oath := {} } 1800).Wins := by
  decide +kernel

/-- 对手用魔法干扰阵把紧急联络网无效的话，限制不算（「1 回合只能发动 1 张」也不算），死者苏生可以发动 -/
theorem puzzle77_negated :
    ((puzzle77 gagagaAcademyEmergencyNetwork 800 [magicJammer.toSet] [doron]).run
      [.activate 0 none, .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.me.grave.map Card.name, s.me.oaths, s.me.locked,
        (s.step (.activate 0 (some (.grave .mine 0)))).isSome)) =
      some (["北风与太阳", "我我我学园的紧急联络网"], [], [], true) := by decide

/-! # 第二十五部分：灵摆

**灵摆区**是魔法与陷阱区里表侧表示的灵摆怪兽卡（`Player.pzone`；残局里可以直接摆好，也可以从手卡发动，
见第二十六部分）。
两边都有卡的时候，自己的主要阶段可以**灵摆召唤**（`Action.pendulum`，每回合一次）：手卡里等级在两个刻度之间
（不含两端）的怪兽，加上额外卡组里表侧表示的灵摆怪兽（最多 1 只，放在额外怪兽区或者连接标记指着的一格），
同时特殊召唤（`State.pendulum_spec`、`State.pendulum_extra`）。召唤方法记作 `.pendulum`。

**灵摆怪兽离场**（被破坏、被解放、作为素材）时不进墓地，表侧表示加入额外卡组（`Player.put_pendulum`），
同一回合还没有灵摆召唤过的话还能再灵摆召唤出来。

**金满之壶**（自己墓地和额外卡组里表侧表示的灵摆怪兽合计 3 只回到卡组洗切，那之后抽 2 张；1 回合只能发动 1 张；
这张卡发动的回合，自己不能作灵摆召唤以外的特殊召唤）：誓约的例外是 `.pendulum` 这个召唤方法
（`Oath.forbids_exceptPendulum`）。模型不洗切卡组：回到卡组的卡放在最下面（`Player.refill`），
所以下面的残局让卡组里的卡和回去的卡都一样。 -/

/-! ## 残局 78：金满之壶

自己的灵摆区是火蛋白石头龙头领（刻度 0）和迦楼加鲁之尸炼魔（刻度 9），灵摆召唤能召唤 1～8 星的怪兽。
手卡是金满之壶和死者苏生，卡组里有 2 只曼陀林草龙（5 星，2500 攻，灵摆怪兽），墓地里有 3 只曼陀林草龙和
青眼白龙（3000 攻）。自己场上没有怪兽，对手 5000 基本分，场上也什么都没有。

金满之壶让墓地的 3 只曼陀林草龙回到卡组，抽 2 只曼陀林草龙，灵摆召唤它们：2500 + 2500 = 5000。
这之后死者苏生不能发动（灵摆召唤以外的特殊召唤）。先用死者苏生叫青眼白龙的话，金满之壶就不能发动了：只有 3000。
没有这个限制的话（假想的卡）：再苏生青眼白龙，5000 + 3000 = 8000。 -/

def puzzle78 (riches : Card) (lp : Nat) : State :=
  State.setup { hand := [riches, monsterReborn], deck := [mandragon, mandragon],
                spellTraps := [fireOpalHead.toFaceUp, gallugalludTheEndlessEnigma.toFaceUp],
                grave := [mandragon, mandragon, mandragon, blueEyesWhiteDragon] } { lp }

/-- 金满之壶让墓地的 3 只曼陀林草龙回到卡组，抽 2 张；灵摆召唤这 2 只曼陀林草龙，直接攻击 -/
theorem puzzle78_line :
    (puzzle78 potOfRiches 5000).isLethal [.activate 0 none, .pass, .pass, .choose (some (.refill [0, 1, 2] [])),
      .pendulum [(1, false), (2, false)] none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle78_wins : (puzzle78 potOfRiches 5000).Wins := by decide +kernel

theorem puzzle78_lp5001 : ¬ (puzzle78 potOfRiches 5001).Wins := by decide +kernel

/-- 金满之壶结算之后：墓地的 3 只曼陀林草龙回到卡组，抽了 2 张；记下了「灵摆召唤以外不能特殊召唤」，
这回合结算过金满之壶了 -/
theorem puzzle78_after :
    ((puzzle78 potOfRiches 5000).run [.activate 0 none, .pass, .pass, .choose (some (.refill [0, 1, 2] []))]).map
      (fun s => (s.me.hand.map Card.name, s.me.deck.length, s.me.grave.map Card.name, s.me.oaths, s.me.refilled)) =
      some (["死者苏生", "曼陀林草龙", "曼陀林草龙"], 3, ["青眼白龙", "金满之壶"],
        [{ noSpecial := true, spHows := [.pendulum false, .pendulum true] }], true) := by decide

/-- 这之后死者苏生不能发动，灵摆召唤照样可以 -/
theorem puzzle78_after_moves :
    ((puzzle78 potOfRiches 5000).run [.activate 0 none, .pass, .pass, .choose (some (.refill [0, 1, 2] []))]).map
      (fun s => ((s.step (.activate 0 (some (.grave .mine 0)))).isSome,
        (s.step (.pendulum [(1, false), (2, false)] none)).isSome)) =
      some (false, true) := by decide

/-- 灵摆召唤每回合一次：只灵摆召唤 1 只的话，另一只这回合不能再灵摆召唤了；召唤的方法记作灵摆召唤 -/
theorem puzzle78_once :
    ((puzzle78 potOfRiches 5000).run [.activate 0 none, .pass, .pass, .choose (some (.refill [0, 1, 2] [])),
      .pendulum [(1, true)] none, .pass, .pass]).map
      (fun s => (s.me.monsters.map fun m => (m.name, m.pos), s.me.specials.map Special.how, s.me.pendSummoned,
        (s.step (.pendulum [(1, false)] none)).isSome)) =
      some ([("曼陀林草龙", .defense)], [.pendulum false], true, false) := by decide

/-- 先用死者苏生叫青眼白龙的话，这回合有了灵摆召唤以外的特殊召唤，金满之壶不能发动 -/
theorem puzzle78_reborn_first :
    ((puzzle78 potOfRiches 5000).run [.activate 1 (some (.grave .mine 3)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.oathOk .mine potOfRiches.oath,
        (s.step (.activate 0 none)).isSome)) =
      some (["青眼白龙"], false, false) := by decide

/-- 没有「灵摆召唤以外不能特殊召唤」的假想的金满之壶：再苏生青眼白龙，5000 + 3000 = 8000 -/
theorem puzzle78_no_oath : (puzzle78 { potOfRiches with oath := {} } 8000).Wins := by decide +kernel

/-! ## 残局 79：回到额外卡组的灵摆怪兽

自己的灵摆区和残局 78 一样（刻度 0 和 9），场上有曼陀林草龙（2500 攻），手卡是黑洞；对手场上有青眼白龙（3000 攻），
2500 基本分。

曼陀林草龙打不过青眼白龙。黑洞把双方的怪兽全部破坏，曼陀林草龙不进墓地，表侧表示加入额外卡组；
这回合还没有灵摆召唤过，从额外卡组把它灵摆召唤到额外怪兽区，直接攻击：2500。 -/

def puzzle79 (lp : Nat) : State :=
  State.setup { hand := [darkHole], monsters := [mandragon.toMonster],
                spellTraps := [fireOpalHead.toFaceUp, gallugalludTheEndlessEnigma.toFaceUp] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 黑洞；从额外卡组灵摆召唤曼陀林草龙；直接攻击 -/
theorem puzzle79_line :
    (puzzle79 2500).isLethal [.activate 0 none, .pass, .pass, .pendulum [] (some (0, false, .emz false)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle79_wins : (puzzle79 2500).Wins := by decide +kernel

theorem puzzle79_lp2501 : ¬ (puzzle79 2501).Wins := by decide +kernel

/-- 黑洞结算之后：曼陀林草龙表侧表示加入了额外卡组，墓地里只有黑洞；青眼白龙进了对手的墓地 -/
theorem puzzle79_after :
    ((puzzle79 2500).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.extraUp.map Card.name, s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (["曼陀林草龙"], ["黑洞"], ["青眼白龙"]) := by decide

/-- 被战斗破坏也一样：曼陀林草龙攻击青眼白龙被破坏，表侧表示加入额外卡组 -/
theorem puzzle79_battle :
    ((puzzle79 2500).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.extraUp.map Card.name, s.me.grave.length, s.me.lp)) =
      some (0, ["曼陀林草龙"], 0, 7500) := by decide

/-! # 第二十六部分：把灵摆怪兽卡发动到灵摆区

自己的主要阶段、开放状态下，灵摆区不到两张的话，可以把手卡的灵摆怪兽卡**当作魔法卡发动**到灵摆区
（`Action.scale`，`State.activateScale_isSome`；灵摆区已经有两张就不行，`State.activateScale_full`）。
它是咒文速度 1 的魔法卡的发动：加入连锁，对手可以用「魔法卡发动时」的卡连锁（`State.activateScale_spell`），
结算之后这张卡表侧表示在灵摆区（`State.resolveBody_scale`）。发动被无效的话被破坏：这时它还在连锁上，
不算场上的卡，所以和别的魔法卡一样送去墓地，不加入额外卡组（`State.resolveBody_scale_negated`）。 -/

/-! ## 残局 80：选哪张当刻度

自己的灵摆区有火蛋白石头龙头领（刻度 0），另一边空着。手卡是迦楼加鲁之尸炼魔（刻度 9，6 星 2000 攻）、
闪光之骑士（刻度 7，4 星 1800 攻）和青眼白龙（8 星 3000 攻）。对手 4800 基本分，场上什么都没有。

把迦楼加鲁之尸炼魔发动到灵摆区：刻度 0 和 9，能灵摆召唤 1～8 星，闪光之骑士和青眼白龙一起灵摆召唤，
1800 + 3000 = 4800。把闪光之骑士当刻度的话只能召唤 1～6 星：只有迦楼加鲁之尸炼魔，2000。 -/

def puzzle80 (lp : Nat) : State :=
  State.setup { hand := [gallugalludTheEndlessEnigma, flashKnight, blueEyesWhiteDragon],
                spellTraps := [fireOpalHead.toFaceUp] } { lp }

/-- 把迦楼加鲁之尸炼魔发动到灵摆区；灵摆召唤闪光之骑士和青眼白龙，直接攻击 -/
theorem puzzle80_line :
    (puzzle80 4800).isLethal [.scale 0, .pass, .pass, .pendulum [(0, false), (1, false)] none, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle80_wins : (puzzle80 4800).Wins := by decide +kernel

theorem puzzle80_lp4801 : ¬ (puzzle80 4801).Wins := by decide +kernel

/-- 发动之后、结算之前：这张卡离开了手卡，在连锁上（还不在灵摆区），对手有优先权 -/
theorem puzzle80_chain :
    ((puzzle80 4800).run [.scale 0]).map
      (fun s => (s.me.hand.map Card.name, s.me.pzone.map Card.name, s.chain.map Link.card, s.priority)) =
      some (["闪光之骑士", "青眼白龙"], ["火蛋白石头龙头领"], [some gallugalludTheEndlessEnigma], .opp) := by decide

/-- 结算之后：迦楼加鲁之尸炼魔在灵摆区，刻度是 0 和 9；灵摆区满了，闪光之骑士不能再发动到灵摆区 -/
theorem puzzle80_after :
    ((puzzle80 4800).run [.scale 0, .pass, .pass]).map
      (fun s => (s.me.pzone.map Card.name, s.me.pendRange, s.me.grave.length, (s.step (.scale 0)).isSome)) =
      some (["火蛋白石头龙头领", "迦楼加鲁之尸炼魔"], some (0, 9), 0, false) := by decide

/-- 把闪光之骑士当刻度的话：刻度 0 和 7，青眼白龙（8 星）不能灵摆召唤，迦楼加鲁之尸炼魔（6 星）可以 -/
theorem puzzle80_wrong_scale :
    ((puzzle80 4800).run [.scale 1, .pass, .pass]).map
      (fun s => (s.me.pendRange, (s.step (.pendulum [(1, false)] none)).isSome,
        (s.step (.pendulum [(0, false)] none)).isSome)) =
      some (some (0, 7), false, true) := by decide

/-! ## 残局 81：魔法干扰阵

和残局 80 一样，不过对手盖放着魔法干扰阵（魔法卡发动时，丢弃 1 张手卡，那次发动无效并破坏），手卡有 1 张可以丢弃。

先发动迦楼加鲁之尸炼魔的话，对手会无效它：它送去墓地（不加入额外卡组），剩下的最多是通常召唤闪光之骑士，1800。
要先把闪光之骑士发动到灵摆区：对手无效它的话，迦楼加鲁之尸炼魔照样当刻度 9，灵摆召唤青眼白龙，3000；
所以对手不会无效它。刻度 0 和 7，灵摆召唤迦楼加鲁之尸炼魔（6 星），2000。 -/

def puzzle81 (lp : Nat) : State :=
  State.setup { hand := [gallugalludTheEndlessEnigma, flashKnight, blueEyesWhiteDragon],
                spellTraps := [fireOpalHead.toFaceUp] }
    { lp, hand := [blueEyesWhiteDragon], spellTraps := [magicJammer.toSet] }

/-- 把闪光之骑士发动到灵摆区，对手不无效；灵摆召唤迦楼加鲁之尸炼魔，直接攻击 -/
theorem puzzle81_line :
    (puzzle81 2000).isLethal [.scale 1, .pass, .pass, .pendulum [(0, false)] none, .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle81_wins : (puzzle81 2000).Wins := by decide +kernel

theorem puzzle81_lp2001 : ¬ (puzzle81 2001).Wins := by decide +kernel

/-- 先发动迦楼加鲁之尸炼魔、被魔法干扰阵无效：它送去墓地，不加入额外卡组；灵摆区还是只有一张；
对手丢弃的青眼白龙和魔法干扰阵进了对手的墓地 -/
theorem puzzle81_negated :
    ((puzzle81 2000).run [.scale 0, .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.me.grave.map Card.name, s.me.extraUp.length, s.me.pzone.map Card.name, s.opp.grave.map Card.name)) =
      some (["迦楼加鲁之尸炼魔"], 0, ["火蛋白石头龙头领"], ["青眼白龙", "魔法干扰阵"]) := by decide

/-- 先发动迦楼加鲁之尸炼魔的话：被无效之后最多打出 1800（通常召唤闪光之骑士） -/
theorem puzzle81_wrong_order :
    [1800, 1801].map (fun lp => ((puzzle81 lp).run [.scale 0, .activateSet 0 none [0], .pass, .pass]).map
      State.hasWin) = [some true, some false] := by decide +kernel

/-- 对手无效闪光之骑士的话：迦楼加鲁之尸炼魔当刻度，灵摆召唤青眼白龙，能打出 3000 -/
theorem puzzle81_negate_flash :
    [3000, 3001].map (fun lp => ((puzzle81 lp).run [.scale 1, .activateSet 0 none [0], .pass, .pass]).map
      State.hasWin) = [some true, some false] := by decide +kernel

/-! # 第二十七部分：以自己墓地满足条件的怪兽为对象特殊召唤

死者苏生以双方墓地任意 1 只怪兽为对象；苏生纹章（「纹章兽」怪兽）、银龙的轰咆（龙族通常怪兽）、
真红眼之魂（「真红眼」怪兽）这类卡只能以**自己墓地满足条件的**怪兽为对象（`Effect.reborn` 的 `own` 和 `f`；
`State.refFor_reborn_filter`、`State.refFor_reborn_own`）。条件看的是卡上原本的数值（`CardFilter.matches`）。
银龙的轰咆还写着「这个卡名的卡在 1 回合只能发动 1 张」（`Card.once`）。

墓地的卡没有编号，连锁上的一环记的是对象在墓地里的位置。连锁上先结算的环让墓地前面的卡离开的话，
对象的位置往前挪；对象自己离开了墓地的话，后结算的环失去对象（`State.graveOut`、`graveIdx`）。 -/

/-! ## 残局 82：银龙的轰咆只能发动 1 张

手卡是 2 张银龙的轰咆（速攻魔法），墓地有宇宙女王（魔法师族通常怪兽，2900 攻）、三角魔龙（龙族通常怪兽，2850 攻）
和真红眼黑龙（龙族通常怪兽，2400 攻）。对手 2850 基本分，场上什么都没有。

宇宙女王不是龙族，不能作为对象；银龙的轰咆 1 回合只能发动 1 张，三角魔龙和真红眼黑龙不能都特殊召唤。
以三角魔龙为对象，2850。 -/

def puzzle82 (lp : Nat) : State :=
  State.setup { hand := [silversCry, silversCry], grave := [cosmoQueen, triHornedDragon, redEyesBlackDragon] } { lp }

/-- 银龙的轰咆以三角魔龙为对象，特殊召唤，直接攻击 -/
theorem puzzle82_line :
    (puzzle82 2850).isLethal [.activate 0 (some (.grave .mine 1)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle82_wins : (puzzle82 2850).Wins := by decide +kernel

theorem puzzle82_lp2851 : ¬ (puzzle82 2851).Wins := by decide +kernel

/-- 银龙的轰咆不能以宇宙女王为对象，可以以三角魔龙、真红眼黑龙为对象 -/
theorem puzzle82_filter :
    [0, 1, 2].map (fun i => ((puzzle82 2850).step (.activate 0 (some (.grave .mine i)))).isSome) =
      [false, true, true] := by decide

/-- 结算之后：三角魔龙在场上，第 1 张银龙的轰咆在墓地；另 1 张银龙的轰咆这回合不能再发动，
以宇宙女王、真红眼黑龙为对象都不行 -/
theorem puzzle82_once :
    ((puzzle82 2850).run [.activate 0 (some (.grave .mine 1)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.grave.map Card.name,
        [0, 1].map fun i => (s.step (.activate 0 (some (.grave .mine i)))).isSome)) =
      some (["三角魔龙"], ["宇宙女王", "真红眼黑龙", "银龙的轰咆"], [false, false]) := by decide

/-! ## 残局 83：哪张卡复活哪只

和残局 82 一样，不过手卡只有 1 张银龙的轰咆，自己场上盖放着真红眼之魂（通常陷阱：以自己墓地 1 只「真红眼」怪兽
为对象，特殊召唤）。对手 5250 基本分。

真红眼之魂只能以真红眼黑龙为对象，所以银龙的轰咆要以三角魔龙为对象：2850 + 2400 = 5250。
银龙的轰咆以真红眼黑龙为对象的话，真红眼之魂就没有对象了，只有 2400。 -/

def puzzle83 (lp : Nat) : State :=
  State.setup { hand := [silversCry], spellTraps := [redEyesSpirit.toSet],
                grave := [cosmoQueen, triHornedDragon, redEyesBlackDragon] } { lp }

/-- 银龙的轰咆以三角魔龙为对象，真红眼之魂以真红眼黑龙为对象，两只直接攻击 -/
theorem puzzle83_line :
    (puzzle83 5250).isLethal [.activate 0 (some (.grave .mine 1)), .pass, .pass,
      .activateSet 0 (some (.grave .mine 1)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle83_wins : (puzzle83 5250).Wins := by decide +kernel

theorem puzzle83_lp5251 : ¬ (puzzle83 5251).Wins := by decide +kernel

/-- 真红眼之魂只能以「真红眼」怪兽为对象：宇宙女王、三角魔龙都不行 -/
theorem puzzle83_filter :
    [0, 1, 2].map (fun i => ((puzzle83 5250).step (.activateSet 0 (some (.grave .mine i)))).isSome) =
      [false, false, true] := by decide

/-- 银龙的轰咆以真红眼黑龙为对象的话：最多打出 2400 -/
theorem puzzle83_wrong_target :
    [2400, 2401].map (fun lp => ((puzzle83 lp).run [.activate 0 (some (.grave .mine 2)), .pass, .pass]).map
      State.hasWin) = [some true, some false] := by decide +kernel

/-- 先发动真红眼之魂（以真红眼黑龙为对象），再连锁银龙的轰咆（以三角魔龙为对象）：银龙的轰咆先结算，
三角魔龙离开墓地，真红眼黑龙在墓地里的位置往前挪了一格，真红眼之魂照样特殊召唤它（`graveIdx_before`）；
连锁结算完，离开墓地的记录清空 -/
theorem puzzle83_chain :
    ((puzzle83 5250).run [.activateSet 0 (some (.grave .mine 2)), .pass, .activate 0 (some (.grave .mine 1)), .pass,
      .pass]).map (fun s => (s.me.monsters.map Monster.name, s.me.grave.map Card.name, s.graveOut)) =
      some (["三角魔龙", "真红眼黑龙"], ["宇宙女王", "银龙的轰咆", "真红眼之魂"], []) := by decide

/-- 两张卡都以真红眼黑龙为对象的话：先结算的银龙的轰咆特殊召唤它，真红眼之魂失去对象，
墓地里的三角魔龙不会被当成对象（`graveIdx_self`） -/
theorem puzzle83_same_target :
    ((puzzle83 5250).run [.activateSet 0 (some (.grave .mine 2)), .pass, .activate 0 (some (.grave .mine 2)), .pass,
      .pass]).map (fun s => (s.me.monsters.map Monster.name, s.me.grave.map Card.name)) =
      some (["真红眼黑龙"], ["宇宙女王", "三角魔龙", "银龙的轰咆", "真红眼之魂"]) := by decide

/-! # 第二十八部分：破坏场上的卡

「破坏场上全部的战士族怪兽」（战士抹杀、神之息吹）这样的卡只破坏表侧表示的、满足条件的怪兽：里侧表示的怪兽
看不出种族，不会被破坏，也不算（范围里没有的话不能发动，`State.refFor_destroyMonsters_none`）。
以场上的卡为对象破坏的效果，对象的条件写在 `FieldFilter` 里：哪一方的卡、怪兽还是魔法陷阱卡、表侧表示还是盖放的卡
（地帝 格兰玛格「盖放的卡」，龙卷「表侧表示的魔法·陷阱卡」；`State.refFor_destroyCard_side`、
`State.refFor_destroyCard_face`、`State.refFor_destroyCard_kind`），结算时对象的表示形式变了的话不破坏
（`State.resolve_destroyCard_flipped`）。千把刀这样「自己场上有「黑魔术师」存在的场合才能发动」的卡，
要有表侧表示的那只怪兽（`Card.ifControl`，`State.cond_no_activate_ctl`）。 -/

/-! ## 残局 84：先破坏，再翻开

自己场上盖放着上一回合的黑魔术师（2500 攻）和暗黑骑士 盖亚（战士族，2300 攻），手卡是战士抹杀和千把刀。
对手场上有元素英雄 新宇侠（战士族，2500 攻）和青眼白龙（3000 攻），4800 基本分。

战士抹杀破坏场上全部的战士族怪兽，盖亚表侧表示的话也会被破坏；千把刀要自己场上有表侧表示的黑魔术师才能发动。
所以先发动战士抹杀（里侧表示的盖亚不会被破坏），再把两只都反转召唤，千把刀破坏青眼白龙，2500 + 2300 = 4800。 -/

def puzzle84 (lp : Nat) : State :=
  State.setup { hand := [warriorElimination, thousandKnives],
                monsters := [darkMagician.toMonster .faceDown, gaiaTheFierceKnight.toMonster .faceDown] }
    { lp, monsters := [elementalHERONeos.toMonster, blueEyesWhiteDragon.toMonster] }

/-- 战士抹杀、反转召唤黑魔术师和盖亚、千把刀以青眼白龙为对象，两只直接攻击 -/
theorem puzzle84_line :
    (puzzle84 4800).isLethal [.activate 0 none, .pass, .pass, .changePosition 0, .pass, .pass,
      .changePosition 1, .pass, .pass, .activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle84_wins : (puzzle84 4800).Wins := by decide +kernel

theorem puzzle84_lp4801 : ¬ (puzzle84 4801).Wins := by decide +kernel

/-- 黑魔术师里侧表示的时候千把刀发动不了；反转召唤之后可以 -/
theorem puzzle84_knives :
    [((puzzle84 4800).step (.activate 1 (some (.monster .opp 1)))).isSome,
     (((puzzle84 4800).run [.changePosition 0, .pass, .pass]).bind
       (·.step (.activate 1 (some (.monster .opp 1))))).isSome] = [false, true] := by decide

/-- 战士抹杀不破坏里侧表示的盖亚，只破坏元素英雄 新宇侠 -/
theorem puzzle84_facedown :
    ((puzzle84 4800).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.opp.monsters.map Monster.name, s.opp.grave.map Card.name)) =
      some (["黑魔术师", "暗黑骑士 盖亚"], ["青眼白龙"], ["元素英雄 新宇侠"]) := by decide

/-- 先反转召唤盖亚的话，战士抹杀把它也破坏了：最多 2500 -/
theorem puzzle84_wrong_order :
    [2500, 2501].map (fun lp => ((puzzle84 lp).run [.changePosition 1, .pass, .pass, .activate 0 none, .pass, .pass]).map
      State.hasWin) = [some true, some false] := by decide +kernel

/-! ## 残局 85：盖放的交给格兰玛格，表侧的交给龙卷

自己场上有精灵剑士（1400 攻），手卡是地帝 格兰玛格（6 星，2400 攻：上级召唤成功时，以场上 1 张盖放的卡为对象破坏）
和龙卷（速攻魔法：支付 500 基本分，以场上 1 张表侧表示的魔法·陷阱卡为对象破坏）。
对手场上有表侧表示的和平使者（攻击力 1500 以上的怪兽不能攻击宣言）和盖放的神圣防护罩，2400 基本分。

精灵剑士能攻击，但会被神圣防护罩破坏。解放它上级召唤格兰玛格，破坏神圣防护罩；格兰玛格不能以和平使者为对象，
龙卷不能以神圣防护罩为对象，所以用龙卷破坏和平使者，格兰玛格直接攻击，2400。 -/

def puzzle85 (lp : Nat) : State :=
  State.setup { hand := [granmargTheRockMonarch, twister], monsters := [celticGuardian.toMonster] }
    { lp, spellTraps := [faceUp messengerOfPeace, mirrorForce.toSet] }

/-- 解放精灵剑士上级召唤格兰玛格，它的效果以神圣防护罩为对象；龙卷以和平使者为对象；格兰玛格直接攻击 -/
theorem puzzle85_line :
    (puzzle85 2400).isLethal [.summon 0 [0], .trigger 0 (some (.spellTrap .opp 1)), .pass, .pass,
      .activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle85_wins : (puzzle85 2400).Wins := by decide +kernel

theorem puzzle85_lp2401 : ¬ (puzzle85 2401).Wins := by decide +kernel

/-- 格兰玛格只能以盖放的卡为对象（不能以和平使者为对象），龙卷只能以表侧表示的卡为对象（不能以神圣防护罩为对象） -/
theorem puzzle85_targets :
    [(((puzzle85 2400).run [.summon 0 [0]]).bind (·.step (.trigger 0 (some (.spellTrap .opp 0))))).isSome,
     (((puzzle85 2400).run [.summon 0 [0]]).bind (·.step (.trigger 0 (some (.spellTrap .opp 1))))).isSome,
     ((puzzle85 2400).step (.activate 1 (some (.spellTrap .opp 0)))).isSome,
     ((puzzle85 2400).step (.activate 1 (some (.spellTrap .opp 1)))).isSome] = [false, true, true, false] := by decide

/-- 精灵剑士（1400 攻）不受和平使者限制，但攻击的话会被神圣防护罩破坏 -/
theorem puzzle85_mirror :
    ((puzzle85 2400).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 1 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.lp)) = some (0, 2400) := by decide

/-! ## 残局 86：留一张卡丢弃

自己场上有黑魔术师（2500 攻），盖放着雷破（通常陷阱：丢弃 1 张手卡，以场上 1 张卡为对象破坏），手卡是精灵剑士。
对手场上有青眼白龙（3000 攻），2500 基本分。

通常召唤精灵剑士的话，手卡没有卡，雷破发动不了。丢弃精灵剑士发动雷破，破坏青眼白龙，黑魔术师直接攻击，2500。 -/

def puzzle86 (lp : Nat) : State :=
  State.setup { hand := [celticGuardian], monsters := [darkMagician.toMonster], spellTraps := [raigekiBreak.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 丢弃精灵剑士发动雷破，以青眼白龙为对象，黑魔术师直接攻击 -/
theorem puzzle86_line :
    (puzzle86 2500).isLethal [.activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle86_wins : (puzzle86 2500).Wins := by decide +kernel

theorem puzzle86_lp2501 : ¬ (puzzle86 2501).Wins := by decide +kernel

/-- 通常召唤了精灵剑士的话，手卡没有可以丢弃的卡，雷破发动不了 -/
theorem puzzle86_no_discard :
    (((puzzle86 2500).run [.summon 0 [], .pass, .pass]).bind
      (·.step (.activateSet 0 (some (.monster .opp 0)) [0]))).isNone = true := by decide

/-- 雷破也可以以自己的卡为对象（「场上 1 张卡」） -/
theorem puzzle86_own :
    ((puzzle86 2500).run [.activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.grave.map Card.name)) = some (0, ["精灵剑士", "黑魔术师", "雷破"]) := by decide

/-! # 第二十九部分：除外

以场上的怪兽为对象除外（黑核）和破坏一样选对象，只是离场的卡不进墓地：怪兽「送去墓地时」的效果不诱发
（`State.resolve_destroyCard_banish_pending`；除外的魔法·陷阱卡离场时的效果也不诱发，
`State.dropSpellTraps_banish_pending`）。以墓地的卡为对象除外（D.D.乌鸦、卡片除外士）只能选对方墓地里的卡
（`State.refFor_banishGrave`）；对着以墓地的怪兽为对象的特殊召唤连锁除外那只怪兽，特殊召唤就什么都不做
（`State.reborn_after_banishGrave`）。活死人的呼声没能特殊召唤、或者它的怪兽被除外的话，它不连着怪兽留在场上
（`State.attachTo_reborn_trap`、`State.removeMonsters_banish_staysOn`）。D.D.乌鸦这样没有时点条件的手坑，
开放状态下回合玩家也能发动。 -/

/-! ## 残局 87：不让它进墓地

自己只剩 500 基本分，场上有黑魔术师（2500 攻），手卡是黑核（通常魔法：丢弃 1 张手卡，以场上 1 只表侧表示的怪兽为对象除外）
和精灵剑士。对手场上有游击风筝（1600 攻：从场上送去墓地的场合，给与对方 500 伤害），2500 基本分。

黑魔术师战斗破坏游击风筝的话，它的效果让自己的基本分变成 0。丢弃精灵剑士发动黑核，把游击风筝除外（不进墓地，
效果不诱发），黑魔术师直接攻击，2500。 -/

def puzzle87 (lp : Nat) : State :=
  State.setup { lp := 500, hand := [darkCore, celticGuardian], monsters := [darkMagician.toMonster] }
    { lp, monsters := [guerillaKite.toMonster] }

/-- 丢弃精灵剑士发动黑核，以游击风筝为对象，黑魔术师直接攻击 -/
theorem puzzle87_line :
    (puzzle87 2500).isLethal [.activate 0 (some (.monster .opp 0)) [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle87_wins : (puzzle87 2500).Wins := by decide +kernel

theorem puzzle87_lp2501 : ¬ (puzzle87 2501).Wins := by decide +kernel

/-- 被除外的游击风筝不进墓地，效果不诱发（自己的墓地里是丢弃的精灵剑士和黑核） -/
theorem puzzle87_banished :
    ((puzzle87 2500).run [.activate 0 (some (.monster .opp 0)) [0], .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.banished.map Card.name, s.opp.grave.map Card.name,
        s.me.grave.map Card.name, s.pending.length)) = some (0, ["游击风筝"], [], ["精灵剑士", "黑核"], 0) := by decide

/-- 黑魔术师攻击游击风筝的话，它的效果让自己的基本分变成 0 -/
theorem puzzle87_battle :
    ((puzzle87 2500).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp)) = some (0, 1600) := by decide

/-! ## 残局 88：等它先发动

自己场上有黑魔术师（2500 攻）和精灵剑士（1400 攻），手卡是 D.D.乌鸦（自己·对方回合，把这张卡从手卡丢弃，
以对方墓地 1 张卡为对象除外）。对手场上盖放着活死人的呼声，墓地里有青眼白龙（3000 攻），3900 基本分。

先发动 D.D.乌鸦的话，对手连锁活死人的呼声特殊召唤青眼白龙，D.D.乌鸦什么都不做。等对手发动活死人的呼声，
再连锁 D.D.乌鸦把青眼白龙除外，活死人的呼声什么都不做（留在场上）；对手不发动的话也不用。两只直接攻击，3900。 -/

def puzzle88 (lp : Nat) : State :=
  State.setup { hand := [dDCrow], monsters := [darkMagician.toMonster, celticGuardian.toMonster] }
    { lp, spellTraps := [callOfTheHaunted.toSet], grave := [blueEyesWhiteDragon] }

/-- 进入战斗阶段，对手发动活死人的呼声，连锁 D.D.乌鸦除外青眼白龙，两只直接攻击 -/
theorem puzzle88_line :
    (puzzle88 3900).isLethal [.toBattle, .pass, .activateSet 0 (some (.grave .opp 0)),
      .activate 0 (some (.grave .opp 0)) [], .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle88_wins : (puzzle88 3900).Wins := by decide +kernel

theorem puzzle88_lp3901 : ¬ (puzzle88 3901).Wins := by decide +kernel

/-- 连锁 D.D.乌鸦之后，青眼白龙被除外，活死人的呼声不连着怪兽留在场上 -/
theorem puzzle88_haunted_stays :
    ((puzzle88 3900).run [.toBattle, .pass, .activateSet 0 (some (.grave .opp 0)),
      .activate 0 (some (.grave .opp 0)) [], .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.banished.map Card.name, s.opp.spellTraps.map (·.card.name),
        s.opp.spellTraps.map (·.attached))) = some (0, ["青眼白龙"], ["活死人的呼声"], [none]) := by decide

/-- 先发动 D.D.乌鸦的话，对手连锁活死人的呼声，青眼白龙特殊召唤，赢不了 -/
theorem puzzle88_crow_first :
    (puzzle88 3900).hasWinAfter [.activate 0 (some (.grave .opp 0)) []] = false := by decide +kernel

/-! ## 残局 89：先逼它出来

自己场上有卡片除外士（400 攻：1 回合 1 次，以对方墓地 1 张卡为对象除外）和黑魔术师（2500 攻），
手卡是黑核和神圣防护罩（手卡的陷阱卡发动不了，只能当作黑核丢弃的卡）。
对手场上盖放着活死人的呼声，墓地里有青眼白龙，2900 基本分。

进入战斗阶段的话，对手用活死人的呼声特殊召唤青眼白龙挡住攻击，黑核在战斗阶段发动不了。
所以在主要阶段用卡片除外士以青眼白龙为对象：对手不连锁的话青眼白龙被除外；连锁活死人的呼声的话，
特殊召唤的青眼白龙用黑核除外（活死人的呼声留在场上）。两只直接攻击，400 + 2500 = 2900。 -/

def puzzle89 (lp : Nat) : State :=
  State.setup { hand := [darkCore, mirrorForce], monsters := [cardEjector.toMonster, darkMagician.toMonster] }
    { lp, spellTraps := [callOfTheHaunted.toSet], grave := [blueEyesWhiteDragon] }

/-- 卡片除外士以青眼白龙为对象，对手连锁活死人的呼声；丢弃神圣防护罩发动黑核除外青眼白龙；两只直接攻击 -/
theorem puzzle89_line :
    (puzzle89 2900).isLethal [.ignite 0 [] (some (.grave .opp 0)), .activateSet 0 (some (.grave .opp 0)), .pass, .pass,
      .activate 0 (some (.monster .opp 0)) [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle89_wins : (puzzle89 2900).Wins := by decide +kernel

theorem puzzle89_lp2901 : ¬ (puzzle89 2901).Wins := by decide +kernel

/-- 对手不连锁的话，青眼白龙被除外，活死人的呼声没有对象了 -/
theorem puzzle89_no_chain :
    ((puzzle89 2900).run [.ignite 0 [] (some (.grave .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.banished.map Card.name, s.opp.grave.length)) = some (["青眼白龙"], 0) := by decide

/-- 先进入战斗阶段的话赢不了 -/
theorem puzzle89_battle_first : (puzzle89 2900).hasWinAfter [.toBattle] = false := by decide +kernel

/-! # 第三十部分：回到手卡

以场上的卡为对象回到手卡（强制脱出装置）和破坏一样选对象（`State.refFor_bounce_kind`、`State.refFor_bounce_side`）。
回到手卡的怪兽可以再召唤（这回合还没有通常召唤的话）；额外卡组的怪兽回到额外卡组（`State.bounceMonster_extra`）。
回到手卡不是送去墓地，怪兽「送去墓地时」的效果不诱发（`State.bounceMonster_pending`）。连着它的装备卡送去墓地，
活死人的呼声、六芒星之咒缚只在它的怪兽被破坏时才破坏，不连着怪兽留在场上（`State.bounceMonster_staysOn`；
怪兽被解放、作为素材离场时也一样，`State.normalSummon_staysOn`）。「以自己场上 1 张卡为对象」的误爆只能选自己的卡
（`FieldFilter.side`）。 -/

/-! ## 残局 90：把自己的怪兽弹回来

自己场上有黑魔术师（2500 攻）和紫翠玉龙（4 星，2000 攻；被对手的六芒星之咒缚束缚，不能攻击），盖放着强制脱出装置
（通常陷阱：以场上 1 只怪兽为对象，回到手卡）。对手场上有精灵剑士（1400 攻），3100 基本分。

用强制脱出装置弹回精灵剑士的话，只有黑魔术师能攻击：2500。弹回自己的紫翠玉龙再通常召唤（这回合还没有通常召唤），
它就不再被束缚了（六芒星之咒缚只在它被破坏时才破坏，不连着怪兽留在场上）：黑魔术师攻击精灵剑士（1100），
紫翠玉龙直接攻击（2000），3100。 -/

def puzzle90 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, { alexandriteDragon.toMonster with id := 1 }],
                spellTraps := [compulsoryEvacuationDevice.toSet] }
    { lp, monsters := [celticGuardian.toMonster], spellTraps := [{ faceUp spellbindingCircle with attached := some 1 }] }

/-- 强制脱出装置以紫翠玉龙为对象，再通常召唤它；黑魔术师攻击精灵剑士，紫翠玉龙直接攻击 -/
theorem puzzle90_line :
    (puzzle90 3100).isLethal [.activateSet 0 (some (.monster .mine 1)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle90_wins : (puzzle90 3100).Wins := by decide +kernel

theorem puzzle90_lp3101 : ¬ (puzzle90 3101).Wins := by decide +kernel

/-- 紫翠玉龙回到手卡，六芒星之咒缚不连着怪兽留在对手场上 -/
theorem puzzle90_stays :
    ((puzzle90 3100).run [.activateSet 0 (some (.monster .mine 1)), .pass, .pass]).map
      (fun s => (s.me.hand.map Card.name, s.me.monsters.map Monster.name,
        s.opp.spellTraps.map fun c => (c.card.name, c.attached))) =
      some (["紫翠玉龙"], ["黑魔术师"], [("六芒星之咒缚", none)]) := by decide

/-- 被束缚的紫翠玉龙不能攻击 -/
theorem puzzle90_bound :
    (((puzzle90 3100).run [.toBattle, .pass, .pass]).bind (·.step (.attack 1 (some 0)))).isNone = true := by decide

/-- 弹回精灵剑士的话最多 2500 -/
theorem puzzle90_bounce_opp :
    [2500, 2501].map (fun lp => ((puzzle90 lp).run [.activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map
      State.hasWin) = [some true, some false] := by decide +kernel

/-! ## 残局 91：在主要阶段逼它发动

自己场上有紫翠玉龙（2000 攻）和精灵剑士（1400 攻），手卡是旋风（速攻魔法：以场上 1 张魔法·陷阱卡为对象破坏）。
对手场上盖放着强制脱出装置，3400 基本分。

直接进入战斗阶段的话，对手在攻击宣言时弹回攻击的怪兽，战斗阶段不能再召唤它。所以在主要阶段用旋风以强制脱出装置为对象：
对手不连锁的话强制脱出装置被破坏；连锁的话，回到手卡的怪兽再通常召唤。两只直接攻击，2000 + 1400 = 3400。 -/

def puzzle91 (lp : Nat) : State :=
  State.setup { hand := [mysticalSpaceTyphoon], monsters := [alexandriteDragon.toMonster, celticGuardian.toMonster] }
    { lp, spellTraps := [compulsoryEvacuationDevice.toSet] }

/-- 旋风以强制脱出装置为对象，对手连锁弹回紫翠玉龙；再通常召唤紫翠玉龙，两只直接攻击 -/
theorem puzzle91_line :
    (puzzle91 3400).isLethal [.activate 0 (some (.spellTrap .opp 0)), .activateSet 0 (some (.monster .mine 0)),
      .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle91_wins : (puzzle91 3400).Wins := by decide +kernel

theorem puzzle91_lp3401 : ¬ (puzzle91 3401).Wins := by decide +kernel

/-- 对手不连锁的话强制脱出装置被破坏 -/
theorem puzzle91_no_chain :
    ((puzzle91 3400).run [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.spellTraps.length, s.opp.grave.map Card.name)) = some (0, ["强制脱出装置"]) := by decide +kernel

/-- 对手连锁的话紫翠玉龙回到手卡，这回合还可以通常召唤 -/
theorem puzzle91_chain :
    ((puzzle91 3400).run [.activate 0 (some (.spellTrap .opp 0)), .activateSet 0 (some (.monster .mine 0)),
      .pass, .pass]).map (fun s => (s.me.hand.map Card.name, s.me.monsters.map Monster.name, s.me.normalSummoned)) =
      some (["紫翠玉龙"], ["精灵剑士"], false) := by decide +kernel

/-- 先进入战斗阶段的话赢不了 -/
theorem puzzle91_battle_first : (puzzle91 3400).hasWinAfter [.toBattle] = false := by decide +kernel

/-! ## 残局 92：最后破坏自己的游击风筝

自己场上有黑魔术师（2500 攻）和游击风筝（1600 攻：从场上送去墓地的场合，给与对方 500 伤害），盖放着误爆
（通常陷阱：以自己场上 1 张卡为对象破坏）。对手场上有精灵剑士（1400 攻），3200 基本分。

一只攻击精灵剑士、一只直接攻击是 2700（游击风筝攻击精灵剑士的话不会被战斗破坏）。攻击之后用误爆破坏自己的游击风筝，
它的效果给与 500 伤害：3200。先破坏游击风筝的话少了它的攻击。误爆不能以对手的卡为对象。 -/

def puzzle92 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, guerillaKite.toMonster], spellTraps := [oops.toSet] }
    { lp, monsters := [celticGuardian.toMonster] }

/-- 游击风筝攻击精灵剑士，黑魔术师直接攻击，误爆破坏游击风筝 -/
theorem puzzle92_line :
    (puzzle92 3200).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .activateSet 0 (some (.monster .mine 1)), .pass, .pass,
      .trigger 0 none, .pass, .pass] = true := by decide

theorem puzzle92_wins : (puzzle92 3200).Wins := by decide +kernel

theorem puzzle92_lp3201 : ¬ (puzzle92 3201).Wins := by decide +kernel

/-- 误爆只能以自己的卡为对象 -/
theorem puzzle92_targets :
    [((puzzle92 3200).step (.activateSet 0 (some (.monster .opp 0)))).isSome,
     ((puzzle92 3200).step (.activateSet 0 (some (.monster .mine 0)))).isSome] = [false, true] := by decide

/-! # 第三十一部分：陷阱卡用魔法卡的效果，有条件的手卡代价

文本和通常魔法一样的通常陷阱（援军、强欲之瓶）在对手的回合、战斗阶段也能发动（`Trigger.free`）。
「丢弃 1 只 8 星怪兽」「把 1 张卡从手卡送去墓地」这样的代价是 `Cost.discard n f`：只有满足条件的手卡能丢弃
（`Cost.ok`），发动的卡自己不算。 -/

/-! ## 残局 93：先交易，再旋涡

手卡是抵价购物（通常魔法：丢弃 1 只 8 星怪兽，抽 2 张）、青眼白龙（8 星）和闪电旋涡（通常魔法：丢弃 1 张手卡，
破坏对方场上全部表侧表示的怪兽），卡组最上面是紫翠玉龙（4 星，2000 攻）和精灵剑士。对手场上有精灵剑士（1400 攻），
2000 基本分。

先用闪电旋涡丢弃青眼白龙的话，抵价购物没有 8 星怪兽可以丢弃，不能发动。先发动抵价购物（丢弃青眼白龙）抽 2 张，
再用闪电旋涡丢弃精灵剑士，通常召唤紫翠玉龙直接攻击：2000。 -/

def puzzle93 (lp : Nat) : State :=
  State.setup { hand := [tradeIn, blueEyesWhiteDragon, lightningVortex], deck := [alexandriteDragon, celticGuardian] }
    { lp, monsters := [celticGuardian.toMonster] }

/-- 抵价购物丢弃青眼白龙，闪电旋涡丢弃精灵剑士，通常召唤紫翠玉龙直接攻击 -/
theorem puzzle93_line :
    (puzzle93 2000).isLethal [.activate 0 none [0], .pass, .pass, .activate 0 none [1], .pass, .pass, .summon 0 [],
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle93_wins : (puzzle93 2000).Wins := by decide +kernel

theorem puzzle93_lp2001 : ¬ (puzzle93 2001).Wins := by decide +kernel

/-- 抵价购物只能丢弃 8 星怪兽；先用闪电旋涡丢弃了青眼白龙的话，抵价购物不能发动 -/
theorem puzzle93_cost :
    [((puzzle93 2000).step (.activate 0 none [1])).isSome,
     (((puzzle93 2000).run [.activate 2 none [1], .pass, .pass]).bind (·.step (.activate 0 none [0]))).isSome] =
      [false, false] := by decide

/-! ## 残局 94：攻击宣言时发动援军

自己场上有黑魔术师（2500 攻）和精灵剑士（1400 攻），盖放着援军（通常陷阱：以场上 1 只表侧表示怪兽为对象，
攻击力上升 500 直到回合结束）。对手场上有紫翠玉龙（2000 攻），2400 基本分。

黑魔术师攻击紫翠玉龙时发动援军：3000 - 2000 = 1000，精灵剑士再直接攻击 1400，2400。不发动援军是 1900。 -/

def puzzle94 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, celticGuardian.toMonster], spellTraps := [reinforcements.toSet] }
    { lp, monsters := [alexandriteDragon.toMonster] }

/-- 黑魔术师攻击紫翠玉龙，攻击宣言时援军以黑魔术师为对象；精灵剑士直接攻击 -/
theorem puzzle94_line :
    (puzzle94 2400).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .activateSet 0 (some (.monster .mine 0)),
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle94_wins : (puzzle94 2400).Wins := by decide +kernel

theorem puzzle94_lp2401 : ¬ (puzzle94 2401).Wins := by decide +kernel

/-! ## 残局 95：在主要阶段抽卡

自己场上有黑魔术师（2500 攻），盖放着强欲之瓶（通常陷阱：抽 1 张），卡组只有精灵剑士。对手场上没有怪兽，3900 基本分。

在主要阶段 1 发动强欲之瓶，抽到的精灵剑士还能通常召唤：2500 + 1400 = 3900。到了战斗阶段才发动的话，
战斗阶段不能召唤，只有 2500。 -/

def puzzle95 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], spellTraps := [jarOfGreed.toSet], deck := [celticGuardian] } { lp }

/-- 主要阶段发动强欲之瓶，通常召唤抽到的精灵剑士，两只直接攻击 -/
theorem puzzle95_line :
    (puzzle95 3900).isLethal [.activateSet 0 none, .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle95_wins : (puzzle95 3900).Wins := by decide +kernel

theorem puzzle95_lp3901 : ¬ (puzzle95 3901).Wins := by decide +kernel

/-- 进入战斗阶段之后才发动强欲之瓶的话，3900 赢不了（2500 还是能赢） -/
theorem puzzle95_late :
    [3900, 2500].map (fun lp => ((puzzle95 lp).run [.toBattle, .pass, .pass, .activateSet 0 none, .pass, .pass]).map
      State.hasWin) = [some false, some true] := by decide +kernel

/-! # 第三十二部分：解放怪兽作为代价的魔法陷阱卡

「解放 1 只爬虫类族怪兽；……」这样的代价是 `Cost.tribute n f`：解放哪几只由发动的一方选，写在
`Action.activate` 的代价里（编号是自己场上的怪兽的编号）。解放的怪兽在发动时就送去墓地了，
空出来的格子可以让效果特殊召唤怪兽（`State.targetState`）。火灵术-「红」的伤害是解放的怪兽原本的攻击力，
发动时定下来（`Cost.effectOf`）。 -/

/-! ## 残局 96：用超进化药，留着通常召唤

自己场上有铠蜥蜴（爬虫类族，1500 攻），手卡是超进化药（通常魔法：解放 1 只爬虫类族怪兽，从手卡特殊召唤
1 只恐龙族怪兽）、冰霜腕龙（恐龙族，6 星，2600 攻）和剑角龙（恐龙族，4 星，1900 攻）。对手场上没有怪兽，4500 基本分。

解放铠蜥蜴上级召唤冰霜腕龙的话只有 2600；通常召唤剑角龙，和铠蜥蜴一起攻击是 3400。用超进化药解放铠蜥蜴
特殊召唤冰霜腕龙，通常召唤还留着，再通常召唤剑角龙：2600 + 1900 = 4500。 -/

def puzzle96 (lp : Nat) : State :=
  State.setup { monsters := [armoredLizard.toMonster], hand := [ultraEvolutionPill, frostosaurus, sabersaurus] } { lp }

/-- 超进化药解放铠蜥蜴，特殊召唤冰霜腕龙；通常召唤剑角龙；两只直接攻击 -/
theorem puzzle96_line :
    (puzzle96 4500).isLethal [.activate 0 none [0], .pass, .pass, .choose (some (.hand 0 false)), .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle96_wins : (puzzle96 4500).Wins := by decide +kernel

theorem puzzle96_lp4501 : ¬ (puzzle96 4501).Wins := by decide +kernel

/-! ## 残局 97：先攻击，再解放

自己场上有火炎木人18（炎属性，1850 攻），盖放着火灵术-「红」（通常陷阱：解放 1 只炎属性怪兽，
给与对方那只怪兽原本的攻击力的伤害）。对手场上没有怪兽，3700 基本分。

先用火炎木人18 直接攻击，战斗阶段里再发动火灵术-「红」解放它：1850 + 1850 = 3700。
在主要阶段就发动的话，没有怪兽可以攻击，只有 1850。 -/

def puzzle97 (lp : Nat) : State :=
  State.setup { monsters := [blazingInpachi.toMonster], spellTraps := [spiritualFireArtKurenai.toSet] } { lp }

/-- 火炎木人18 直接攻击，然后发动火灵术-「红」解放它 -/
theorem puzzle97_line :
    (puzzle97 3700).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .activateSet 0 none [0], .pass, .pass] = true := by decide

theorem puzzle97_wins : (puzzle97 3700).Wins := by decide +kernel

theorem puzzle97_lp3701 : ¬ (puzzle97 3701).Wins := by decide +kernel

/-- 主要阶段就发动火灵术-「红」的话，3700 赢不了（伤害是 1850） -/
theorem puzzle97_early :
    [3700, 1850].map (fun lp => ((puzzle97 lp).run [.activateSet 0 none [0], .pass, .pass]).map
      State.hasWin) = [some false, some true] := by decide +kernel

/-! ## 残局 98：解放青眼白龙抽卡

自己场上有表侧攻击表示的青眼白龙（8 星，3000 攻），手卡是高等抽卡（通常魔法：解放自己场上 1 只表侧表示的
8 星以上的怪兽，抽 2 张），卡组是昼夜的大火灾（800 伤害）和火球（500 伤害）。对手场上也有青眼白龙，1300 基本分。

青眼白龙攻击对手的青眼白龙，两只都被破坏，没有伤害。用高等抽卡解放青眼白龙，抽到的两张魔法卡：800 + 500 = 1300。
里侧表示的青眼白龙不能解放（高等抽卡要表侧表示的怪兽）。 -/

def puzzle98 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [advanceDraw], deck := [ookazi, hinotama] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 高等抽卡解放青眼白龙，发动抽到的昼夜的大火灾和火球 -/
theorem puzzle98_line :
    (puzzle98 1300).isLethal [.activate 0 none [0], .pass, .pass, .activate 0 none, .pass, .pass, .activate 0 none,
      .pass, .pass] = true := by decide

theorem puzzle98_wins : (puzzle98 1300).Wins := by decide +kernel

theorem puzzle98_lp1301 : ¬ (puzzle98 1301).Wins := by decide +kernel

/-- 高等抽卡只能解放表侧表示的怪兽：里侧表示的青眼白龙不行 -/
theorem puzzle98_faceDown :
    (State.setup
      { monsters := [blueEyesWhiteDragon.toMonster .faceDown], hand := [advanceDraw], deck := [ookazi, hinotama] }
      { lp := 1300 } |>.step (.activate 0 none [0])).isSome = false := by decide

/-! # 第三十三部分：得到控制权

心变、洗脑（魔法卡）和恶魔驯服者（反转效果）以对方场上的怪兽为对象，得到它的控制权（`Effect.control`）：
对象是 `Target.take side i z`，`z` 是放到自己怪兽区的哪里（不是连接怪兽的话是 `.main`，连接怪兽选主要怪兽区的一格）。
得到的怪兽这回合还没有攻击过的话可以攻击，也可以解放；它的持有者还是对手，离场时送去对手的墓地。
「直到结束阶段」在建模的回合之外。 -/

/-! ## 残局 99：心变，然后解放

自己场上没有怪兽，手卡是心变和恶魔召唤（6 星，2500 攻）。对手场上有一只里侧守备表示的圣精灵，2500 基本分。

恶魔召唤要解放 1 只怪兽才能通常召唤。用心变得到里侧表示的圣精灵（心变不要求表侧表示），解放它上级召唤恶魔召唤，
直接攻击：2500。圣精灵的持有者是对手，解放之后送去对手的墓地。 -/

def puzzle99 (lp : Nat) : State :=
  State.setup { hand := [changeOfHeart, summonedSkull] } { lp, monsters := [mysticalElf.toMonster .faceDown] }

/-- 心变得到圣精灵，解放它上级召唤恶魔召唤，直接攻击 -/
theorem puzzle99_line :
    (puzzle99 2500).isLethal [.activate 0 (some (.take .opp 0 .main)), .pass, .pass, .summon 0 [0], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle99_wins : (puzzle99 2500).Wins := by decide +kernel

theorem puzzle99_lp2501 : ¬ (puzzle99 2501).Wins := by decide +kernel

/-- 解放的圣精灵送去持有者（对手）的墓地（在场上出现过，记作正规召唤过），心变送去自己的墓地 -/
theorem puzzle99_owner :
    ((puzzle99 2500).run [.activate 0 (some (.take .opp 0 .main)), .pass, .pass, .summon 0 [0]]).map
      (fun s => (s.opp.grave, s.me.grave)) = some ([{ mysticalElf with proper := true }], [changeOfHeart]) := by
  decide

/-! ## 残局 100：洗脑只能拿主卡组的怪兽

自己场上没有怪兽，手卡是洗脑（支付 800 基本分，以对方场上 1 只可以通常召唤的表侧表示怪兽为对象）。
对手场上有龙骑士 盖亚（融合怪兽，2600 攻）和青眼白龙（3000 攻），400 基本分。

融合怪兽不能通常召唤，洗脑只能拿青眼白龙；用它攻击龙骑士 盖亚：3000 − 2600 = 400。 -/

def puzzle100 (lp : Nat) : State :=
  State.setup { hand := [brainControl] }
    { lp, monsters := [gaiaTheDragonChampion.toMonster, blueEyesWhiteDragon.toMonster] }

/-- 洗脑得到青眼白龙，攻击龙骑士 盖亚 -/
theorem puzzle100_line :
    (puzzle100 400).isLethal [.activate 0 (some (.take .opp 1 .main)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle100_wins : (puzzle100 400).Wins := by decide +kernel

theorem puzzle100_lp401 : ¬ (puzzle100 401).Wins := by decide +kernel

/-- 洗脑不能以龙骑士 盖亚（融合怪兽）为对象，心变可以；洗脑支付 800 基本分 -/
theorem puzzle100_summonable :
    [brainControl, changeOfHeart].map (fun c => ((State.setup { hand := [c] }
      { monsters := [gaiaTheDragonChampion.toMonster] }).step (.activate 0 (some (.take .opp 0 .main)))).isSome) =
      [false, true] ∧
    ((puzzle100 400).run [.activate 0 (some (.take .opp 1 .main)), .pass, .pass]).map (·.me.lp) = some 7200 := by
  decide

/-- 得到连接怪兽的控制权要选主要怪兽区的一格：对方额外怪兽区的电影之骑士 盖亚剑士不能放到 `.main`，可以放到第 2 格 -/
theorem puzzle100_link :
    [Zone.main, .col 2].map (fun z => ((State.setup { hand := [changeOfHeart] }
      { monsters := [gaiaSaberTheLightningShadow.toMonster (zone := .emz true)] }).step
        (.activate 0 (some (.take .opp 0 z)))).isSome) = [false, true] := by decide

/-! ## 残局 101：恶魔驯服者

自己场上有上一回合盖放的恶魔驯服者（反转：以对方场上 1 只恶魔族怪兽为对象，得到控制权；800 攻），
对手场上有恶魔召唤（恶魔族，2500 攻），3300 基本分。

反转召唤恶魔驯服者，它的效果得到恶魔召唤，对手场上没有怪兽了，两只直接攻击：800 + 2500 = 3300。 -/

def puzzle101 (lp : Nat) : State :=
  State.setup { monsters := [shadowTamer.toMonster .faceDown] } { lp, monsters := [summonedSkull.toMonster] }

/-- 反转召唤恶魔驯服者，以恶魔召唤为对象得到控制权，两只直接攻击 -/
theorem puzzle101_line :
    (puzzle101 3300).isLethal [.changePosition 0, .trigger 0 (some (.take .opp 0 .main)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle101_wins : (puzzle101 3300).Wins := by decide +kernel

theorem puzzle101_lp3301 : ¬ (puzzle101 3301).Wins := by decide +kernel

/-- 恶魔驯服者只能拿恶魔族怪兽：对手场上是青眼白龙（龙族）的话，它的效果没有对象 -/
theorem puzzle101_fiendOnly :
    (State.setup { monsters := [shadowTamer.toMonster .faceDown] } { monsters := [blueEyesWhiteDragon.toMonster] }
      |>.run [.changePosition 0, .trigger 0 (some (.take .opp 0 .main))]) = none := by decide

/-! # 第三十四部分：衍生物

动态密码、替罪羊、迷途的羔羊（魔法卡）和竹头木屑（陷阱卡）把衍生物守备表示特殊召唤（`Effect.tokens`）：
发动时那一边的主要怪兽区要空着足够的格子，结算时格子不够的话一只也不特殊召唤。衍生物是表侧守备表示的，
这回合不能攻击，也不能改变表示形式；它可以解放（替罪羊的「羊衍生物」不能为上级召唤而解放，作为代价解放可以），
可以作为连接素材，不能作为超量素材；离场的话直接消失，不进墓地。

替罪羊和迷途的羔羊的「这张卡发动的回合，自己不能用这张卡的效果以外把怪兽召唤·反转召唤·特殊召唤」
是誓约（`Oath.noSummon`）：这回合已经通常召唤（表侧）、反转召唤或者特殊召唤过的话不能发动，
发动之后不能通常召唤、反转召唤、特殊召唤；盖放不受限制。 -/

/-! ## 残局 102：动态密码，再上级召唤

自己场上没有怪兽，手卡是动态密码（通常魔法：把 1 只「安全令牌衍生物」守备表示特殊召唤）和恶魔召唤（6 星，2500 攻）。
对手场上没有怪兽，2500 基本分。

恶魔召唤要解放 1 只怪兽。先用动态密码特殊召唤衍生物，解放它上级召唤恶魔召唤，直接攻击：2500。 -/

def puzzle102 (lp : Nat) : State :=
  State.setup { hand := [oneTimePasscode, summonedSkull] } { lp }

/-- 动态密码特殊召唤衍生物，解放它上级召唤恶魔召唤，直接攻击 -/
theorem puzzle102_line :
    (puzzle102 2500).isLethal [.activate 0 none, .pass, .pass, .summon 0 [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle102_wins : (puzzle102 2500).Wins := by decide +kernel

theorem puzzle102_lp2501 : ¬ (puzzle102 2501).Wins := by decide +kernel

/-- 衍生物是表侧守备表示的，这回合不能攻击；解放之后它不进墓地，墓地里只有动态密码 -/
theorem puzzle102_token :
    ((puzzle102 2500).run [.activate 0 none, .pass, .pass]).map
      (fun s => s.me.monsters.map fun m => (m.name, m.pos, m.token)) =
      some [("安全令牌衍生物", .defense, true)] ∧
    ((puzzle102 2500).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none]).isSome = false ∧
    ((puzzle102 2500).run [.activate 0 none, .pass, .pass, .summon 0 [0], .pass, .pass]).map (·.me.grave) =
      some [oneTimePasscode] := by decide

/-- 「动态密码」在 1 回合只能发动 1 张 -/
theorem puzzle102_once :
    ((State.setup { hand := [oneTimePasscode, oneTimePasscode] } {}).run [.activate 0 none, .pass, .pass,
      .activate 0 none]).isSome = false := by decide

/-! ## 残局 103：迷途的羔羊和加农炮兵

自己场上有加农炮兵（解放 1 只怪兽：给与对方 500 伤害；1400 攻），手卡是迷途的羔羊（通常魔法：
把 2 只「羔羊衍生物」守备表示特殊召唤）。对手场上没有怪兽，2900 基本分。

用迷途的羔羊特殊召唤 2 只衍生物，加农炮兵解放它们：500 + 500；加农炮兵直接攻击：1400；
第二个主要阶段再解放加农炮兵自己：500。一共 2900。 -/

def puzzle103 (lp : Nat) : State :=
  State.setup { monsters := [cannonSoldier.toMonster], hand := [strayLambs] } { lp }

/-- 迷途的羔羊，加农炮兵解放两只衍生物，直接攻击，第二个主要阶段解放自己 -/
theorem puzzle103_line :
    (puzzle103 2900).isLethal [.activate 0 none, .pass, .pass, .ignite 0 [1] none, .pass, .pass,
      .ignite 0 [1] none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .toMain2, .ignite 0 [0] none, .pass, .pass] = true := by decide

theorem puzzle103_wins : (puzzle103 2900).Wins := by decide +kernel

theorem puzzle103_lp2901 : ¬ (puzzle103 2901).Wins := by decide +kernel

/-- 残局 103 的手卡多了豌豆战士和恶魔召唤 -/
def puzzle103b : State :=
  State.setup { monsters := [cannonSoldier.toMonster], hand := [strayLambs, beanSoldier, summonedSkull] } {}

/-- 迷途的羔羊发动之后不能通常召唤豌豆战士，可以盖放它；羔羊衍生物可以解放来盖放恶魔召唤 -/
theorem puzzle103_set :
    [(puzzle103b.run [.activate 0 none, .pass, .pass, .summon 0 []]).isSome,
      (puzzle103b.run [.activate 0 none, .pass, .pass, .set 0 []]).isSome,
      (puzzle103b.run [.activate 0 none, .pass, .pass, .set 1 [1]]).isSome] = [false, true, true] := by decide

/-! ## 残局 104：替罪羊的衍生物作为代价

先攻的第一个回合（不能进行战斗阶段）。自己场上有亚马逊射手（解放 2 只怪兽：给与对方 1200 伤害），
手卡是替罪羊（速攻魔法：把 4 只「羊衍生物」守备表示特殊召唤）。对手 2400 基本分。

羊衍生物不能为上级召唤而解放，但是可以作为亚马逊射手的代价解放：两次 1200，一共 2400。 -/

def puzzle104 (lp : Nat) : State :=
  State.setup { monsters := [amazonessArcher.toMonster], hand := [scapegoat] } { lp } (firstTurn := true)

/-- 替罪羊，亚马逊射手两次各解放两只衍生物 -/
theorem puzzle104_line :
    (puzzle104 2400).isLethal [.activate 0 none, .pass, .pass, .ignite 0 [1, 2] none, .pass, .pass,
      .ignite 0 [1, 2] none, .pass, .pass] = true := by decide

theorem puzzle104_wins : (puzzle104 2400).Wins := by decide +kernel

theorem puzzle104_lp2401 : ¬ (puzzle104 2401).Wins := by decide +kernel

/-- 替罪羊和恶魔召唤（不是先攻的第一个回合） -/
def puzzle104b : State :=
  State.setup { monsters := [amazonessArcher.toMonster], hand := [scapegoat, summonedSkull] } {}

/-- 替罪羊和豌豆战士 -/
def puzzle104c : State :=
  State.setup { hand := [scapegoat, beanSoldier] } {}

/-- 羊衍生物不能解放来盖放恶魔召唤（解放亚马逊射手可以）；通常召唤（表侧）豌豆战士之后不能发动替罪羊，
盖放之后可以；自己场上已经有 2 只怪兽（主要怪兽区只空着 3 格）的话不能发动替罪羊 -/
theorem puzzle104_rules :
    [(puzzle104b.run [.activate 0 none, .pass, .pass, .set 0 [1]]).isSome,
      (puzzle104b.run [.activate 0 none, .pass, .pass, .set 0 [0]]).isSome] = [false, true] ∧
    [(puzzle104c.run [.summon 1 [], .pass, .pass, .activate 0 none]).isSome,
      (puzzle104c.run [.set 1 [], .activate 0 none]).isSome] = [false, true] ∧
    ((State.setup { monsters := [amazonessArcher.toMonster, beanSoldier.toMonster], hand := [scapegoat] } {}).run
      [.activate 0 none]).isSome = false := by decide

/-- 竹头木屑解放豌豆战士，在对手场上把 2 只植物衍生物守备表示特殊召唤；对手场上已经有 4 只怪兽的话不能发动 -/
theorem puzzle104_bambooScrap :
    ((State.setup { monsters := [beanSoldier.toMonster], spellTraps := [bambooScrap.toSet] } {}).run
      [.activateSet 0 none [0], .pass, .pass]).map (fun s => (s.opp.monsters.map fun m => (m.name, m.pos),
        s.me.monsters.length, s.me.grave)) =
      some ([("植物衍生物", .defense), ("植物衍生物", .defense)], 0,
        [{ beanSoldier with proper := true }, bambooScrap]) ∧
    ((State.setup { monsters := [beanSoldier.toMonster], spellTraps := [bambooScrap.toSet] }
      { monsters := List.replicate 4 mysticalElf.toMonster }).run [.activateSet 0 none [0]]).isSome = false := by
  decide

/-! # 第三十五部分：召唤规则的特殊召唤

电子龙（「只有对方场上有怪兽存在的场合，这张卡可以从手卡特殊召唤」）这样的卡用自己的规则从手卡特殊召唤
（`MonsterSpec.proc`，动作 `Action.proc`）：不入连锁，不是效果，也不占通常召唤的次数；特殊召唤之后和别的特殊召唤
一样有一次响应的机会。条件有：自己场上没有怪兽（只有对方场上有怪兽）、对方场上没有怪兽、对方的怪兽比自己多 n 只以上、
对方场上有攻击力 n 以上的怪兽、自己场上有 n 只表侧表示的某种怪兽（「除了……以外」）。数怪兽的数目时里侧表示的也算，
「自己场上有……怪兽」要表侧表示的。代价有丢弃 1 张手卡（诡术师）和解放自己 1 只怪兽（触腕鲨，里侧表示的也行）。
有的卡只能表侧攻击表示或者表侧守备表示特殊召唤（古代的齿车、先史遗产 摩艾石像），没写的话两种都行；
「这个方法的特殊召唤 1 回合只能有 1 次」按卡名计（乌爪鸦）。「不能特殊召唤」的誓约也管这种特殊召唤。 -/

/-! ## 残局 105：电子龙和诡术师

自己场上没有怪兽，手卡是诡术师（丢弃 1 张手卡，从手卡特殊召唤；2000 攻）、电子龙（只有对方场上有怪兽的场合，
从手卡特殊召唤；2100 攻）和豌豆战士（1400 攻）。对手场上有守备表示的圣精灵（守备力 2000），2000 基本分。

电子龙要先特殊召唤：自己场上有了怪兽就不行了。然后诡术师丢弃豌豆战士特殊召唤。
电子龙战斗破坏圣精灵，诡术师直接攻击：2000。通常召唤豌豆战士的话，诡术师就没有可以丢弃的手卡了。 -/

def puzzle105 (lp : Nat) : State :=
  State.setup { hand := [theTricky, cyberDragon, beanSoldier] } { monsters := [mysticalElf.toMonster .defense], lp }

/-- 电子龙，诡术师丢弃豌豆战士；电子龙攻击圣精灵，诡术师直接攻击 -/
theorem puzzle105_line :
    (puzzle105 2000).isLethal [.proc 1 false [], .pass, .pass, .proc 0 false [0], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle105_wins : (puzzle105 2000).Wins := by decide +kernel

theorem puzzle105_lp2001 : ¬ (puzzle105 2001).Wins := by decide +kernel

/-- 诡术师或者豌豆战士先上场的话，自己场上有了怪兽，电子龙就不能特殊召唤了 -/
theorem puzzle105_order :
    ((puzzle105 2000).run [.proc 0 false [1], .pass, .pass, .proc 0 false []]).isSome = false ∧
    ((puzzle105 2000).run [.summon 2 [], .pass, .pass, .proc 1 false []]).isSome = false := by decide

/-- 电子龙可以表侧守备表示特殊召唤，之后还能通常召唤；对方场上没有怪兽、自己场上有里侧表示的怪兽的话
电子龙不能特殊召唤；诡术师没有别的手卡可以丢弃的话不能特殊召唤 -/
theorem puzzle105_rules :
    ((puzzle105 2000).run [.proc 1 true [], .pass, .pass, .summon 1 [], .pass, .pass]).map
      (fun s => (s.me.monsters.map fun m => (m.name, m.pos), s.me.hand.map Card.name)) =
      some ([("电子龙", .defense), ("豌豆战士", .attack)], ["诡术师"]) ∧
    ((State.setup { hand := [cyberDragon] } {}).run [.proc 0 false []]).isSome = false ∧
    ((State.setup { monsters := [beanSoldier.toMonster .faceDown], hand := [cyberDragon] }
      { monsters := [mysticalElf.toMonster] }).run [.proc 0 false []]).isSome = false ∧
    [((State.setup { hand := [theTricky] } {}).run [.proc 0 false []]).isSome,
      ((State.setup { hand := [theTricky] } {}).run [.proc 0 false [0]]).isSome] = [false, false] := by decide

/-! ## 残局 106：废品前锋和触腕鲨

自己场上没有怪兽，手卡是废品前锋（自己场上没有怪兽的场合，从手卡特殊召唤；900 攻）、触腕鲨（解放自己 1 只水属性怪兽，
从手卡特殊召唤；6 星，2400 攻）和狂鱼（水属性 4 星，1600 攻）。对手 3300 基本分，场上什么都没有。

废品前锋特殊召唤，通常召唤狂鱼，解放狂鱼特殊召唤触腕鲨：900 + 2400 = 3300。
上级召唤触腕鲨（解放废品前锋）只有 2400；狂鱼先上场的话废品前锋就不能特殊召唤了。 -/

def puzzle106 (lp : Nat) : State :=
  State.setup { hand := [junkForward, sharkraken, crazyFish] } { lp }

/-- 废品前锋，通常召唤狂鱼，解放它特殊召唤触腕鲨，两只直接攻击 -/
theorem puzzle106_line :
    (puzzle106 3300).isLethal [.proc 0 false [], .pass, .pass, .summon 1 [], .pass, .pass, .proc 0 false [1], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle106_wins : (puzzle106 3300).Wins := by decide +kernel

theorem puzzle106_lp3301 : ¬ (puzzle106 3301).Wins := by decide +kernel

/-- 触腕鲨可以解放里侧表示的狂鱼（狂鱼进墓地），不能解放地属性的废品前锋；
自己场上有里侧表示的怪兽的话废品前锋不能特殊召唤 -/
theorem puzzle106_rules :
    ((State.setup { monsters := [crazyFish.toMonster .faceDown], hand := [sharkraken] } {}).run
      [.proc 0 false [0], .pass, .pass]).map (fun s => (s.me.monsters.map Monster.name, s.me.grave.map Card.name)) =
      some (["触腕鲨"], ["狂鱼"]) ∧
    ((State.setup { monsters := [junkForward.toMonster], hand := [sharkraken] } {}).run
      [.proc 0 false [0]]).isSome = false ∧
    ((State.setup { monsters := [crazyFish.toMonster .faceDown], hand := [junkForward] } {}).run
      [.proc 0 false []]).isSome = false := by decide

/-! ## 残局 107：乌爪鸦 1 回合 1 次

自己场上没有怪兽，手卡是 2 张乌爪鸦（暗属性 2 星，900 攻；自己场上有表侧表示的暗属性怪兽的场合，从手卡特殊召唤，
这个方法的特殊召唤 1 回合只能有 1 次）和恶魔士兵（暗属性 4 星，1900 攻）。对手 2800 基本分，场上什么都没有。

通常召唤恶魔士兵，乌爪鸦特殊召唤：1900 + 900 = 2800。第二张乌爪鸦不能用同样的方法特殊召唤了；
没有 1 回合 1 次的限制的话（假想的卡）两张乌爪鸦都能特殊召唤，打出 3700。 -/

def puzzle107 (lp : Nat) : State :=
  State.setup { hand := [caligoClawCrow, caligoClawCrow, archfiendSoldier] } { lp }

/-- 通常召唤恶魔士兵，乌爪鸦特殊召唤，两只直接攻击 -/
theorem puzzle107_line :
    (puzzle107 2800).isLethal [.summon 2 [], .pass, .pass, .proc 0 false [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle107_wins : (puzzle107 2800).Wins := by decide +kernel

theorem puzzle107_lp2801 : ¬ (puzzle107 2801).Wins := by decide +kernel

/-- 没有「1 回合只能有 1 次」的假想的乌爪鸦 -/
def caligoClawCrowNoOnce : Card :=
  { caligoClawCrow with
    kind := .monster { level := 2, atk := 900, dfn := 600, race := .wingedBeast, attr := .dark,
                       proc := some { cond := .control { attrs := [.dark] } 1 false } } }

/-- 假想的乌爪鸦两张都能特殊召唤：1900 + 900 + 900 = 3700 -/
theorem puzzle107_no_once :
    (State.setup { hand := [caligoClawCrowNoOnce, caligoClawCrowNoOnce, archfiendSoldier] } { lp := 3700 }).Wins := by
  decide +kernel

/-- 第二张乌爪鸦不能用这个方法特殊召唤；里侧表示的暗属性怪兽不算 -/
theorem puzzle107_once :
    ((puzzle107 2800).run [.summon 2 [], .pass, .pass, .proc 0 false [], .pass, .pass, .proc 0 false []]).isSome =
      false ∧
    ((State.setup { monsters := [archfiendSoldier.toMonster .faceDown], hand := [caligoClawCrow] } {}).run
      [.proc 0 false []]).isSome = false := by decide

/-- 先史遗产 摩艾石像只能表侧守备表示、古代的齿车只能表侧攻击表示特殊召唤；我我我书记要「我我我书记」以外的
「我我我」怪兽；似耳怪要对方场上有怪兽（自己场上有 3 星的魔天老） -/
theorem puzzle107_conditions :
    [((State.setup { monsters := [chronomalyMoai.toMonster], hand := [chronomalyMoai] } {}).run
        [.proc 0 false []]).isSome,
      ((State.setup { monsters := [chronomalyMoai.toMonster], hand := [chronomalyMoai] } {}).run
        [.proc 0 true []]).isSome,
      ((State.setup { monsters := [ancientGear.toMonster], hand := [ancientGear] } {}).run
        [.proc 0 false []]).isSome,
      ((State.setup { monsters := [ancientGear.toMonster], hand := [ancientGear] } {}).run
        [.proc 0 true []]).isSome,
      ((State.setup { monsters := [gagagaClerk.toMonster], hand := [gagagaClerk] } {}).run
        [.proc 0 false []]).isSome,
      ((State.setup { monsters := [ancientBrain.toMonster], hand := [mimimic] } {}).run
        [.proc 0 false []]).isSome,
      ((State.setup { monsters := [ancientBrain.toMonster], hand := [mimimic] }
        { monsters := [mysticalElf.toMonster] }).run [.proc 0 false []]).isSome] =
      [false, true, true, false, false, false, true] := by decide

/-- 自己场上有黑羽-东云之东风，手卡是黑羽之宝札、黑羽-东云之东风和黑羽-黑枪之布拉斯特（自己场上有布拉斯特以外的
「黑羽」怪兽的场合，从手卡特殊召唤） -/
def puzzle107b : State :=
  State.setup { monsters := [kochiTheDaybreak.toMonster], hand := [cardsForBlackFeathers, kochiTheDaybreak,
    blackwingBoraTheSpear], deck := [beanSoldier, beanSoldier] } {}

/-- 黑羽之宝札的「不能特殊召唤」也管召唤规则的特殊召唤：发动之后布拉斯特不能特殊召唤，
布拉斯特特殊召唤之后黑羽之宝札不能发动 -/
theorem puzzle107_oath :
    [(puzzle107b.run [.activate 0 none [0], .pass, .pass, .proc 2 false []]).isSome,
      (puzzle107b.run [.proc 2 false [], .pass, .pass, .activate 0 none [0]]).isSome,
      (puzzle107b.run [.proc 2 false [], .pass, .pass]).isSome] = [false, false, true] := by decide

/-! ## 残局 108：超级流星

自己场上没有怪兽，手卡是电子龙（只有对方场上有怪兽的场合，从手卡特殊召唤；光属性 2100 攻）和超级流星（光属性 2 星，
500 攻；场上的光属性怪兽攻击力上升 500，暗属性怪兽攻击力下降 400）。对手场上有攻击表示的恶魔士兵（暗属性 1900 攻），
2100 基本分。

电子龙先特殊召唤，再通常召唤超级流星：电子龙 2600、超级流星自己也是光属性 1000，恶魔士兵只剩 1500。
电子龙战斗破坏恶魔士兵（1100），超级流星直接攻击（1000）。超级流星先攻击的话它会被战斗破坏，电子龙也就回到 2100。 -/

def puzzle108 (lp : Nat) : State :=
  State.setup { hand := [cyberDragon, hoshiningen] } { monsters := [archfiendSoldier.toMonster], lp }

/-- 电子龙，超级流星；电子龙攻击恶魔士兵，超级流星直接攻击 -/
theorem puzzle108_line :
    (puzzle108 2100).isLethal [.proc 0 false [], .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle108_wins : (puzzle108 2100).Wins := by decide +kernel

theorem puzzle108_lp2101 : ¬ (puzzle108 2101).Wins := by decide +kernel

/-- 双方场上的怪兽的攻击力：表侧表示的超级流星让光属性的电子龙和它自己上升 500、暗属性的恶魔士兵下降 400；
里侧表示的超级流星不适用；小奇美拉让炎属性的怪兽上升 500、水属性的怪兽下降 400 -/
theorem puzzle108_rules :
    (let s := State.setup { monsters := [hoshiningen.toMonster, cyberDragon.toMonster] }
        { monsters := [archfiendSoldier.toMonster] };
      (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.atkOf .opp))) = ([1000, 2600], [1500]) ∧
    (let s := State.setup { monsters := [hoshiningen.toMonster .faceDown, cyberDragon.toMonster] }
        { monsters := [archfiendSoldier.toMonster] };
      (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.atkOf .opp))) = ([500, 2100], [1900]) ∧
    (let s := State.setup { monsters := [littleChimera.toMonster] } { monsters := [crazyFish.toMonster] };
      (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.atkOf .opp))) = ([1100], [1200]) := by decide

/-! ## 残局 109：机械王

自己场上有完美机械王（双方场上每有 1 只这张卡以外的表侧表示的机械族怪兽，攻击力上升 500；原本 2700）和
机械王（双方场上每有 1 只表侧表示的机械族怪兽，攻击力上升 100，也数自己；原本 2200），手卡是机械王-原型
（3 星，原本 1600；这张卡以外的机械族怪兽每有 1 只，攻击力·守备力上升 100）。对手场上有攻击表示的电子龙（机械族 2100 攻），
6400 基本分。

通常召唤机械王-原型，双方场上有 4 只机械族怪兽：完美机械王 4200、机械王 2600、机械王-原型 1900。
完美机械王攻击电子龙（2100），电子龙不在了，机械王 2500、机械王-原型 1800 直接攻击：6400。
机械王先攻击电子龙的话只有 500 + 3700 + 1800 = 6000。 -/

def puzzle109 (lp : Nat) : State :=
  State.setup { monsters := [perfectMachineKing.toMonster, machineKing.toMonster], hand := [machineKingPrototype] }
    { monsters := [cyberDragon.toMonster], lp }

/-- 机械王-原型，完美机械王攻击电子龙，另外两只直接攻击 -/
theorem puzzle109_line :
    (puzzle109 6400).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle109_wins : (puzzle109 6400).Wins := by decide +kernel

theorem puzzle109_lp6401 : ¬ (puzzle109 6401).Wins := by decide +kernel

/-- 张数只数表侧表示的怪兽：对方的电子龙里侧表示的话不算；完美机械王、机械王-原型不数自己，机械王数自己；
机械王-原型的守备力也上升 -/
theorem puzzle109_rules :
    (let s := State.setup { monsters := [perfectMachineKing.toMonster, machineKing.toMonster,
          machineKingPrototype.toMonster] } { monsters := [cyberDragon.toMonster .faceDown] };
      (s.me.monsters.map (s.atkOf .mine), s.me.monsters.map (s.defOf .mine))) =
      ([3700, 2500, 1800], [1500, 2000, 1700]) ∧
    (let s := State.setup { monsters := [perfectMachineKing.toMonster, machineKing.toMonster] } {};
      s.me.monsters.map (s.atkOf .mine)) = [3200, 2400] := by decide

/-! ## 残局 110：弱体化之假面

自己场上有电子龙（2100 攻），盖放着能量提升（丢弃 1 张手卡，以场上 1 只表侧表示怪兽为对象，攻击力上升 1500），
手卡是豌豆战士（1400 攻）。对手场上没有怪兽，盖放着弱体化之假面（以攻击的怪兽为对象，攻击力下降 700），2900 基本分。

对手会对攻击的怪兽发动弱体化之假面。通常召唤豌豆战士一起攻击的话是 2100 + 1400 − 700 = 2800；
留着豌豆战士作为能量提升的代价丢弃，电子龙是 2100 + 1500 − 700 = 2900。 -/

def puzzle110 (lp : Nat) : State :=
  State.setup { monsters := [cyberDragon.toMonster], spellTraps := [risingEnergy.toSet], hand := [beanSoldier] }
    { spellTraps := [maskOfWeakness.toSet], lp }

/-- 丢弃豌豆战士发动能量提升，电子龙直接攻击；对手发动弱体化之假面 -/
theorem puzzle110_line :
    (puzzle110 2900).isLethal [.activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .activateSet 0 (some (.monster .mine 0)) [], .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle110_wins : (puzzle110 2900).Wins := by decide +kernel

theorem puzzle110_lp2901 : ¬ (puzzle110 2901).Wins := by decide +kernel

/-- 弱体化之假面在没有攻击的怪兽时不能发动；鼓舞只能以自己的怪兽为对象；喷水引擎只能以自己的鱼族·海龙族·水族怪兽为对象；
盾矛让守备力也上升 400；突进上升的攻击力在怪兽变成里侧表示之后就没有了（月之书） -/
theorem puzzle110_rules :
    ((State.setup { monsters := [cyberDragon.toMonster] } { spellTraps := [maskOfWeakness.toSet] }).run
      [.toBattle, .pass, .activateSet 0 (some (.monster .mine 0)) []]).isSome = false ∧
    [((State.setup { spellTraps := [inspiration.toSet] } { monsters := [cyberDragon.toMonster] }).run
        [.activateSet 0 (some (.monster .opp 0)) []]).isSome,
      ((State.setup { monsters := [cyberDragon.toMonster], spellTraps := [inspiration.toSet] } {}).run
        [.activateSet 0 (some (.monster .mine 0)) []]).isSome,
      ((State.setup { monsters := [cyberDragon.toMonster], hand := [aquaJet] } {}).run
        [.activate 0 (some (.monster .mine 0)) []]).isSome,
      ((State.setup { monsters := [crazyFish.toMonster], hand := [aquaJet] } {}).run
        [.activate 0 (some (.monster .mine 0)) []]).isSome] = [false, true, false, true] ∧
    ((State.setup { monsters := [cyberDragon.toMonster], spellTraps := [shieldSpear.toSet] } {}).run
      [.activateSet 0 (some (.monster .mine 0)) [], .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.me.monsters.map (s.defOf .mine))) = some ([2500], [2000]) ∧
    ((State.setup { monsters := [cyberDragon.toMonster], hand := [rushRecklessly, bookOfMoon] } {}).run
      [.activate 0 (some (.monster .mine 0)) [], .pass, .pass, .activate 0 (some (.monster .mine 0)) [], .pass,
        .pass]).map (fun s => s.me.monsters.map fun m => (m.pos, m.atkBonus)) = some [(.faceDown, 0)] := by
  decide +kernel

/-- 进入战斗阶段，自己的第 1 只怪兽攻击对手的第 1 只怪兽，双方都不发动卡（残局 111～113 的规则检查用） -/
def battleOnce : List Action := [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]

/-! ## 残局 111：翻弄敌人的精灵剑士

自己场上有电子龙（2100 攻）和枪兵龙人（1500 攻）。对手场上有攻击表示的翻弄敌人的精灵剑士（1400 攻；
不会被和攻击力 1900 以上的怪兽的战斗破坏），2200 基本分。

电子龙攻击的话精灵剑士不会被破坏（700 伤害），还挡着直接攻击。先用枪兵龙人战斗破坏它（100），
电子龙再直接攻击（2100）。 -/

def puzzle111 (lp : Nat) : State :=
  State.setup { monsters := [cyberDragon.toMonster, lancerDragonute.toMonster] }
    { monsters := [obnoxiousCelticGuard.toMonster], lp }

/-- 枪兵龙人攻击翻弄敌人的精灵剑士，电子龙直接攻击 -/
theorem puzzle111_line :
    (puzzle111 2200).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle111_wins : (puzzle111 2200).Wins := by decide +kernel

theorem puzzle111_lp2201 : ¬ (puzzle111 2201).Wins := by decide +kernel

/-- 攻击力 1900 的恶魔士兵破坏不了翻弄敌人的精灵剑士（伤害照样有），1800 的长枪鳞虫可以；
精灵剑士攻击电子龙的话也不会被破坏，只是自己受到伤害；自然蜻蜓要对方攻击力 2000 以上才不会被破坏 -/
theorem puzzle111_rules :
    [(State.setup { monsters := [archfiendSoldier.toMonster] } { monsters := [obnoxiousCelticGuard.toMonster] }).run
        battleOnce,
      (State.setup { monsters := [lancerLindwurm.toMonster] } { monsters := [obnoxiousCelticGuard.toMonster] }).run
        battleOnce,
      (State.setup { monsters := [obnoxiousCelticGuard.toMonster] } { monsters := [cyberDragon.toMonster] }).run
        battleOnce,
      (State.setup { monsters := [archfiendSoldier.toMonster] } { monsters := [naturiaDragonfly.toMonster] }).run
        battleOnce].map
      (·.map fun s => (s.me.lp, s.opp.lp, s.me.monsters.map (·.name), s.opp.monsters.map (·.name))) =
      [some (8000, 7500, ["恶魔士兵"], ["翻弄敌人的精灵剑士"]), some (8000, 7600, ["长枪鳞虫"], []),
        some (7300, 8000, ["翻弄敌人的精灵剑士"], ["电子龙"]), some (8000, 7300, ["恶魔士兵"], [])] := by decide

/-! ## 残局 112：旋翼机人

自己场上有电子龙（2100 攻）、长枪鳞虫（1800 攻，贯穿）和枪兵龙人（1500 攻，贯穿）。对手场上有表侧守备表示的
旋翼机人（守备力 1000；每回合第一次要被战斗破坏时不会被破坏），3400 基本分。

旋翼机人要攻击两次才能破坏。让两只贯穿的怪兽去攻击它（800 + 500），电子龙留着直接攻击（2100）。
电子龙去攻击旋翼机人的话没有伤害，只有 800 + 1500 = 2300。 -/

def puzzle112 (lp : Nat) : State :=
  State.setup { monsters := [cyberDragon.toMonster, lancerLindwurm.toMonster, lancerDragonute.toMonster] }
    { monsters := [gyroid.toMonster .defense], lp }

/-- 长枪鳞虫、枪兵龙人攻击旋翼机人，电子龙直接攻击 -/
theorem puzzle112_line :
    (puzzle112 3400).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 2 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle112_wins : (puzzle112 3400).Wins := by decide +kernel

theorem puzzle112_lp3401 : ¬ (puzzle112 3401).Wins := by decide +kernel

/-- 盾翼怪鸟每回合 2 次不会被战斗破坏，第 3 次才被破坏；隆隆隆石人只在守备表示时不会被破坏；
和睦的使者保护着的话不用掉次数；变成里侧表示（月之书）之后次数重新计算 -/
theorem puzzle112_rules :
    (let s := State.setup {} { monsters := [shieldWing.toMonster .defense] };
      let s1 := s.battleDestroy .opp 0 2000;
      let s2 := s1.battleDestroy .opp 0 2000;
      let s3 := s2.battleDestroy .opp 0 2000;
      [s1, s2, s3].map (·.opp.monsters.map (·.proofUsed))) = [[1], [2], []] ∧
    [(State.setup { monsters := [cyberDragon.toMonster] } { monsters := [gogogoGolem.toMonster] }).run battleOnce,
      (State.setup { monsters := [cyberDragon.toMonster] } { monsters := [gogogoGolem.toMonster .defense] }).run
        battleOnce].map (·.map fun s => s.opp.monsters.map (·.proofUsed)) = [some [], some [1]] ∧
    (let s := State.setup {} { monsters := [gyroid.toMonster], battleProtected := true };
      (s.battleDestroy .opp 0 2000).opp.monsters.map (·.proofUsed)) = [0] ∧
    ((State.setup { hand := [bookOfMoon] } { monsters := [{ gyroid.toMonster with proofUsed := 1 }] }).run
      [.activate 0 (some (.monster .opp 0)) [], .pass, .pass]).map
      (·.opp.monsters.map fun m => (m.pos, m.proofUsed)) = some [(.faceDown, 0)] := by decide +kernel

/-! ## 残局 113：再生僵尸

自己场上有电子龙（2100 攻）和长枪鳞虫（1800 攻，贯穿），手卡是月之书。对手场上有攻击表示的再生僵尸
（1000 攻 / 1600 守；自己没有手卡、这张卡攻击表示时不会被战斗破坏），没有手卡，2300 基本分。

直接攻击再生僵尸只有 1100 + 800 = 1900 伤害，它也不会被破坏。用月之书把它变成里侧守备表示：长枪鳞虫攻击它，
翻开是守备表示，不再受保护，被破坏并造成 200 贯穿伤害，电子龙再直接攻击（2100）。 -/

def puzzle113 (lp : Nat) : State :=
  State.setup { monsters := [cyberDragon.toMonster, lancerLindwurm.toMonster], hand := [bookOfMoon] }
    { monsters := [rebornZombie.toMonster], lp }

/-- 月之书让再生僵尸变成里侧表示，长枪鳞虫攻击它，电子龙直接攻击 -/
theorem puzzle113_line :
    (puzzle113 2300).isLethal [.activate 0 (some (.monster .opp 0)) [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle113_wins : (puzzle113 2300).Wins := by decide +kernel

theorem puzzle113_lp2301 : ¬ (puzzle113 2301).Wins := by decide +kernel

/-- 再生僵尸在对手有手卡时被破坏；亚马逊格斗战士进行的战斗中对手不受伤害，亚马逊女王表侧表示时它（和女王自己）
不会被战斗破坏，女王里侧表示时不保护；武神器-足保护自己场上的兽战士族怪兽（牛头人），不保护自己；
重型战士攻击电子龙时自己不受伤害、也不被破坏（每回合 1 次） -/
theorem puzzle113_rules :
    [(State.setup { monsters := [cyberDragon.toMonster] } { monsters := [rebornZombie.toMonster] }).run battleOnce,
      (State.setup { monsters := [cyberDragon.toMonster] }
        { monsters := [rebornZombie.toMonster], hand := [beanSoldier] }).run battleOnce,
      (State.setup { monsters := [cyberDragon.toMonster] } { monsters := [amazonessFighter.toMonster] }).run
        battleOnce,
      (State.setup { monsters := [cyberDragon.toMonster] }
        { monsters := [amazonessFighter.toMonster, amazonessQueen.toMonster] }).run battleOnce,
      (State.setup { monsters := [cyberDragon.toMonster] }
        { monsters := [amazonessQueen.toMonster .faceDown, amazonessFighter.toMonster] }).run
        [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass],
      (State.setup { monsters := [cyberDragon.toMonster] }
        { monsters := [bujingiWolf.toMonster, battleOx.toMonster] }).run battleOnce,
      (State.setup { monsters := [cyberDragon.toMonster] }
        { monsters := [battleOx.toMonster, bujingiWolf.toMonster] }).run battleOnce,
      (State.setup { monsters := [fortressWarrior.toMonster] } { monsters := [cyberDragon.toMonster] }).run
        battleOnce].map
      (·.map fun s => (s.me.lp, s.opp.lp, s.me.monsters.map (·.name), s.opp.monsters.map (·.name))) =
      [some (8000, 6900, ["电子龙"], ["再生僵尸"]), some (8000, 6900, ["电子龙"], []), some (8000, 8000, ["电子龙"], []),
        some (8000, 8000, ["电子龙"], ["亚马逊格斗战士", "亚马逊女王"]), some (8000, 8000, ["电子龙"], ["亚马逊女王"]),
        some (8000, 7000, ["电子龙"], ["牛头人"]), some (8000, 7600, ["电子龙"], ["牛头人", "武神器-足"]),
        some (8000, 8000, ["重型战士"], ["电子龙"])] := by decide

/-! # 第三十六部分：仪式召唤

仪式怪兽（`MonsterSpec.ritual`）不能通常召唤，要用对应的仪式魔法（`SpellType.ritual`，效果 `.ritual f e`）仪式召唤：
从自己的手卡·场上解放等级合计足够的怪兽（里侧表示的也可以），从手卡把仪式怪兽特殊召唤。
仪式怪兽和素材在结算时选（`.choose (some (.ritual i hs fs d))`：手卡的第 `i` 张仪式怪兽，解放第 `hs` 张手卡和
自己的第 `fs` 只怪兽，`d` 为真时守备表示；编号都是仪式魔法离开手卡之后的）。

* 「等级合计直到 N 以上」（`e = false`，大部分仪式魔法）：合计不少于仪式怪兽的等级，而且去掉哪一只都不够，
  多余的素材不能解放；
* 「等级合计直到变成和仪式召唤的怪兽相同」（`e = true`，与奈落的契约这样的）：合计正好等于等级。

仪式怪兽没有正规仪式召唤过的话不能用其他方法特殊召唤（`Card.proper`）：从手卡丢弃、从卡组送去墓地的不能用死者苏生
复活；正规召唤过之后送去墓地或者除外的可以；回到手卡、卡组的话重新算作没有正规召唤过。 -/

/-! ## 残局 114：混沌的仪式

手卡是混沌的仪式（「混沌战士」的降临必需。从手卡·场上把等级合计直到 8 以上的怪兽解放）、
混沌战士（8 星仪式怪兽，3000 攻）和冥界的番人（4 星，1000 攻），这回合已经通常召唤过。自己场上有
电子龙（5 星，2100 攻）和里侧守备表示的战斗橄榄球员（4 星，1000 攻）。对手 5100 基本分，场上没有怪兽。

不仪式召唤的话，反转召唤战斗橄榄球员，一共 2100 + 1000 = 3100。解放电子龙的话只剩 3000 + 1000。
解放手卡的冥界的番人和里侧表示的战斗橄榄球员（4 + 4 = 8），混沌战士和电子龙一起攻击：5100 正好。
三只都解放不行：去掉一只还有 8 以上，多余的素材不能解放。 -/

def puzzle114 (lp : Nat) : State :=
  State.setup { hand := [blackLusterRitual, blackLusterSoldier5405694, guardianOfTheLabyrinth],
                monsters := [cyberDragon.toMonster, battleFootballer.toMonster .faceDown], normalSummoned := true }
    { lp }

/-- 发动混沌的仪式；结算时选手卡的混沌战士（仪式魔法离开之后是第 0 张），解放第 1 张手卡（冥界的番人）和
自己的第 1 只怪兽（战斗橄榄球员），攻击表示；电子龙和混沌战士直接攻击 -/
theorem puzzle114_line :
    (puzzle114 5100).isLethal [.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [1] [1] false)),
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle114_wins : (puzzle114 5100).Wins := by decide +kernel

theorem puzzle114_lp5101 : ¬ (puzzle114 5101).Wins := by decide +kernel

/-- 仪式召唤之后：两只素材和混沌的仪式在墓地，混沌战士在场上、算作正规召唤过 -/
theorem puzzle114_grave :
    ((puzzle114 5100).run [.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [1] [1] false))]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.grave.map Card.name, s.me.hand.length,
        s.me.monsters.map (·.toCard.proper))) =
      some (["电子龙", "混沌战士"], ["冥界的番人", "战斗橄榄球员", "混沌的仪式"], 0, [true, true]) := by decide

/-- 仪式召唤的规则：多余的素材（三只合计 13，去掉一只还有 8 以上）和不够的素材（4）都不行；
手卡·场上的等级合计不够 8 的话混沌的仪式发动不了，手卡没有混沌战士的话也发动不了；
混沌战士不能解放两只通常召唤或者盖放 -/
theorem puzzle114_rules :
    [[.ritual 0 [1] [0, 1] false], [.ritual 0 [] [1] false], [.ritual 0 [1] [] false],
        [.ritual 0 [1] [0] false], [.ritual 0 [] [0, 1] true]].map
      (fun ts => ((puzzle114 5100).run ([.activate 0 none, .pass, .pass] ++ ts.map (.choose ∘ some))).isSome) =
      [false, false, false, true, true] ∧
    ((State.setup { hand := [blackLusterRitual, blackLusterSoldier5405694, guardianOfTheLabyrinth] } {}).step
      (.activate 0 none)).isNone ∧
    ((State.setup { hand := [blackLusterRitual, guardianOfTheLabyrinth, guardianOfTheLabyrinth] } {}).step
      (.activate 0 none)).isNone ∧
    [Action.summon 0 [0, 1], .set 0 [0, 1]].map (fun a =>
      ((State.setup { hand := [blackLusterSoldier5405694], monsters := [cyberDragon.toMonster, lancerDragonute.toMonster] }
        {}).step a).isSome) = [false, false] := by
  decide

/-! ## 残局 115：假面魔兽的仪式和与奈落的契约

手卡是一张仪式魔法、假面魔兽 鬼面修道士（暗属性 8 星仪式怪兽，3200 攻）和冥界的番人（4 星，1000 攻），
这回合已经通常召唤过。自己场上有电子龙（5 星，2100 攻）和岩石巨兵（3 星，1300 攻）。对手场上没有怪兽。

* 仪式魔法是假面魔兽的仪式（等级合计直到 8 以上）：解放电子龙和手卡的冥界的番人（5 + 4 = 9，去掉哪一只都不够 8），
  假面魔兽和岩石巨兵攻击：3200 + 1300 = 4500。
* 仪式魔法是与奈落的契约（等级合计正好等于仪式怪兽的等级）：合计正好 8 只有电子龙和岩石巨兵（5 + 3），
  只有 3200，不如不仪式召唤：2100 + 1300 = 3400。 -/

def puzzle115 (spell : Card) (lp : Nat) : State :=
  State.setup { hand := [spell, theMaskedBeast, guardianOfTheLabyrinth],
                monsters := [cyberDragon.toMonster, giantSoldierOfStone.toMonster], normalSummoned := true } { lp }

/-- 发动假面魔兽的仪式，解放手卡的冥界的番人和电子龙；岩石巨兵和假面魔兽直接攻击 -/
theorem puzzle115_line :
    (puzzle115 curseOfTheMaskedBeast 4500).isLethal [.activate 0 none, .pass, .pass,
      .choose (some (.ritual 0 [1] [0] false)), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle115_wins : (puzzle115 curseOfTheMaskedBeast 4500).Wins := by decide +kernel

theorem puzzle115_lp4501 : ¬ (puzzle115 curseOfTheMaskedBeast 4501).Wins := by decide +kernel

/-- 换成与奈落的契约的话只有 3400 -/
theorem puzzle115_contract :
    (puzzle115 contractWithTheAbyss 3400).Wins ∧ ¬ (puzzle115 contractWithTheAbyss 3401).Wins := by
  decide +kernel

/-- 与奈落的契约只能解放合计正好 8 的电子龙和岩石巨兵（守备表示也可以），电子龙和冥界的番人（9）不行；
假面魔兽的仪式两种都可以 -/
theorem puzzle115_rules :
    [contractWithTheAbyss, curseOfTheMaskedBeast].map (fun spell =>
      [Target.ritual 0 [1] [0] false, .ritual 0 [] [0, 1] true].map fun t =>
        ((puzzle115 spell 4500).run [.activate 0 none, .pass, .pass, .choose (some t)]).isSome) =
      [[false, true], [true, true]] := by decide

/-! ## 残局 116：仪式怪兽和死者苏生

手卡是死者苏生，自己场上有电子龙（2100 攻）。自己墓地有混沌战士（仪式怪兽，3000 攻；仪式召唤之后被破坏的），
对手墓地有假面魔兽 鬼面修道士（仪式怪兽，3200 攻；从手卡送去墓地的，没有正规召唤过）。对手 5100 基本分。

攻击力更高的假面魔兽没有正规仪式召唤过，死者苏生不能以它为对象；特殊召唤自己墓地的混沌战士，
和电子龙一起攻击：5100 正好。 -/

def puzzle116 (lp : Nat) : State :=
  State.setup { hand := [monsterReborn], monsters := [cyberDragon.toMonster],
                grave := [{ blackLusterSoldier5405694 with proper := true }] }
    { grave := [theMaskedBeast], lp }

/-- 死者苏生特殊召唤自己墓地的混沌战士；电子龙和混沌战士直接攻击 -/
theorem puzzle116_line :
    (puzzle116 5100).isLethal [.activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle116_wins : (puzzle116 5100).Wins := by decide +kernel

theorem puzzle116_lp5101 : ¬ (puzzle116 5101).Wins := by decide +kernel

/-- 混沌的仪式的场面（残局 114），再加上几张手卡和盖放的卡 -/
def chaosRitual (hand : List Card) (sts : List SetCard := []) : State :=
  State.setup { hand := [blackLusterRitual, blackLusterSoldier5405694, guardianOfTheLabyrinth] ++ hand,
                monsters := [cyberDragon.toMonster, battleFootballer.toMonster .faceDown], spellTraps := sts } {}

/-- 死者苏生不能以没有正规召唤过的假面魔兽为对象；仪式召唤的混沌战士被黑洞破坏之后可以用死者苏生复活；
被强制脱出装置送回手卡的话重新算作没有正规召唤过 -/
theorem puzzle116_rules :
    ((puzzle116 5100).step (.activate 0 (some (.grave .opp 0)))).isNone ∧
    ((chaosRitual [darkHole, monsterReborn]).run [.activate 0 none, .pass, .pass,
      .choose (some (.ritual 0 [1] [1] false)), .activate 0 none, .pass, .pass,
      .activate 0 (some (.grave .mine 4)), .pass, .pass]).map (·.me.monsters.map Monster.name) = some ["混沌战士"] ∧
    ((chaosRitual [] [compulsoryEvacuationDevice.toSet]).run [.activate 0 none, .pass, .pass,
      .choose (some (.ritual 0 [1] [1] false)), .activateSet 0 (some (.monster .mine 1)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.hand.map fun c => (c.name, c.proper))) =
      some (["电子龙"], [("混沌战士", false)]) := by decide

/-! # 第三十七部分：召唤无效

对手盖放的反击陷阱可以在回合玩家召唤怪兽之际（召唤之际的窗口 `Event.summoning`）把召唤无效
（时点 `Trigger.summoning`，效果 `.negateSummon f fate`）：通常召唤（上级召唤）、反转召唤和规则上的特殊召唤
（额外卡组的怪兽、诡术师这样的召唤手续、灵摆召唤）可以；死者苏生这样用效果的特殊召唤不行。召唤之际只能发动这样的卡，
而且只能作为连锁的第 1 环（ygopro 的 `aux.NegateSummonCondition`）。模型只在对手盖放着这样的卡的时候打开召唤之际的窗口，
只有对手可以发动（回合玩家不会无效自己的召唤），对手放弃的话召唤成功，和以前一样。

召唤被无效的怪兽没有召唤成功：

* 破坏（送去墓地）、除外，或者回到手卡（反冲）；不算正规召唤过（`Card.proper`），额外卡组的怪兽和仪式怪兽不能用
  死者苏生这样的效果复活；不算从场上离开（「从场上送去墓地时」的效果不诱发），灵摆怪兽送去墓地而不是额外卡组，
  超量素材送去墓地；反转召唤被无效的怪兽本来就在场上，和别的效果破坏一样；
* 通常召唤照样用掉了；「1 回合 1 次」的召唤手续还可以再用；这回合不算召唤过、特殊召唤过；
* 召唤成功时诱发的效果不发动，作为解放、素材的怪兽诱发的效果照样发动。

神之宣告、神之警告、神之通告这样的卡也可以在（某些）卡的效果发动时发动（`SumWhen.alt`），和魔宫的贿赂一样，
那个发动无效并破坏。 -/

/-! ## 残局 117：诡术师和基因狼人

手卡是诡术师（风属性 5 星，2000 攻。丢弃 1 张手卡，可以从手卡特殊召唤）、基因狼人（地属性 4 星，2000 攻）和
豌豆战士。双方场上都没有怪兽，对手盖放着 1 张反击陷阱。

丢弃豌豆战士特殊召唤诡术师，再通常召唤基因狼人：4000。对手盖放的是

* 反冲（通常召唤·反转召唤无效，回到手卡）：基因狼人的通常召唤被无效、回到手卡，这回合不能再通常召唤，
  只有诡术师的 2000；先通常召唤基因狼人也一样；
* 升天之黑角笛（对方只把 1 只怪兽特殊召唤之际）：诡术师被无效、破坏，只有基因狼人的 2000；
* 神之通告（特殊召唤，支付 1500 基本分）：无效诡术师的话对手的基本分少 1500，3500 以下还能赢；
* 神之宣告（支付一半基本分）：无效哪一只，剩下的 2000 都要打掉对手剩下的一半：4000，和没有陷阱一样；
* 混沌落穴（光·暗属性）：哪一只都无效不了；升天之角笛（解放自己的 1 只怪兽）：对手场上没有怪兽，发动不了：都是 4000。 -/

def puzzle117 (trap : Card) (lp : Nat) : State :=
  State.setup { hand := [theTricky, geneWarpedWarwolf, beanSoldier] } { lp, spellTraps := [trap.toSet] }

/-- 丢弃豌豆战士（诡术师离开手卡之后是第 1 张）特殊召唤诡术师，反冲无效不了特殊召唤；通常召唤基因狼人，
对手发动反冲，基因狼人回到手卡；诡术师直接攻击 -/
theorem puzzle117_line :
    (puzzle117 forcedBack 2000).isLethal [.proc 0 false [1], .pass, .pass, .summon 0 [], .activateSet 0 none [],
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle117_wins : (puzzle117 forcedBack 2000).Wins := by decide +kernel

theorem puzzle117_lp2001 : ¬ (puzzle117 forcedBack 2001).Wins := by decide +kernel

/-- 换成升天之黑角笛是 2000，神之通告是 3500 -/
theorem puzzle117_horn_strike :
    (puzzle117 blackHornOfHeaven 2000).Wins ∧ ¬ (puzzle117 blackHornOfHeaven 2001).Wins ∧
    (puzzle117 solemnStrike 3500).Wins ∧ ¬ (puzzle117 solemnStrike 3501).Wins := by decide +kernel

/-- 换成神之宣告、混沌落穴、升天之角笛都是 4000，和没有陷阱一样 -/
theorem puzzle117_judgment :
    (puzzle117 solemnJudgment 4000).Wins ∧ ¬ (puzzle117 solemnJudgment 4001).Wins ∧
    (puzzle117 chaosTrapHole 4000).Wins ∧ ¬ (puzzle117 chaosTrapHole 4001).Wins ∧
    (puzzle117 hornOfHeaven 4000).Wins ∧ ¬ (puzzle117 hornOfHeaven 4001).Wins := by decide +kernel

/-- 召唤之际的窗口只有对手能发动，只在对手盖放着能无效这种召唤的卡时打开：通常召唤基因狼人，盖放着反冲的话对手先行动，
盖放着升天之黑角笛的话直接召唤成功（轮到自己）。反冲无效的基因狼人回到手卡（放在最后），这回合的通常召唤已经用掉；
升天之黑角笛无效的诡术师送去墓地（作为代价丢弃的豌豆战士已经在墓地），不算这回合特殊召唤过，还可以通常召唤 -/
theorem puzzle117_rules :
    [forcedBack, blackHornOfHeaven].map (fun t => ((puzzle117 t 8000).run [.summon 1 []]).map State.actor) =
      [some .opp, some .mine] ∧
    ((puzzle117 forcedBack 8000).run [.summon 1 [], .activateSet 0 none [], .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.hand.map Card.name, s.me.normalSummoned, (s.step (.summon 1 [])).isSome)) =
      some (0, ["诡术师", "豌豆战士", "基因狼人"], true, false) ∧
    ((puzzle117 blackHornOfHeaven 8000).run [.proc 0 false [1], .activateSet 0 none [], .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.grave.map Card.name, s.me.specials.length, (s.step (.summon 0 [])).isSome)) =
      some (0, ["豌豆战士", "诡术师"], 0, true) := by decide

/-! ## 残局 118：神之警告

手卡是死者苏生和基因狼人（2000 攻），自己墓地有恶魔召唤（2500 攻），双方场上都没有怪兽。对手盖放着神之警告
（支付 2000 基本分：怪兽的召唤·反转召唤·特殊召唤无效并破坏，或者包含特殊召唤怪兽效果的卡的发动无效并破坏）。

没有神之警告的话死者苏生特殊召唤恶魔召唤，通常召唤基因狼人：4500。神之警告无效不了死者苏生的特殊召唤
（效果的特殊召唤），但是可以无效死者苏生的发动：对手支付 2000，只剩基因狼人的 2000：4000。先通常召唤基因狼人的话，
对手留着神之警告等死者苏生：还是 4000。
换成神之通告（只能无效特殊召唤和怪兽效果的发动）什么都无效不了：4500；神之宣告：4000；反冲（无效通常召唤）：2500。 -/

def puzzle118 (trap : Card) (lp : Nat) : State :=
  State.setup { hand := [monsterReborn, geneWarpedWarwolf], grave := [summonedSkull] } { lp, spellTraps := [trap.toSet] }

/-- 发动死者苏生，对手连锁神之警告（支付 2000）把它无效；通常召唤基因狼人直接攻击 -/
theorem puzzle118_line :
    (puzzle118 solemnWarning 4000).isLethal [.activate 0 (some (.grave .mine 0)), .activateSet 0 none [], .pass, .pass,
      .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle118_wins : (puzzle118 solemnWarning 4000).Wins := by decide +kernel

theorem puzzle118_lp4001 : ¬ (puzzle118 solemnWarning 4001).Wins := by decide +kernel

/-- 换成神之通告是 4500，神之宣告是 4000，反冲是 2500 -/
theorem puzzle118_others :
    (puzzle118 solemnStrike 4500).Wins ∧ ¬ (puzzle118 solemnStrike 4501).Wins ∧
    (puzzle118 solemnJudgment 4000).Wins ∧ ¬ (puzzle118 solemnJudgment 4001).Wins ∧
    (puzzle118 forcedBack 2500).Wins ∧ ¬ (puzzle118 forcedBack 2501).Wins := by decide +kernel

/-- 两只暗黑之剑超量召唤的宝石骑士·珍珠，召唤被神之通告无效（对手支付 1500）：珍珠送去墓地，没有正规召唤过，
死者苏生不能以它为对象（只能选第 1、2 张，两只超量素材）；超量素材也送去墓地。
对手盖放着神之宣告和和睦的使者的话，召唤之际只能发动神之宣告；对手放弃之后召唤成功，轮到自己 -/
theorem puzzle118_rules :
    let s := State.setup { hand := [monsterReborn], monsters := [darkBlade.toMonster, darkBlade.toMonster],
                           extra := [gemKnightPearl] } { spellTraps := [solemnStrike.toSet] }
    (s.run [.extraSummon 0 [0, 1] false, .activateSet 0 none [], .pass, .pass]).map
        (fun s => (s.me.monsters.length, s.me.grave.map fun c => (c.name, c.proper), s.opp.lp,
          [0, 1, 2].map fun i => (s.step (.activate 0 (some (.grave .mine i)))).isSome)) =
      some (0, [("宝石骑士·珍珠", false), ("暗魔界的战士 暗黑之剑", true), ("暗魔界的战士 暗黑之剑", true)], 6500,
        [false, true, true]) ∧
    let t := State.setup { hand := [geneWarpedWarwolf] } { spellTraps := [solemnJudgment.toSet, waboku.toSet] }
    [Action.activateSet 0 none [], .activateSet 1 none []].map (fun a => ((t.run [.summon 0 []]).bind (·.step a)).isSome) =
      [true, false] ∧
    ((t.run [.summon 0 [], .pass]).map State.actor) = some .mine := by decide

/-! # 第三十八部分：改变表示形式

改变表示形式的效果：`Effect.positions` 改变一方或双方场上的所有怪兽，`Effect.repos` 改变作为对象的 1 只怪兽，
`PosMap` 写着每种表示形式变成什么。魔法陷阱有伊塔库亚的暴风、重力解除（表侧表示的怪兽攻击 ↔ 守备）、地震、
进入禁止！No Entry！！（攻击表示的变成守备表示）、沙漠之光（自己的怪兽都变成表侧守备表示）、卡片反转者（对方的怪兽：
里侧表示的变成表侧攻击表示，其他的攻击 ↔ 守备）、『攻击』封禁、太阳之书；怪兽有重力球（反转）、巴尔萨斯异虫
（通常召唤成功时，必须发动）、星圣·毕星团和侍刀男爵（起动效果）。和 ygopro 一样：

* 连接怪兽不会改变表示形式；没有会改变的怪兽的话不能发动；
* 里侧表示的怪兽被效果翻成表侧表示时，反转效果诱发（`State.flipTo`）；
* 被效果改变表示形式不算「改变过表示形式」：这回合没有召唤、没有手动改变过表示形式、没有攻击过的怪兽，
  还可以在主要阶段手动改回来；
* 攻击宣言之后攻击怪兽变成守备表示的话攻击取消（`State.attackValid`），战斗阶段不能手动改回来。 -/

/-! ## 残局 119：进入禁止！No Entry！！

自己场上有暗魔界的战士 暗黑之剑（1800 攻，攻击表示，不是这回合召唤的），手卡是旋风和豌豆战士（1400 攻）；
对手场上没有怪兽，盖放着进入禁止！No Entry！！（场上的攻击表示怪兽全部变成守备表示）。

直接攻击的话，对手在攻击宣言时发动：攻击取消，怪兽都变成守备表示，战斗阶段改不回来，一点伤害都没有。
先发动旋风：对手连锁发动，暗黑之剑变成守备表示，但是被效果改变表示形式不妨碍手动改回来；再通常召唤豌豆战士：
1800 + 1400 = 3200。先召唤豌豆战士的话，对手在召唤成功后发动，这回合召唤的豌豆战士改不回来：只有 1800。
换成伊塔库亚的暴风、重力解除也是 3200；沙漠之光只改变对手自己的怪兽，发动不了，也是 3200。 -/

def puzzle119 (trap : Card) (lp : Nat) : State :=
  State.setup { hand := [mysticalSpaceTyphoon, beanSoldier], monsters := [darkBlade.toMonster] }
    { lp, spellTraps := [trap.toSet] }

/-- 发动旋风，对手连锁进入禁止！No Entry！！；暗黑之剑改回攻击表示，通常召唤豌豆战士，两只直接攻击 -/
theorem puzzle119_line :
    (puzzle119 noEntry 3200).isLethal [.activate 0 (some (.spellTrap .opp 0)), .activateSet 0 none [], .pass, .pass,
      .changePosition 0, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle119_wins : (puzzle119 noEntry 3200).Wins := by decide +kernel

theorem puzzle119_lp3201 : ¬ (puzzle119 noEntry 3201).Wins := by decide +kernel

/-- 换成伊塔库亚的暴风也是 3200 -/
theorem puzzle119_windstorm :
    (puzzle119 windstormOfEtaqua 3200).Wins ∧ ¬ (puzzle119 windstormOfEtaqua 3201).Wins := by decide +kernel

/-- 换成重力解除也是 3200 -/
theorem puzzle119_zeroGravity :
    (puzzle119 zeroGravity 3200).Wins ∧ ¬ (puzzle119 zeroGravity 3201).Wins := by decide +kernel

/-- 换成沙漠之光（发动不了）也是 3200 -/
theorem puzzle119_desertSunlight :
    (puzzle119 desertSunlight 3200).Wins ∧ ¬ (puzzle119 desertSunlight 3201).Wins := by decide +kernel

/-- 攻击宣言时对手发动进入禁止！No Entry！！：暗黑之剑变成守备表示，攻击取消（对手的基本分不变），轮到自己，
也不能再攻击了。召唤豌豆战士之后对手发动的话，暗黑之剑还可以手动改回攻击表示，这回合召唤的豌豆战士不行。
伊塔库亚的暴风改变不了连接怪兽（流量幽灵）的表示形式，自己场上只有它的话对手发动不了 -/
theorem puzzle119_rules :
    ((puzzle119 noEntry 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none [], .pass,
      .pass]).map (fun s => (s.me.monsters.map (·.pos), s.opp.lp, s.actor, (s.step (.attack 0 none)).isSome)) =
      some ([.defense], 8000, .mine, false) ∧
    ((puzzle119 noEntry 8000).run [.summon 1 [], .pass, .activateSet 0 none [], .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.pos), [0, 1].map fun i => (s.step (.changePosition i)).isSome)) =
      some ([.defense, .defense], [true, false]) ∧
    [trafficGhost, darkBlade].map (fun c =>
      ((State.setup { monsters := [c.toMonster] } { spellTraps := [windstormOfEtaqua.toSet] }).run [.toBattle, .pass]).map
        fun s => (s.step (.activateSet 0 none [])).isSome) = [some false, some true] := by decide

/-! ## 残局 120：卡片反转者和重力球

自己场上有基因狼人（2000 攻，攻击表示，不是这回合召唤的）；手卡是卡片反转者（把 1 张手卡送去墓地发动：
对方场上的怪兽全部改变表示形式，里侧守备表示的变成表侧攻击表示）和蟹龟（仪式怪兽，不能通常召唤）。
对手场上有里侧守备表示的重力球（1100 攻 / 700 守。反转：对方场上的表侧表示怪兽全部改变表示形式）和
守备表示的人造木人18（500 攻 / 2500 守）。

攻击守备表示的怪兽没有伤害。把蟹龟送去墓地发动卡片反转者：重力球和人造木人18 都变成表侧攻击表示；
重力球被翻开，反转效果诱发（对手的效果），基因狼人变成守备表示。它不是这回合召唤的，还可以手动改回攻击表示，
攻击人造木人18：1500。换成太阳之书只能翻开重力球（人造木人18 还是守备表示），攻击重力球：900；
『攻击』封禁（对方的表侧攻击表示怪兽）、暗之拜访（要丢弃 2 张手卡）发动不了，一点伤害都没有。 -/

def puzzle120 (spell : Card) (lp : Nat) : State :=
  State.setup { hand := [spell, crabTurtle], monsters := [geneWarpedWarwolf.toMonster] }
    { lp, monsters := [graviticOrb.toMonster .faceDown, woodborgInpachi.toMonster .defense] }

/-- 把蟹龟送去墓地发动卡片反转者；对手的重力球的反转效果把基因狼人变成守备表示，手动改回来，攻击人造木人18 -/
theorem puzzle120_line :
    (puzzle120 cardRotator 1500).isLethal [.activate 0 none [0], .pass, .pass, .trigger 0 none, .pass, .pass,
      .changePosition 0, .toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle120_wins : (puzzle120 cardRotator 1500).Wins := by decide +kernel

theorem puzzle120_lp1501 : ¬ (puzzle120 cardRotator 1501).Wins := by decide +kernel

/-- 换成太阳之书是 900；『攻击』封禁、暗之拜访发动不了，一点伤害都没有 -/
theorem puzzle120_others :
    (puzzle120 bookOfTaiyou 900).Wins ∧ ¬ (puzzle120 bookOfTaiyou 901).Wins ∧
    ¬ (puzzle120 blockAttack 1).Wins ∧ ¬ (puzzle120 darknessApproaches 1).Wins := by decide +kernel

/-- 卡片反转者处理完：对手的两只怪兽都是表侧攻击表示，被翻开的重力球的反转效果等着对手发动；
它把基因狼人变成守备表示之后，基因狼人还可以手动改变表示形式 -/
theorem puzzle120_rules :
    ((puzzle120 cardRotator 8000).run [.activate 0 none [0], .pass, .pass]).map
      (fun s => (s.opp.monsters.map (·.pos), s.me.grave.map Card.name, s.actor, s.pending.length)) =
      some ([.attack, .attack], ["蟹龟", "卡片反转者"], .opp, 1) ∧
    ((puzzle120 cardRotator 8000).run [.activate 0 none [0], .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.pos), (s.step (.changePosition 0)).isSome)) = some ([.defense], true) := by
  decide

/-! ## 残局 121：侍刀男爵和巴尔萨斯异虫

自己场上有侍刀男爵（1600 攻，不是这回合召唤的。1 回合 1 次：对方场上 1 只守备表示的怪兽变成表侧攻击表示），
手卡是巴尔萨斯异虫（1400 攻。通常召唤成功时必须发动：场上 1 只守备表示的怪兽变成表侧攻击表示）。
对手场上只有里侧守备表示的重力球（1100 攻 / 700 守。反转：对方场上的表侧表示怪兽全部改变表示形式）。

先用侍刀男爵的效果翻开重力球：它的反转效果只把侍刀男爵变成守备表示，手动改回来；再通常召唤巴尔萨斯异虫，
场上没有守备表示的怪兽，它的效果不发动：侍刀男爵攻击重力球（500），巴尔萨斯异虫直接攻击（1400）：1900。
先召唤巴尔萨斯异虫的话，它的效果必须以重力球为对象，重力球翻开时巴尔萨斯异虫也变成守备表示，
这回合召唤的改不回来：只有 500。战斗阶段攻击里侧表示的重力球的话，反转效果在战斗之后把攻击怪兽变成守备表示。 -/

def puzzle121 (lp : Nat) : State :=
  State.setup { hand := [wormBarses], monsters := [samuraiSwordBaron.toMonster] }
    { lp, monsters := [graviticOrb.toMonster .faceDown] }

/-- 侍刀男爵的效果翻开重力球，重力球的反转效果把侍刀男爵变成守备表示，手动改回来；通常召唤巴尔萨斯异虫
（效果没有对象，不能发动，放弃）；侍刀男爵攻击重力球，巴尔萨斯异虫直接攻击 -/
theorem puzzle121_line :
    (puzzle121 1900).isLethal [.ignite 0 [] (some (.monster .opp 0)), .pass, .pass, .trigger 0 none, .pass, .pass,
      .changePosition 0, .summon 0 [], .pass, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle121_wins : (puzzle121 1900).Wins := by decide +kernel

theorem puzzle121_lp1901 : ¬ (puzzle121 1901).Wins := by decide +kernel

/-- 先召唤巴尔萨斯异虫的话，它的效果必须发动（不能放弃），只能以里侧守备表示的重力球为对象；重力球的反转效果
把自己的两只怪兽都变成守备表示，侍刀男爵可以手动改回来，这回合召唤的巴尔萨斯异虫不行 -/
theorem puzzle121_rules :
    ((puzzle121 8000).run [.summon 0 []]).map
      (fun s => ([some (Target.monster .opp 0), some (.monster .mine 0), some (.monster .mine 1), none].map
        fun t => (s.step (.trigger 0 t)).isSome, (s.step .pass).isSome)) =
      some ([true, false, false, false], false) ∧
    ((puzzle121 8000).run [.summon 0 [], .trigger 0 (some (.monster .opp 0)), .pass, .pass, .trigger 0 none, .pass,
      .pass]).map (fun s => (s.me.monsters.map (·.pos), [0, 1].map fun i => (s.step (.changePosition i)).isSome)) =
      some ([.defense, .defense], [true, false]) := by decide

/-! # 第三十九部分：抽卡和丢弃

抽卡和丢弃的效果：天使的施舍（`Effect.drawDiscard`：抽 3 张，然后从抽卡之后的手卡里选 2 张丢弃）、成金哥布林和
强欲的赠物（`Effect.draws`：自己抽、对方抽，自己真的抽到了的话对方回复基本分）、手札抹杀和变形壶
（`Effect.handReset`：双方丢弃全部手卡，再抽丢弃的张数或者 5 张）、骸骨天使（反转：抽 1 张）、冰结界的番人 冰凤
（被战斗破坏送去墓地时抽 1 张）。和 ygopro 一样：

* 发动时要卡组的张数够：天使的施舍 3 张，成金哥布林 1 张，强欲的赠物是对方 2 张，手札抹杀是自己手卡的张数
  （这张卡不算）而且双方手卡合计 1 张以上；
* 天使的施舍抽到 3 张才丢弃，丢弃的卡在结算时从抽卡之后的手卡里选（`.choose (some (.discard 编号))`，
  抽到的卡排在原来的手卡后面）；成金哥布林抽到了才让对方回复；
* 卡组不够时 ygopro 的玩家会输，这个模型只是抽完为止（见 `YuGiOh/Basic.lean` 的简化）。 -/

/-! ## 残局 122：天使的施舍

自己场上没有怪兽，手卡是天使的施舍和蟹龟（仪式怪兽，不能通常召唤）；卡组从上往下是豌豆战士（1400 攻）、死者苏生、
青眼白龙（3000 攻，8 星：没有解放的怪兽不能通常召唤）。对手场上什么都没有。

发动天使的施舍抽 3 张：手卡是蟹龟、豌豆战士、死者苏生、青眼白龙，选 2 张丢弃。丢弃蟹龟和青眼白龙，用死者苏生
特殊召唤青眼白龙，再通常召唤豌豆战士：3000 + 1400 = 4400。丢弃豌豆战士的话只有 3000，丢弃死者苏生的话只有 1400。
卡组只有 2 张的话天使的施舍发动不了。 -/

def puzzle122 (deck : List Card) (lp : Nat) : State :=
  State.setup { hand := [gracefulCharity, crabTurtle], deck } { lp }

/-- 卡组：豌豆战士、死者苏生、青眼白龙 -/
def puzzle122Deck : List Card := [beanSoldier, monsterReborn, blueEyesWhiteDragon]

/-- 发动天使的施舍，丢弃第 0 张（蟹龟）和第 3 张（青眼白龙）；死者苏生特殊召唤青眼白龙，通常召唤豌豆战士 -/
theorem puzzle122_line :
    (puzzle122 puzzle122Deck 4400).isLethal [.activate 0 none, .pass, .pass, .choose (some (.discard [0, 3])),
      .activate 1 (some (.grave .mine 1)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] =
      true := by decide

theorem puzzle122_wins : (puzzle122 puzzle122Deck 4400).Wins := by decide +kernel

theorem puzzle122_lp4401 : ¬ (puzzle122 puzzle122Deck 4401).Wins := by decide +kernel

/-- 天使的施舍结算时要选 2 张丢弃（编号是抽卡之后的手卡：蟹龟、豌豆战士、死者苏生、青眼白龙），不能不选，
不能只选 1 张；丢弃的 2 张和天使的施舍进墓地。卡组只有 2 张的话不能发动 -/
theorem puzzle122_rules :
    ((puzzle122 puzzle122Deck 8000).run [.activate 0 none, .pass, .pass]).map
      (fun s => ([none, some (Target.discard [3]), some (.discard [0, 3]), some (.discard [1, 2]),
          some (.discard [0, 4])].map fun t => (s.step (.choose t)).isSome)) =
      some [false, false, true, true, false] ∧
    ((puzzle122 puzzle122Deck 8000).run [.activate 0 none, .pass, .pass, .choose (some (.discard [0, 3]))]).map
      (fun s => (s.me.hand.map Card.name, s.me.grave.map Card.name, s.me.deck.length)) =
      some (["豌豆战士", "死者苏生"], ["蟹龟", "青眼白龙", "天使的施舍"], 0) ∧
    ((puzzle122 [monsterReborn, blueEyesWhiteDragon] 8000).step (.activate 0 none)).isSome = false := by decide

/-! ## 残局 123：冰结界的番人 冰凤和成金哥布林

自己场上有冰结界的番人 冰凤（300 攻）和暗魔界的战士 暗黑之剑（1800 攻），都不是这回合召唤的；手卡是成金哥布林；
卡组只有 1 张火球（给与对方 500 伤害）。对手场上有攻击表示的杂技猴（1000 攻）。

冰凤先攻击杂技猴，被战斗破坏送去墓地，效果抽 1 张：火球。暗黑之剑攻击杂技猴（800），第二主要阶段发动火球（500）：
1300。先发动成金哥布林的话抽到火球，对手回复 1000：800 + 300 + 500 − 1000 = 600。
暗黑之剑先攻击的话杂技猴没了，冰凤只能直接攻击：800 + 300 = 1100。 -/

def puzzle123 (lp : Nat) : State :=
  State.setup { hand := [upstartGoblin], deck := [hinotama],
                monsters := [blizzedDefenderOfTheIceBarrier.toMonster, darkBlade.toMonster] }
    { lp, monsters := [acrobatMonkey.toMonster] }

/-- 冰凤攻击杂技猴，被破坏，抽到火球；暗黑之剑攻击杂技猴；第二主要阶段发动火球 -/
theorem puzzle123_line :
    (puzzle123 1300).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .toMain2,
      .activate 1 none, .pass, .pass] = true := by decide

theorem puzzle123_wins : (puzzle123 1300).Wins := by decide +kernel

theorem puzzle123_lp1301 : ¬ (puzzle123 1301).Wins := by decide +kernel

/-- 成金哥布林：自己抽 1 张，对手回复 1000；卡组没有卡的话不能发动。冰凤被战斗破坏之后抽卡的效果必须发动 -/
theorem puzzle123_rules :
    ((puzzle123 8000).run [.activate 0 none, .pass, .pass]).map (fun s => (s.me.hand.map Card.name, s.opp.lp)) =
      some (["火球"], 9000) ∧
    ((State.setup { hand := [upstartGoblin] } {}).step (.activate 0 none)).isSome = false ∧
    ((puzzle123 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map Pend.name, (s.step .pass).isSome)) = some (["冰结界的番人 冰凤"], false) := by decide

/-! ## 残局 124：手札抹杀和栗子球

自己场上有暗魔界的战士 暗黑之剑（1800 攻，不是这回合召唤的），手卡是手札抹杀、蟹龟（仪式怪兽，不能通常召唤）和
青眼白龙（没有解放的怪兽不能通常召唤）；卡组从上往下是豌豆战士（1400 攻）、基因狼人（2000 攻）。
对手手卡是栗子球（伤害计算时丢弃：那次战斗的伤害变成 0），卡组是 2 张杂技猴。

不发动手札抹杀的话，暗黑之剑的攻击被栗子球挡住，一点伤害都没有。发动手札抹杀：自己丢弃蟹龟和青眼白龙抽 2 张
（豌豆战士、基因狼人），对手丢弃栗子球抽 1 张杂技猴。通常召唤基因狼人：1800 + 2000 = 3800。
对手卡组最上面是另一张栗子球的话，对手又拿到栗子球：只有 1800（对手挡住基因狼人的攻击）。
换成变形壶（自己场上里侧守备表示，不是这回合放的，反转召唤：双方丢弃全部手卡，各抽 5 张）也能丢掉栗子球。 -/

def puzzle124 (oppDeck : List Card) (lp : Nat) : State :=
  State.setup { hand := [cardDestruction, crabTurtle, blueEyesWhiteDragon], deck := [beanSoldier, geneWarpedWarwolf],
                monsters := [darkBlade.toMonster] }
    { lp, hand := [kuriboh], deck := oppDeck }

/-- 发动手札抹杀；通常召唤基因狼人，两只直接攻击 -/
theorem puzzle124_line :
    (puzzle124 [acrobatMonkey, acrobatMonkey] 3800).isLethal [.activate 0 none, .pass, .pass, .summon 1 [], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle124_wins : (puzzle124 [acrobatMonkey, acrobatMonkey] 3800).Wins := by decide +kernel

theorem puzzle124_lp3801 : ¬ (puzzle124 [acrobatMonkey, acrobatMonkey] 3801).Wins := by decide +kernel

/-- 对手卡组最上面是栗子球的话只有 1800 -/
theorem puzzle124_kuriboh :
    (puzzle124 [kuriboh, acrobatMonkey] 1800).Wins ∧ ¬ (puzzle124 [kuriboh, acrobatMonkey] 1801).Wins := by
  decide +kernel

/-- 手札抹杀：自己丢弃 2 张抽 2 张，对手丢弃 1 张抽 1 张，丢弃的卡按手卡的顺序进墓地。
双方都没有别的手卡的话不能发动（手札抹杀自己不算）。变形壶反转召唤：双方丢弃全部手卡，各抽 5 张（卡组不够就抽完） -/
theorem puzzle124_rules :
    ((puzzle124 [acrobatMonkey, acrobatMonkey] 8000).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.hand.map Card.name, s.me.grave.map Card.name, s.opp.hand.map Card.name, s.opp.grave.map Card.name,
        s.opp.deck.length)) =
      some (["豌豆战士", "基因狼人"], ["蟹龟", "青眼白龙", "手札抹杀"], ["杂技猴"], ["栗子球"], 1) ∧
    ((State.setup { hand := [cardDestruction], deck := [beanSoldier] } { deck := [beanSoldier] }).step
      (.activate 0 none)).isSome = false ∧
    ((State.setup { hand := [crabTurtle], deck := [beanSoldier, geneWarpedWarwolf], monsters := [morphingJar.toMonster .faceDown] }
      { hand := [kuriboh], deck := [acrobatMonkey] }).run [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.hand.map Card.name, s.me.grave.map Card.name, s.opp.hand.map Card.name)) =
      some (["豌豆战士", "基因狼人"], ["蟹龟"], ["杂技猴"]) := by decide

/-! # 第四十部分：战斗破坏对方怪兽时

「这张卡战斗破坏对方怪兽时」的诱发效果（`TrigWhen.destroysByBattle`）：死魔袋獾（从卡组把 1 只 4 星以下的兽族怪兽
加入手卡）、长毛兽化石（战斗破坏对方怪兽送去墓地时，给与对方 400 伤害）。和 ygopro 一样：

* 和被破坏的怪兽「送去墓地时」的效果一起处理（按 SEGOC 的顺序组成连锁）；
* 这张卡要还在场上：两只怪兽互相破坏的话不诱发（ygopro 的条件 `aux.bdocon`、`aux.bdogcon` 要 `c:IsRelateToBattle()`）；
* 「送去墓地时」的效果在被破坏的是衍生物、灵摆怪兽（表侧表示加入额外卡组）时不诱发。 -/

/-! ## 残局 125：死魔袋獾和加农炮兵

自己场上有死魔袋獾（1700 攻）和加农炮兵（1400 攻。解放自己 1 只怪兽：给与对方 500 伤害），都不是这回合召唤的，
这回合还没有通常召唤，手卡没有卡；卡组是豌豆战士（战士族）和暗黑之狂犬（4 星兽族）。
对手场上有攻击表示的斩首的美女（1600 攻）。

死魔袋獾攻击斩首的美女（100），效果把暗黑之狂犬加入手卡；加农炮兵直接攻击（1400）。第二主要阶段通常召唤暗黑之狂犬，
加农炮兵解放暗黑之狂犬、死魔袋獾和自己（1500）：一共 3000。加农炮兵打不过斩首的美女，要死魔袋獾先破坏它。
卡组里没有兽族怪兽的话只有 2500。 -/

def puzzle125 (deck : List Card) (lp : Nat) : State :=
  State.setup { deck, monsters := [desmanianDevil.toMonster, cannonSoldier.toMonster] }
    { lp, monsters := [beautifulHeadhuntress.toMonster] }

/-- 卡组：豌豆战士、暗黑之狂犬 -/
def puzzle125Deck : List Card := [beanSoldier, madDogOfDarkness]

/-- 死魔袋獾攻击斩首的美女，效果把暗黑之狂犬（卡组第 1 张）加入手卡；加农炮兵直接攻击；第二主要阶段通常召唤暗黑之狂犬，
加农炮兵（第 1 只）解放暗黑之狂犬（第 2 只）、死魔袋獾（第 0 只），最后解放自己 -/
theorem puzzle125_line :
    (puzzle125 puzzle125Deck 3000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false)), .attack 1 none, .pass, .pass, .pass, .pass,
      .toMain2, .summon 0 [], .pass, .pass, .ignite 1 [2] none, .pass, .pass, .ignite 1 [0] none, .pass, .pass,
      .ignite 0 [0] none, .pass, .pass] = true := by decide

theorem puzzle125_wins : (puzzle125 puzzle125Deck 3000).Wins := by decide +kernel

theorem puzzle125_lp3001 : ¬ (puzzle125 puzzle125Deck 3001).Wins := by decide +kernel

/-- 卡组里没有兽族怪兽的话只有 2500 -/
theorem puzzle125_noBeast : (puzzle125 [beanSoldier] 2500).Wins ∧ ¬ (puzzle125 [beanSoldier] 2501).Wins := by
  decide +kernel

/-- 死魔袋獾的效果是选发效果（可以不发动）；结算时只能选兽族怪兽（豌豆战士是战士族）。
和攻击力相同的暗杀者（1700 攻）互相破坏的话不诱发 -/
theorem puzzle125_rules :
    ((puzzle125 puzzle125Deck 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map Pend.name, (s.step .pass).isSome)) = some (["死魔袋獾"], true) ∧
    ((puzzle125 puzzle125Deck 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass]).map
      (fun s => [0, 1].map fun i => (s.step (.choose (some (.deck i false)))).isSome) = some [false, true] ∧
    ((State.setup { monsters := [desmanianDevil.toMonster], deck := [madDogOfDarkness] }
      { monsters := [ansatsu.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass]).map (fun s => (s.me.monsters.length, s.opp.monsters.length, s.pending.length)) = some (0, 0, 0) := by
  decide

/-! ## 残局 126：长毛兽化石和闪光之骑士

自己场上有长毛兽化石（1800 攻）和暗魔界的战士 暗黑之剑（1800 攻），都不是这回合召唤的。对手场上有表侧守备表示的
闪光之骑士（灵摆怪兽，1800 攻 / 600 守）和攻击表示的斩首的美女（1600 攻）。

长毛兽化石攻击斩首的美女（200），斩首的美女送去墓地，效果给与 400 伤害：600。长毛兽化石攻击闪光之骑士的话，
闪光之骑士表侧表示加入额外卡组，没有送去墓地，效果不诱发：暗黑之剑再攻击斩首的美女也只有 200。 -/

def puzzle126 (lp : Nat) : State :=
  State.setup { monsters := [fossilTusker.toMonster, darkBlade.toMonster] }
    { lp, monsters := [flashKnight.toMonster .defense, beautifulHeadhuntress.toMonster] }

/-- 长毛兽化石攻击斩首的美女（对手的第 1 只），效果给与 400 伤害 -/
theorem puzzle126_line :
    (puzzle126 600).isLethal [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass] = true := by decide

theorem puzzle126_wins : (puzzle126 600).Wins := by decide +kernel

theorem puzzle126_lp601 : ¬ (puzzle126 601).Wins := by decide +kernel

/-- 长毛兽化石破坏闪光之骑士：闪光之骑士加入额外卡组，效果不诱发。破坏斩首的美女：效果必须发动（不能放弃），
战斗伤害已经让对手少了 200。和攻击力相同的暗黑之剑互相破坏的话不诱发 -/
theorem puzzle126_rules :
    ((puzzle126 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map Pend.name, s.opp.extraUp.map Card.name, s.opp.grave.map Card.name)) =
      some ([], ["闪光之骑士"], []) ∧
    ((puzzle126 8000).run [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map Pend.name, (s.step .pass).isSome, s.opp.lp)) = some (["长毛兽化石"], false, 7800) ∧
    ((State.setup { monsters := [fossilTusker.toMonster] } { monsters := [darkBlade.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length, s.pending.length)) = some (0, 0, 0) := by decide

/-! # 第四十一部分：丢弃手卡作为代价的起动效果

起动效果的代价是丢弃手卡（`IgnCost.discard`：「从手卡丢弃 1 张魔法卡」「从手卡把 1 张……送去墓地」），
丢弃哪几张由发动的一方选（`Action.ignite` 的第二个参数是手卡的编号）。和 ygopro 一样：

* 手卡里没有满足条件的卡就不能发动；丢弃的卡送去墓地（这里的卡都没有「被丢弃时」的效果，见第四十七部分）；
* 先支付代价再选对象（`Duel.DiscardHand`、`Duel.SendtoGrave` 在 `SetCost` 里）；
* 没有「1 回合 1 次」的（命运英雄 扣杀人、树熊海獭树熊）一回合可以发动多次，每次都要丢弃一张手卡
  （所以一回合能发动的次数有限，见 `State.ignite_budget`）；
* 抽卡的效果要卡组里有卡才能发动（ygopro 的 `Duel.IsPlayerCanDraw(tp,1)` 要卡组至少 1 张）。 -/

/-! ## 残局 127：命运英雄 扣杀人

自己场上有命运英雄 扣杀人（1200 攻。从手卡把 1 张「命运英雄」卡送去墓地：给与对方 500 伤害），不是这回合召唤的；
手卡是 2 张命运英雄 扣杀人。对手场上有攻击表示的杂技猴（1000 攻）。

通常召唤 1 张，另一张送去墓地（500）；场上的那只攻击杂技猴（200），召唤的那只直接攻击（1200）：一共 1900。
2 张都送去墓地只有 1000 + 200。 -/

def puzzle127 (hand : List Card) (lp : Nat) : State :=
  State.setup { hand, monsters := [destinyHERODunker.toMonster] } { lp, monsters := [acrobatMonkey.toMonster] }

/-- 通常召唤手卡的命运英雄 扣杀人，场上的命运英雄 扣杀人把另一张送去墓地（500）；第 0 只攻击杂技猴（200），第 1 只直接攻击（1200） -/
theorem puzzle127_line :
    (puzzle127 [destinyHERODunker, destinyHERODunker] 1900).isLethal [.summon 0 [], .pass, .pass,
      .ignite 0 [0] none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle127_wins : (puzzle127 [destinyHERODunker, destinyHERODunker] 1900).Wins := by decide +kernel

theorem puzzle127_lp1901 : ¬ (puzzle127 [destinyHERODunker, destinyHERODunker] 1901).Wins := by decide +kernel

/-- 把杂技猴（不是「命运英雄」卡）送去墓地不能发动；没有「1 回合 1 次」：同一只可以连着发动两次，送去墓地的卡在墓地里 -/
theorem puzzle127_rules :
    (puzzle127 [destinyHERODunker, acrobatMonkey] 8000).run [.ignite 0 [1] none] = none ∧
    ((puzzle127 [destinyHERODunker, destinyHERODunker] 8000).run [.ignite 0 [1] none, .pass, .pass,
      .ignite 0 [0] none, .pass, .pass]).map (fun s => (s.opp.lp, s.me.hand.length, s.me.grave.map Card.name)) =
      some (7000, 0, ["命运英雄 扣杀人", "命运英雄 扣杀人"]) := by decide

/-! ## 残局 128：贤者 喀戎和神圣防护罩 -反射镜力-

自己场上有贤者 喀戎（1800 攻。1 回合 1 次，从手卡丢弃 1 张魔法卡，以对方场上 1 张魔法·陷阱卡为对象：破坏），
手卡是昼夜的大火灾（给与对方 800 伤害）和落穴。对手的魔法与陷阱区盖着神圣防护罩 -反射镜力-。

丢弃昼夜的大火灾破坏反射镜力，再直接攻击：1800。发动昼夜的大火灾的话只有 800，攻击会被反射镜力挡下来。
落穴是陷阱卡，不能丢弃。 -/

def puzzle128 (lp : Nat) : State :=
  State.setup { hand := [ookazi, trapHole], monsters := [chironTheMage.toMonster] }
    { lp, spellTraps := [mirrorForce.toSet] }

/-- 贤者 喀戎丢弃昼夜的大火灾，破坏神圣防护罩 -反射镜力-，然后直接攻击 -/
theorem puzzle128_line :
    (puzzle128 1800).isLethal [.ignite 0 [0] (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle128_wins : (puzzle128 1800).Wins := by decide +kernel

theorem puzzle128_lp1801 : ¬ (puzzle128 1801).Wins := by decide +kernel

/-- 丢弃落穴（陷阱卡）不能发动；发动之后丢弃的卡在自己的墓地，反射镜力在对手的墓地；「1 回合 1 次」：不能再发动 -/
theorem puzzle128_rules :
    (puzzle128 8000).run [.ignite 0 [1] (some (.spellTrap .opp 0))] = none ∧
    ((puzzle128 8000).run [.ignite 0 [0] (some (.spellTrap .opp 0)), .pass, .pass]).map
      (fun s => (s.me.grave.map Card.name, s.opp.grave.map Card.name,
        (s.step (.ignite 0 [0] (some (.spellTrap .opp 0)))).isSome)) =
      some (["昼夜的大火灾"], ["神圣防护罩 -反射镜力-"], false) := by decide +kernel

/-! ## 残局 129：冰结界的军师

自己场上有冰结界的军师（1600 攻。1 回合 1 次，从手卡把 1 只「冰结界」怪兽送去墓地：自己抽 1 张），
手卡是冰结界的修验者（1500 攻）和杂技猴（1000 攻），卡组只有恶魔士兵（1900 攻）。对手场上没有卡。

把冰结界的修验者送去墓地，抽到恶魔士兵，通常召唤它：1600 + 1900 = 3500。通常召唤冰结界的修验者只有 3100。 -/

def puzzle129 (deck : List Card) (lp : Nat) : State :=
  State.setup
    { hand := [pilgrimOfTheIceBarrier, acrobatMonkey], deck, monsters := [strategistOfTheIceBarrier.toMonster] }
    { lp }

/-- 冰结界的军师把冰结界的修验者送去墓地，抽到恶魔士兵，通常召唤它；两只都直接攻击 -/
theorem puzzle129_line :
    (puzzle129 [archfiendSoldier] 3500).isLethal [.ignite 0 [0] none, .pass, .pass, .summon 1 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle129_wins : (puzzle129 [archfiendSoldier] 3500).Wins := by decide +kernel

theorem puzzle129_lp3501 : ¬ (puzzle129 [archfiendSoldier] 3501).Wins := by decide +kernel

/-- 卡组没有卡的话不能发动（抽不了卡），只有 3100 -/
theorem puzzle129_noDeck : (puzzle129 [] 3100).Wins ∧ ¬ (puzzle129 [] 3101).Wins := by decide +kernel

/-- 把杂技猴（不是「冰结界」怪兽）送去墓地不能发动；卡组没有卡的话也不能发动 -/
theorem puzzle129_rules :
    (puzzle129 [archfiendSoldier] 8000).run [.ignite 0 [1] none] = none ∧
    (puzzle129 [] 8000).run [.ignite 0 [0] none] = none := by decide

/-! ## 残局 130：树熊海獭树熊

自己场上有树熊海獭树熊（融合怪兽，2800 攻。从手卡把 1 只兽族怪兽送去墓地，以对方场上 1 只怪兽为对象：破坏），
手卡是杂技猴（机械族，1000 攻）和暗黑之狂犬（兽族，1900 攻）。对手场上有青眼白龙（3000 攻）。

把暗黑之狂犬送去墓地破坏青眼白龙，通常召唤杂技猴：2800 + 1000 = 3800。杂技猴不是兽族，不能用来发动。 -/

def puzzle130 (lp : Nat) : State :=
  State.setup { hand := [acrobatMonkey, madDogOfDarkness], monsters := [koaloKoala.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 树熊海獭树熊把暗黑之狂犬（第 1 张手卡）送去墓地，破坏青眼白龙；通常召唤杂技猴，两只都直接攻击 -/
theorem puzzle130_line :
    (puzzle130 3800).isLethal [.ignite 0 [1] (some (.monster .opp 0)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle130_wins : (puzzle130 3800).Wins := by decide +kernel

theorem puzzle130_lp3801 : ¬ (puzzle130 3801).Wins := by decide +kernel

/-- 把杂技猴（机械族）送去墓地不能发动；不能以自己的怪兽为对象；发动之后暗黑之狂犬在自己的墓地，青眼白龙在对手的墓地 -/
theorem puzzle130_rules :
    (puzzle130 8000).run [.ignite 0 [0] (some (.monster .opp 0))] = none ∧
    (puzzle130 8000).run [.ignite 0 [1] (some (.monster .mine 0))] = none ∧
    ((puzzle130 8000).run [.ignite 0 [1] (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.me.grave.map Card.name, s.opp.grave.map Card.name)) = some (["暗黑之狂犬"], ["青眼白龙"]) := by
  decide

/-! ## 残局 131：疾行机人 弹珠机卡丁车

自己场上有疾行机人 弹珠机卡丁车（1800 攻。1 回合 1 次，从手卡丢弃 1 只机械族怪兽，以场上 1 只怪兽为对象：破坏），
手卡和对手场上和残局 130 一样。这次要丢弃杂技猴（机械族），通常召唤暗黑之狂犬：1800 + 1900 = 3700。 -/

def puzzle131 (lp : Nat) : State :=
  State.setup { hand := [madDogOfDarkness, acrobatMonkey], monsters := [speedroidPachingoKart.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 疾行机人 弹珠机卡丁车丢弃杂技猴（第 1 张手卡），破坏青眼白龙；通常召唤暗黑之狂犬，两只都直接攻击 -/
theorem puzzle131_line :
    (puzzle131 3700).isLethal [.ignite 0 [1] (some (.monster .opp 0)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle131_wins : (puzzle131 3700).Wins := by decide +kernel

theorem puzzle131_lp3701 : ¬ (puzzle131 3701).Wins := by decide +kernel

/-- 丢弃暗黑之狂犬（兽族）不能发动；可以以自己的怪兽为对象（「场上 1 只怪兽」）；「1 回合 1 次」：不能再发动 -/
theorem puzzle131_rules :
    (puzzle131 8000).run [.ignite 0 [0] (some (.monster .opp 0))] = none ∧
    ((puzzle131 8000).step (.ignite 0 [1] (some (.monster .mine 0)))).isSome = true ∧
    ((puzzle131 8000).run [.ignite 0 [1] (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.step (.ignite 0 [0] (some (.monster .mine 0)))).isSome) = some false := by decide

/-! # 第四十二部分：按张数给与伤害、回复基本分

「每有 1 张……，给与对方……伤害」「……数量×300 基本分回复」（`Effect.tally`、`Tally`）。和 ygopro 一样：

* 张数在**结算时**数（脚本在 `operation` 里再数一次 `Duel.GetFieldGroupCount`）：连锁上先结算的效果让张数变了的话，
  按变了的算；
* 魔法陷阱卡、起动效果发动时数的地方至少要有 1 张（`chk==0` 里的 `GetFieldGroupCount(...)>0`）；
  反转效果没有这个条件（`if chk==0 then return true end`），一张都没有的话也发动，给与 0 伤害；
* 「对方场上的怪兽」里侧表示的也算；「对方场上的魔法·陷阱卡」是 `LOCATION_SZONE`：场地魔法、灵摆区的卡也算；
  「表侧表示的……怪兽」只数表侧表示的；死亡兔「衍生物以外的通常怪兽」不数衍生物。 -/

/-! ## 残局 132：漏雷和革命

自己场上有血腥魔兽人（1900 攻），手卡是漏雷（对方场上的怪兽每只 400 伤害）和革命（对方的手卡每张 200 伤害）。
对手手卡 3 张，场上有攻击表示的杂技猴（1000 攻）和里侧守备表示的精灵剑士。

先发动漏雷（里侧表示的也算：800）和革命（600），再攻击杂技猴（900）：一共 2300。
战斗之后再发动漏雷的话，杂技猴已经被破坏，只有 400。 -/

def puzzle132 (oppHand : List Card) (lp : Nat) : State :=
  State.setup { hand := [thunderShort, restructerRevolution], monsters := [vorseRaider.toMonster] }
    { lp, hand := oppHand, monsters := [acrobatMonkey.toMonster, celticGuardian.toMonster .faceDown] }

/-- 发动漏雷、革命，然后攻击杂技猴 -/
theorem puzzle132_line :
    (puzzle132 [blueEyesWhiteDragon, blueEyesWhiteDragon, blueEyesWhiteDragon] 2300).isLethal [.activate 0 none,
      .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle132_wins : (puzzle132 [blueEyesWhiteDragon, blueEyesWhiteDragon, blueEyesWhiteDragon] 2300).Wins := by
  decide +kernel

theorem puzzle132_lp2301 :
    ¬ (puzzle132 [blueEyesWhiteDragon, blueEyesWhiteDragon, blueEyesWhiteDragon] 2301).Wins := by decide +kernel

/-- 对手没有手卡的话革命不能发动；战斗破坏杂技猴之后，主要阶段 2 发动的漏雷只数剩下的 1 只（400） -/
theorem puzzle132_rules :
    (puzzle132 [] 8000).run [.activate 1 none] = none ∧
    ((puzzle132 [] 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .toMain2,
      .activate 0 none, .pass, .pass]).map (fun s => s.opp.lp) = some 6700 := by decide

/-! ## 残局 133：公墓炸弹和旋风

自己的魔法与陷阱区盖着公墓炸弹（对方墓地每张 100 伤害），手卡是旋风。对手墓地有 4 张卡，魔法与陷阱区盖着落穴。

旋风破坏落穴，对手墓地变成 5 张，公墓炸弹给与 500。先发动公墓炸弹、再连锁旋风也一样：旋风先结算，
公墓炸弹结算时数到 5 张。反过来先发动旋风、再连锁公墓炸弹的话，公墓炸弹先结算，只有 400。 -/

def puzzle133 (grave : List Card) (lp : Nat) : State :=
  State.setup { hand := [mysticalSpaceTyphoon], spellTraps := [cemetaryBomb.toSet] }
    { lp, grave, spellTraps := [trapHole.toSet] }

/-- 发动公墓炸弹，连锁旋风破坏落穴 -/
theorem puzzle133_line :
    (puzzle133 [acrobatMonkey, celticGuardian, potOfGreed, ookazi] 500).isLethal [.activateSet 0 none, .pass,
      .activate 0 (some (.spellTrap .opp 0)), .pass, .pass] = true := by decide +kernel

theorem puzzle133_wins : (puzzle133 [acrobatMonkey, celticGuardian, potOfGreed, ookazi] 500).Wins := by decide +kernel

theorem puzzle133_lp501 : ¬ (puzzle133 [acrobatMonkey, celticGuardian, potOfGreed, ookazi] 501).Wins := by
  decide +kernel

/-- 先发动旋风、再连锁公墓炸弹：公墓炸弹先结算，只数到 4 张；对手墓地没有卡的话公墓炸弹不能发动 -/
theorem puzzle133_rules :
    ((puzzle133 [acrobatMonkey, celticGuardian, potOfGreed, ookazi] 8000).run
      [.activate 0 (some (.spellTrap .opp 0)), .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.opp.grave.length)) = some (7600, 5) ∧
    (puzzle133 [] 8000).run [.activateSet 0 none] = none := by decide +kernel

/-! ## 残局 134：剑之女王

自己场上有里侧守备表示的剑之女王（900 攻。反转：对方场上的魔法·陷阱卡每张 500 伤害），手卡是旋风。
对手的魔法与陷阱区盖着落穴、强欲之壶和神圣防护罩 -反射镜力-。

先反转召唤剑之女王（3 张：1500；900 攻，落穴不能发动），再用旋风破坏反射镜力，然后直接攻击（900）：一共 2400。
先用旋风的话只有 1000 + 900；不用旋风的话攻击会被反射镜力挡下来。 -/

def puzzle134 (sts : List SetCard) (lp : Nat) : State :=
  State.setup { hand := [mysticalSpaceTyphoon], monsters := [princessOfTsurugi.toMonster .faceDown] }
    { lp, spellTraps := sts }

/-- 反转召唤剑之女王，旋风破坏神圣防护罩 -反射镜力-，直接攻击 -/
theorem puzzle134_line :
    (puzzle134 [trapHole.toSet, potOfGreed.toSet, mirrorForce.toSet] 2400).isLethal [.changePosition 0,
      .trigger 0 none, .pass, .pass, .activate 0 (some (.spellTrap .opp 2)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle134_wins : (puzzle134 [trapHole.toSet, potOfGreed.toSet, mirrorForce.toSet] 2400).Wins := by
  decide +kernel

theorem puzzle134_lp2401 : ¬ (puzzle134 [trapHole.toSet, potOfGreed.toSet, mirrorForce.toSet] 2401).Wins := by
  decide +kernel

/-- 先用旋风的话只数到 2 张；对手的魔法与陷阱区没有卡也发动（0 伤害）；表侧表示的场地魔法、灵摆区的卡也算 -/
theorem puzzle134_rules :
    ((puzzle134 [trapHole.toSet, potOfGreed.toSet, mirrorForce.toSet] 8000).run
      [.activate 0 (some (.spellTrap .opp 2)), .pass, .pass, .changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => s.opp.lp) = some 7000 ∧
    ((puzzle134 [] 8000).run [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.chain.length)) = some (8000, 0) ∧
    ((puzzle134 [yami.toFaceUp, fireOpalHead.toFaceUp] 8000).run [.changePosition 0, .trigger 0 none, .pass,
      .pass]).map (fun s => s.opp.lp) = some 7000 := by decide +kernel

/-! ## 残局 135：死亡兔

自己场上有里侧守备表示的死亡兔（1000 攻。反转：衍生物以外的自己场上表侧表示的通常怪兽每只 1000 伤害），
手卡是基因狼人（2000 攻）和动态密码（特殊召唤 1 只安全令牌衍生物，衍生物都是通常怪兽）。对手场上没有卡。

先通常召唤基因狼人，再反转召唤死亡兔（1000），两只都直接攻击（3000）：一共 4000。先反转召唤的话数不到通常怪兽；
动态密码的衍生物不算。 -/

def puzzle135 (lp : Nat) : State :=
  State.setup { hand := [geneWarpedWarwolf, oneTimePasscode], monsters := [creepyConey.toMonster .faceDown] } { lp }

/-- 通常召唤基因狼人，反转召唤死亡兔，两只都直接攻击 -/
theorem puzzle135_line :
    (puzzle135 4000).isLethal [.summon 0 [], .pass, .pass, .changePosition 0, .trigger 0 none, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle135_wins : (puzzle135 4000).Wins := by decide +kernel

theorem puzzle135_lp4001 : ¬ (puzzle135 4001).Wins := by decide +kernel

/-- 安全令牌衍生物（通常怪兽）不算；盖放的基因狼人（里侧表示）不算；一只都没有也发动（0 伤害） -/
theorem puzzle135_rules :
    ((puzzle135 8000).run [.summon 0 [], .pass, .pass, .activate 0 none, .pass, .pass, .changePosition 0,
      .trigger 0 none, .pass, .pass]).map (fun s => (s.opp.lp, s.me.monsters.length)) = some (7000, 3) ∧
    ((puzzle135 8000).run [.set 0 [], .changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.chain.length)) = some (8000, 0) := by decide

/-! ## 残局 136：新空间侠·天空蜂鸟和洗脑

自己基本分只有 100。自己场上有新空间侠·天空蜂鸟（800 攻。1 回合 1 次：对方的手卡每张回复 500），
魔法与陷阱区盖着圣精灵的祝福（场上的怪兽每只回复 300），手卡是洗脑（支付 800 基本分，得到对方 1 只表侧表示怪兽的控制权）。
对手手卡 1 张，场上有青眼白龙（3000 攻）。

天空蜂鸟回复 500、圣精灵的祝福回复 600，才付得起洗脑的 800；拿过青眼白龙，两只都直接攻击：3800。 -/

def puzzle136 (oppHand : List Card) (lp : Nat) : State :=
  State.setup
    { lp := 100, hand := [brainControl], monsters := [neoSpacianAirHummingbird.toMonster],
      spellTraps := [giftOfTheMysticalElf.toSet] }
    { lp, hand := oppHand, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 天空蜂鸟和圣精灵的祝福回复基本分，洗脑拿过青眼白龙，两只都直接攻击 -/
theorem puzzle136_line :
    (puzzle136 [ookazi] 3800).isLethal [.ignite 0 [] none, .pass, .pass, .activateSet 0 none, .pass, .pass,
      .activate 0 (some (.take .opp 0 .main)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle136_wins : (puzzle136 [ookazi] 3800).Wins := by decide +kernel

theorem puzzle136_lp3801 : ¬ (puzzle136 [ookazi] 3801).Wins := by decide +kernel

/-- 基本分不够 800 不能发动洗脑（只用天空蜂鸟回复到 600 也不行）；天空蜂鸟 1 回合 1 次；
对手没有手卡的话天空蜂鸟不能发动；两个效果之后自己基本分是 1200 -/
theorem puzzle136_rules :
    (puzzle136 [ookazi] 8000).run [.activate 0 (some (.take .opp 0 .main))] = none ∧
    (puzzle136 [ookazi] 8000).run [.ignite 0 [] none, .pass, .pass, .activate 0 (some (.take .opp 0 .main))] = none ∧
    (puzzle136 [ookazi] 8000).run [.ignite 0 [] none, .pass, .pass, .ignite 0 [] none] = none ∧
    (puzzle136 [] 8000).run [.ignite 0 [] none] = none ∧
    ((puzzle136 [ookazi] 8000).run [.ignite 0 [] none, .pass, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => s.me.lp) = some 1200 := by decide

/-! ## 残局 137：内置式机枪、自业自得和死亡树熊

自己场上有里侧守备表示的死亡树熊（反转：对方的手卡每张 400 伤害），魔法与陷阱区盖着内置式机枪
（对方的手卡和场上的卡每张 200 伤害）和自业自得（对方场上的怪兽每只 500 伤害）。
对手手卡 2 张，场上有青眼白龙和里侧守备表示的杂技猴，魔法与陷阱区盖着强欲之壶。

三个效果都发动：800 + 1000 + 1000 = 2800（死亡树熊打不过青眼白龙，也打不穿杂技猴的守备力）。 -/

def puzzle137 (oppHand : List Card) (oppMonsters : List Monster) (lp : Nat) : State :=
  State.setup
    { monsters := [desKoala.toMonster .faceDown], spellTraps := [secretBarrel.toSet, justDesserts.toSet] }
    { lp, hand := oppHand, monsters := oppMonsters, spellTraps := [potOfGreed.toSet] }

/-- 反转召唤死亡树熊，发动内置式机枪和自业自得 -/
theorem puzzle137_line :
    (puzzle137 [ookazi, hinotama] [blueEyesWhiteDragon.toMonster, acrobatMonkey.toMonster .faceDown] 2800).isLethal
      [.changePosition 0, .trigger 0 none, .pass, .pass, .activateSet 0 none, .pass, .pass, .activateSet 0 none,
        .pass, .pass] = true := by decide

theorem puzzle137_wins :
    (puzzle137 [ookazi, hinotama] [blueEyesWhiteDragon.toMonster, acrobatMonkey.toMonster .faceDown] 2800).Wins := by
  decide +kernel

theorem puzzle137_lp2801 :
    ¬ (puzzle137 [ookazi, hinotama] [blueEyesWhiteDragon.toMonster, acrobatMonkey.toMonster .faceDown] 2801).Wins := by
  decide +kernel

/-- 对手没有手卡的话死亡树熊也发动（0 伤害）；对手场上没有怪兽的话自业自得不能发动，内置式机枪可以（手卡 2 张、
强欲之壶 1 张：600） -/
theorem puzzle137_rules :
    ((puzzle137 [] [blueEyesWhiteDragon.toMonster] 8000).run [.changePosition 0, .trigger 0 none, .pass,
      .pass]).map (fun s => (s.opp.lp, s.chain.length)) = some (8000, 0) ∧
    (puzzle137 [ookazi, hinotama] [] 8000).run [.activateSet 1 none] = none ∧
    ((puzzle137 [ookazi, hinotama] [] 8000).run [.activateSet 0 none, .pass, .pass]).map (fun s => s.opp.lp) =
      some 7400 := by decide

/-! ## 残局 138：太阳射线

自己场上有元素英雄 电光侠（光属性，1600 攻），魔法与陷阱区盖着太阳射线（自己场上表侧表示的光属性怪兽每只 600 伤害），
手卡是机界骑士 亚伯拉姆（光属性，2000 攻）。对手场上没有卡。

先通常召唤亚伯拉姆，再发动太阳射线（1200），两只都直接攻击（3600）：一共 4800。
先发动太阳射线、或者把亚伯拉姆盖放的话只数到 1 只。 -/

def puzzle138 (extra : List SetCard) (banished : List Card) (lp : Nat) : State :=
  State.setup
    { hand := [mekkKnightAvram], monsters := [elementalHEROSparkman.toMonster], spellTraps := solarRay.toSet :: extra }
    { lp, banished }

/-- 通常召唤机界骑士 亚伯拉姆，发动太阳射线，两只都直接攻击 -/
theorem puzzle138_line :
    (puzzle138 [] [] 4800).isLethal [.summon 0 [], .pass, .pass, .activateSet 0 none, .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle138_wins : (puzzle138 [] [] 4800).Wins := by decide +kernel

theorem puzzle138_lp4801 : ¬ (puzzle138 [] [] 4801).Wins := by decide +kernel

/-- 盖放的亚伯拉姆不算（600）；D.D.炸药：对方除外的卡每张 300（3 张：900），对方没有除外的卡的话不能发动；
元素充能只数「元素英雄」（电光侠），念力治愈只数念动力族（亚伯拉姆），各回复 1000 -/
theorem puzzle138_rules :
    ((puzzle138 [] [] 8000).run [.set 0 [], .activateSet 0 none, .pass, .pass]).map
      (fun s => s.opp.lp) = some 7400 ∧
    ((puzzle138 [dDDynamite.toSet] [acrobatMonkey, celticGuardian, ookazi] 8000).run [.activateSet 1 none, .pass,
      .pass]).map (fun s => s.opp.lp) = some 7100 ∧
    (puzzle138 [dDDynamite.toSet] [] 8000).run [.activateSet 1 none] = none ∧
    ((puzzle138 [elementalRecharge.toSet, psychicRejuvenation.toSet] [] 8000).run [.summon 0 [], .pass, .pass,
      .activateSet 1 none, .pass, .pass, .activateSet 1 none, .pass, .pass]).map (fun s => s.me.lp) = some 10000 := by
  decide

/-! # 第四十三部分：给与对方战斗伤害时

「这张卡给与对方战斗伤害时」的诱发效果（`TrigWhen.battleDamage`）：假面魔道士、天空骑士 珀耳修斯（自己抽 1 张）、
电气眼镜王蛇（直接攻击给与伤害时，从卡组把 1 只「电气」怪兽加入手卡）、古代鲨 超巨齿鲨（可以破坏对方 1 只怪兽）、
恶魔烹调师（对方抽 2 张）、炎狱恶魔（自己墓地的炎族怪兽每只 200 伤害）。和 ygopro 一样：

* 只在基本分真的减少了的时候诱发（`State.hurtBy`）：栗子球、和睦的使者挡住的话不诱发；
* 攻击的怪兽战斗伤害（攻击表示的怪兽之间、贯穿、直接攻击）是攻击的怪兽给与的；被攻击的怪兽攻击力（守备力）更高、
  攻击的一方受到的伤害是被攻击的怪兽给与的，对方的守备表示的假面魔道士也会诱发；
* 脚本的条件 `ep~=tp`：受到伤害的是对方；电气眼镜王蛇还要 `Duel.GetAttackTarget()==nil`（直接攻击）；
* 古代鲨 超巨齿鲨是选发效果（`EFFECT_TYPE_TRIGGER_O`），其余是必发效果；炎狱恶魔在结算时数墓地，一只都没有也发动。

同一回合里还收录了陷阱卡魔力爆发（「自己手卡 0 张的时候才能发动」，`Card.ifNoHand`；自己墓地的魔法卡每张 200 伤害）。 -/

/-! ## 残局 139：天空骑士 珀耳修斯和假面魔道士

自己场上有天空骑士 珀耳修斯（1900 攻，贯穿）和假面魔道士（900 攻），卡组是昼夜的大火灾（800 伤害）和火球（500 伤害），
手卡没有卡。对手场上有里侧守备表示的精灵剑士（1200 守）。

珀耳修斯攻击精灵剑士（贯穿 700），抽到昼夜的大火灾；假面魔道士直接攻击（900），抽到火球；主要阶段 2 发动这两张：
一共 2900。假面魔道士先攻击精灵剑士的话，自己受到 300 反弹伤害，什么都不诱发。 -/

def puzzle139 (deck : List Card) (lp : Nat) : State :=
  State.setup { deck, monsters := [airknightParshath.toMonster, maskedSorcerer.toMonster] }
    { lp, monsters := [celticGuardian.toMonster .faceDown] }

/-- 珀耳修斯攻击精灵剑士、抽 1 张，假面魔道士直接攻击、抽 1 张；主要阶段 2 发动昼夜的大火灾和火球 -/
theorem puzzle139_line :
    (puzzle139 [ookazi, hinotama] 2900).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass, .trigger 0 none, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
      .toMain2, .activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass] = true := by decide

theorem puzzle139_wins : (puzzle139 [ookazi, hinotama] 2900).Wins := by decide +kernel

theorem puzzle139_lp2901 : ¬ (puzzle139 [ookazi, hinotama] 2901).Wins := by decide +kernel

/-- 珀耳修斯的效果是必发效果（不能放弃），结算之后抽到昼夜的大火灾；假面魔道士攻击精灵剑士：自己受到 300 伤害，不诱发。
攻击守备力 3000 的青眼白龙：没有战斗伤害，不诱发。对手用栗子球挡住假面魔道士的直接攻击：不诱发。
杂技猴攻击对手守备表示的假面魔道士（1400 守）：自己受到 400 反弹伤害，诱发的是对手的假面魔道士 -/
theorem puzzle139_rules :
    ((puzzle139 [ookazi, hinotama] 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass]).map (fun s => (s.pending.map Pend.name, (s.step .pass).isSome, s.opp.lp)) =
      some (["天空骑士 珀耳修斯"], false, 7300) ∧
    ((puzzle139 [ookazi, hinotama] 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass, .trigger 0 none, .pass, .pass]).map (fun s => s.me.hand.map Card.name) = some ["昼夜的大火灾"] ∧
    ((puzzle139 [ookazi, hinotama] 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass,
      .pass]).map (fun s => (s.me.lp, s.opp.lp, s.pending.length)) = some (7700, 8000, 0) ∧
    ((State.setup { deck := [ookazi], monsters := [airknightParshath.toMonster] }
      { monsters := [blueEyesWhiteDragon.toMonster .defense] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp, s.pending.length)) = some (7400, 8000, 0) ∧
    ((State.setup { deck := [ookazi], monsters := [maskedSorcerer.toMonster] } { hand := [kuriboh] }).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .activate 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.pending.length, s.me.hand.length)) = some (8000, 0, 0) ∧
    ((State.setup { monsters := [acrobatMonkey.toMonster] }
      { deck := [ookazi], monsters := [maskedSorcerer.toMonster .defense] }).run [.toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass]).map (fun s => (s.me.lp, s.pending.map Pend.name)) =
      some (7600, ["假面魔道士"]) := by decide

/-! ## 残局 140：电气眼镜王蛇和加农炮兵

自己场上有电气眼镜王蛇（1000 攻，可以直接攻击）和加农炮兵（1400 攻。解放自己 1 只怪兽：给与对方 500 伤害），
都不是这回合召唤的，这回合还没有通常召唤，手卡没有卡；卡组是豌豆战士和电气小子（「电气」怪兽）。
对手场上有青眼白龙（3000 攻）。

电气眼镜王蛇直接攻击（1000），效果把电气小子加入手卡；主要阶段 2 通常召唤电气小子，加农炮兵解放电气小子、
电气眼镜王蛇和自己（1500）：一共 2500。卡组里没有「电气」怪兽的话只有 2000。 -/

def puzzle140 (deck : List Card) (lp : Nat) : State :=
  State.setup { deck, monsters := [wattcobra.toMonster, cannonSoldier.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 电气眼镜王蛇直接攻击，效果把电气小子（卡组第 1 张）加入手卡；主要阶段 2 通常召唤电气小子，
加农炮兵（第 1 只）解放电气小子（第 2 只）、电气眼镜王蛇（第 0 只），最后解放自己 -/
theorem puzzle140_line :
    (puzzle140 [beanSoldier, wattkid] 2500).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false)), .toMain2, .summon 0 [], .pass, .pass,
      .ignite 1 [2] none, .pass, .pass, .ignite 1 [0] none, .pass, .pass, .ignite 0 [0] none, .pass, .pass] = true := by
  decide

theorem puzzle140_wins : (puzzle140 [beanSoldier, wattkid] 2500).Wins := by decide +kernel

theorem puzzle140_lp2501 : ¬ (puzzle140 [beanSoldier, wattkid] 2501).Wins := by decide +kernel

/-- 卡组里没有「电气」怪兽的话只有 2000 -/
theorem puzzle140_noWatt : (puzzle140 [beanSoldier] 2000).Wins ∧ ¬ (puzzle140 [beanSoldier] 2001).Wins := by
  decide +kernel

/-- 效果是必发效果；结算时只能选「电气」怪兽（豌豆战士不是）。攻击怪兽（栗子球，300 攻）给与的战斗伤害不诱发 -/
theorem puzzle140_rules :
    ((puzzle140 [beanSoldier, wattkid] 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass]).map (fun s => (s.pending.map Pend.name, (s.step .pass).isSome)) = some (["电气眼镜王蛇"], false) ∧
    ((puzzle140 [beanSoldier, wattkid] 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => [0, 1].map fun i => (s.step (.choose (some (.deck i false)))).isSome) = some [false, true] ∧
    ((State.setup { deck := [wattkid], monsters := [wattcobra.toMonster] } { monsters := [kuriboh.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.opp.lp, s.pending.length, s.opp.monsters.length)) = some (7300, 0, 0) := by decide

/-! ## 残局 141：古代鲨 超巨齿鲨

自己场上有古代鲨 超巨齿鲨（2900 攻）和基因狼人（2000 攻）。对手场上有攻击表示的杂技猴（1000 攻）和青眼白龙（3000 攻）。

超巨齿鲨攻击杂技猴（1900），效果破坏青眼白龙；基因狼人直接攻击（2000）：一共 3900。 -/

def puzzle141 (lp : Nat) : State :=
  State.setup { monsters := [hyperAncientSharkMegalodon.toMonster, geneWarpedWarwolf.toMonster] }
    { lp, monsters := [acrobatMonkey.toMonster, blueEyesWhiteDragon.toMonster] }

/-- 超巨齿鲨攻击杂技猴，效果以青眼白龙（杂技猴离场之后是对手的第 0 只）为对象破坏；基因狼人直接攻击 -/
theorem puzzle141_line :
    (puzzle141 3900).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle141_wins : (puzzle141 3900).Wins := by decide +kernel

theorem puzzle141_lp3901 : ¬ (puzzle141 3901).Wins := by decide +kernel

/-- 选发效果（可以不发动）；不能以自己的怪兽为对象；里侧表示的怪兽也可以破坏 -/
theorem puzzle141_rules :
    ((puzzle141 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map Pend.name, (s.step .pass).isSome, s.opp.lp)) =
      some (["古代鲨 超巨齿鲨"], true, 6100) ∧
    (puzzle141 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 (some (.monster .mine 0))] = none ∧
    ((State.setup { monsters := [hyperAncientSharkMegalodon.toMonster] }
      { monsters := [acrobatMonkey.toMonster, celticGuardian.toMonster .faceDown] }).run [.toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => s.opp.grave.map Card.name) = some ["杂技猴", "精灵剑士"] := by decide

/-! ## 残局 142：恶魔烹调师和革命

自己场上有恶魔烹调师（1800 攻。给与对方战斗伤害时，对方抽 2 张）和基因狼人（2000 攻），手卡是革命
（对方的手卡每张 200 伤害）。对手没有手卡，卡组是栗子球和杂技猴，场上没有卡。

先让基因狼人直接攻击（2000），再让恶魔烹调师直接攻击（1800），对手抽到栗子球和杂技猴；主要阶段 2 发动革命（400）：
一共 4200。恶魔烹调师先攻击的话，对手抽到的栗子球会挡住基因狼人，革命也只数到 1 张：一共 2000。 -/

def puzzle142 (oppDeck : List Card) (lp : Nat) : State :=
  State.setup { hand := [restructerRevolution], monsters := [theBistroButcher.toMonster, geneWarpedWarwolf.toMonster] }
    { lp, deck := oppDeck }

/-- 基因狼人先直接攻击，恶魔烹调师再直接攻击（效果：对手抽 2 张）；主要阶段 2 发动革命 -/
theorem puzzle142_line :
    (puzzle142 [kuriboh, acrobatMonkey] 4200).isLethal [.toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .toMain2, .activate 0 none,
      .pass, .pass] = true := by decide

theorem puzzle142_wins : (puzzle142 [kuriboh, acrobatMonkey] 4200).Wins := by decide +kernel

theorem puzzle142_lp4201 : ¬ (puzzle142 [kuriboh, acrobatMonkey] 4201).Wins := by decide +kernel

/-- 对手没有手卡的话革命不能发动。恶魔烹调师先攻击：对手抽到栗子球和杂技猴，用栗子球挡住基因狼人，
革命只有 200（对手剩 6000）。效果是必发效果 -/
theorem puzzle142_rules :
    (puzzle142 [kuriboh, acrobatMonkey] 8000).run [.activate 0 none] = none ∧
    ((puzzle142 [kuriboh, acrobatMonkey] 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass]).map (fun s => (s.pending.map Pend.name, (s.step .pass).isSome)) = some (["恶魔烹调师"], false) ∧
    ((puzzle142 [kuriboh, acrobatMonkey] 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .trigger 0 none, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .activate 0 none, .pass, .pass,
      .toMain2, .activate 0 none, .pass, .pass]).map (fun s => (s.opp.hand.map Card.name, s.opp.lp)) =
      some (["杂技猴"], 6000) := by decide

/-! ## 残局 143：炎狱恶魔和魔力爆发

自己场上有炎狱恶魔（2100 攻。给与对方战斗伤害时，自己墓地的炎族怪兽每只 200 伤害），魔法与陷阱区盖着魔力爆发
（自己手卡 0 张的时候才能发动：自己墓地的魔法卡每张 200 伤害），手卡是昼夜的大火灾。
自己墓地有燃烧士兵、强欲之壶和炎之剑豪（都是炎族）。对手场上没有卡。

先发动昼夜的大火灾（800），手卡没有了，墓地的魔法卡变成 2 张：魔力爆发 400；炎狱恶魔直接攻击（2100），效果 400：
一共 3700。手卡还有昼夜的大火灾的时候魔力爆发不能发动。 -/

def puzzle143 (hand grave : List Card) (lp : Nat) : State :=
  State.setup { hand, grave, monsters := [flamvellFiend.toMonster], spellTraps := [magicalExplosion.toSet] } { lp }

/-- 发动昼夜的大火灾，再发动魔力爆发；炎狱恶魔直接攻击，效果给与伤害 -/
theorem puzzle143_line :
    (puzzle143 [ookazi] [darkfireSoldier1, potOfGreed, darkfireSoldier2] 3700).isLethal [.activate 0 none, .pass,
      .pass, .activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass] = true := by decide

theorem puzzle143_wins : (puzzle143 [ookazi] [darkfireSoldier1, potOfGreed, darkfireSoldier2] 3700).Wins := by
  decide +kernel

theorem puzzle143_lp3701 : ¬ (puzzle143 [ookazi] [darkfireSoldier1, potOfGreed, darkfireSoldier2] 3701).Wins := by
  decide +kernel

/-- 有手卡的时候、墓地没有魔法卡的时候魔力爆发不能发动；炎狱恶魔的效果是必发效果，墓地没有炎族怪兽也发动（0 伤害） -/
theorem puzzle143_rules :
    (puzzle143 [ookazi] [darkfireSoldier1, potOfGreed, darkfireSoldier2] 8000).run [.activateSet 0 none] = none ∧
    (puzzle143 [] [darkfireSoldier1, darkfireSoldier2] 8000).run [.activateSet 0 none] = none ∧
    ((puzzle143 [] [darkfireSoldier1, potOfGreed, darkfireSoldier2] 8000).run [.toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass]).map (fun s => (s.pending.map Pend.name, (s.step .pass).isSome)) =
      some (["炎狱恶魔"], false) ∧
    ((puzzle143 [] [potOfGreed] 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass]).map (fun s => (s.opp.lp, s.chain.length)) = some (5900, 0) := by decide

/-! # 第四十四部分：召唤·特殊召唤成功时

「这张卡特殊召唤成功时」（`TrigWhen.spSummoned false false`）、「这张卡通常召唤·特殊召唤成功时」
（`.spSummoned true false`）、「这张卡召唤·反转召唤·特殊召唤成功时」（`.spSummoned true true`）的诱发效果。
和 ygopro 一样（脚本登记的是 `EVENT_SPSUMMON_SUCCESS`，还有 `EVENT_SUMMON_SUCCESS`、`EVENT_FLIP_SUMMON_SUCCESS`）：

* 规则上的特殊召唤（灵摆召唤、额外卡组的召唤、召唤规则的特殊召唤）在召唤成功时诱发；效果的特殊召唤
  （死者苏生、光子引导、怪兽的效果从手卡·卡组·墓地特殊召唤、融合召唤、仪式召唤）在那一环结算时诱发；
* 「……时，可以……」的选发效果（`EFFECT_TYPE_TRIGGER_O`，没有 `EFFECT_FLAG_DELAY`）在连锁 2 以上被特殊召唤、
  之后还有别的环要结算的话，**错过时点**；「……的场合，可以……」（有 `EFFECT_FLAG_DELAY`）和必发效果不会；
* 只写了「特殊召唤」的圣鸟 仙鹤、破晓者通常召唤的时候不诱发。

收录的卡：圣鸟 仙鹤、虹蜥（抽 1 张，必发）、守墓的咒术师（500 伤害，必发）、星因士 左旗一（可以给与 1000 伤害）；
绿色·红色·黄色零件、嗅探龙、次世代鼓风人、星圣·氐宿四、遗式深渊鲛、调试瓢虫女郎、星因士 天津四（从卡组检索）；
破晓者、机关傀儡-小矮蛋、星因士 织女一、控件小子（从手卡特殊召唤）；念力帝皇（自己墓地的念动力族怪兽每只回复 500，
必发）；石像怪道化师（改变场上 1 只表侧表示怪兽的表示形式，必发）。 -/

/-! ## 残局 144：星因士 织女一和星因士 左旗一

手卡是星因士 织女一（1200 攻。召唤·反转召唤·特殊召唤的场合，可以从手卡把织女一以外的 1 只「星因士」怪兽
特殊召唤）和 2 只星因士 左旗一（1400 攻。召唤·反转召唤·特殊召唤的场合，可以给与对方 1000 伤害）。
这两张卡的效果都是「这个卡名的效果 1 回合只能使用 1 次」。双方场上都没有卡。

通常召唤织女一，效果特殊召唤左旗一，左旗一的效果 1000；两只直接攻击（2600）：一共 3600。
通常召唤左旗一的话只有 2400；另一只左旗一出来也不能再给与伤害。 -/

def puzzle144 (lp : Nat) : State :=
  State.setup { hand := [satellarknightVega, satellarknightAlsahm, satellarknightAlsahm] } { lp }

/-- 通常召唤织女一，效果特殊召唤手卡的第 0 张（左旗一），左旗一的效果给与 1000；两只直接攻击 -/
theorem puzzle144_line :
    (puzzle144 3600).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.hand 0 false)),
      .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle144_wins : (puzzle144 3600).Wins := by decide +kernel

theorem puzzle144_lp3601 : ¬ (puzzle144 3601).Wins := by decide +kernel

/-- 织女一的效果是选发效果（可以不发动），「……的场合」不会错过时点；效果特殊召唤的左旗一诱发；
通常召唤的左旗一也诱发。左旗一的效果 1 回合只能使用 1 次：再用死者苏生特殊召唤墓地的左旗一，诱发了也不能发动。
反转召唤的左旗一也诱发 -/
theorem puzzle144_rules :
    ((puzzle144 8000).run [.summon 0 []]).map
      (fun s => (s.pending.map Pend.name, (s.step .pass).isSome, s.pending.map Pend.canMiss)) =
      some (["星因士 织女一"], true, [false]) ∧
    ((puzzle144 8000).run [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.hand 0 false))]).map
      (fun s => (s.pending.map Pend.name, s.pending.map Pend.canMiss, s.me.monsters.map Monster.name)) =
      some (["星因士 左旗一"], [false], ["星因士 织女一", "星因士 左旗一"]) ∧
    ((puzzle144 8000).run [.summon 1 [], .trigger 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.hand.map Card.name)) = some (7000, ["星因士 织女一", "星因士 左旗一"]) ∧
    ((State.setup { hand := [satellarknightVega, satellarknightAlsahm, monsterReborn],
                    grave := [satellarknightAlsahm] } {}).run [.summon 0 [], .trigger 0 none, .pass, .pass,
      .choose (some (.hand 0 false)), .trigger 0 none, .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass,
      .pass]).map (fun s => (s.pending.map Pend.name, s.opp.lp, (s.step .pass).isSome)) =
      some (["星因士 左旗一"], 7000, true) ∧
    (State.setup { hand := [satellarknightVega, satellarknightAlsahm, monsterReborn],
                   grave := [satellarknightAlsahm] } {}).run [.summon 0 [], .trigger 0 none, .pass, .pass,
      .choose (some (.hand 0 false)), .trigger 0 none, .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass,
      .pass, .trigger 0 none] = none ∧
    ((State.setup { monsters := [satellarknightAlsahm.toMonster .faceDown] } {}).run [.changePosition 0]).map
      (fun s => s.pending.map Pend.name) = some ["星因士 左旗一"] := by decide

/-! ## 残局 145：光子引导和破晓者

自己的魔法与陷阱区盖着光子引导（速攻魔法：从手卡把 1 只 4 星以下的光属性怪兽攻击表示特殊召唤），
手卡是 2 只破晓者（光属性，4 星，1700 攻。特殊召唤成功时，可以从手卡把 1 只「破晓者」特殊召唤）和死者苏生，
墓地里有青眼白龙（3000 攻）。这回合已经通常召唤过了。对手场上没有卡。

发动光子引导，特殊召唤破晓者，效果再特殊召唤另一只；死者苏生青眼白龙：1700 + 1700 + 3000 = 6400。
先发动死者苏生、再连锁光子引导的话：破晓者在连锁 2 特殊召唤，之后连锁 1 还要结算，「……时，可以……」的效果
**错过时点**，另一只破晓者出不来：只有 4700。 -/

def puzzle145 (lp : Nat) : State :=
  State.setup { hand := [daybreaker, daybreaker, monsterReborn], grave := [blueEyesWhiteDragon],
                spellTraps := [photonLead.toSet], normalSummoned := true } { lp }

/-- 发动光子引导，特殊召唤手卡的第 0 张（破晓者），效果再特殊召唤手卡的第 0 张（另一只）；
它的效果没有能特殊召唤的卡，不发动（双方再各让过一次）；死者苏生墓地的第 0 张（青眼白龙），三只直接攻击 -/
theorem puzzle145_line :
    (puzzle145 6400).isLethal [.activateSet 0 none, .pass, .pass, .choose (some (.hand 0 false)), .trigger 0 none,
      .pass, .pass, .choose (some (.hand 0 false)), .pass, .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle145_wins : (puzzle145 6400).Wins := by decide +kernel

theorem puzzle145_lp6401 : ¬ (puzzle145 6401).Wins := by decide +kernel

/-- 光子引导特殊召唤的破晓者诱发（「……时，可以……」：会错过时点）。死者苏生（连锁 1）连锁光子引导（连锁 2）：
光子引导特殊召唤的破晓者错过时点，诱发的效果没有了，不能发动；死者苏生把青眼白龙特殊召唤，另一只破晓者留在手卡。
通常召唤的破晓者不诱发 -/
theorem puzzle145_rules :
    ((puzzle145 8000).run [.activateSet 0 none, .pass, .pass, .choose (some (.hand 0 false))]).map
      (fun s => (s.pending.map Pend.name, s.pending.map Pend.canMiss)) = some (["破晓者"], [true]) ∧
    ((puzzle145 8000).run [.activate 2 (some (.grave .mine 0)), .pass, .activateSet 0 none, .pass, .pass,
      .choose (some (.hand 0 false))]).map
      (fun s => (s.pending.map Pend.name, s.me.monsters.map Monster.name, s.me.hand.map Card.name)) =
      some ([], ["破晓者", "青眼白龙"], ["破晓者"]) ∧
    (puzzle145 8000).run [.activate 2 (some (.grave .mine 0)), .pass, .activateSet 0 none, .pass, .pass,
      .choose (some (.hand 0 false)), .trigger 0 none] = none ∧
    ((State.setup { hand := [daybreaker, daybreaker] } {}).run [.summon 0 []]).map
      (fun s => s.pending.map Pend.name) = some [] := by decide

/-! ## 残局 146：灵摆召唤圣鸟 仙鹤

自己的灵摆区是火蛋白石头龙头领（刻度 0）和迦楼加鲁之尸炼魔（刻度 9），手卡是圣鸟 仙鹤（4 星，1600 攻。
特殊召唤成功时，自己抽 1 张），卡组是昼夜的大火灾（800 伤害）。对手场上没有卡。

灵摆召唤圣鸟 仙鹤，抽到昼夜的大火灾，发动；圣鸟 仙鹤直接攻击：一共 2400。通常召唤的话不诱发：只有 1600。 -/

def puzzle146 (lp : Nat) : State :=
  State.setup { hand := [sacredCrane], deck := [ookazi],
                spellTraps := [fireOpalHead.toFaceUp, gallugalludTheEndlessEnigma.toFaceUp] } { lp }

/-- 灵摆召唤圣鸟 仙鹤，效果抽 1 张；发动昼夜的大火灾，直接攻击 -/
theorem puzzle146_line :
    (puzzle146 2400).isLethal [.pendulum [(0, false)] none, .trigger 0 none, .pass, .pass, .activate 0 none, .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle146_wins : (puzzle146 2400).Wins := by decide +kernel

theorem puzzle146_lp2401 : ¬ (puzzle146 2401).Wins := by decide +kernel

/-- 灵摆召唤（规则上的特殊召唤）成功时诱发，必发效果（不能不发动）；通常召唤的话不诱发 -/
theorem puzzle146_rules :
    ((puzzle146 8000).run [.pendulum [(0, false)] none]).map
      (fun s => (s.pending.map Pend.name, (s.step .pass).isSome, s.me.specials.map Special.how)) =
      some (["圣鸟 仙鹤"], false, [.pendulum false]) ∧
    ((puzzle146 8000).run [.summon 0 []]).map (fun s => (s.pending.map Pend.name, s.me.hand.length)) = some ([], 0) ∧
    (puzzle146 8000).run [.summon 0 [], .trigger 0 none] = none := by decide

/-! ## 残局 147：守墓的咒术师和石像怪道化师

自己场上有里侧守备表示的守墓的咒术师（800 攻。召唤·反转召唤·特殊召唤的场合，给与对方 500 伤害），
手卡是石像怪道化师（800 攻。召唤·反转召唤·特殊召唤时，以场上 1 只表侧表示怪兽为对象，改变它的表示形式；必发）。
对手场上有表侧守备表示的比特机灵（200 攻，2000 守）。

反转召唤守墓的咒术师（500）；通常召唤石像怪道化师，效果让比特机灵变成攻击表示；守墓的咒术师攻击比特机灵（600），
道化师直接攻击（800）：一共 1900。比特机灵还是守备表示的话一点战斗伤害都打不出：只有 500。 -/

def puzzle147 (lp : Nat) : State :=
  State.setup { hand := [ryuKishinClown], monsters := [gravekeepersCurse.toMonster .faceDown] }
    { lp, monsters := [bitron.toMonster .defense] }

/-- 反转召唤守墓的咒术师，效果 500；通常召唤石像怪道化师，效果以比特机灵为对象；咒术师攻击比特机灵，道化师直接攻击 -/
theorem puzzle147_line :
    (puzzle147 1900).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass, .summon 0 [],
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle147_wins : (puzzle147 1900).Wins := by decide +kernel

theorem puzzle147_lp1901 : ¬ (puzzle147 1901).Wins := by decide +kernel

/-- 两只的效果都是必发效果；道化师的效果要有对象，也可以以自己为对象（变成守备表示） -/
theorem puzzle147_rules :
    ((puzzle147 8000).run [.changePosition 0]).map (fun s => (s.pending.map Pend.name, (s.step .pass).isSome)) =
      some (["守墓的咒术师"], false) ∧
    (puzzle147 8000).run [.changePosition 0, .pass] = none ∧
    ((puzzle147 8000).run [.changePosition 0, .trigger 0 none, .pass, .pass, .summon 0 []]).map
      (fun s => (s.opp.lp, s.pending.map Pend.name, (s.step .pass).isSome, (s.step (.trigger 0 none)).isSome)) =
      some (7500, ["石像怪道化师"], false, false) ∧
    ((puzzle147 8000).run [.changePosition 0, .trigger 0 none, .pass, .pass, .summon 0 [],
      .trigger 0 (some (.monster .mine 1)), .pass, .pass]).map (fun s => s.me.monsters.map fun m => (m.name, m.pos)) =
      some [("守墓的咒术师", .attack), ("石像怪道化师", .defense)] := by decide

/-! # 第四十五部分：以自己墓地的怪兽为对象的诱发效果，守备表示特殊召唤

「这张卡召唤成功时，以自己墓地 1 只……怪兽为对象」加入手卡（`TrigEffect.recover`）或者特殊召唤（`TrigEffect.reborn`）
的诱发效果，和「以自己墓地 1 只怪兽为对象，守备表示特殊召唤」的魔法陷阱卡（`Effect.reborn own f true`）。
和 ygopro 一样（`EFFECT_TYPE_SINGLE+EFFECT_TYPE_TRIGGER_O`、`EVENT_SUMMON_SUCCESS`、`EFFECT_FLAG_CARD_TARGET`）：

* 发动时选对象，要满足效果的条件（系列、等级、属性、种族，「……以外」的卡名不能选）；没有对象就不能发动；
* 只在通常召唤成功时诱发：特殊召唤、反转召唤的时候不诱发；
* 「守备表示特殊召唤」（`POS_FACEUP_DEFENSE`）的怪兽这回合不能攻击，也不能改变表示形式；连接怪兽不能守备表示，选不到；
* 黑羽-极北之布利扎德「不能特殊召唤」（`EFFECT_SPSUMMON_CONDITION`）。

收录的卡：极星灵 暗精灵（加入手卡）；食恶餐刀鬼、天轮之葬送士、疾行机人 双球悠悠（特殊召唤）；遗式兽、黑羽-极北之布利扎德
（守备表示特殊召唤）；浮上、战线复归（守备表示特殊召唤的魔法、陷阱卡）。 -/

/-! ## 残局 148：黑羽-极北之布利扎德和大地之骑士 盖亚骑士

手卡是黑羽-极北之布利扎德（2 星调整，1300 攻。不能特殊召唤。召唤成功时，可以以自己墓地 1 只 4 星以下的「黑羽」怪兽为对象，
守备表示特殊召唤），墓地里有黑羽-黑枪之布拉斯特（4 星，1700 攻），额外卡组是大地之骑士 盖亚骑士（6 星同调，2600 攻。
调整＋调整以外的怪兽 1 只以上）。双方场上都没有卡。

通常召唤布利扎德，效果守备表示特殊召唤布拉斯特；两只同调召唤盖亚骑士，直接攻击：2600。
布拉斯特是守备表示，不能攻击，也不能改变表示形式：不同调的话只有 1300。 -/

def puzzle148 (lp : Nat) : State :=
  State.setup { hand := [blackwingBlizzardTheFarNorth], grave := [blackwingBoraTheSpear],
                extra := [gaiaKnightTheForceOfEarth] } { lp }

/-- 通常召唤布利扎德，效果以墓地的第 0 张（布拉斯特）为对象；同调召唤盖亚骑士，直接攻击 -/
theorem puzzle148_line :
    (puzzle148 2600).isLethal [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass,
      .extraSummon 0 [0, 1] false, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle148_wins : (puzzle148 2600).Wins := by decide +kernel

theorem puzzle148_lp2601 : ¬ (puzzle148 2601).Wins := by decide +kernel

/-- 布利扎德的效果是选发效果（可以不发动）；布拉斯特守备表示特殊召唤，不能改变表示形式；布利扎德不能用死者苏生特殊召唤；
反转召唤的话不诱发 -/
theorem puzzle148_rules :
    ((puzzle148 8000).run [.summon 0 []]).map (fun s => (s.pending.map Pend.name, (s.step .pass).isSome)) =
      some (["黑羽-极北之布利扎德"], true) ∧
    ((puzzle148 8000).run [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map fun m => (m.name, m.pos), (s.step (.changePosition 1)).isSome)) =
      some ([("黑羽-极北之布利扎德", .attack), ("黑羽-黑枪之布拉斯特", .defense)], false) ∧
    (State.setup { hand := [monsterReborn], grave := [blackwingBlizzardTheFarNorth] } {}).run
      [.activate 0 (some (.grave .mine 0))] = none ∧
    ((State.setup { monsters := [blackwingBlizzardTheFarNorth.toMonster .faceDown],
                    grave := [blackwingBoraTheSpear] } {}).run [.changePosition 0]).map
      (fun s => s.pending.map Pend.name) = some [] := by decide

/-! ## 残局 149：遗式兽和宝石骑士·珍珠

手卡是遗式兽（4 星，1500 攻。召唤成功时，可以以自己墓地 1 只 4 星以下的「遗式」怪兽为对象，表侧守备表示特殊召唤）和
疾行机人 双球悠悠（4 星，1400 攻。召唤成功时，可以以自己墓地 1 只 3 星以下的「疾行机人」怪兽为对象，特殊召唤），
墓地里有疾行机人 弹珠机卡丁车（4 星）和遗式术师·艾莉娅儿（4 星），额外卡组是宝石骑士·珍珠（4 阶超量，2600 攻。
4 星怪兽 × 2）。双方场上都没有卡。

通常召唤遗式兽，效果守备表示特殊召唤艾莉娅儿；两只超量召唤珍珠，直接攻击：2600。
双球悠悠的效果选不了 4 星的弹珠机卡丁车：通常召唤双球悠悠的话只有 1400。 -/

def puzzle149 (lp : Nat) : State :=
  State.setup { hand := [gishkiBeast, speedroidDoubleYoyo], grave := [speedroidPachingoKart, gishkiAriel],
                extra := [gemKnightPearl] } { lp }

/-- 通常召唤遗式兽，效果以墓地的第 1 张（艾莉娅儿）为对象；超量召唤珍珠，直接攻击 -/
theorem puzzle149_line :
    (puzzle149 2600).isLethal [.summon 0 [], .trigger 0 (some (.grave .mine 1)), .pass, .pass,
      .extraSummon 0 [0, 1] false, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle149_wins : (puzzle149 2600).Wins := by decide +kernel

theorem puzzle149_lp2601 : ¬ (puzzle149 2601).Wins := by decide +kernel

/-- 双球悠悠诱发了，但是选不了 4 星的弹珠机卡丁车，不能发动；遗式兽也选不了不是「遗式」的弹珠机卡丁车；
艾莉娅儿表侧守备表示特殊召唤；用死者苏生特殊召唤遗式兽的话不诱发 -/
theorem puzzle149_rules :
    ((puzzle149 8000).run [.summon 1 []]).map (fun s => (s.pending.map Pend.name, (s.step .pass).isSome)) =
      some (["疾行机人 双球悠悠"], true) ∧
    (puzzle149 8000).run [.summon 1 [], .trigger 0 (some (.grave .mine 0))] = none ∧
    (puzzle149 8000).run [.summon 0 [], .trigger 0 (some (.grave .mine 0))] = none ∧
    ((puzzle149 8000).run [.summon 0 [], .trigger 0 (some (.grave .mine 1)), .pass, .pass]).map
      (fun s => s.me.monsters.map fun m => (m.name, m.pos)) =
      some [("遗式兽", .attack), ("遗式术师·艾莉娅儿", .defense)] ∧
    ((State.setup { hand := [monsterReborn], grave := [gishkiBeast, gishkiAriel] } {}).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.pending.map Pend.name)) = some (["遗式兽"], []) := by decide

/-! ## 残局 150：战线复归和死者苏生

自己的魔法与陷阱区盖着战线复归（通常陷阱：以自己墓地 1 只怪兽为对象，守备表示特殊召唤），手卡是死者苏生，
墓地里有正规召唤过的电影之骑士 盖亚剑士（连接 3，2600 攻）和星因士 左旗一（1400 攻。召唤·反转召唤·特殊召唤的场合，
可以给与对方 1000 伤害）。双方场上都没有怪兽。

死者苏生特殊召唤盖亚剑士，战线复归守备表示特殊召唤左旗一（1000）；盖亚剑士直接攻击（2600）：一共 3600。
连接怪兽不能守备表示，战线复归选不了盖亚剑士：死者苏生用在左旗一身上的话只有 2400。 -/

def puzzle150 (lp : Nat) : State :=
  State.setup { hand := [monsterReborn], grave := [{ gaiaSaberTheLightningShadow with proper := true },
                satellarknightAlsahm], spellTraps := [backToTheFront.toSet] } { lp }

/-- 死者苏生墓地的第 0 张（盖亚剑士，放在中间一格）；战线复归墓地的第 0 张（左旗一），左旗一的效果给与 1000；
盖亚剑士直接攻击 -/
theorem puzzle150_line :
    (puzzle150 3600).isLethal [.activate 0 (some (.grave .mine 0 (.col 2))), .pass, .pass,
      .activateSet 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle150_wins : (puzzle150 3600).Wins := by decide +kernel

theorem puzzle150_lp3601 : ¬ (puzzle150 3601).Wins := by decide +kernel

/-- 战线复归选不了连接怪兽；守备表示特殊召唤的左旗一诱发；死者苏生的话是攻击表示 -/
theorem puzzle150_rules :
    (puzzle150 8000).run [.activateSet 0 (some (.grave .mine 0 (.col 2)))] = none ∧
    ((puzzle150 8000).run [.activateSet 0 (some (.grave .mine 1)), .pass, .pass]).map
      (fun s => (s.me.monsters.map fun m => (m.name, m.pos), s.pending.map Pend.name)) =
      some ([("星因士 左旗一", .defense)], ["星因士 左旗一"]) ∧
    ((puzzle150 8000).run [.activate 0 (some (.grave .mine 1)), .pass, .pass]).map
      (fun s => s.me.monsters.map fun m => (m.name, m.pos)) = some [("星因士 左旗一", .attack)] := by decide

/-! ## 残局 151：浮上和食恶餐刀鬼

手卡是食恶餐刀鬼（2 星，600 攻。召唤成功时，可以以自己墓地「食恶餐刀鬼」以外的 1 只「食恶」怪兽为对象，特殊召唤）
和浮上（通常魔法：以自己墓地 1 只 3 星以下的鱼族·海龙族·水族怪兽为对象，守备表示特殊召唤），墓地里有另一只食恶餐刀鬼和
海皇的长枪兵（2 星海龙族，1400 攻），额外卡组是 LAN喙嘴龙（连接 2，1200 攻。怪兽 2 只）。双方场上都没有卡。

通常召唤食恶餐刀鬼（效果选不了另一只食恶餐刀鬼，不能发动），浮上守备表示特殊召唤海皇的长枪兵；两只连接召唤 LAN喙嘴龙，
直接攻击：1200。长枪兵是守备表示，不能攻击：不连接召唤的话只有 600。 -/

def puzzle151 (lp : Nat) : State :=
  State.setup { hand := [malicevorousKnife, surface], grave := [malicevorousKnife, atlanteanPikeman],
                extra := [lANphorhynchus] } { lp }

/-- 通常召唤食恶餐刀鬼，效果不发动（双方再各让过一次）；浮上以墓地的第 1 张（海皇的长枪兵）为对象；
连接召唤 LAN喙嘴龙（放在左边的额外怪兽区），直接攻击 -/
theorem puzzle151_line :
    (puzzle151 1200).isLethal [.summon 0 [], .pass, .pass, .pass, .activate 0 (some (.grave .mine 1)), .pass, .pass,
      .extraSummon 0 [0, 1] false (.emz false), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide

theorem puzzle151_wins : (puzzle151 1200).Wins := by decide +kernel

theorem puzzle151_lp1201 : ¬ (puzzle151 1201).Wins := by decide +kernel

/-- 食恶餐刀鬼的效果选不了另一只食恶餐刀鬼（「……以外」），也选不了不是「食恶」的长枪兵；浮上守备表示特殊召唤，
选不了不是鱼族·海龙族·水族的食恶餐刀鬼。极星灵 暗精灵（5 星，解放 1 只上级召唤）的效果把墓地的「极星」怪兽加入手卡，
选不了不是「极星」的怪兽；天轮之葬送士的效果把墓地的光属性 1 星怪兽攻击表示特殊召唤，选不了地属性的格斗战士 阿提米特 -/
theorem puzzle151_rules :
    ((puzzle151 8000).run [.summon 0 []]).map
      (fun s => (s.pending.map Pend.name, (s.step (.trigger 0 (some (.grave .mine 0)))).isSome,
        (s.step (.trigger 0 (some (.grave .mine 1)))).isSome)) = some (["食恶餐刀鬼"], false, false) ∧
    ((puzzle151 8000).run [.summon 0 [], .pass, .pass, .pass, .activate 0 (some (.grave .mine 1)), .pass,
      .pass]).map (fun s => s.me.monsters.map fun m => (m.name, m.pos)) =
      some [("食恶餐刀鬼", .attack), ("海皇的长枪兵", .defense)] ∧
    (puzzle151 8000).run [.activate 1 (some (.grave .mine 0))] = none ∧
    ((State.setup { hand := [svartalfOfTheNordicAlfar], monsters := [battleWarrior.toMonster],
                    grave := [svartalfOfTheNordicAlfar] } {}).run [.summon 0 [0], .trigger 0 (some (.grave .mine 0)),
      .pass, .pass]).map (fun s => (s.me.hand.map Card.name, s.me.grave.map Card.name)) =
      some (["极星灵 暗精灵"], ["格斗战士 阿提米特"]) ∧
    (State.setup { hand := [svartalfOfTheNordicAlfar], monsters := [battleWarrior.toMonster],
                   grave := [svartalfOfTheNordicAlfar] } {}).run [.summon 0 [0], .trigger 0 (some (.grave .mine 1))] =
      none ∧
    ((State.setup { hand := [guidingLight], grave := [keyMace, battleWarrior] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 0)), .pass, .pass]).map (fun s => s.me.monsters.map fun m => (m.name, m.pos)) =
      some [("天轮之葬送士", .attack), ("心钥妖精", .attack)] ∧
    (State.setup { hand := [guidingLight], grave := [keyMace, battleWarrior] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 1))] = none := by decide

/-! # 第四十六部分：效果无效

「特殊召唤，但是效果无效化」（`TrigEffect.reborn f dfn true`、`SummonFrom.negate`）和「以场上 1 只表侧表示怪兽为对象，
攻击力上升 400，效果无效」（`Effect.pump { negate := true }`）。和 ygopro 一样（`EFFECT_DISABLE`、`EFFECT_DISABLE_EFFECT`）：

* 效果无效的怪兽没有持续效果：贯穿、直接攻击、不会被战斗破坏这些都没有了；等级、攻击力和守备力不变；
* 起动效果、诱发效果照样能发动，代价照付，但是什么都不做：解放自己作为代价、处理时已经不在场上了也一样
  （ygopro 在支付代价之前给这一环 `EFFECT_DISABLE_CHAIN`）；
* 「效果无效化」的特殊召唤（特殊召唤的同时效果无效）：特殊召唤成功时的诱发效果照样诱发（必发效果照样发动），处理时什么都不做；
* 已经在连锁上的效果，发动的怪兽在处理时效果无效了的话，这个效果也无效（禁忌的圣杯的 `Duel.NegateRelatedChain`）；
* 怪兽离开场上（送去墓地、回到手卡）以后，效果无效就没有了：再特殊召唤的话效果是有的。

收录的卡：废品同调士、黑色炸弹球、锁猫、怒气冲冲的队长、起重鹤、同调士探索者（以墓地的怪兽为对象）；黑羽-苍炎之修罗
（从卡组）；缔结契约的龙之战士（从手卡或卡组）；禁忌的圣杯（速攻魔法）。 -/

/-! ## 残局 152：黑色炸弹球和废铁死亡恶魔

手卡是黑色炸弹球（3 星暗属性机械族调整，100 攻。召唤成功时，可以以自己墓地 1 只 4 星暗属性机械族怪兽为对象，
效果无效守备表示特殊召唤），墓地里有加农炮兵（4 星暗属性机械族，1400 攻。解放 1 只怪兽，给与对方 500 伤害）和
黑羽-黑枪之布拉斯特（4 星暗属性鸟兽族），额外卡组是废铁死亡恶魔（7 星同调，2700 攻。调整＋调整以外的怪兽 1 只以上）。
双方场上都没有卡。

通常召唤黑色炸弹球，效果特殊召唤加农炮兵；两只同调召唤废铁死亡恶魔，直接攻击：2700。
加农炮兵的效果无效：可以解放怪兽发动效果，但是不给与伤害（解放自己也一样）；守备表示，也不能攻击。 -/

def puzzle152 (lp : Nat) : State :=
  State.setup { hand := [blackSalvo], grave := [cannonSoldier, blackwingBoraTheSpear], extra := [scrapArchfiend] }
    { lp }

/-- 通常召唤黑色炸弹球，效果以墓地的第 0 张（加农炮兵）为对象；同调召唤废铁死亡恶魔，直接攻击 -/
theorem puzzle152_line :
    (puzzle152 2700).isLethal [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass,
      .extraSummon 0 [0, 1] false, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle152_wins : (puzzle152 2700).Wins := by decide +kernel

theorem puzzle152_lp2701 : ¬ (puzzle152 2701).Wins := by decide +kernel

/-- 加农炮兵守备表示特殊召唤，效果无效：解放黑色炸弹球或者自己发动效果都不给与伤害；
不能改变表示形式；黑色炸弹球选不了鸟兽族的布拉斯特；同调素材送去墓地的加农炮兵是原来的卡。
废品同调士效果无效守备表示特殊召唤的虹蜥（特殊召唤成功时抽 1 张，必发）照样诱发、发动，但是不抽卡，
死者苏生的话抽 1 张；废品同调士选不了 4 星的加农炮兵；死者苏生特殊召唤的加农炮兵发动效果给与 500 伤害 -/
theorem puzzle152_rules :
    ((puzzle152 8000).run [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map fun m => (m.name, m.pos, m.base.isSome), s.pending.map Pend.name)) =
      some ([("黑色炸弹球", .attack, false), ("加农炮兵", .defense, true)], []) ∧
    ((puzzle152 8000).run [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass, .ignite 1 [0] none, .pass,
      .pass]).map (fun s => (s.opp.lp, s.me.monsters.map Monster.name)) = some (8000, ["加农炮兵"]) ∧
    ((puzzle152 8000).run [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass, .ignite 1 [1] none, .pass,
      .pass]).map (fun s => (s.opp.lp, s.me.monsters.map Monster.name)) = some (8000, ["黑色炸弹球"]) ∧
    (puzzle152 8000).run [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass, .changePosition 1] =
      none ∧
    (puzzle152 8000).run [.summon 0 [], .trigger 0 (some (.grave .mine 1))] = none ∧
    ((puzzle152 8000).run [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass,
      .extraSummon 0 [0, 1] false, .pass, .pass]).map (fun s => s.me.grave.map fun c => (c.name,
        c.kind == cannonSoldier.kind)) =
      some [("黑羽-黑枪之布拉斯特", false), ("黑色炸弹球", false), ("加农炮兵", true)] ∧
    ((State.setup { hand := [junkSynchron], grave := [ipiria, cannonSoldier], deck := [blackwingBoraTheSpear] }
      {}).run [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map fun m => (m.name, m.pos), s.pending.map Pend.name)) =
      some ([("废品同调士", .attack), ("虹蜥", .defense)], ["虹蜥"]) ∧
    ((State.setup { hand := [junkSynchron], grave := [ipiria, cannonSoldier], deck := [blackwingBoraTheSpear] }
      {}).run [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.hand.length, s.me.deck.length)) = some (0, 1) ∧
    ((State.setup { hand := [monsterReborn], grave := [ipiria], deck := [blackwingBoraTheSpear] } {}).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => s.me.hand.map Card.name) = some ["黑羽-黑枪之布拉斯特"] ∧
    (State.setup { hand := [junkSynchron], grave := [ipiria, cannonSoldier] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 1))] = none ∧
    ((State.setup { hand := [monsterReborn], grave := [cannonSoldier], monsters := [ipiria.toMonster] } {}).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass, .ignite 1 [0] none, .pass, .pass]).map
      (fun s => s.opp.lp) = some 7500 := by decide

/-! ## 残局 153：禁忌的圣杯和冰结界的修验者

手卡是禁忌的圣杯（速攻魔法：以场上 1 只表侧表示怪兽为对象，直到回合结束时攻击力上升 400，效果无效），自己场上是
绿宝石龙（2400 攻）和紫翠玉龙（2000 攻），对方场上是冰结界的修验者（1500 攻。不会被攻击力 1900 以上的怪兽战斗破坏）。

禁忌的圣杯以修验者为对象：修验者攻击力 1900，效果无效；紫翠玉龙攻击修验者（100），绿宝石龙直接攻击（2400）：2500。
不用禁忌的圣杯的话修验者不会被战斗破坏：只有 900＋500＝1400。 -/

def puzzle153 (lp : Nat) : State :=
  State.setup { hand := [forbiddenChalice], monsters := [lusterDragon2.toMonster, alexandriteDragon.toMonster] }
    { lp, monsters := [pilgrimOfTheIceBarrier.toMonster] }

/-- 禁忌的圣杯以对方的第 0 只怪兽（修验者）为对象；紫翠玉龙攻击修验者，绿宝石龙直接攻击 -/
theorem puzzle153_line :
    (puzzle153 2500).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle153_wins : (puzzle153 2500).Wins := by decide +kernel

theorem puzzle153_lp2501 : ¬ (puzzle153 2501).Wins := by decide +kernel

/-- 不用禁忌的圣杯的话修验者不会被战斗破坏；禁忌的圣杯处理后修验者攻击力 1900，效果无效，不会被战斗破坏的效果没有了；
加农炮兵的效果发动以后连锁禁忌的圣杯：加农炮兵的效果无效，不给与伤害 -/
theorem puzzle153_rules :
    ((puzzle153 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.opp.monsters.map Monster.name, s.opp.lp)) = some (["冰结界的修验者"], 7100) ∧
    ((puzzle153 8000).run [.activate 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => s.opp.monsters.map fun m => (m.atk, m.base.isSome, m.spec.battleProof.isSome)) =
      some [(1900, true, false)] ∧
    ((State.setup { hand := [forbiddenChalice], monsters := [cannonSoldier.toMonster, alexandriteDragon.toMonster] }
      {}).run [.ignite 0 [1] none, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.monsters.map fun m => (m.base.isSome, m.atk))) = some (8000, [(true, 1800)]) ∧
    ((State.setup { hand := [forbiddenChalice], monsters := [cannonSoldier.toMonster, alexandriteDragon.toMonster] }
      {}).run [.ignite 0 [1] none, .pass, .pass]).map (fun s => s.opp.lp) = some 7500 := by decide

/-! ## 残局 154：缔结契约的龙之战士和长枪鳞虫

手卡是战线复归，卡组里有长枪鳞虫（4 星龙族，1800 攻。贯穿），自己场上是缔结契约的龙之战士（4 星龙族，1500 攻。
1 回合 1 次，丢弃 1 张手卡，从手卡·卡组把「缔结契约的龙之战士」以外的 1 只 4 星以下的龙族怪兽效果无效特殊召唤）和
另一只长枪鳞虫，对方场上是两只守备表示的格斗战士 阿提米特（守备 1000）。

龙之战士丢弃战线复归，从卡组特殊召唤长枪鳞虫（效果无效，没有贯穿）；有贯穿的长枪鳞虫攻击阿提米特（800），
龙之战士攻击另一只阿提米特，效果无效的长枪鳞虫直接攻击（1800）：2600。
两只长枪鳞虫都有贯穿的话可以 800＋800＋1500＝3100：效果无效的长枪鳞虫攻击守备表示的阿提米特不贯穿。 -/

def puzzle154 (lp : Nat) : State :=
  State.setup
    { hand := [backToTheFront], deck := [lancerLindwurm],
      monsters := [dragonicWarrior.toMonster, lancerLindwurm.toMonster] }
    { lp, monsters := [battleWarrior.toMonster .defense, battleWarrior.toMonster .defense] }

/-- 龙之战士丢弃手卡的第 0 张（战线复归），特殊召唤卡组的第 0 张（长枪鳞虫，攻击表示）；
有贯穿的长枪鳞虫和龙之战士攻击阿提米特，效果无效的长枪鳞虫直接攻击 -/
theorem puzzle154_line :
    (puzzle154 2600).isLethal [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 false)), .toBattle, .pass,
      .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle154_wins : (puzzle154 2600).Wins := by decide +kernel

theorem puzzle154_lp2601 : ¬ (puzzle154 2601).Wins := by decide +kernel

/-- 卡组特殊召唤的长枪鳞虫效果无效，没有贯穿；龙之战士的效果 1 回合只能使用 1 次，选不了「缔结契约的龙之战士」，
卡组里只有「缔结契约的龙之战士」的话不能发动；可以守备表示特殊召唤，也可以从手卡特殊召唤 -/
theorem puzzle154_rules :
    ((puzzle154 8000).run [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.monsters.map fun m => (m.base.isSome, m.spec.piercing), s.me.grave.map Card.name)) =
      some ([(false, false), (false, true), (true, false)], ["战线复归"]) ∧
    (State.setup
      { hand := [lancerLindwurm, backToTheFront], deck := [dragonicWarrior, lancerLindwurm],
        monsters := [dragonicWarrior.toMonster] } {}).run
      [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 false))] = none ∧
    (State.setup
      { hand := [lancerLindwurm, backToTheFront], deck := [dragonicWarrior, lancerLindwurm],
        monsters := [dragonicWarrior.toMonster] } {}).run
      [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 1 false)), .ignite 0 [0] none] = none ∧
    (State.setup { hand := [backToTheFront], deck := [dragonicWarrior], monsters := [dragonicWarrior.toMonster] }
      {}).run [.ignite 0 [0] none] = none ∧
    ((State.setup { hand := [backToTheFront], deck := [lancerLindwurm], monsters := [dragonicWarrior.toMonster] }
      {}).run [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 true))]).map
      (fun s => s.me.monsters.map fun m => (m.pos, m.base.isSome)) = some [(.attack, false), (.defense, true)] ∧
    ((State.setup { hand := [backToTheFront, lancerLindwurm], monsters := [dragonicWarrior.toMonster] }
      {}).run [.ignite 0 [0] none, .pass, .pass, .choose (some (.hand 0 false))]).map
      (fun s => (s.me.monsters.map fun m => m.base.isSome, s.me.hand.length)) = some ([false, true], 0) := by decide

/-- 同调士探索者效果无效特殊召唤墓地的「同调士」怪兽，选不了加农炮兵；起重鹤效果无效特殊召唤墓地的 3 星怪兽；
锁猫效果无效守备表示特殊召唤墓地的 1 星兽族怪兽，选不了 3 星的阿提米特；怒气冲冲的队长效果无效守备表示特殊召唤的
加农炮兵发动效果不给与伤害（解放队长、解放自己都一样）；黑羽-苍炎之修罗诱发了，但是卡组里只有不能特殊召唤的布利扎德和攻击力 1700 的布拉斯特，不能发动 -/
theorem puzzle154_reborn :
    ((State.setup { hand := [synchronExplorer], grave := [junkSynchron, cannonSoldier] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => s.me.monsters.map fun m => (m.name, m.pos, m.base.isSome)) =
      some [("同调士探索者", .attack, false), ("废品同调士", .attack, true)] ∧
    (State.setup { hand := [synchronExplorer], grave := [junkSynchron, cannonSoldier] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 1))] = none ∧
    ((State.setup { hand := [craneCrane], grave := [kaibaman, cannonSoldier] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => s.me.monsters.map fun m => (m.name, m.pos, m.base.isSome)) =
      some [("起重鹤", .attack, false), ("正义的同伴 海马侠", .attack, true)] ∧
    (State.setup { hand := [craneCrane], grave := [kaibaman, cannonSoldier] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 1))] = none ∧
    ((State.setup { hand := [lockCat], grave := [bunilla, battleWarrior] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => s.me.monsters.map fun m => (m.name, m.pos, m.base.isSome)) =
      some [("锁猫", .attack, false), ("小白兔", .defense, true)] ∧
    (State.setup { hand := [lockCat], grave := [bunilla, battleWarrior] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 1))] = none ∧
    ((State.setup { hand := [motivatingCaptain], grave := [cannonSoldier] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 0)), .pass, .pass, .ignite 1 [0] none, .pass, .pass]).map (fun s => s.opp.lp) =
      some 8000 ∧
    ((State.setup { hand := [motivatingCaptain], grave := [cannonSoldier] } {}).run [.summon 0 [],
      .trigger 0 (some (.grave .mine 0)), .pass, .pass, .ignite 1 [1] none, .pass, .pass]).map (fun s => s.opp.lp) =
      some 8000 ∧
    ((State.setup { monsters := [blackwingShuraTheBlueFlame.toMonster],
                    deck := [blackwingBlizzardTheFarNorth, blackwingBoraTheSpear] }
      { monsters := [battleWarrior.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass]).map (fun s => (s.pending.map Pend.name, s.opp.monsters.length)) =
      some (["黑羽-苍炎之修罗"], 0) ∧
    (State.setup { monsters := [blackwingShuraTheBlueFlame.toMonster],
                   deck := [blackwingBlizzardTheFarNorth, blackwingBoraTheSpear] }
      { monsters := [battleWarrior.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .trigger 0 none] = none := by decide

/-! # 第四十七部分：「被丢弃时」的效果

「这张卡被丢弃去墓地时」的诱发效果（`TrigWhen.discarded byEffect byOpp`）。和 ygopro 一样：

* 暗黑界的刺客 卡其（以场上 1 只怪兽为对象破坏）、暗黑界的策士 格林（以场上 1 张魔法·陷阱卡为对象破坏）：
  被**效果**丢弃才诱发（脚本的条件 `bit.band(r,0x4040)==0x4040`，`REASON_EFFECT＋REASON_DISCARD`）：
  天使的施舍、手札抹杀、变形壶；作为代价丢弃（闪电旋涡、缔结契约的龙之战士……）、诡术师的召唤规则丢弃都不诱发；
* 魔轰神兽 凯希（以场上 1 张表侧表示的卡为对象破坏）：只要是丢弃（`bit.band(r,REASON_DISCARD)~=0`）就诱发，
  作为代价丢弃、诡术师的召唤规则丢弃（`REASON_SPSUMMON＋REASON_DISCARD`）也诱发；
* 电蛇（抽 2 张）、伊比（给与对方 1000 伤害）：被**对方**的卡的效果从手卡丢弃才诱发（`rp==1-tp`）：
  对方的变形壶、自己的手札抹杀丢弃对方的电蛇和伊比；
* 「把手卡送去墓地」的代价不是丢弃（脚本只给 `REASON_COST`）：卡片反转者、电脑网挖矿、疾行机人刮刮乐、魔法再生
  （`Card.sendCost`）、命运英雄 扣杀人、冰结界的军师、树熊海獭树熊（`IgnAbility.send`）送去墓地的卡不诱发；
* 都是必发效果，能发动就一定要发动。效果丢弃的卡在效果处理完以后诱发，和同时诱发的别的效果按 SEGOC 的顺序组成连锁
  （回合玩家的先）；作为代价丢弃的卡在发动时诱发，这一环的连锁处理完以后才发动。 -/

/-! ## 残局 155：天使的施舍和暗黑界

手卡是天使的施舍，卡组从上往下是暗黑界的刺客 卡其、暗黑界的策士 格林、豌豆战士（1400 攻），自己场上是
紫翠玉龙（2000 攻）。对方场上是守备表示的神秘精灵（守备 2000）和盖放的神圣防护罩 -反射镜力-
（对方怪兽宣言攻击时，对方场上攻击表示的怪兽全部破坏）。

天使的施舍抽 3 张，丢弃卡其和格林：卡其破坏神秘精灵，格林破坏反射镜力。通常召唤豌豆战士，两只直接攻击：3400。
丢弃豌豆战士的话少了一只攻击的怪兽（卡其、格林只有 300 攻）；只丢弃卡其或者格林的话，不是反射镜力把攻击的怪兽全部破坏，
就是紫翠玉龙打不破神秘精灵。 -/

def puzzle155 (lp : Nat) : State :=
  State.setup
    { hand := [gracefulCharity], deck := [kahkkiGuerillaOfDarkWorld, grenTacticianOfDarkWorld, beanSoldier],
      monsters := [alexandriteDragon.toMonster] }
    { lp, monsters := [mysticalElf.toMonster .defense], spellTraps := [mirrorForce.toSet] }

/-- 天使的施舍丢弃第 0 张（卡其）和第 1 张（格林）：卡其以神秘精灵为对象，格林以反射镜力为对象；
通常召唤豌豆战士，两只直接攻击 -/
theorem puzzle155_line :
    (puzzle155 3400).isLethal [.activate 0 none, .pass, .pass, .choose (some (.discard [0, 1])),
      .trigger 0 (some (.monster .opp 0)), .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass, .summon 0 [], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle155_wins : (puzzle155 3400).Wins := by decide +kernel

theorem puzzle155_lp3401 : ¬ (puzzle155 3401).Wins := by decide +kernel

/-- 卡其、格林必须发动（不能放弃）：卡其只能以怪兽为对象（自己的也行），格林只能以魔法·陷阱卡为对象；
只丢弃卡其的话只有卡其诱发；以自己的紫翠玉龙为对象的话破坏它。作为代价丢弃（闪电旋涡）的卡其不诱发；
自己的天使的施舍丢弃的电蛇、伊比不诱发（要被对方的效果丢弃）。
手札抹杀：自己的卡其诱发，自己的电蛇不诱发，对方的电蛇和伊比诱发（自己的先组成连锁）：
对方抽 1＋2 张，自己受到 1000 伤害 -/
theorem puzzle155_rules :
    ((puzzle155 8000).run [.activate 0 none, .pass, .pass, .choose (some (.discard [0, 1]))]).map
      (fun s => (s.pending.map Pend.name, (s.step .pass).isSome,
        [some (Target.monster .mine 0), some (.monster .opp 0), some (.spellTrap .opp 0), none].map fun t =>
          ((s.step (.trigger 0 t)).isSome, (s.step (.trigger 1 t)).isSome))) =
      some (["暗黑界的刺客 卡其", "暗黑界的策士 格林"], false,
        [(true, false), (true, false), (false, true), (false, false)]) ∧
    ((puzzle155 8000).run [.activate 0 none, .pass, .pass, .choose (some (.discard [0, 2]))]).map
      (fun s => (s.pending.map Pend.name, s.me.hand.map Card.name)) =
      some (["暗黑界的刺客 卡其"], ["暗黑界的策士 格林"]) ∧
    ((puzzle155 8000).run [.activate 0 none, .pass, .pass, .choose (some (.discard [0, 2])),
      .trigger 0 (some (.monster .mine 0)), .pass, .pass]).map (fun s => (s.me.monsters.length, s.me.grave.map Card.name)) =
      some (0, ["暗黑界的刺客 卡其", "豌豆战士", "天使的施舍", "紫翠玉龙"]) ∧
    ((State.setup { hand := [lightningVortex, kahkkiGuerillaOfDarkWorld, grenTacticianOfDarkWorld] }
      { monsters := [alexandriteDragon.toMonster] }).run [.activate 0 none [0], .pass, .pass]).map
      (fun s => (s.pending.map Pend.name, s.me.grave.map Card.name, s.opp.monsters.length)) =
      some ([], ["暗黑界的刺客 卡其", "闪电旋涡"], 0) ∧
    ((State.setup { hand := [gracefulCharity, electricSnake, minar], deck := [beanSoldier, beanSoldier, beanSoldier] }
      {}).run [.activate 0 none, .pass, .pass, .choose (some (.discard [0, 1]))]).map
      (fun s => (s.pending.map Pend.name, s.opp.lp)) = some ([], 8000) ∧
    ((State.setup
      { hand := [cardDestruction, kahkkiGuerillaOfDarkWorld, electricSnake], deck := [beanSoldier, beanSoldier, beanSoldier] }
      { hand := [electricSnake, minar], deck := [beanSoldier, beanSoldier, beanSoldier, beanSoldier],
        monsters := [alexandriteDragon.toMonster] }).run [.activate 0 none, .pass, .pass]).map
      (fun s => s.pending.map fun p => (p.who, p.name)) =
      some [(.mine, "暗黑界的刺客 卡其"), (.opp, "电蛇"), (.opp, "伊比")] ∧
    ((State.setup
      { hand := [cardDestruction, kahkkiGuerillaOfDarkWorld, electricSnake], deck := [beanSoldier, beanSoldier, beanSoldier] }
      { hand := [electricSnake, minar], deck := [beanSoldier, beanSoldier, beanSoldier, beanSoldier],
        monsters := [alexandriteDragon.toMonster] }).run [.activate 0 none, .pass, .pass,
      .trigger 0 (some (.monster .opp 0)), .trigger 0 none, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.opp.hand.length, s.opp.monsters.length, s.chain.length)) = some (7000, 4, 0, 0) := by
  decide

/-! ## 残局 156：诡术师和魔轰神兽 凯希

手卡是诡术师（5 星，2000 攻。丢弃 1 张手卡，从手卡特殊召唤）、魔轰神兽 凯希（800 攻）、暗黑界的刺客 卡其（300 攻），
自己场上没有卡。对方场上是表侧表示的和平使者（攻击力 1500 以上的怪兽不能攻击）。

诡术师丢弃凯希特殊召唤：凯希诱发，破坏和平使者。通常召唤卡其，两只直接攻击：2300。
丢弃卡其的话卡其不诱发（不是被效果丢弃），诡术师不能攻击，只有通常召唤的凯希 800。 -/

def puzzle156 (lp : Nat) : State :=
  State.setup { hand := [theTricky, theFabledCatsith, kahkkiGuerillaOfDarkWorld] }
    { lp, spellTraps := [messengerOfPeace.toFaceUp] }

/-- 诡术师丢弃第 0 张（除去诡术师以后的手卡：凯希），凯希以和平使者为对象；通常召唤卡其，两只直接攻击 -/
theorem puzzle156_line :
    (puzzle156 2300).isLethal [.proc 0 false [0], .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass, .summon 0 [],
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle156_wins : (puzzle156 2300).Wins := by decide +kernel

theorem puzzle156_lp2301 : ¬ (puzzle156 2301).Wins := by decide +kernel

/-- 诡术师丢弃卡其的话不诱发；凯希只能以表侧表示的卡为对象（盖放的反射镜力、里侧表示的神秘精灵不行，
自己的诡术师可以）。作为代价丢弃也诱发：闪电旋涡、缔结契约的龙之战士的连锁处理完以后发动；
「把手卡送去墓地」的卡片反转者、树熊海獭树熊不诱发 -/
theorem puzzle156_rules :
    ((puzzle156 8000).run [.proc 0 false [1]]).map (fun s => s.pending.map Pend.name) = some [] ∧
    ((State.setup { hand := [theTricky, theFabledCatsith] }
      { spellTraps := [mirrorForce.toSet, messengerOfPeace.toFaceUp], monsters := [mysticalElf.toMonster .faceDown] }).run
      [.proc 0 false [0]]).map (fun s =>
        [some (Target.spellTrap .opp 0), some (.spellTrap .opp 1), some (.monster .opp 0), some (.monster .mine 0),
          none].map fun t => (s.step (.trigger 0 t)).isSome) = some [false, true, false, true, false] ∧
    ((State.setup { hand := [lightningVortex, theFabledCatsith] }
      { spellTraps := [messengerOfPeace.toFaceUp], monsters := [alexandriteDragon.toMonster] }).run
      [.activate 0 none [0]]).map (fun s => (s.pending.map Pend.name, s.chain.length)) = some ([], 1) ∧
    ((State.setup { hand := [lightningVortex, theFabledCatsith] }
      { spellTraps := [messengerOfPeace.toFaceUp], monsters := [alexandriteDragon.toMonster] }).run
      [.activate 0 none [0], .pass, .pass, .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.spellTraps.length, s.opp.monsters.length, s.me.grave.map Card.name)) =
      some (0, 0, ["魔轰神兽 凯希", "闪电旋涡"]) ∧
    ((State.setup { hand := [theFabledCatsith], deck := [lancerLindwurm], monsters := [dragonicWarrior.toMonster] }
      { spellTraps := [messengerOfPeace.toFaceUp] }).run
      [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 false))]).map (fun s => s.pending.map Pend.name) =
      some ["魔轰神兽 凯希"] ∧
    ((State.setup { hand := [cardRotator, theFabledCatsith] }
      { spellTraps := [messengerOfPeace.toFaceUp], monsters := [alexandriteDragon.toMonster] }).run
      [.activate 0 none [0], .pass, .pass]).map (fun s => (s.pending.map Pend.name, s.me.grave.map Card.name)) =
      some ([], ["魔轰神兽 凯希", "卡片反转者"]) ∧
    ((State.setup { hand := [theFabledCatsith], monsters := [koaloKoala.toMonster] }
      { spellTraps := [messengerOfPeace.toFaceUp], monsters := [alexandriteDragon.toMonster] }).run
      [.ignite 0 [0] (some (.monster .opp 0)), .pass, .pass]).map (fun s => (s.pending.map Pend.name, s.opp.monsters.length)) =
      some ([], 0) := by decide +kernel

/-! ## 残局 157：对方的变形壶和伊比

手卡是伊比（3 星，850 攻。被对方的卡的效果从手卡丢弃时，给与对方 1000 伤害）和豌豆战士（4 星，1400 攻），
自己场上是基因狼人（2000 攻），卡组是 5 张蟹龟（仪式怪兽，不能通常召唤）。对方场上是里侧守备表示的变形壶
（守备 600。反转：双方丢弃全部手卡，各抽 5 张），卡组是 5 张蟹龟。

通常召唤豌豆战士，攻击变形壶：变形壶反转，伊比被对方的效果丢弃，给与对方 1000 伤害；基因狼人直接攻击：3000。
通常召唤伊比的话只有基因狼人的 2000；基因狼人攻击变形壶的话只有 1000＋1400。 -/

def puzzle157 (lp : Nat) : State :=
  State.setup
    { hand := [minar, beanSoldier], monsters := [geneWarpedWarwolf.toMonster],
      deck := [crabTurtle, crabTurtle, crabTurtle, crabTurtle, crabTurtle] }
    { lp, monsters := [morphingJar.toMonster .faceDown], deck := [crabTurtle, crabTurtle, crabTurtle, crabTurtle, crabTurtle] }

/-- 通常召唤第 1 张（豌豆战士），攻击变形壶；对方发动变形壶的效果，自己发动伊比的效果；基因狼人直接攻击 -/
theorem puzzle157_line :
    (puzzle157 3000).isLethal [.summon 1 [], .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass,
      .pass, .pass, .trigger 0 none, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle157_wins : (puzzle157 3000).Wins := by decide +kernel

theorem puzzle157_lp3001 : ¬ (puzzle157 3001).Wins := by decide +kernel

/-- 变形壶的效果必须发动；丢弃的豌豆战士没有效果，伊比诱发。电蛇（被对方的卡的效果从手卡丢弃时抽 2 张）也被丢弃的话
两个都诱发：给与对方 1000 伤害，抽 5＋2 张。自己的手札抹杀、自己反转召唤的变形壶丢弃的伊比和电蛇不诱发，
对方手卡里的伊比诱发，给与自己 1000 伤害 -/
theorem puzzle157_rules :
    ((puzzle157 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step .pass).isSome)) =
      some ([(.opp, "变形壶")], false) ∧
    ((puzzle157 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none,
      .pass, .pass]).map (fun s => s.pending.map fun p => (p.who, p.name)) = some [(.mine, "伊比")] ∧
    ((State.setup
      { hand := [minar, electricSnake], monsters := [geneWarpedWarwolf.toMonster],
        deck := [crabTurtle, crabTurtle, crabTurtle, crabTurtle, crabTurtle, ookazi, hinotama] }
      { monsters := [morphingJar.toMonster .faceDown], deck := [crabTurtle, crabTurtle, crabTurtle, crabTurtle, crabTurtle] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => s.pending.map fun p => (p.who, p.name)) = some [(.mine, "伊比"), (.mine, "电蛇")] ∧
    ((State.setup
      { hand := [minar, electricSnake], monsters := [geneWarpedWarwolf.toMonster],
        deck := [crabTurtle, crabTurtle, crabTurtle, crabTurtle, crabTurtle, ookazi, hinotama] }
      { monsters := [morphingJar.toMonster .faceDown], deck := [crabTurtle, crabTurtle, crabTurtle, crabTurtle, crabTurtle] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
        .trigger 0 none, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.hand.map Card.name |>.drop 5)) = some (7000, ["昼夜的大火灾", "火球"]) ∧
    ((State.setup { hand := [cardDestruction, minar, electricSnake], deck := [beanSoldier, beanSoldier] }
      { hand := [minar], deck := [beanSoldier] }).run [.activate 0 none, .pass, .pass]).map
      (fun s => s.pending.map fun p => (p.who, p.name)) = some [(.opp, "伊比")] ∧
    ((State.setup
      { hand := [minar, electricSnake], deck := [beanSoldier, beanSoldier, beanSoldier, beanSoldier, beanSoldier],
        monsters := [morphingJar.toMonster .faceDown] }
      { hand := [minar], deck := [beanSoldier, beanSoldier, beanSoldier, beanSoldier, beanSoldier] }).run
      [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => s.pending.map fun p => (p.who, p.name)) = some [(.opp, "伊比")] ∧
    ((State.setup
      { hand := [minar, electricSnake], deck := [beanSoldier, beanSoldier, beanSoldier, beanSoldier, beanSoldier],
        monsters := [morphingJar.toMonster .faceDown] }
      { hand := [minar], deck := [beanSoldier, beanSoldier, beanSoldier, beanSoldier, beanSoldier] }).run
      [.changePosition 0, .trigger 0 none, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.opp.lp)) = some (7000, 8000) := by decide +kernel

/-! # 第四十八部分：诱发效果的「全部破坏」

诱发效果把满足条件的怪兽全部破坏（`TrigEffect.destroyMonsters mine opp f`，和魔法卡的全部破坏一样是 `Effect.destroyMonsters`）。
和 ygopro 一样：

* 狂怒大地、寂静深渊、地狱日珥、死亡旋风、暗冥之魂、光明之灵：被战斗破坏送去墓地时，双方场上里侧表示的怪兽和
  这张卡的属性以外的怪兽全部破坏（`c:IsFacedown() or c:GetAttribute()~=ATTRIBUTE_EARTH`：里侧表示的怪兽不看属性，
  `MonsterFilter.notAttrs`）；自己的怪兽也会被破坏，同归于尽的时候也诱发；
* 电磁蚊（反转）：双方场上表侧表示的机械族怪兽全部破坏（`c:IsFaceup() and c:IsRace(RACE_MACHINE)`），里侧表示的不破坏；
* 死之四星瓢虫（反转）：对方场上表侧表示的 4 星怪兽全部破坏（`c:IsFaceup() and c:IsLevel(4)`，`tp,0,LOCATION_MZONE`）；
  超量怪兽没有等级，不破坏；自己的 4 星怪兽也不破坏；
* 都是必发效果。ygopro 什么都破坏不了的时候也发动（`if chk==0 then return true end`），模型不发动（`State.refFor`，
  和抽卡的诱发效果卡组里没有卡的时候一样）；这里的残局里诱发的时候总有要破坏的怪兽。 -/

/-! ## 残局 158：狂怒大地自爆

自己场上是狂怒大地（地属性，2000 攻）、紫翠玉龙（光属性，2000 攻）、基因狼人（地属性，2000 攻）。
对方场上是青眼白龙（3000 攻）、攻击表示的圣精灵（光属性，800 攻）和里侧守备表示的岩石巨兵（地属性，守备 2000）。

紫翠玉龙先攻击圣精灵（1200），再让狂怒大地攻击青眼白龙被战斗破坏：青眼白龙、里侧表示的岩石巨兵（里侧表示的不看属性）和
自己的紫翠玉龙都被破坏，基因狼人直接攻击（2000）：3200。先让狂怒大地自爆的话紫翠玉龙来不及攻击，只有 2000；
基因狼人攻击圣精灵的话只有 1200。 -/

def puzzle158 (lp : Nat) : State :=
  State.setup
    { monsters := [ragingEarth.toMonster, alexandriteDragon.toMonster, geneWarpedWarwolf.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, mysticalElf.toMonster, giantSoldierOfStone.toMonster .faceDown] }

/-- 紫翠玉龙（第 1 只）攻击圣精灵，狂怒大地攻击青眼白龙，狂怒大地的效果发动，剩下的基因狼人直接攻击 -/
theorem puzzle158_line :
    (puzzle158 3200).isLethal [.toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide

theorem puzzle158_wins : (puzzle158 3200).Wins := by decide +kernel

theorem puzzle158_lp3201 : ¬ (puzzle158 3201).Wins := by decide +kernel

/-- 狂怒大地的效果必须发动（不能放弃）；结算之后自己场上只剩基因狼人，对方场上没有怪兽。自己里侧表示的紫翠玉龙也被破坏，
对方表侧表示的岩石巨兵（地属性）不破坏，里侧表示的圣精灵被破坏 -/
theorem puzzle158_rules :
    ((puzzle158 8000).run [.toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step .pass).isSome)) =
      some ([(.mine, "狂怒大地")], false) ∧
    ((puzzle158 8000).run [.toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length, s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (1, 0, ["狂怒大地", "紫翠玉龙"], ["圣精灵", "青眼白龙", "岩石巨兵"]) ∧
    ((State.setup { monsters := [ragingEarth.toMonster, alexandriteDragon.toMonster .faceDown] }
      { monsters := [blueEyesWhiteDragon.toMonster, giantSoldierOfStone.toMonster, mysticalElf.toMonster .faceDown] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length, s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (0, 1, ["狂怒大地", "紫翠玉龙"], ["青眼白龙", "圣精灵"]) := by decide

/-! ## 残局 159：对方的寂静深渊

自己场上是青眼白龙（光属性，3000 攻）、基因狼人（地属性，2000 攻）、海龙神（水属性，1800 攻）。
对方场上是寂静深渊（水属性，2000 攻。被战斗破坏送去墓地时，双方场上里侧表示的怪兽和水属性以外的怪兽全部破坏）。

谁战斗破坏寂静深渊，自己场上水属性以外的怪兽都会被破坏。青眼白龙攻击寂静深渊（1000），青眼白龙和基因狼人被破坏，
海龙神直接攻击（1800）：2800。基因狼人和寂静深渊同归于尽也诱发，只剩海龙神的 1800。 -/

def puzzle159 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, geneWarpedWarwolf.toMonster, kairyuShin.toMonster] }
    { lp, monsters := [silentAbyss.toMonster] }

/-- 青眼白龙攻击寂静深渊；对方发动寂静深渊的效果；剩下的海龙神直接攻击 -/
theorem puzzle159_line :
    (puzzle159 2800).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle159_wins : (puzzle159 2800).Wins := by decide +kernel

theorem puzzle159_lp2801 : ¬ (puzzle159 2801).Wins := by decide +kernel

/-- 寂静深渊的效果必须发动；结算之后自己场上只剩海龙神。基因狼人和寂静深渊同归于尽也诱发。
自己里侧表示的海龙神（水属性）也被破坏，表侧表示的大白鲨（水属性）不破坏 -/
theorem puzzle159_rules :
    ((puzzle159 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step .pass).isSome)) =
      some ([(.opp, "寂静深渊")], false) ∧
    ((puzzle159 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none,
      .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length, s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (1, 0, ["青眼白龙", "基因狼人"], ["寂静深渊"]) ∧
    ((puzzle159 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some ([(.opp, "寂静深渊")], ["基因狼人"], ["寂静深渊"]) ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster, kairyuShin.toMonster .faceDown, greatWhite.toMonster] }
      { monsters := [silentAbyss.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass, .trigger 0 none, .pass, .pass]).map (fun s => (s.me.monsters.length, s.me.grave.map Card.name)) =
      some (1, ["青眼白龙", "海龙神"]) := by decide

/-! ## 残局 160：死之四星瓢虫

自己场上是里侧守备表示的死之四星瓢虫（800 攻。反转：对方场上表侧表示的 4 星怪兽全部破坏）和基因狼人（4 星，2000 攻）。
对方场上是恶魔士兵（4 星，1900 攻）、暗黑之狂犬（4 星，1900 攻）、杂技猴（3 星，1000 攻）。

反转召唤死之四星瓢虫，破坏恶魔士兵和暗黑之狂犬（自己的基因狼人不破坏）；基因狼人攻击杂技猴（1000），
死之四星瓢虫直接攻击（800）：1800。不反转召唤的话只有基因狼人攻击杂技猴的 1000。 -/

def puzzle160 (lp : Nat) : State :=
  State.setup { monsters := [c4StarredLadybugOfDoom.toMonster .faceDown, geneWarpedWarwolf.toMonster] }
    { lp, monsters := [archfiendSoldier.toMonster, madDogOfDarkness.toMonster, acrobatMonkey.toMonster] }

/-- 反转召唤死之四星瓢虫，发动效果；基因狼人（第 1 只）攻击杂技猴，死之四星瓢虫直接攻击 -/
theorem puzzle160_line :
    (puzzle160 1800).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle160_wins : (puzzle160 1800).Wins := by decide +kernel

theorem puzzle160_lp1801 : ¬ (puzzle160 1801).Wins := by decide +kernel

/-- 死之四星瓢虫的效果必须发动；结算之后自己的基因狼人（4 星）还在，对方只剩杂技猴（3 星）。
对方里侧表示的圣精灵（4 星）、宝石骑士·珍珠（超量怪兽，4 阶）、岩石巨兵（3 星）不破坏，表侧表示的圣精灵被破坏 -/
theorem puzzle160_rules :
    ((puzzle160 8000).run [.changePosition 0]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step .pass).isSome)) =
      some ([(.mine, "死之四星瓢虫")], false) ∧
    ((puzzle160 8000).run [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length, s.opp.grave.map Card.name)) =
      some (2, 1, ["恶魔士兵", "暗黑之狂犬"]) ∧
    ((State.setup { monsters := [c4StarredLadybugOfDoom.toMonster .faceDown] }
      { monsters := [mysticalElf.toMonster .faceDown, gemKnightPearl.toMonster, mysticalElf.toMonster,
          giantSoldierOfStone.toMonster] }).run [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.grave.map Card.name)) = some (3, ["圣精灵"]) := by decide

/-! ## 残局 161：对方里侧表示的电磁蚊

自己场上是机械猎手（机械族，1850 攻）、基因狼人（兽战士族，2000 攻）。对方场上是里侧守备表示的电磁蚊
（守备 1000。反转：双方场上表侧表示的机械族怪兽全部破坏）和电子龙（机械族，2100 攻）。

用机械猎手攻击电磁蚊：电磁蚊反转，电子龙和机械猎手都被破坏，基因狼人直接攻击：2000。
基因狼人攻击电磁蚊的话，机械猎手被破坏了，没有怪兽能再攻击。 -/

def puzzle161 (lp : Nat) : State :=
  State.setup { monsters := [mechanicalchaser.toMonster, geneWarpedWarwolf.toMonster] }
    { lp, monsters := [magneticMosquito.toMonster .faceDown, cyberDragon.toMonster] }

/-- 机械猎手攻击电磁蚊；对方发动电磁蚊的效果；基因狼人直接攻击 -/
theorem puzzle161_line :
    (puzzle161 2000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle161_wins : (puzzle161 2000).Wins := by decide +kernel

theorem puzzle161_lp2001 : ¬ (puzzle161 2001).Wins := by decide +kernel

/-- 被战斗破坏的电磁蚊的反转效果也要发动；结算之后双方的机械族怪兽都被破坏。
自己反转召唤电磁蚊：自己的 X-首领加农和对方的电子龙被破坏，对方里侧表示的杂技猴（机械族）不破坏 -/
theorem puzzle161_rules :
    ((puzzle161 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step .pass).isSome)) =
      some ([(.opp, "电磁蚊")], false) ∧
    ((puzzle161 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none,
      .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length, s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (1, 0, ["机械猎手"], ["电磁蚊", "电子龙"]) ∧
    ((State.setup { monsters := [magneticMosquito.toMonster .faceDown, xHeadCannon.toMonster] }
      { monsters := [cyberDragon.toMonster, acrobatMonkey.toMonster .faceDown] }).run
      [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length, s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (1, 1, ["X-首领加农"], ["电子龙"]) := by decide

/-! # 第四十九部分：诱发效果的发动条件

「……的场合，这张卡召唤成功时」的诱发效果有发动条件（`TrigAbility.cond`，ygopro 脚本的 `SetCondition`），
在发动的时候检查（`State.trigCond`、`State.trigRef`）。和 ygopro 一样：

* 国王骑士：自己场上有表侧表示的「王后骑士」（`c:IsFaceup() and c:IsCode(25652259)`，`TrigCond.control`），
  从卡组特殊召唤「卫兵骑士」；里侧表示的王后骑士不算；
* 自然南瓜：对方场上有怪兽（`GetFieldGroupCount(tp,0,LOCATION_MZONE)~=0`，里侧表示的也算，`TrigCond.oppHas`），
  从手卡特殊召唤「自然」怪兽；
* 锁链共鸣者：场上有表侧表示的同调怪兽（`tp,LOCATION_MZONE,LOCATION_MZONE`，对方的也算，`TrigCond.synchro`），
  从卡组特殊召唤「锁链共鸣者」以外的「共鸣者」怪兽；
* 机甲士兵：自己场上没有别的怪兽（`GetFieldGroupCount(tp,LOCATION_MZONE,0)==1`，`TrigCond.alone`），
  从手卡特殊召唤「机甲士兵」以外的「机甲」怪兽（收录的卡里没有别的「机甲」怪兽，这里的残局不用）。

这一部分还用到几种新收录的特殊召唤的诱发效果：氢素龙（战斗破坏对方怪兽送去墓地时，从卡组特殊召唤「氢素龙」）、
炎狱地狱犬、薰风鹫（同样的时点，从卡组特殊召唤守备力在某个数值以下的怪兽）、军队龙（被战斗破坏送去墓地时，必发，
从卡组特殊召唤「军队龙」）、地狱治安警察（同样必发，从卡组特殊召唤 1 星恶魔族怪兽）、魔装战士 地虎（通常召唤成功时，
从手卡守备表示特殊召唤 4 星以下的通常怪兽）。 -/

/-! ## 残局 162：国王骑士

自己场上是里侧守备表示的王后骑士（1500 攻），手卡是国王骑士（1600 攻），卡组里是卫兵骑士（1900 攻）；
对方场上什么都没有。

先反转召唤王后骑士，再通常召唤国王骑士，用它的效果从卡组特殊召唤卫兵骑士，三只一起直接攻击：
1500 + 1600 + 1900 = 5000。先通常召唤国王骑士的话王后骑士还是里侧表示，效果不能发动，只有 3100。 -/

def puzzle162 (lp : Nat) : State :=
  State.setup { monsters := [queensKnight.toMonster .faceDown], hand := [kingsKnight], deck := [jacksKnight] } { lp }

/-- 反转召唤王后骑士，通常召唤国王骑士，发动效果特殊召唤卫兵骑士，三只直接攻击 -/
theorem puzzle162_line :
    (puzzle162 5000).isLethal [.changePosition 0, .pass, .pass, .summon 0 [], .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle162_wins : (puzzle162 5000).Wins := by decide +kernel

theorem puzzle162_lp5001 : ¬ (puzzle162 5001).Wins := by decide +kernel

/-- 王后骑士还是里侧表示的时候国王骑士的效果不能发动（只能不发动）；反转召唤之后能发动，结算之后自己场上是
三只表侧表示的骑士。一开始就是表侧表示的王后骑士也可以 -/
theorem puzzle162_rules :
    ((puzzle162 8000).run [.summon 0 []]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step (.trigger 0 none)).isSome, (s.step .pass).isSome)) =
      some ([(.mine, "国王骑士")], false, true) ∧
    ((puzzle162 8000).run [.changePosition 0, .pass, .pass, .summon 0 [], .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false))]).map (fun s => (s.me.monsters.map fun m => (m.name, m.faceUp), s.me.deck.length)) =
      some ([("王后骑士", true), ("国王骑士", true), ("卫兵骑士", true)], 0) ∧
    ((State.setup { monsters := [queensKnight.toMonster], hand := [kingsKnight], deck := [jacksKnight] } {}).run
      [.summon 0 []]).map (fun s => (s.step (.trigger 0 none)).isSome) = some true := by decide

/-! ## 残局 163：自然南瓜和雷击

手卡是自然南瓜（1400 攻）、自然蜻蜓（1200 攻）、雷击；对方场上是里侧守备表示的岩石巨兵（守备 2000）。

先通常召唤自然南瓜（对方场上有怪兽，里侧表示的也算），用它的效果从手卡特殊召唤自然蜻蜓，再发动雷击破坏岩石巨兵，
两只直接攻击：1400 + 1200 = 2600。先发动雷击的话对方场上没有怪兽了，自然南瓜的效果不能发动，只有 1400。 -/

def puzzle163 (lp : Nat) : State :=
  State.setup { hand := [naturiaPumpkin, naturiaDragonfly, raigeki] }
    { lp, monsters := [giantSoldierOfStone.toMonster .faceDown] }

/-- 通常召唤自然南瓜，发动效果特殊召唤自然蜻蜓，发动雷击，两只直接攻击 -/
theorem puzzle163_line :
    (puzzle163 2600).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.hand 0 false)),
      .activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle163_wins : (puzzle163 2600).Wins := by decide +kernel

theorem puzzle163_lp2601 : ¬ (puzzle163 2601).Wins := by decide +kernel

/-- 先发动雷击的话自然南瓜的效果不能发动；后发动的话结算之后自己场上是自然南瓜和自然蜻蜓。
魔装战士 地虎的效果守备表示特殊召唤 4 星以下的通常怪兽（火炎木人18）：不能攻击表示，也不能选 5 星的彼者 -/
theorem puzzle163_rules :
    ((puzzle163 8000).run [.activate 2 none, .pass, .pass, .summon 0 []]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step (.trigger 0 none)).isSome, s.opp.monsters.length)) =
      some ([(.mine, "自然南瓜")], false, 0) ∧
    ((puzzle163 8000).run [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.hand 0 false))]).map
      (fun s => s.me.monsters.map (·.name)) = some ["自然南瓜", "自然蜻蜓"] ∧
    ((State.setup { hand := [terratigerTheEmpoweredWarrior, blazingInpachi, aitsu] } {}).run
      [.summon 0 [], .trigger 0 none, .pass, .pass]).map
      (fun s => ((s.step (.choose (some (.hand 0 true)))).map fun t => t.me.monsters.map fun m => (m.name, m.pos),
                 (s.step (.choose (some (.hand 0 false)))).isSome, (s.step (.choose (some (.hand 1 true)))).isSome)) =
      some (some [("魔装战士 地虎", .attack), ("火炎木人18", .defense)], false, false) := by decide

/-! ## 残局 164：对方的同调怪兽

自己场上是基因狼人（2000 攻），手卡是锁链共鸣者（100 攻），卡组里是暗黑共鸣者（1300 攻）；
对方场上是表侧守备表示的大地之骑士 盖亚骑士（同调怪兽，守备 800）。

对方的同调怪兽也满足锁链共鸣者的条件：通常召唤锁链共鸣者，从卡组特殊召唤暗黑共鸣者。暗黑共鸣者攻击盖亚骑士把它破坏，
基因狼人和锁链共鸣者直接攻击：2000 + 100 = 2100。让基因狼人去破坏盖亚骑士的话只有 1300 + 100 = 1400。 -/

def puzzle164 (lp : Nat) : State :=
  State.setup { monsters := [geneWarpedWarwolf.toMonster], hand := [chainResonator], deck := [darkResonator] }
    { lp, monsters := [gaiaKnightTheForceOfEarth.toMonster .defense] }

/-- 通常召唤锁链共鸣者，发动效果特殊召唤暗黑共鸣者；暗黑共鸣者（第 3 只）攻击盖亚骑士，另外两只直接攻击 -/
theorem puzzle164_line :
    (puzzle164 2100).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .toBattle, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle164_wins : (puzzle164 2100).Wins := by decide +kernel

theorem puzzle164_lp2101 : ¬ (puzzle164 2101).Wins := by decide +kernel

/-- 里侧表示的同调怪兽不算；自己场上的同调怪兽也可以；场上没有同调怪兽的话不能发动 -/
theorem puzzle164_rules :
    ((State.setup { hand := [chainResonator], deck := [darkResonator] }
      { monsters := [gaiaKnightTheForceOfEarth.toMonster .faceDown] }).run [.summon 0 []]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step (.trigger 0 none)).isSome)) =
      some ([(.mine, "锁链共鸣者")], false) ∧
    ((State.setup
        { monsters := [gaiaKnightTheForceOfEarth.toMonster], hand := [chainResonator], deck := [darkResonator] } {}).run
      [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => s.me.monsters.map (·.name)) = some ["大地之骑士 盖亚骑士", "锁链共鸣者", "暗黑共鸣者"] ∧
    ((State.setup { monsters := [geneWarpedWarwolf.toMonster], hand := [chainResonator], deck := [darkResonator] } {}).run
      [.summon 0 []]).map (fun s => (s.step (.trigger 0 none)).isSome) = some false := by decide

/-! ## 残局 165：氢素龙接力

自己场上是氢素龙（1600 攻），卡组里还有 2 只氢素龙；对方场上是圣精灵（800 攻）、杂技猴（1000 攻）。

氢素龙战斗破坏对方的怪兽送去墓地时，可以从卡组特殊召唤 1 只氢素龙；战斗阶段特殊召唤的氢素龙这回合还可以攻击。
第 1 只攻击圣精灵（800），第 2 只攻击杂技猴（600），第 3 只直接攻击（1600）：3000。 -/

def puzzle165 (lp : Nat) : State :=
  State.setup { monsters := [hydrogeddon.toMonster], deck := [hydrogeddon, hydrogeddon] }
    { lp, monsters := [mysticalElf.toMonster, acrobatMonkey.toMonster] }

/-- 每只氢素龙战斗破坏对方的怪兽之后发动效果，特殊召唤的下一只接着攻击 -/
theorem puzzle165_line :
    (puzzle165 3000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle165_wins : (puzzle165 3000).Wins := by decide +kernel

theorem puzzle165_lp3001 : ¬ (puzzle165 3001).Wins := by decide +kernel

/-- 破坏守备表示的怪兽也诱发（没有伤害）。炎狱地狱犬不能特殊召唤另一只炎狱地狱犬，可以特殊召唤火炎木人18
（炎属性，守备 0）；薰风鹫特殊召唤退电之刺卫（风属性念动力族，守备 1000） -/
theorem puzzle165_rules :
    ((State.setup { monsters := [hydrogeddon.toMonster], deck := [hydrogeddon] }
      { monsters := [kozaky.toMonster .defense] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), s.opp.lp)) = some ([(.mine, "氢素龙")], 8000) ∧
    ((State.setup { monsters := [flamvellFiredog.toMonster], deck := [flamvellFiredog, blazingInpachi] }
      { monsters := [mysticalElf.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => ((s.step (.choose (some (.deck 0 false)))).isSome,
                 (s.step (.choose (some (.deck 1 false)))).map fun t => t.me.monsters.map (·.name))) =
      some (false, some ["炎狱地狱犬", "火炎木人18"]) ∧
    ((State.setup { monsters := [gustoCodor.toMonster], deck := [stingerTheElectricExpeller] }
      { monsters := [mysticalElf.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => s.me.monsters.map (·.name)) = some ["薰风鹫", "退电之刺卫"] := by decide

/-! ## 残局 166：对方的军队龙

自己场上是青眼白龙（3000 攻）、基因狼人（2000 攻）；对方场上是军队龙（700 攻），卡组里还有 2 只军队龙。

军队龙被战斗破坏送去墓地时必须从卡组特殊召唤 1 只军队龙，表示形式由对方选：对方会选守备表示（守备 800），
之后的攻击都没有伤害。所以要用青眼白龙去打攻击表示的第 1 只军队龙：3000 − 700 = 2300；基因狼人先打的话只有 1300。 -/

def puzzle166 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, geneWarpedWarwolf.toMonster] }
    { lp, monsters := [troopDragon.toMonster], deck := [troopDragon, troopDragon] }

/-- 青眼白龙攻击军队龙 -/
theorem puzzle166_line :
    (puzzle166 2300).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle166_wins : (puzzle166 2300).Wins := by decide +kernel

theorem puzzle166_lp2301 : ¬ (puzzle166 2301).Wins := by decide +kernel

/-- 军队龙的效果必须发动（不能不发动）；卡组里没有军队龙的话不能发动（只能不发动）。地狱治安警察同样必须发动，
从卡组特殊召唤平庸鬼（1 星恶魔族），表示形式由对方选 -/
theorem puzzle166_rules :
    ((puzzle166 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step .pass).isSome)) = some ([(.opp, "军队龙")], false) ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster] } { monsters := [troopDragon.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step (.trigger 0 none)).isSome, (s.step .pass).isSome)) =
      some ([(.opp, "军队龙")], false, true) ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster] }
      { monsters := [stygianSecurity.toMonster], deck := [kozaky] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step .pass).isSome)) =
      some ([(.opp, "地狱治安警察")], false) ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster] }
      { monsters := [stygianSecurity.toMonster], deck := [kozaky] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
       .choose (some (.deck 0 true))]).map (fun s => s.opp.monsters.map fun m => (m.name, m.pos)) =
      some [("平庸鬼", .defense)] := by decide

/-! # 第五十部分：伤害步骤开始时

「伤害步骤开始时，这张卡攻击……的场合」的诱发效果（ygopro 脚本的 `EVENT_BATTLE_START`，`TrigWhen.battleStart`）：
攻击宣言的连锁处理完、攻击还有效的时候，攻击怪兽的这种效果诱发（`State.battleStart`），先处理这个连锁
（`AttackStep.started`），之后攻击还有效才进入伤害计算。发动条件看攻击对象（`TrigCond.foe`），效果破坏攻击对象
（`Effect.destroyFoe`，处理时再检查一次）。和 ygopro 的脚本一样，这些效果都是必发的（`EFFECT_TYPE_TRIGGER_F`）：

* 一刀两断侍：攻击里侧守备表示的怪兽（`d:IsFacedown() and d:IsDefensePos()`），处理时那只怪兽还在战斗中
  （`d:IsRelateToBattle()`）就破坏，不翻开；
* 忍者头领 佐助、刷拉拉骑士：攻击表侧守备表示的怪兽（`d:IsFaceup() and d:IsDefensePos()`、
  `d:IsPosition(POS_FACEUP_DEFENSE)`），处理时还是守备表示（`d:IsDefensePos()`）就破坏；
* 燃烧拳击手 击后脑勺拳手：攻击守备表示的怪兽（`d:IsDefensePos()`，里侧的也算）；
* 纳米破坏者：攻击表侧表示的 3 星以下的怪兽（`d:IsFaceup() and d:IsLevelBelow(3)`，攻击表示的也算）。

攻击对象被破坏之后不进行伤害计算，攻击怪兽也不能再攻击。 -/

/-! ## 残局 167：一刀两断侍

自己场上是一刀两断侍（500 攻）、基因狼人（2000 攻）；对方场上是里侧守备表示的食人虫（反转时破坏场上 1 只怪兽）。

一刀两断侍攻击里侧守备表示的食人虫，伤害步骤开始时把它破坏，食人虫没有翻开，反转效果不发动；基因狼人直接攻击：2000。
让基因狼人去攻击的话食人虫会翻开，反转效果破坏自己的怪兽。 -/

def puzzle167 (lp : Nat) : State :=
  State.setup { monsters := [sasukeSamurai.toMonster, geneWarpedWarwolf.toMonster] }
    { lp, monsters := [manEaterBug.toMonster .faceDown] }

/-- 一刀两断侍攻击食人虫，发动效果把它破坏；基因狼人直接攻击 -/
theorem puzzle167_line :
    (puzzle167 2000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .trigger 0 none, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle167_wins : (puzzle167 2000).Wins := by decide +kernel

theorem puzzle167_lp2001 : ¬ (puzzle167 2001).Wins := by decide +kernel

/-- 效果必须发动（不能不发动），食人虫还是里侧表示；破坏之后战斗结束。攻击表侧守备表示的怪兽不诱发，直接进入伤害计算；
效果破坏的杀人番茄不是被战斗破坏，自己的效果不诱发 -/
theorem puzzle167_rules :
    ((puzzle167 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass]).map
      (fun s => (s.pending.map fun p => (p.who, p.name), (s.step .pass).isSome, s.opp.monsters.map (·.pos))) =
      some ([(.mine, "一刀两断侍")], false, [.faceDown]) ∧
    ((puzzle167 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .trigger 0 none, .pass,
      .pass]).map (fun s => (s.opp.monsters.length, s.opp.grave.map (·.name), s.pending.length, s.battle.isSome)) =
      some (0, ["食人虫"], 0, false) ∧
    ((State.setup { monsters := [sasukeSamurai.toMonster] } { monsters := [manEaterBug.toMonster .defense] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass]).map (fun s => (s.pending.length, s.window)) =
      some (0, some .damageCalc) ∧
    ((State.setup { monsters := [sasukeSamurai.toMonster] }
      { monsters := [mysticTomato.toMonster .faceDown], deck := [mysticTomato] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.pending.length, s.opp.grave.map (·.name), s.battle.isSome)) = some (0, ["杀人番茄"], false) := by
  decide

/-! ## 残局 168：守备表示的分工

自己场上是刷拉拉骑士（1600 攻）、忍者头领 佐助（1800 攻）、一刀两断侍（500 攻）；对方场上是表侧守备表示的千年盾
（守备 3000）、里侧守备表示的迷宫壁（守备 3000）。

刷拉拉骑士和忍者头领 佐助只能破坏表侧守备表示的怪兽，一刀两断侍只能破坏里侧守备表示的怪兽。一刀两断侍攻击迷宫壁，
刷拉拉骑士攻击千年盾，忍者头领 佐助直接攻击：1800。让忍者头领 佐助去攻击千年盾的话只有 1600。 -/

def puzzle168 (lp : Nat) : State :=
  State.setup { monsters := [zubabaKnight.toMonster, ninjaGrandmasterSasuke.toMonster, sasukeSamurai.toMonster] }
    { lp, monsters := [millenniumShield.toMonster .defense, labyrinthWall.toMonster .faceDown] }

/-- 一刀两断侍（第 3 只）攻击迷宫壁，刷拉拉骑士攻击千年盾，各自发动效果；忍者头领 佐助直接攻击 -/
theorem puzzle168_line :
    (puzzle168 1800).isLethal [.toBattle, .pass, .pass, .attack 2 (some 1), .pass, .pass, .trigger 0 none, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .trigger 0 none, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle168_wins : (puzzle168 1800).Wins := by decide +kernel

theorem puzzle168_lp1801 : ¬ (puzzle168 1801).Wins := by decide +kernel

/-- 刷拉拉骑士攻击里侧守备表示的迷宫壁不诱发；忍者头领 佐助攻击攻击表示的平庸鬼不诱发；
忍者头领 佐助破坏千年盾没有伤害，战斗结束 -/
theorem puzzle168_rules :
    ((puzzle168 8000).run [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass]).map
      (fun s => (s.pending.length, s.window)) = some (0, some .damageCalc) ∧
    ((State.setup { monsters := [ninjaGrandmasterSasuke.toMonster] } { monsters := [kozaky.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass]).map (fun s => (s.pending.length, s.window)) =
      some (0, some .damageCalc) ∧
    ((puzzle168 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .trigger 0 none, .pass,
      .pass]).map (fun s => (s.opp.monsters.map (·.name), s.opp.lp, s.battle.isSome)) =
      some (["迷宫壁"], 8000, false) := by decide

/-! ## 残局 169：纳米破坏者

自己场上是燃烧拳击手 击后脑勺拳手（800 攻）、纳米破坏者（1600 攻）、基因狼人（2000 攻）；
对方场上是里侧守备表示的迷宫壁（守备 3000）、攻击表示的平庸鬼（1 星，400 攻）。

击后脑勺拳手攻击迷宫壁把它破坏，基因狼人攻击平庸鬼（1600），纳米破坏者直接攻击（1600）：3200。
纳米破坏者攻击平庸鬼的话效果会把它破坏，没有伤害，只有 2000。 -/

def puzzle169 (lp : Nat) : State :=
  State.setup
    { monsters := [battlinBoxerRabbitPuncher.toMonster, nanobreaker.toMonster, geneWarpedWarwolf.toMonster] }
    { lp, monsters := [labyrinthWall.toMonster .faceDown, kozaky.toMonster] }

/-- 击后脑勺拳手攻击迷宫壁，发动效果；基因狼人攻击平庸鬼，纳米破坏者直接攻击 -/
theorem puzzle169_line :
    (puzzle169 3200).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .trigger 0 none, .pass,
      .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle169_wins : (puzzle169 3200).Wins := by decide +kernel

theorem puzzle169_lp3201 : ¬ (puzzle169 3201).Wins := by decide +kernel

/-- 纳米破坏者攻击平庸鬼：效果破坏它，没有伤害；攻击里侧表示的迷宫壁、表侧表示的 4 星怪兽（圣精灵）不诱发。
击后脑勺拳手攻击攻击表示的平庸鬼不诱发，正常战斗 -/
theorem puzzle169_rules :
    ((puzzle169 8000).run [.toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .trigger 0 none, .pass,
      .pass]).map (fun s => (s.opp.monsters.map (·.name), s.opp.lp, s.battle.isSome)) = some (["迷宫壁"], 8000, false) ∧
    ((puzzle169 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass]).map
      (fun s => (s.pending.length, s.window)) = some (0, some .damageCalc) ∧
    ((State.setup { monsters := [nanobreaker.toMonster] } { monsters := [mysticalElf.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass]).map (fun s => (s.pending.length, s.window)) =
      some (0, some .damageCalc) ∧
    ((puzzle169 8000).run [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.length, s.opp.monsters.map (·.name), s.opp.lp)) = some (0, ["迷宫壁"], 7600) := by decide

/-! # 第五十一部分：从手卡发动的起动效果

「把这张卡从手卡丢弃才能发动」「把这张卡从手卡送去墓地才能发动」的起动效果（ygopro 脚本的 `EFFECT_TYPE_IGNITION`、
`SetRange(LOCATION_HAND)`，`Trigger.main`）：只能在自己的主要阶段、开放状态下发动，速度 1，不能连锁别的卡和效果
（`State.timingOk_main`、`State.canActivate_main`）。代价是这张卡自己（`Duel.SendtoGrave(c,REASON_COST+REASON_DISCARD)`；
垃圾食人魔是 `REASON_COST`，不是丢弃）。

* 守墓的司令官、亚特兰蒂斯的战士、嗜杀恐龙、赫卡忒利斯、爆裂兽、垃圾食人魔：从卡组把 1 张指定卡名的卡加入手卡
  （`Duel.GetFirstMatchingCard`，`Effect.search`；卡组里没有的话不能发动）；
* 电虫、傀儡植物、傀儡虫：以对方场上 1 只表侧表示的指定种族的怪兽为对象（`c:IsFaceup() and c:IsRace(...)`），
  得到它的控制权直到结束阶段（`Duel.GetControl(tc,tp,PHASE_END,1)`，`Effect.control`；结算时再检查表侧表示和种族）。

垃圾食人魔的「这个卡名的效果 1 回合只能使用 1 次」（`SetCountLimit(1,18698739)`，`Card.once`）：发动时记下卡名，
被无效也算用过（`State.resolveBody_negated_monster_locked`）。 -/

/-! ## 残局 170：侏罗纪世界

自己场上是剑角龙（恐龙族，1900 攻）和巨噬者X（恐龙族，2000 攻），手卡是嗜杀恐龙（恐龙族，4 星，1800 攻），
卡组里有侏罗纪世界（场地魔法：恐龙族怪兽的攻击力、守备力上升 300）。对手场上是攻击表示的电子龙（2100 攻）。

通常召唤嗜杀恐龙的话谁也打不过电子龙。把嗜杀恐龙丢弃，从卡组把侏罗纪世界加入手卡并发动：剑角龙 2200、
巨噬者X 2300。巨噬者X 攻击电子龙（200），剑角龙直接攻击（2200）：2400。 -/

def puzzle170 (lp : Nat) : State :=
  State.setup { monsters := [sabersaurus.toMonster, megalosmasherX.toMonster], hand := [destroyersaurus],
                deck := [jurassicWorld] }
    { lp, monsters := [cyberDragon.toMonster] }

/-- 丢弃嗜杀恐龙，检索侏罗纪世界并发动；巨噬者X 攻击电子龙，剑角龙直接攻击 -/
theorem puzzle170_line :
    (puzzle170 2400).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)), .activate 0 none, .pass,
      .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide

theorem puzzle170_wins : (puzzle170 2400).Wins := by decide +kernel

theorem puzzle170_lp2401 : ¬ (puzzle170 2401).Wins := by decide +kernel

/-- 结算之后侏罗纪世界在手卡，嗜杀恐龙在墓地（这个效果没有 1 回合 1 次的限制）。不能连锁：发动之后对手放弃连锁，
自己不能再发动第 2 张嗜杀恐龙；战斗阶段不能发动；卡组里没有侏罗纪世界的话不能发动 -/
theorem puzzle170_rules :
    ((puzzle170 8000).run [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.hand.map (·.name), s.me.grave.map (·.name), s.me.deck.length, s.me.locked)) =
      some (["侏罗纪世界"], ["嗜杀恐龙"], 0, []) ∧
    ((State.setup { hand := [destroyersaurus, destroyersaurus], deck := [jurassicWorld, jurassicWorld] } {}).run
      [.activate 0 none, .pass]).map (fun s => (s.priority, s.window, (s.step (.activate 0 none)).isSome)) =
      some (.mine, some .activation, false) ∧
    ((puzzle170 8000).run [.toBattle, .pass, .pass]).map (fun s => (s.step (.activate 0 none)).isSome) = some false ∧
    ((State.setup { hand := [destroyersaurus] } {}).step (.activate 0 none)).isSome = false := by decide

/-! ## 残局 171：电虫和傀儡虫

自己场上没有怪兽，手卡是电虫（以对方场上 1 只表侧表示的机械族·龙族怪兽为对象）和傀儡虫（恶魔族·不死族，
3 星，1000 攻）。对手场上是攻击表示的电子龙（机械族，2100 攻）和里侧守备表示的平庸鬼（恶魔族，守备 400）。

傀儡虫不能拿里侧表示的平庸鬼。用电虫得到电子龙，通常召唤傀儡虫攻击平庸鬼把它破坏，电子龙直接攻击：2100。
只用电子龙的话它要先去打平庸鬼，没有伤害。 -/

def puzzle171 (lp : Nat) : State :=
  State.setup { hand := [electricVirus, marionetteMite] }
    { lp, monsters := [cyberDragon.toMonster, kozaky.toMonster .faceDown] }

/-- 电虫得到电子龙；通常召唤傀儡虫攻击平庸鬼，电子龙直接攻击 -/
theorem puzzle171_line :
    (puzzle171 2100).isLethal [.activate 0 (some (.take .opp 0 .main)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle171_wins : (puzzle171 2100).Wins := by decide +kernel

theorem puzzle171_lp2101 : ¬ (puzzle171 2101).Wins := by decide +kernel

/-- 电虫结算之后电子龙在自己场上，电虫在墓地。傀儡虫不能以里侧表示的平庸鬼为对象（表侧表示的可以），
电虫不能以平庸鬼（恶魔族）为对象；傀儡植物只能拿战士族·魔法师族（巨斧袭击者可以，电子龙不行） -/
theorem puzzle171_rules :
    ((puzzle171 8000).run [.activate 0 (some (.take .opp 0 .main)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.monsters.map (·.name), s.me.grave.map (·.name))) =
      some (["电子龙"], ["平庸鬼"], ["电虫"]) ∧
    ((puzzle171 8000).step (.activate 1 (some (.take .opp 1 .main)))).isSome = false ∧
    ((State.setup { hand := [marionetteMite] } { monsters := [kozaky.toMonster] }).step
      (.activate 0 (some (.take .opp 0 .main)))).isSome = true ∧
    ((State.setup { hand := [electricVirus] } { monsters := [kozaky.toMonster] }).step
      (.activate 0 (some (.take .opp 0 .main)))).isSome = false ∧
    [cyberDragon, axeRaider].map (fun c => ((State.setup { hand := [puppetPlant] } { monsters := [c.toMonster] }).step
      (.activate 0 (some (.take .opp 0 .main)))).isSome) = [false, true] := by decide

/-- 只有卡名和数值的垃圾王（密码 44682448；5 星暗属性恶魔族，0 / 2400），只是垃圾食人魔检索的对象。
它的效果（支付 2000 基本分从手卡特殊召唤）模型没有收录，所以差分测试把它当作假想的卡，不比较用到它的定理 -/
def garbageLordStub : Card :=
  { name := "垃圾王", kind := .monster { level := 5, atk := 0, dfn := 2400, race := .fiend, attr := .dark } }

/-- **垃圾食人魔：这个卡名的效果 1 回合只能使用 1 次，被无效也算用过**。卡组里放 2 张 `garbageLordStub`。
发动一次之后第 2 张垃圾食人魔不能发动；对手用天罚（丢弃 1 张手卡）把发动无效的话也一样
（魔法陷阱卡的「1 回合只能发动 1 张」被无效就不算：`puzzle50_negated`） -/
theorem garbageOgre_once :
    ((State.setup { hand := [garbageOgre, garbageOgre], deck := [garbageLordStub, garbageLordStub] } {}).run
      [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.hand.map (·.name), s.me.locked, (s.step (.activate 0 none)).isSome)) =
      some (["垃圾食人魔", "垃圾王"], ["垃圾食人魔"], false) ∧
    ((State.setup { hand := [garbageOgre, garbageOgre], deck := [garbageLordStub, garbageLordStub] }
      { hand := [kozaky], spellTraps := [divineWrath.toSet] }).run
      [.activate 0 none, .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.deck.length, s.opp.grave.map (·.name), s.me.locked, s.window.isNone,
        (s.step (.activate 0 none)).isSome)) =
      some (["垃圾食人魔"], 2, ["平庸鬼", "天罚"], ["垃圾食人魔"], true, false) := by decide

/-! # 第五十二部分：破坏攻击力最高（最低）的 1 只怪兽

「攻击力最高的 1 只怪兽破坏（相同的话自己选）」（`Effect.destroyTop`，`Top`）：不取对象，满足条件的怪兽至少有 1 只
才能发动（ygopro 脚本 `target` 里的 `IsExistingMatchingCard`），结算时才看谁最高（`GetMaxGroup`、`GetMinGroup`），
最高的有几只相同时发动的一方从中选 1 只（`if tg:GetCount()>1 then ... tg:Select(tp,1,1,nil)`）。

* 槌击：双方场上的表侧攻击表示怪兽（`IsPosition(POS_FACEUP_ATTACK)`），攻击力最高；
* 万能地雷 阔剑式：对方怪兽的攻击宣言时，对方场上的表侧攻击表示怪兽（`IsFaceup() and IsAttackPos()`），攻击力最高；
* 地碎：对方场上的表侧表示怪兽，守备力最高（`IsDefenseAbove(0)`：连接怪兽没有守备力，不算）；
* 地割：对方场上的表侧表示怪兽，攻击力最低。 -/

/-! ## 残局 172：槌击

自己场上是攻击表示的蓝宝石龙（1900 攻），手卡是槌击。对手场上是攻击表示的双生精灵（1900 攻）。

槌击破坏双方场上攻击力最高的 1 只：两只都是 1900，相同的话自己选。选对手的双生精灵，蓝宝石龙直接攻击：1900。 -/

def puzzle172 (lp : Nat) : State :=
  State.setup { monsters := [lusterDragon.toMonster], hand := [hammerShot] }
    { lp, monsters := [geminiElf.toMonster] }

/-- 发动槌击，最高的有 2 只：选对手的双生精灵；蓝宝石龙直接攻击 -/
theorem puzzle172_line :
    (puzzle172 1900).isLethal [.activate 0 none, .pass, .pass, .choose (some (.monster .opp 0)), .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle172_wins : (puzzle172 1900).Wins := by decide +kernel

theorem puzzle172_lp1901 : ¬ (puzzle172 1901).Wins := by decide +kernel

/-- 结算到槌击时停下来，由自己选（不能不选），两只都可以选；选自己的蓝宝石龙的话破坏的是它。
最高的只有 1 只（紫翠玉龙 2000）的话不停下来，直接破坏它；守备表示、里侧表示的怪兽不算，没有攻击表示的怪兽时不能发动 -/
theorem puzzle172_rules :
    ((puzzle172 8000).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.resolving.isSome, s.actor, (s.step (.choose none)).isSome,
        (s.step (.choose (some (.monster .mine 0)))).isSome, (s.step (.choose (some (.monster .opp 0)))).isSome)) =
      some (true, .mine, false, true, true) ∧
    ((puzzle172 8000).run [.activate 0 none, .pass, .pass, .choose (some (.monster .mine 0))]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.monsters.map (·.name), s.me.grave.map (·.name))) =
      some ([], ["双生精灵"], ["蓝宝石龙", "槌击"]) ∧
    ((State.setup { monsters := [lusterDragon.toMonster], hand := [hammerShot] }
      { monsters := [alexandriteDragon.toMonster, kozaky.toMonster] }).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.resolving.isSome, s.me.monsters.map (·.name), s.opp.monsters.map (·.name))) =
      some (false, ["蓝宝石龙"], ["平庸鬼"]) ∧
    ((State.setup { monsters := [lusterDragon.toMonster .defense], hand := [hammerShot] }
      { monsters := [summonedSkull.toMonster .faceDown, geminiElf.toMonster .defense] }).step
      (.activate 0 none)).isSome = false := by decide

/-! ## 残局 173：地碎和地割

自己场上是攻击表示的血腥魔兽人（1900 攻），手卡是地割（对方场上攻击力最低的 1 只）和地碎（守备力最高的 1 只）。
对手场上是表侧守备表示的迷宫壁（0 / 3000）和连接怪兽 LAN喙嘴龙（1200 攻）。

迷宫壁攻击力最低、守备力也最高。先发动地碎破坏迷宫壁，地割再破坏 LAN喙嘴龙，血腥魔兽人直接攻击：1900。
先发动地割的话破坏的是迷宫壁，地碎就不能发动了（连接怪兽没有守备力），只能攻击 LAN喙嘴龙（700）。 -/

def puzzle173 (lp : Nat) : State :=
  State.setup { monsters := [vorseRaider.toMonster], hand := [fissure, smashingGround] }
    { lp, monsters := [labyrinthWall.toMonster .defense, lANphorhynchus.toMonster (zone := .emz false)] }

/-- 先发动地碎破坏迷宫壁，再发动地割破坏 LAN喙嘴龙；血腥魔兽人直接攻击 -/
theorem puzzle173_line :
    (puzzle173 1900).isLethal [.activate 1 none, .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle173_wins : (puzzle173 1900).Wins := by decide +kernel

theorem puzzle173_lp1901 : ¬ (puzzle173 1901).Wins := by decide +kernel

/-- 先发动地割的话，攻击力最低的是守备表示的迷宫壁（0），之后对手场上只剩连接怪兽，没有守备力，地碎不能发动。
先发动地碎也是破坏迷宫壁（守备力最高）。地割不看里侧表示的怪兽：对手场上是里侧表示的平庸鬼和双生精灵的话破坏双生精灵 -/
theorem puzzle173_rules :
    ((puzzle173 8000).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.opp.monsters.map (·.name), (s.step (.activate 0 none)).isSome)) =
      some (["LAN喙嘴龙"], false) ∧
    ((puzzle173 8000).run [.activate 1 none, .pass, .pass]).map (fun s => s.opp.monsters.map (·.name)) =
      some ["LAN喙嘴龙"] ∧
    ((State.setup { hand := [fissure] } { monsters := [kozaky.toMonster .faceDown, geminiElf.toMonster] }).run
      [.activate 0 none, .pass, .pass]).map (fun s => s.opp.monsters.map (·.name)) = some ["平庸鬼"] := by decide

/-! ## 残局 174：万能地雷 阔剑式

自己场上是攻击表示的恶魔召唤（2500 攻）和双生精灵（1900 攻），手卡是旋风。对手盖放着万能地雷 阔剑式
（对方怪兽的攻击宣言时，对方场上攻击力最高的 1 只攻击表示怪兽破坏）。

直接攻击的话，第一次攻击宣言时对手就会破坏恶魔召唤，最多 1900 伤害。先用旋风破坏万能地雷 阔剑式，
两只怪兽直接攻击：4400。 -/

def puzzle174 (lp : Nat) : State :=
  State.setup { monsters := [summonedSkull.toMonster, geminiElf.toMonster], hand := [mysticalSpaceTyphoon] }
    { lp, spellTraps := [widespreadRuin.toSet] }

/-- 先用旋风破坏盖放的万能地雷 阔剑式，恶魔召唤和双生精灵直接攻击 -/
theorem puzzle174_line :
    (puzzle174 4400).isLethal [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle174_wins : (puzzle174 4400).Wins := by decide +kernel

theorem puzzle174_lp4401 : ¬ (puzzle174 4401).Wins := by decide +kernel

/-- 自己场上是攻击力相同的蓝宝石龙和双生精灵（都是 1900），对手盖放着万能地雷 阔剑式 -/
def widespreadRuinTie : State :=
  State.setup { monsters := [lusterDragon.toMonster, geminiElf.toMonster] } { spellTraps := [widespreadRuin.toSet] }

/-- 不先破坏万能地雷 阔剑式的话：恶魔召唤攻击时对手发动，攻击力最高的恶魔召唤被破坏，这次攻击结束。
攻击力相同的 2 只时，结算时由对手（发动的一方）选，只能选自己场上的怪兽：选没有攻击的蓝宝石龙的话攻击继续，
选攻击的双生精灵的话这次攻击结束 -/
theorem puzzle174_rules :
    ((puzzle174 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.battle.isSome, s.opp.lp, s.opp.grave.map (·.name))) =
      some (["双生精灵"], false, 8000, ["万能地雷 阔剑式"]) ∧
    (widespreadRuinTie.run [.toBattle, .pass, .pass, .attack 1 none, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.resolving.isSome, s.actor, (s.step (.choose (some (.monster .opp 0)))).isSome)) =
      some (true, .opp, false) ∧
    (widespreadRuinTie.run [.toBattle, .pass, .pass, .attack 1 none, .pass, .activateSet 0 none, .pass, .pass,
      .choose (some (.monster .mine 0))]).map (fun t => (t.me.monsters.map (·.name), t.battle.isSome)) =
      some (["双生精灵"], true) ∧
    (widespreadRuinTie.run [.toBattle, .pass, .pass, .attack 1 none, .pass, .activateSet 0 none, .pass, .pass,
      .choose (some (.monster .mine 1))]).map (fun t => (t.me.monsters.map (·.name), t.battle.isSome)) =
      some (["蓝宝石龙"], false) := by decide

/-! # 第五十三部分：从卡组送去墓地

「从卡组把 1 只怪兽送去墓地」（`Effect.dump`、`TrigEffect.dump`）：不取对象，卡组里有满足条件的卡才能发动
（ygopro 脚本 `target` 里的 `IsExistingMatchingCard(…,tp,LOCATION_DECK,0,1,nil)`），结算时才从卡组选
（`SelectMatchingCard`），送去墓地（`SendtoGrave(g,REASON_EFFECT)`）。

* 愚蠢的埋葬：怪兽；愚蠢的副葬：魔法·陷阱卡（这个卡名的卡 1 回合只能发动 1 张）；
* 终末之骑士：召唤·反转召唤·特殊召唤成功时可以发动，暗属性怪兽；龙骑兵团-军事官：通常召唤·特殊召唤成功时，
  3 星以下的龙族怪兽；机关傀儡-剪刀臂：通常召唤成功时，「机关傀儡」怪兽；
  堕天使 乌科巴克、星因士 天市右垣七：「1 回合只能使用 1 次」；
* 沙尘之骑士：反转时必发，地属性怪兽。 -/

/-! ## 残局 175：愚蠢的埋葬

手卡是愚蠢的埋葬和死者苏生，卡组是强欲之壶、黑魔术师（2500 攻）和青眼白龙（3000 攻）。对手场上没有卡。

愚蠢的埋葬把青眼白龙送去墓地，死者苏生把它特殊召唤，直接攻击：3000。送黑魔术师的话只有 2500。 -/

def puzzle175 (lp : Nat) : State :=
  State.setup { hand := [foolishBurial, monsterReborn], deck := [potOfGreed, darkMagician, blueEyesWhiteDragon] }
    { lp }

/-- 愚蠢的埋葬选卡组的青眼白龙，死者苏生特殊召唤它，直接攻击 -/
theorem puzzle175_line :
    (puzzle175 3000).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 2 false)),
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide

theorem puzzle175_wins : (puzzle175 3000).Wins := by decide +kernel

theorem puzzle175_lp3001 : ¬ (puzzle175 3001).Wins := by decide +kernel

/-- 结算到愚蠢的埋葬时停下来，由自己选（不能不选），只能选卡组的怪兽：强欲之壶选不到。
选的卡从卡组送去墓地，放在愚蠢的埋葬前面（愚蠢的埋葬结算完才送去墓地）。卡组里没有怪兽的话不能发动。
愚蠢的副葬选魔法·陷阱卡（黑魔术师选不到），发动之后这回合不能再发动同名卡 -/
theorem puzzle175_rules :
    ((puzzle175 8000).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.resolving.isSome, s.actor, (s.step (.choose none)).isSome,
        (s.step (.choose (some (.deck 0 false)))).isSome, (s.step (.choose (some (.deck 1 false)))).isSome,
        (s.step (.choose (some (.deck 1 true)))).isSome)) =
      some (true, .mine, false, false, true, false) ∧
    ((puzzle175 8000).run [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false))]).map
      (fun s => (s.me.deck.map (·.name), s.me.grave.map (·.name), s.me.hand.map (·.name))) =
      some (["强欲之壶", "青眼白龙"], ["黑魔术师", "愚蠢的埋葬"], ["死者苏生"]) ∧
    ((State.setup { hand := [foolishBurial], deck := [potOfGreed] } {}).step (.activate 0 none)).isSome = false ∧
    ((State.setup { hand := [foolishBurialGoods], deck := [darkMagician, potOfGreed] } {}).run
      [.activate 0 none, .pass, .pass]).map
      (fun s => ((s.step (.choose (some (.deck 0 false)))).isSome, (s.step (.choose (some (.deck 1 false)))).isSome)) =
      some (false, true) ∧
    ((State.setup { hand := [foolishBurialGoods], deck := [darkMagician, potOfGreed] } {}).run
      [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false))]).map
      (fun s => (s.me.grave.map (·.name), s.me.locked)) = some (["强欲之壶", "愚蠢的副葬"], ["愚蠢的副葬"]) := by
  decide

/-! ## 残局 176：终末之骑士

手卡是终末之骑士（1400 攻）和死者苏生，卡组是青眼白龙（光属性）、栗子球和黑魔术师（都是暗属性）。对手场上没有卡。

通常召唤终末之骑士，诱发效果把黑魔术师送去墓地，死者苏生特殊召唤它，两只怪兽直接攻击：1400 + 2500 = 3900。
青眼白龙不是暗属性，选不到。 -/

def puzzle176 (lp : Nat) : State :=
  State.setup { hand := [armageddonKnight, monsterReborn], deck := [blueEyesWhiteDragon, kuriboh, darkMagician] }
    { lp }

/-- 通常召唤终末之骑士，发动诱发效果，选黑魔术师；死者苏生特殊召唤黑魔术师，两只直接攻击 -/
theorem puzzle176_line :
    (puzzle176 3900).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 2 false)),
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle176_wins : (puzzle176 3900).Wins := by decide +kernel

theorem puzzle176_lp3901 : ¬ (puzzle176 3901).Wins := by decide +kernel

/-- 终末之骑士的效果是选发效果（可以不发动），结算时只能选暗属性怪兽（青眼白龙选不到）；卡组里没有暗属性怪兽的话
不能发动。机关傀儡-剪刀臂只在通常召唤成功时诱发：用死者苏生特殊召唤的话没有要处理的效果。
龙骑兵团-军事官特殊召唤成功时也诱发，只能选 3 星以下的龙族怪兽（青眼白龙 8 星，选不到；宝贝龙 3 星） -/
theorem puzzle176_rules :
    ((puzzle176 8000).run [.summon 0 []]).map
      (fun s => (s.pending.length, (s.step .pass).isSome, (s.step (.trigger 0 none)).isSome)) = some (1, true, true) ∧
    ((puzzle176 8000).run [.summon 0 [], .trigger 0 none, .pass, .pass]).map
      (fun s => (s.resolving.isSome, (s.step (.choose (some (.deck 0 false)))).isSome,
        (s.step (.choose (some (.deck 1 false)))).isSome)) = some (true, false, true) ∧
    ((State.setup { hand := [armageddonKnight], deck := [blueEyesWhiteDragon] } {}).run [.summon 0 []]).map
      (fun s => (s.step (.trigger 0 none)).isSome) = some false ∧
    ((State.setup
        { hand := [monsterReborn], grave := [gimmickPuppetScissorArms], deck := [gimmickPuppetHumptyDumpty] } {}).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.pending.length, s.me.monsters.map (·.name))) = some (0, ["机关傀儡-剪刀臂"]) ∧
    ((State.setup { hand := [gimmickPuppetScissorArms], deck := [gimmickPuppetHumptyDumpty] } {}).run
      [.summon 0 []]).map (fun s => (s.step (.trigger 0 none)).isSome) = some true ∧
    ((State.setup { hand := [monsterReborn], grave := [dragunityTribus], deck := [blueEyesWhiteDragon, babyDragon] }
      {}).run [.activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.resolving.isSome, (s.step (.choose (some (.deck 0 false)))).isSome,
        (s.step (.choose (some (.deck 1 false)))).isSome)) = some (true, false, true) := by decide

/-! ## 残局 177：沙尘之骑士

自己场上里侧守备表示的沙尘之骑士（1400 攻），手卡是死者苏生，卡组是黑魔术师（暗属性）、岩石巨兵（地属性，1300 攻）
和暗黑骑士 盖亚（地属性，2300 攻）。对手场上没有卡。

反转召唤沙尘之骑士，反转效果（必发）把暗黑骑士 盖亚送去墓地，死者苏生特殊召唤它，两只怪兽直接攻击：
1400 + 2300 = 3700。黑魔术师不是地属性，选不到。 -/

def puzzle177 (lp : Nat) : State :=
  State.setup
    { monsters := [dustKnight.toMonster .faceDown], hand := [monsterReborn],
      deck := [darkMagician, giantSoldierOfStone, gaiaTheFierceKnight] }
    { lp }

/-- 反转召唤沙尘之骑士，反转效果选暗黑骑士 盖亚；死者苏生特殊召唤它，两只直接攻击 -/
theorem puzzle177_line :
    (puzzle177 3700).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.deck 2 false)),
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle177_wins : (puzzle177 3700).Wins := by decide +kernel

theorem puzzle177_lp3701 : ¬ (puzzle177 3701).Wins := by decide +kernel

/-- 反转效果是必发效果（不能不发动），结算时必须选（不能不选），只能选地属性怪兽（黑魔术师选不到）。
卡组里没有地属性怪兽的话模型里不发动（ygopro 的脚本不检查，照样发动、什么都不送：见 `scripts/difftest/README.md`） -/
theorem puzzle177_rules :
    (puzzle177 8000).run [.changePosition 0, .pass] = none ∧
    ((puzzle177 8000).run [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.resolving.isSome, (s.step (.choose none)).isSome, (s.step (.choose (some (.deck 0 false)))).isSome,
        (s.step (.choose (some (.deck 1 false)))).isSome)) = some (true, false, false, true) ∧
    ((State.setup { monsters := [dustKnight.toMonster .faceDown], deck := [darkMagician] } {}).run
      [.changePosition 0]).map (fun s => ((s.step (.trigger 0 none)).isSome, (s.step .pass).isSome)) =
      some (false, true) := by decide

/-! # 第五十四部分：除外卡组最上面的卡、除外墓地的卡的代价

两种新的代价（`Cost`）：

* 「把自己卡组上面 10 张卡里侧表示除外」（`Cost.banishTop`，强欲而贪欲之壶）：不用选，自己卡组至少有 12 张卡
  才能发动（ygopro 脚本的代价：`GetFieldGroupCount(tp,LOCATION_DECK,0)>=12`，抽 2 张的卡也要留下）；
* 「把自己墓地 3 只「我我我」怪兽除外」（`Cost.banishGY`，我我我抽卡、偷偷靠近的黑暗、深海咏叹调、终结之始）：
  发动时选墓地的哪几张（`Action.activate` 的第三个参数，这时是墓地的编号；ygopro 是 `SelectMatchingCard` 之后
  `Remove(g,POS_FACEUP,REASON_COST)`）。终结之始还要自己墓地有 7 只以上暗属性怪兽（`need`）。
  这些都是通常魔法（只能作为连锁 1 发动），连锁上没有以墓地的卡为对象的环，墓地的卡离开不用换算对象的位置。

另外，检索、特殊召唤的模板现在也认「4 星的……怪兽」（正好那个等级）：偷偷靠近的黑暗、龙棋战术
（解放 2 只龙族怪兽，从卡组特殊召唤 1 只 8 星的龙族怪兽）。 -/

/-! ## 残局 178：强欲而贪欲之壶

手卡是强欲而贪欲之壶和强欲之壶，卡组 12 张：最上面是岩石巨兵（1300 攻）、宝贝龙（1200 攻），然后 8 张岩石巨兵，
最下面两张是暗黑之海龙兵（1800 攻）和宝贝龙。对手场上没有卡。

两张壶只能用一张：先用强欲之壶的话卡组只剩 10 张，强欲而贪欲之壶发动不了；先用强欲而贪欲之壶的话卡组空了，
强欲之壶发动不了。强欲而贪欲之壶除外上面 10 张，抽到暗黑之海龙兵：1800。强欲之壶只能抽到岩石巨兵：1300。 -/

def puzzle178 (lp : Nat) : State :=
  State.setup
    { hand := [potOfDesires, potOfGreed],
      deck := [giantSoldierOfStone, babyDragon, giantSoldierOfStone, giantSoldierOfStone, giantSoldierOfStone,
        giantSoldierOfStone, giantSoldierOfStone, giantSoldierOfStone, giantSoldierOfStone, giantSoldierOfStone,
        seaSerpentWarriorOfDarkness, babyDragon] }
    { lp }

/-- 强欲而贪欲之壶除外卡组上面 10 张、抽 2 张，召唤暗黑之海龙兵直接攻击 -/
theorem puzzle178_line :
    (puzzle178 1800).isLethal [.activate 0 none, .pass, .pass, .summon 1 [], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle178_wins : (puzzle178 1800).Wins := by decide +kernel

theorem puzzle178_lp1801 : ¬ (puzzle178 1801).Wins := by decide +kernel

/-- 发动强欲而贪欲之壶时（代价）卡组最上面的 10 张卡就除外了，剩下的 2 张结算时抽；「1 回合只能发动 1 张」。
先用强欲之壶的话卡组只剩 10 张，不能发动（要 12 张）；卡组 11 张的时候也不能发动；
用了强欲而贪欲之壶之后卡组空了，强欲之壶也不能发动 -/
theorem puzzle178_rules :
    ((puzzle178 8000).step (.activate 0 none)).map
      (fun s => (s.me.deck.map (·.name), s.me.banished.length, s.chain.length)) =
      some (["暗黑之海龙兵", "宝贝龙"], 10, 1) ∧
    ((puzzle178 8000).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.deck.length, s.me.locked, (s.step (.activate 0 none)).isSome)) =
      some (["强欲之壶", "暗黑之海龙兵", "宝贝龙"], 0, ["强欲而贪欲之壶"], false) ∧
    ((puzzle178 8000).run [.activate 1 none, .pass, .pass]).map
      (fun s => (s.me.deck.length, (s.step (.activate 0 none)).isSome)) = some (10, false) ∧
    ((puzzle178 8000).run [.activate 1 none, .pass, .pass, .activate 0 none]).isSome = false ∧
    ((puzzle178 8000).run [.activate 0 none, .pass, .pass, .activate 0 none]).isSome = false ∧
    ((State.setup { hand := [potOfDesires], deck := List.replicate 11 babyDragon } {}).run
      [.activate 0 none]).isSome = false := by decide

/-! ## 残局 179：我我我抽卡

手卡是我我我抽卡和死者苏生，墓地是我我我书记、黑魔术师（2500 攻）、我我我书记、我我我书记，
卡组是暗黑之海龙兵（1800 攻）和宝贝龙。对手场上没有卡。

我我我抽卡除外墓地的 3 只我我我书记（黑魔术师不是「我我我」怪兽，不能除外），抽 2 张；
死者苏生特殊召唤黑魔术师（现在是墓地的第 1 张），召唤暗黑之海龙兵，两只直接攻击：2500 + 1800 = 4300。 -/

def puzzle179 (lp : Nat) : State :=
  State.setup
    { hand := [gagagadraw, monsterReborn], grave := [gagagaClerk, darkMagician, gagagaClerk, gagagaClerk],
      deck := [seaSerpentWarriorOfDarkness, babyDragon] }
    { lp }

/-- 我我我抽卡除外墓地第 1、3、4 张（3 只我我我书记）；死者苏生特殊召唤黑魔术师，召唤暗黑之海龙兵，两只直接攻击 -/
theorem puzzle179_line :
    (puzzle179 4300).isLethal [.activate 0 none [0, 2, 3], .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass,
      .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle179_wins : (puzzle179 4300).Wins := by decide +kernel

theorem puzzle179_lp4301 : ¬ (puzzle179 4301).Wins := by decide +kernel

/-- 除外的正好是 3 只「我我我」怪兽（选了黑魔术师、只选 2 只都不行），发动时就从墓地除外了；
墓地里「我我我」怪兽不到 3 只的话不能发动。深海咏叹调：除外 1 只水属性怪兽（栗子球是暗属性），
结算时只能选 4 星以下的海龙族怪兽（海龙神 5 星），「1 回合只能发动 1 张」 -/
theorem puzzle179_rules :
    ((puzzle179 8000).run [.activate 0 none [0, 1, 2]]).isSome = false ∧
    ((puzzle179 8000).run [.activate 0 none [0, 2]]).isSome = false ∧
    ((puzzle179 8000).step (.activate 0 none [0, 2, 3])).map
      (fun s => (s.me.grave.map (·.name), s.me.banished.map (·.name))) =
      some (["黑魔术师"], ["我我我书记", "我我我书记", "我我我书记"]) ∧
    ((State.setup
        { hand := [gagagadraw], grave := [gagagaClerk, darkMagician, gagagaClerk],
          deck := [babyDragon, babyDragon] } {}).run [.activate 0 none [0, 2]]).isSome = false ∧
    ((State.setup
        { hand := [deepSeaAria, deepSeaAria], grave := [seaSerpentWarriorOfDarkness, kuriboh],
          deck := [kairyuShin, seaSerpentWarriorOfDarkness] } {}).run [.activate 0 none [1]]).isSome = false ∧
    ((State.setup
        { hand := [deepSeaAria, deepSeaAria], grave := [seaSerpentWarriorOfDarkness, kuriboh],
          deck := [kairyuShin, seaSerpentWarriorOfDarkness] } {}).run [.activate 0 none [0], .pass, .pass]).map
      (fun s => ((s.step (.choose (some (.deck 0 false)))).isSome, (s.step (.choose (some (.deck 1 false)))).isSome,
        s.me.locked)) = some (false, true, ["深海咏叹调"]) ∧
    ((State.setup
        { hand := [deepSeaAria, deepSeaAria], grave := [seaSerpentWarriorOfDarkness, kuriboh],
          deck := [kairyuShin, seaSerpentWarriorOfDarkness] } {}).run
      [.activate 0 none [0], .pass, .pass, .choose (some (.deck 0 false))]).isSome = false := by decide

/-! ## 残局 180：偷偷靠近的黑暗

手卡是偷偷靠近的黑暗和死者苏生，墓地是栗子球、黑魔术师（2500 攻）、栗子球（都是暗属性），
卡组是黑魔术师（7 星）和恶魔士兵（4 星暗属性，1900 攻）。对手场上没有卡。

偷偷靠近的黑暗除外 2 只栗子球（留下黑魔术师），检索恶魔士兵；死者苏生特殊召唤黑魔术师，召唤恶魔士兵，
两只直接攻击：2500 + 1900 = 4400。除外了黑魔术师的话死者苏生只能特殊召唤栗子球（300 攻）。 -/

def puzzle180 (lp : Nat) : State :=
  State.setup
    { hand := [creepingDarkness, monsterReborn], grave := [kuriboh, darkMagician, kuriboh],
      deck := [darkMagician, archfiendSoldier] }
    { lp }

/-- 偷偷靠近的黑暗除外墓地第 1、3 张（2 只栗子球），选卡组的恶魔士兵；死者苏生特殊召唤黑魔术师，
召唤恶魔士兵，两只直接攻击 -/
theorem puzzle180_line :
    (puzzle180 4400).isLethal [.activate 0 none [0, 2], .pass, .pass, .choose (some (.deck 1 false)),
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle180_wins : (puzzle180 4400).Wins := by decide +kernel

theorem puzzle180_lp4401 : ¬ (puzzle180 4401).Wins := by decide +kernel

/-- 除外的是 2 只暗属性怪兽（青眼白龙是光属性），结算时只能选 4 星的暗属性怪兽（黑魔术师 7 星）。
终结之始：自己墓地有 7 只以上暗属性怪兽才能发动（只有 6 只的话，即使能除外 5 只也不行），除外 5 只，抽 3 张；
卡组不到 3 张的话不能发动 -/
theorem puzzle180_rules :
    ((puzzle180 8000).run [.activate 0 none [0, 2], .pass, .pass]).map
      (fun s => (s.me.grave.map (·.name), s.me.banished.map (·.name), (s.step (.choose (some (.deck 0 false)))).isSome,
        (s.step (.choose (some (.deck 1 false)))).isSome)) =
      some (["黑魔术师"], ["栗子球", "栗子球"], false, true) ∧
    ((puzzle180 8000).run [.activate 0 none [0, 2], .pass, .pass, .choose (some (.deck 0 false))]).isSome = false ∧
    ((State.setup
        { hand := [creepingDarkness], grave := [kuriboh, blueEyesWhiteDragon, darkMagician],
          deck := [archfiendSoldier] } {}).run [.activate 0 none [0, 1]]).isSome = false ∧
    ((State.setup
        { hand := [theBeginningOfTheEnd],
          grave := [kuriboh, darkMagician, kuriboh, kuriboh, kuriboh, kuriboh, archfiendSoldier],
          deck := [babyDragon, babyDragon, babyDragon] } {}).run [.activate 0 none [0, 2, 3, 4, 5], .pass, .pass]).map
      (fun s => (s.me.grave.map (·.name), s.me.hand.length)) = some (["黑魔术师", "恶魔士兵", "终结之始"], 3) ∧
    ((State.setup
        { hand := [theBeginningOfTheEnd],
          grave := [kuriboh, darkMagician, kuriboh, kuriboh, kuriboh, kuriboh, giantSoldierOfStone],
          deck := [babyDragon, babyDragon, babyDragon] } {}).run [.activate 0 none [0, 2, 3, 4, 5]]).isSome = false ∧
    ((State.setup
        { hand := [theBeginningOfTheEnd],
          grave := [kuriboh, darkMagician, kuriboh, kuriboh, kuriboh, kuriboh, archfiendSoldier],
          deck := [babyDragon, babyDragon] } {}).run [.activate 0 none [0, 2, 3, 4, 5]]).isSome = false := by decide

/-! ## 残局 181：龙棋战术

自己场上表侧攻击表示的宝贝龙（1200 攻）和里侧守备表示的宝贝龙，手卡是龙棋战术，卡组是真红眼黑龙（7 星）和
青眼白龙（8 星，3000 攻）。对手场上没有卡。

两只宝贝龙攻击（里侧的要先反转召唤）只有 2400。龙棋战术解放两只宝贝龙（里侧的也可以），从卡组特殊召唤青眼白龙，
直接攻击：3000。真红眼黑龙不是 8 星，选不到。 -/

def puzzle181 (lp : Nat) : State :=
  State.setup
    { monsters := [babyDragon.toMonster, babyDragon.toMonster .faceDown], hand := [dragonicTactics],
      deck := [redEyesBlackDragon, blueEyesWhiteDragon] }
    { lp }

/-- 龙棋战术解放两只宝贝龙，选卡组的青眼白龙特殊召唤，直接攻击 -/
theorem puzzle181_line :
    (puzzle181 3000).isLethal [.activate 0 none [0, 1], .pass, .pass, .choose (some (.deck 1 false)), .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle181_wins : (puzzle181 3000).Wins := by decide +kernel

theorem puzzle181_lp3001 : ¬ (puzzle181 3001).Wins := by decide +kernel

/-- 解放的两只送去墓地，结算时只能选 8 星的龙族怪兽（真红眼黑龙 7 星）；解放的要都是龙族（岩石巨兵是岩石族），
卡组里没有 8 星的龙族怪兽的话不能发动 -/
theorem puzzle181_rules :
    ((puzzle181 8000).run [.activate 0 none [0, 1], .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.me.grave.map (·.name), (s.step (.choose (some (.deck 0 false)))).isSome,
        (s.step (.choose (some (.deck 1 false)))).isSome)) =
      some ([], ["宝贝龙", "宝贝龙"], false, true) ∧
    ((puzzle181 8000).run [.activate 0 none [0, 1], .pass, .pass, .choose (some (.deck 0 false))]).isSome = false ∧
    ((State.setup
        { monsters := [babyDragon.toMonster, giantSoldierOfStone.toMonster], hand := [dragonicTactics],
          deck := [blueEyesWhiteDragon] } {}).run [.activate 0 none [0, 1]]).isSome = false ∧
    ((State.setup
        { monsters := [babyDragon.toMonster, babyDragon.toMonster], hand := [dragonicTactics],
          deck := [redEyesBlackDragon] } {}).run [.activate 0 none [0, 1]]).isSome = false := by decide

/-! # 第五十五部分：破坏了的话抽卡、按破坏的怪兽数给与伤害，代价是解放怪兽的破坏

* 「那张卡破坏，破坏了的话抽 1 张」（`Effect.destroyCard` 的第三个参数，鱼弹突击、粗人对刺）：自己卡组没有卡的话
  不能发动（ygopro 脚本的 `IsPlayerCanDraw(tp,1)`）；对象在结算前已经离场的话什么都不做，也不抽卡。
* 「破坏，给与对方破坏的怪兽数量 × 300 的伤害」（`Effect.destroyMonsters` 的 `burn`，雷轰）：里侧表示的怪兽、
  衍生物也算；「送去墓地的水属性怪兽数量 × 500」（`grave`，冰晶）不算衍生物和灵摆怪兽（它们不去墓地）。
  冰晶只破坏表侧表示的水属性怪兽（ygopro 脚本的 `IsFaceup() and IsAttribute(ATTRIBUTE_WATER)`），自己的也破坏。
* 代价是解放怪兽、以场上的卡为对象的魔法陷阱卡（弩弓部队、电脑网交叉清除、威风妖怪旋风、威风妖怪龙卷，还有上面两张）：
  先解放再选对象，对象的编号是解放之后的局面里的（发动的卡、解放的怪兽、装备在它上面的卡都不能选；
  ygopro 脚本的 `desfilter` 也排除它们）。威风妖怪旋风、龙卷要解放「风属性的魔法师族」怪兽，两个条件都要满足。 -/

/-! ## 残局 182：雷轰

自己场上有巨斧袭击者（1700 攻），手卡是替罪羊（速攻魔法：4 只衍生物）和雷轰（通常魔法：破坏自己场上的所有怪兽，
每只给与对方 300 伤害）。对手场上没有卡。

巨斧袭击者直接攻击：1700。主要阶段 2 发动替罪羊，再发动雷轰破坏自己场上的 5 只怪兽：5 × 300 = 1500，一共 3200。
在主要阶段 1 就用雷轰的话巨斧袭击者没法攻击了，只有 1500。 -/

def puzzle182 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster], hand := [scapegoat, thunderCrash] } { lp }

/-- 巨斧袭击者直接攻击，主要阶段 2 发动替罪羊和雷轰 -/
theorem puzzle182_line :
    (puzzle182 3200).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .toMain2,
      .activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass] = true := by decide

theorem puzzle182_wins : (puzzle182 3200).Wins := by decide +kernel

theorem puzzle182_lp3201 : ¬ (puzzle182 3201).Wins := by decide +kernel

/-- 衍生物也算被破坏的怪兽（不进墓地）；里侧表示的怪兽也破坏、也算。雷轰要自己场上有怪兽才能发动
（只有对手场上有怪兽不行），是通常魔法，战斗阶段不能发动 -/
theorem puzzle182_rules :
    ((puzzle182 8000).run [.activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.monsters.length, s.me.grave.map (·.name))) =
      some (6500, 0, ["替罪羊", "巨斧袭击者", "雷轰"]) ∧
    ((State.setup { monsters := [kuriboh.toMonster .faceDown, axeRaider.toMonster], hand := [thunderCrash] } {}).run
      [.activate 0 none, .pass, .pass]).map (fun s => (s.opp.lp, s.me.grave.map (·.name))) =
      some (7400, ["栗子球", "巨斧袭击者", "雷轰"]) ∧
    ((State.setup { hand := [thunderCrash] } { monsters := [axeRaider.toMonster] }).run
      [.activate 0 none]).isSome = false ∧
    ((puzzle182 8000).run [.toBattle, .pass, .pass, .activate 1 none]).isSome = false := by decide

/-! ## 残局 183：冰晶

自己场上有大白鲨（水属性，1600 攻）和巨斧袭击者（地属性，1700 攻），盖放着冰晶（通常陷阱：破坏场上所有表侧表示的
水属性怪兽，每只送去墓地的给与对方 500 伤害）。对手场上有表侧攻击表示的要塞鲸（水属性，2350 攻）和
海原的女战士（水属性，1300 攻）。

冰晶连自己的大白鲨一起破坏：3 × 500 = 1500；巨斧袭击者直接攻击：1700，一共 3200。
先用大白鲨攻击海原的女战士（300）再发动冰晶的话只破坏 2 只（1000），一共 3000。 -/

def puzzle183 (lp : Nat) : State :=
  State.setup { monsters := [greatWhite.toMonster, axeRaider.toMonster], spellTraps := [diamondDust.toSet] }
    { lp, monsters := [fortressWhale.toMonster, amazonOfTheSeas.toMonster] }

/-- 发动冰晶破坏 3 只水属性怪兽，巨斧袭击者直接攻击 -/
theorem puzzle183_line :
    (puzzle183 3200).isLethal [.activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass] = true := by decide

theorem puzzle183_wins : (puzzle183 3200).Wins := by decide +kernel

theorem puzzle183_lp3201 : ¬ (puzzle183 3201).Wins := by decide +kernel

/-- 双方的水属性怪兽都破坏；里侧表示的水属性怪兽不破坏，场上没有表侧表示的水属性怪兽的话不能发动 -/
theorem puzzle183_rules :
    ((puzzle183 8000).run [.activateSet 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.monsters.map (·.name), s.opp.grave.map (·.name))) =
      some (6500, ["巨斧袭击者"], ["要塞鲸", "海原的女战士"]) ∧
    ((State.setup { monsters := [axeRaider.toMonster], spellTraps := [diamondDust.toSet] }
        { monsters := [amazonOfTheSeas.toMonster .faceDown, fortressWhale.toMonster] }).run
      [.activateSet 0 none, .pass, .pass]).map (fun s => (s.opp.lp, s.opp.monsters.map (·.name))) =
      some (7500, ["海原的女战士"]) ∧
    ((State.setup { monsters := [axeRaider.toMonster], spellTraps := [diamondDust.toSet] }
        { monsters := [amazonOfTheSeas.toMonster .faceDown] }).run [.activateSet 0 none]).isSome = false := by decide

/-! ## 残局 184：粗人对刺

自己场上有精灵剑士（战士族，1400 攻）和青眼白龙（龙族，3000 攻），盖放着粗人对刺（通常陷阱：解放 1 只战士族怪兽，
以场上 1 张卡为对象，那张卡破坏，破坏了的话抽 1 张），卡组是火球（500 伤害）。对手场上盖放着神圣防护罩 -反射镜力-。

攻击的话对手发动反射镜力，两只都破坏。粗人对刺解放精灵剑士（青眼白龙不是战士族）破坏反射镜力，抽到火球：
青眼白龙直接攻击 3000，火球 500，一共 3500。 -/

def puzzle184 (lp : Nat) : State :=
  State.setup
    { monsters := [celticGuardian.toMonster, blueEyesWhiteDragon.toMonster], spellTraps := [expendableDai.toSet],
      deck := [hinotama] }
    { lp, spellTraps := [mirrorForce.toSet] }

/-- 粗人对刺解放精灵剑士、破坏反射镜力，发动抽到的火球，青眼白龙直接攻击 -/
theorem puzzle184_line :
    (puzzle184 3500).isLethal [.activateSet 0 (some (.spellTrap .opp 0)) [0], .pass, .pass, .activate 0 none, .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle184_wins : (puzzle184 3500).Wins := by decide +kernel

theorem puzzle184_lp3501 : ¬ (puzzle184 3501).Wins := by decide +kernel

/-- 解放的要是战士族；卡组没有卡的话不能发动。对象的编号是解放之后的局面里的：解放精灵剑士之后自己场上的第 0 只是
青眼白龙。对象在结算前离场的话不抽卡：对手连锁发动火灵术-「红」解放了作为对象的火炎木人18。
鱼弹突击（解放 1 只鱼族怪兽）一样：解放大白鲨、以自己的魔法陷阱区的第 0 张为对象，那是反射镜力（鱼弹突击自己已经不算）。
精灵剑士攻击、粗人对刺把它解放的话，青眼白龙变成了守备表示时对手不能发动反射镜力（没有攻击表示的怪兽可以破坏），
青眼白龙是攻击表示的话可以 -/
theorem puzzle184_rules :
    ((puzzle184 8000).run [.activateSet 0 (some (.spellTrap .opp 0)) [1]]).isSome = false ∧
    ((State.setup { monsters := [celticGuardian.toMonster], spellTraps := [expendableDai.toSet] }
        { spellTraps := [mirrorForce.toSet] }).run [.activateSet 0 (some (.spellTrap .opp 0)) [0]]).isSome = false ∧
    ((puzzle184 8000).run [.activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.monsters.length, s.me.grave.map (·.name))) =
      some (["火球"], 0, ["精灵剑士", "青眼白龙", "粗人对刺"]) ∧
    ((State.setup { monsters := [celticGuardian.toMonster], spellTraps := [expendableDai.toSet], deck := [hinotama] }
        { monsters := [blazingInpachi.toMonster], spellTraps := [spiritualFireArtKurenai.toSet] }).run
      [.activateSet 0 (some (.monster .opp 0)) [0], .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.me.hand.length, s.me.deck.length, s.me.lp)) = some (0, 1, 6150) ∧
    ((State.setup
        { monsters := [greatWhite.toMonster], spellTraps := [fishDepthCharge.toSet, mirrorForce.toSet],
          deck := [hinotama] } {}).run [.activateSet 0 (some (.spellTrap .mine 0)) [0], .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.spellTraps.length, s.me.grave.map (·.name))) =
      some (["火球"], 0, ["大白鲨", "神圣防护罩 -反射镜力-", "鱼弹突击"]) ∧
    ((puzzle184 8000).run [.changePosition 1, .toBattle, .pass, .pass, .attack 0 none,
      .activateSet 0 (some (.monster .mine 0)) [0], .activateSet 0 none]).isSome = false ∧
    ((puzzle184 8000).run [.toBattle, .pass, .pass, .attack 0 none, .activateSet 0 (some (.monster .mine 0)) [0],
      .activateSet 0 none]).isSome = true := by decide +kernel

/-! ## 残局 185：弩弓部队

自己场上有里侧守备表示的栗子球和黑魔术师（2500 攻），盖放着弩弓部队（通常陷阱：解放 1 只怪兽，以对方场上 1 张卡为对象，
那张卡破坏）。对手场上盖放着魔法筒。

黑魔术师攻击的话对手发动魔法筒。弩弓部队解放里侧表示的栗子球（里侧的也可以），破坏魔法筒，黑魔术师直接攻击：2500。
把栗子球反转召唤、两只都攻击的话对手用魔法筒挡住黑魔术师，只有 300。 -/

def puzzle185 (lp : Nat) : State :=
  State.setup
    { monsters := [kuriboh.toMonster .faceDown, darkMagician.toMonster], spellTraps := [ballistaSquad.toSet] }
    { lp, spellTraps := [magicCylinder.toSet] }

/-- 弩弓部队解放里侧表示的栗子球、破坏魔法筒，黑魔术师直接攻击 -/
theorem puzzle185_line :
    (puzzle185 2500).isLethal [.activateSet 0 (some (.spellTrap .opp 0)) [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle185_wins : (puzzle185 2500).Wins := by decide +kernel

theorem puzzle185_lp2501 : ¬ (puzzle185 2501).Wins := by decide +kernel

/-- 弩弓部队只能以对方场上的卡为对象。电脑网交叉清除（速攻魔法）：解放的要是电子界族（黑魔术师不行），
解放骑狮机兽之后自己场上的第 0 只是黑魔术师 -/
theorem puzzle185_rules :
    ((puzzle185 8000).run [.activateSet 0 (some (.monster .mine 0)) [1]]).isSome = false ∧
    ((State.setup { monsters := [leotron.toMonster, darkMagician.toMonster], hand := [cynetCrosswipe] } {}).run
      [.activate 0 (some (.monster .mine 0)) [1]]).isSome = false ∧
    ((State.setup { monsters := [leotron.toMonster, darkMagician.toMonster], hand := [cynetCrosswipe] } {}).run
      [.activate 0 (some (.monster .mine 0)) [0], .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.grave.map (·.name))) =
      some (0, ["骑狮机兽", "黑魔术师", "电脑网交叉清除"]) := by decide

/-! ## 残局 186：威风妖怪旋风

自己场上有霞之谷的看守者（风属性魔法师族，1500 攻）和暗黑骑士 盖亚（2300 攻），手卡是威风妖怪旋风（速攻魔法：
解放 1 只风属性魔法师族怪兽，以对方场上 1 只怪兽为对象，那只怪兽破坏）。对手场上有表侧攻击表示的食人玩偶（1200 攻）
和守备表示的千年盾（3000 守）。

霞之谷的看守者攻击食人玩偶（300），然后在战斗阶段发动威风妖怪旋风解放它、破坏千年盾，盖亚直接攻击：2300，一共 2600。
先发动威风妖怪旋风的话，盖亚只能攻击食人玩偶：1100。 -/

def puzzle186 (lp : Nat) : State :=
  State.setup { monsters := [mistValleyWatcher.toMonster, gaiaTheFierceKnight.toMonster], hand := [majespecterCyclone] }
    { lp, monsters := [stuffedAnimal.toMonster, millenniumShield.toMonster .defense] }

/-- 霞之谷的看守者攻击食人玩偶，再发动威风妖怪旋风解放它、破坏千年盾，盖亚直接攻击 -/
theorem puzzle186_line :
    (puzzle186 2600).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .activate 0 (some (.monster .opp 0)) [0], .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle186_wins : (puzzle186 2600).Wins := by decide +kernel

theorem puzzle186_lp2601 : ¬ (puzzle186 2601).Wins := by decide +kernel

/-- 解放的要是风属性的魔法师族：飞鱼（风属性鱼族）、黑魔术师（暗属性魔法师族）都不行；
对象只能是对方场上的怪兽（自己的怪兽、对方的魔法陷阱卡都不行）。威风妖怪龙卷（通常陷阱）把对象除外，不进墓地 -/
theorem puzzle186_rules :
    ((State.setup { monsters := [flyingFish.toMonster, darkMagician.toMonster], hand := [majespecterCyclone] }
        { monsters := [axeRaider.toMonster] }).run [.activate 0 (some (.monster .opp 0)) [0]]).isSome = false ∧
    ((State.setup { monsters := [flyingFish.toMonster, darkMagician.toMonster], hand := [majespecterCyclone] }
        { monsters := [axeRaider.toMonster] }).run [.activate 0 (some (.monster .opp 0)) [1]]).isSome = false ∧
    ((State.setup { monsters := [mistValleyWatcher.toMonster, darkMagician.toMonster], hand := [majespecterCyclone] }
        { monsters := [axeRaider.toMonster], spellTraps := [mirrorForce.toSet] }).run
      [.activate 0 (some (.monster .mine 0)) [0]]).isSome = false ∧
    ((State.setup { monsters := [mistValleyWatcher.toMonster, darkMagician.toMonster], hand := [majespecterCyclone] }
        { monsters := [axeRaider.toMonster], spellTraps := [mirrorForce.toSet] }).run
      [.activate 0 (some (.spellTrap .opp 0)) [0]]).isSome = false ∧
    ((State.setup { monsters := [mistValleyWatcher.toMonster], spellTraps := [majespecterTornado.toSet] }
        { monsters := [millenniumShield.toMonster .defense] }).run
      [.activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass]).map
      (fun s => (s.opp.banished.map (·.name), s.opp.grave.length, s.me.grave.map (·.name))) =
      some (["千年盾"], 0, ["霞之谷的看守者", "威风妖怪龙卷"]) := by decide

/-! ## 残局 187：二重旋风

自己场上有黑魔术师（2500 攻）、暗黑骑士 盖亚（2300 攻）和表侧表示的超重力网（永续陷阱：场上 4 星以上的怪兽
不能攻击），手卡是二重旋风（速攻魔法：以自己场上 1 张魔法·陷阱卡和对方场上 1 张魔法·陷阱卡为对象，那些卡破坏）。
对手场上盖放着神圣防护罩 -反射镜力-。

二重旋风破坏自己的超重力网和对手的反射镜力，两只怪兽直接攻击：4800。 -/

def puzzle187 (lp : Nat) : State :=
  State.setup
    { monsters := [darkMagician.toMonster, gaiaTheFierceKnight.toMonster], spellTraps := [gravityBind.toFaceUp],
      hand := [doubleCyclone] }
    { lp, spellTraps := [mirrorForce.toSet] }

/-- 二重旋风破坏超重力网和反射镜力，两只怪兽直接攻击 -/
theorem puzzle187_line :
    (puzzle187 4800).isLethal [.activate 0 (some (.cards [⟨.mine, false, 0⟩, ⟨.opp, false, 0⟩])) [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle187_wins : (puzzle187 4800).Wins := by decide +kernel

theorem puzzle187_lp4801 : ¬ (puzzle187 4801).Wins := by decide +kernel

/-- 第一个对象是自己的魔法·陷阱卡、第二个是对方的：以自己的怪兽为对象、顺序反过来、只选对方的 1 张都不行；
自己场上没有别的魔法·陷阱卡的话不能发动。结算之后两张都进了墓地 -/
theorem puzzle187_rules :
    ((puzzle187 8000).run [.activate 0 (some (.cards [⟨.mine, false, 0⟩, ⟨.opp, false, 0⟩])) [], .pass, .pass]).map
      (fun s => (s.me.grave.map (·.name), s.opp.grave.map (·.name))) =
      some (["超重力网", "二重旋风"], ["神圣防护罩 -反射镜力-"]) ∧
    ((puzzle187 8000).run [.activate 0 (some (.cards [⟨.mine, true, 0⟩, ⟨.opp, false, 0⟩])) []]).isSome = false ∧
    ((puzzle187 8000).run [.activate 0 (some (.cards [⟨.opp, false, 0⟩, ⟨.mine, false, 0⟩])) []]).isSome = false ∧
    ((puzzle187 8000).run [.activate 0 (some (.cards [⟨.opp, false, 0⟩])) []]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster], hand := [doubleCyclone] }
        { spellTraps := [mirrorForce.toSet] }).run
      [.activate 0 (some (.cards [⟨.mine, false, 0⟩, ⟨.opp, false, 0⟩])) []]).isSome = false := by decide +kernel

/-! ## 残局 188：超兽的咆哮

自己场上有精灵剑士（1400 攻）和青眼白龙（3000 攻），手卡是超兽的咆哮（速攻魔法：以自己场上 1 只怪兽和对方场上
1 张卡为对象，那些卡破坏；这个卡名的卡 1 回合只能发动 1 张）。对手场上有表侧攻击表示的食人玩偶（1200 攻）和
守备表示的千年盾（3000 守）。

精灵剑士攻击食人玩偶（200），然后在战斗阶段发动超兽的咆哮破坏精灵剑士和千年盾，青眼白龙直接攻击：3000，
一共 3200。先发动的话青眼白龙只能攻击食人玩偶：1800。 -/

def puzzle188 (lp : Nat) : State :=
  State.setup
    { monsters := [celticGuardian.toMonster, blueEyesWhiteDragon.toMonster], hand := [finalBringerOfTheEndTimes] }
    { lp, monsters := [stuffedAnimal.toMonster, millenniumShield.toMonster .defense] }

/-- 精灵剑士攻击食人玩偶，超兽的咆哮破坏精灵剑士和千年盾，青眼白龙直接攻击 -/
theorem puzzle188_line :
    (puzzle188 3200).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .activate 0 (some (.cards [⟨.mine, true, 0⟩, ⟨.opp, true, 0⟩])) [], .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle188_wins : (puzzle188 3200).Wins := by decide +kernel

theorem puzzle188_lp3201 : ¬ (puzzle188 3201).Wins := by decide +kernel

/-- 两个对象都是对方的、都是自己的都不行；这个卡名的卡 1 回合只能发动 1 张：第一张结算之后第二张不能发动 -/
theorem puzzle188_rules :
    ((puzzle188 8000).run [.activate 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩])) []]).isSome = false ∧
    ((puzzle188 8000).run [.activate 0 (some (.cards [⟨.mine, true, 0⟩, ⟨.mine, true, 1⟩])) []]).isSome = false ∧
    ((State.setup
        { monsters := [celticGuardian.toMonster, blueEyesWhiteDragon.toMonster],
          hand := [finalBringerOfTheEndTimes, finalBringerOfTheEndTimes] }
        { monsters := [stuffedAnimal.toMonster, millenniumShield.toMonster .defense] }).run
      [.activate 0 (some (.cards [⟨.mine, true, 0⟩, ⟨.opp, true, 0⟩])) [], .pass, .pass,
       .activate 0 (some (.cards [⟨.mine, true, 0⟩, ⟨.opp, true, 0⟩])) []]).isSome = false := by decide +kernel

/-! ## 残局 189：神鸟攻击

自己场上有鹰身女郎（鸟兽族，1300 攻）和黑魔术师（2500 攻），盖放着神鸟攻击（通常陷阱：解放自己场上 1 只鸟兽族怪兽，
以场上 2 张卡为对象，那些卡破坏）。对手场上有守备表示的千年盾（3000 守），盖放着魔法筒。

神鸟攻击解放鹰身女郎，破坏千年盾和魔法筒，黑魔术师直接攻击：2500。 -/

def puzzle189 (lp : Nat) : State :=
  State.setup { monsters := [harpieLady.toMonster, darkMagician.toMonster], spellTraps := [icarusAttack.toSet] }
    { lp, monsters := [millenniumShield.toMonster .defense], spellTraps := [magicCylinder.toSet] }

/-- 神鸟攻击解放鹰身女郎，破坏千年盾和魔法筒，黑魔术师直接攻击 -/
theorem puzzle189_line :
    (puzzle189 2500).isLethal [.activateSet 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, false, 0⟩])) [0], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle189_wins : (puzzle189 2500).Wins := by decide +kernel

theorem puzzle189_lp2501 : ¬ (puzzle189 2501).Wins := by decide +kernel

/-- 两张盖放的崩界的守护龙（通常陷阱：解放自己场上 1 只龙族怪兽，以场上 2 张卡为对象，那些卡破坏；
这个卡名的卡 1 回合只能发动 1 张） -/
def guardragonField : State :=
  State.setup
    { monsters := [blueEyesWhiteDragon.toMonster, blueEyesWhiteDragon.toMonster, darkMagician.toMonster],
      spellTraps := [guardragonCataclysm.toSet, guardragonCataclysm.toSet] }
    { monsters := [millenniumShield.toMonster .defense, stuffedAnimal.toMonster],
      spellTraps := [magicCylinder.toSet, mirrorForce.toSet] }

/-- 神鸟攻击解放的要是鸟兽族（黑魔术师不行），对象要正好 2 张。崩界的守护龙解放的要是龙族（黑魔术师不行），
对象的编号是解放之后的；第一张结算之后，第二张不能发动 -/
theorem puzzle189_rules :
    ((puzzle189 8000).run [.activateSet 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, false, 0⟩])) [1]]).isSome = false ∧
    ((puzzle189 8000).run [.activateSet 0 (some (.cards [⟨.opp, true, 0⟩])) [0]]).isSome = false ∧
    (guardragonField.run [.activateSet 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, false, 0⟩])) [2]]).isSome = false ∧
    (guardragonField.run [.activateSet 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, false, 0⟩])) [0], .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.monsters.map (·.name), s.opp.spellTraps.length)) =
      some (["青眼白龙", "黑魔术师"], ["食人玩偶"], 1) ∧
    (guardragonField.run [.activateSet 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, false, 0⟩])) [0], .pass, .pass,
      .activateSet 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, false, 0⟩])) [0]]).isSome = false := by decide +kernel

/-! ## 残局 190：双龙卷

自己场上有黑魔术师（2500 攻），手卡是双龙卷（速攻魔法：丢弃 1 张手卡，以场上最多 2 张魔法·陷阱卡为对象，
那些卡破坏）和火球（通常魔法：给与对方 500 伤害）。对手场上盖放着神圣防护罩 -反射镜力- 和魔法筒。

把火球作为代价丢弃，双龙卷破坏两张陷阱卡，黑魔术师直接攻击：2500。用火球的话只有 500。 -/

def puzzle190 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [twinTwisters, hinotama] }
    { lp, spellTraps := [mirrorForce.toSet, magicCylinder.toSet] }

/-- 丢弃火球，双龙卷破坏反射镜力和魔法筒，黑魔术师直接攻击 -/
theorem puzzle190_line :
    (puzzle190 2500).isLethal [.activate 0 (some (.cards [⟨.opp, false, 0⟩, ⟨.opp, false, 1⟩])) [0], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle190_wins : (puzzle190 2500).Wins := by decide +kernel

theorem puzzle190_lp2501 : ¬ (puzzle190 2501).Wins := by decide +kernel

/-- 只选 1 张也可以；两张的顺序反过来不算另一种选法；不能以怪兽为对象；要丢弃 1 张手卡
（先用了火球就没有可以丢弃的手卡了） -/
theorem puzzle190_rules :
    ((puzzle190 8000).run [.activate 0 (some (.cards [⟨.opp, false, 1⟩])) [0], .pass, .pass]).map
      (fun s => (s.me.grave.map (·.name), s.opp.grave.map (·.name))) =
      some (["火球", "双龙卷"], ["魔法筒"]) ∧
    ((puzzle190 8000).run [.activate 0 (some (.cards [⟨.opp, false, 1⟩, ⟨.opp, false, 0⟩])) [0]]).isSome = false ∧
    ((puzzle190 8000).run [.activate 0 (some (.cards [⟨.mine, true, 0⟩, ⟨.opp, false, 0⟩])) [0]]).isSome = false ∧
    ((puzzle190 8000).run [.activate 0 (some (.cards [⟨.opp, false, 0⟩, ⟨.opp, false, 1⟩])) []]).isSome = false ∧
    ((puzzle190 8000).run [.activate 1 none [], .pass, .pass,
      .activate 0 (some (.cards [⟨.opp, false, 0⟩, ⟨.opp, false, 1⟩])) []]).isSome = false := by
  decide +kernel

/-! ## 残局 191：沙尘之大风暴

自己手卡是两张火球（给与对方 500 伤害），盖放着沙尘之大风暴（通常陷阱：以场上最多 2 张魔法·陷阱卡为对象，
那些卡破坏；这张卡发动的回合，自己不能进行战斗阶段）。对手手卡有两张卡，盖放着两张魔法干扰阵（反击陷阱：
丢弃 1 张手卡，魔法卡的发动无效并破坏）。

沙尘之大风暴破坏两张魔法干扰阵，两张火球：1000。不发动的话两张火球都会被无效，只破坏 1 张的话只有 500。 -/

def puzzle191 (lp : Nat) : State :=
  State.setup { hand := [hinotama, hinotama], spellTraps := [heavyStormDuster.toSet] }
    { lp, hand := [kuriboh, kuriboh], spellTraps := [magicJammer.toSet, magicJammer.toSet] }

/-- 沙尘之大风暴破坏两张魔法干扰阵，再发动两张火球 -/
theorem puzzle191_line :
    (puzzle191 1000).isLethal [.activateSet 0 (some (.cards [⟨.opp, false, 0⟩, ⟨.opp, false, 1⟩])) [], .pass, .pass,
      .activate 0 none [], .pass, .pass, .activate 0 none [], .pass, .pass] = true := by decide +kernel

theorem puzzle191_wins : (puzzle191 1000).Wins := by decide +kernel

theorem puzzle191_lp1001 : ¬ (puzzle191 1001).Wins := by decide +kernel

/-- 发动之后这回合不能进入战斗阶段；盖放的卡不能以自己为对象；进行过战斗阶段的话不能发动
（没进行过的话可以） -/
theorem puzzle191_rules :
    ((puzzle191 8000).run [.activateSet 0 (some (.cards [⟨.opp, false, 0⟩])) [], .pass, .pass, .toBattle]).isSome =
      false ∧
    ((puzzle191 8000).run [.activateSet 0 (some (.cards [⟨.mine, false, 0⟩])) []]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster], spellTraps := [heavyStormDuster.toSet] }
        { spellTraps := [magicJammer.toSet] }).run
      [.toBattle, .pass, .pass, .toMain2, .activateSet 0 (some (.cards [⟨.opp, false, 0⟩])) []]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster], spellTraps := [heavyStormDuster.toSet] }
        { spellTraps := [magicJammer.toSet] }).run
      [.activateSet 0 (some (.cards [⟨.opp, false, 0⟩])) []]).isSome = true := by
  decide +kernel

/-! ## 残局 192：死亡流星

自己场上有黑魔术师（2500 攻），手卡是死亡流星（通常魔法：对方基本分比 3000 多的场合才能发动，给与对方 1000 伤害）。
对手场上没有卡。

先发动死亡流星（对方 3500，比 3000 多），再直接攻击：3500。先攻击的话对方只剩 1000，主要阶段 2 就发动不了死亡流星了。
对方的基本分是 3000 的话反而赢不了：死亡流星发动不了，只有直接攻击的 2500（2500 以下又能赢）。 -/

def puzzle192 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [meteorOfDestruction] } { lp }

/-- 死亡流星给与 1000 伤害，黑魔术师直接攻击 -/
theorem puzzle192_line :
    (puzzle192 3500).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide

theorem puzzle192_wins : (puzzle192 3500).Wins := by decide +kernel

theorem puzzle192_lp3501 : ¬ (puzzle192 3501).Wins := by decide +kernel

theorem puzzle192_lp3000 : ¬ (puzzle192 3000).Wins := by decide +kernel

theorem puzzle192_lp2500 : (puzzle192 2500).Wins := by decide +kernel

/-- 对方 3001 可以发动、3000 不行；先攻击的话主要阶段 2 发动不了；给与对方 1000 伤害 -/
theorem puzzle192_rules :
    ((puzzle192 3001).run [.activate 0 none]).isSome = true ∧
    ((puzzle192 3000).run [.activate 0 none]).isSome = false ∧
    ((puzzle192 3500).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .toMain2,
      .activate 0 none]).isSome = false ∧
    ((puzzle192 8000).run [.activate 0 none, .pass, .pass]).map (fun s => s.opp.lp) = some 7000 := by
  decide

/-! ## 残局 193：古之叶

自己基本分 8500，手卡是红色药剂（回复 500 基本分）和古之叶（通常魔法：自己基本分 9000 以上的场合，支付 2000 基本分，
抽 2 张），卡组是两张火球（给与对方 500 伤害）。对手场上没有卡。

红色药剂回复到 9000，古之叶支付 2000 抽 2 张火球：1000。8500 的时候古之叶发动不了。 -/

def puzzle193 (lp : Nat) : State :=
  State.setup { lp := 8500, hand := [redMedicine, ancientLeaf], deck := [hinotama, hinotama] } { lp }

/-- 红色药剂回复到 9000，古之叶抽 2 张火球 -/
theorem puzzle193_line :
    (puzzle193 1000).isLethal [.activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass, .activate 0 none, .pass,
      .pass, .activate 0 none, .pass, .pass] = true := by decide

theorem puzzle193_wins : (puzzle193 1000).Wins := by decide +kernel

theorem puzzle193_lp1001 : ¬ (puzzle193 1001).Wins := by decide +kernel

/-- 8500 的时候古之叶发动不了；发动之后自己 7000，抽到两张火球；卡组只有 1 张的话发动不了 -/
theorem puzzle193_rules :
    ((puzzle193 8000).run [.activate 1 none]).isSome = false ∧
    ((puzzle193 8000).run [.activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.me.hand.map (·.name), s.me.deck.length)) = some (7000, ["火球", "火球"], 0) ∧
    ((State.setup { lp := 9000, hand := [ancientLeaf], deck := [hinotama] } {}).run [.activate 0 none]).isSome =
      false := by
  decide

/-! ## 残局 194：生命转换

自己基本分只有 100。自己场上有黑魔术师（2500 攻），盖着生命转换（通常陷阱：双方基本分相差 8000 以上的场合才能发动，
双方的基本分变成 3000），手卡是火球（给与对方 500 伤害）。对手基本分 8100。

生命转换让对方变成 3000，火球和直接攻击：3000。对方的基本分越多越好：8099 的话相差不到 8000，生命转换发动不了，
赢不了；20000 的话也是变成 3000，能赢。对方 3001～8099 都赢不了。 -/

def puzzle194 (lp : Nat) : State :=
  State.setup { lp := 100, monsters := [darkMagician.toMonster], hand := [hinotama],
                spellTraps := [lifeEqualizer.toSet] } { lp }

/-- 生命转换让对方变成 3000，火球和黑魔术师直接攻击 -/
theorem puzzle194_line :
    (puzzle194 8100).isLethal [.activateSet 0 none, .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle194_wins : (puzzle194 8100).Wins := by decide +kernel

theorem puzzle194_lp8099 : ¬ (puzzle194 8099).Wins := by decide +kernel

theorem puzzle194_lp20000 : (puzzle194 20000).Wins := by decide +kernel

theorem puzzle194_lp3001 : ¬ (puzzle194 3001).Wins := by decide +kernel

/-- 相差 7999 发动不了；对方 20000 也变成 3000；自己多 8000 以上也能发动（双方都变成 3000） -/
theorem puzzle194_rules :
    ((puzzle194 8099).run [.activateSet 0 none]).isSome = false ∧
    ((puzzle194 20000).run [.activateSet 0 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp)) =
      some (3000, 3000) ∧
    ((State.setup { lp := 9000, spellTraps := [lifeEqualizer.toSet] } { lp := 1000 }).run
      [.activateSet 0 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp)) = some (3000, 3000) := by
  decide

/-! ## 残局 195：对手的生命转换和宇宙旋风

自己基本分 9999，场上有黑魔术师（2500 攻），手卡是旋风（速攻魔法：以场上 1 张魔法·陷阱卡为对象破坏）和
宇宙旋风（速攻魔法：支付 1000 基本分，以场上 1 张魔法·陷阱卡为对象除外）。对手基本分 1000，盖着生命转换
（双方基本分相差 8000 以上的场合才能发动，双方的基本分变成 3000）。

双方相差 8999，对手随时可以发动生命转换，变成 3000 的话黑魔术师就打不死了。宇宙旋风的代价在发动时就支付了：
自己变成 8999，相差不到 8000，对手已经不能连锁生命转换；再直接攻击：2500。用旋风的话对手连锁生命转换。
自己基本分是 10000 的话，支付 1000 之后还相差 8000，赢不了。 -/

def puzzle195 (lp : Nat) : State :=
  State.setup { lp, monsters := [darkMagician.toMonster], hand := [mysticalSpaceTyphoon, cosmicCyclone] }
    { lp := 1000, spellTraps := [lifeEqualizer.toSet] }

/-- 宇宙旋风支付 1000 基本分（对手不能连锁生命转换），黑魔术师直接攻击 -/
theorem puzzle195_line :
    (puzzle195 9999).isLethal [.activate 1 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle195_wins : (puzzle195 9999).Wins := by decide +kernel

theorem puzzle195_lp10000 : ¬ (puzzle195 10000).Wins := by decide +kernel

/-- 旋风的话对手连锁生命转换，双方都变成 3000；宇宙旋风支付了代价之后对手不能连锁生命转换 -/
theorem puzzle195_rules :
    ((puzzle195 9000).run [.activate 0 (some (.spellTrap .opp 0)), .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.opp.lp)) = some (3000, 3000) ∧
    ((puzzle195 9000).run [.activate 1 (some (.spellTrap .opp 0)), .activateSet 0 none]).isSome = false := by
  decide +kernel

/-! ## 残局 196：伤停补时和洗脑

自己基本分只有 100。自己场上有黑魔术师（2500 攻），盖着伤停补时（通常陷阱：对方基本分 4000 以上的场合，
自己的基本分变成比对方少 1000），手卡是洗脑（支付 800 基本分，得到对方 1 只表侧表示怪兽的控制权）。
对手基本分 5500，场上有青眼白龙（3000 攻）。

伤停补时让自己变成 4500，才付得起洗脑的 800；拿过青眼白龙，两只都直接攻击：5500。
对方的基本分不到 4000 的话伤停补时发动不了，反而赢不了。 -/

def puzzle196 (lp : Nat) : State :=
  State.setup { lp := 100, monsters := [darkMagician.toMonster], hand := [brainControl],
                spellTraps := [lossTime.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 伤停补时让自己变成 4500，洗脑拿过青眼白龙，两只直接攻击 -/
theorem puzzle196_line :
    (puzzle196 5500).isLethal [.activateSet 0 none, .pass, .pass, .activate 0 (some (.take .opp 0 .main)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle196_wins : (puzzle196 5500).Wins := by decide +kernel

theorem puzzle196_lp5501 : ¬ (puzzle196 5501).Wins := by decide +kernel

theorem puzzle196_lp3999 : ¬ (puzzle196 3999).Wins := by decide +kernel

/-- 对方不到 4000 发动不了；基本分 100 付不起洗脑；发动之后自己 4500；已经比对方少 1000 的话发动不了 -/
theorem puzzle196_rules :
    ((puzzle196 3999).run [.activateSet 0 none]).isSome = false ∧
    ((puzzle196 5500).run [.activate 0 (some (.take .opp 0 .main))]).isSome = false ∧
    ((puzzle196 5500).run [.activateSet 0 none, .pass, .pass]).map (fun s => s.me.lp) = some 4500 ∧
    ((State.setup { lp := 4000, spellTraps := [lossTime.toSet] } { lp := 5000 }).run [.activateSet 0 none]).isSome =
      false := by
  decide

/-! ## 残局 197：对活路的希望

自己基本分 1500，场上有青眼白龙（3000 攻），盖着对活路的希望（通常陷阱：对方基本分比自己多 1000 以上的场合，
支付 1000 基本分，双方基本分每相差 2000 抽 1 张），卡组是死亡流星（对方基本分比 3000 多的场合，1000 伤害）和
昼夜的大火灾（800 伤害）。对手基本分 4800。

支付 1000 之后相差 4300，抽 2 张；先发动死亡流星，再发动昼夜的大火灾，青眼白龙直接攻击：4800。
抽几张看的是支付了代价之后的基本分：支付之前只相差 3300，只够抽 1 张。 -/

def puzzle197 (lp : Nat) : State :=
  State.setup { lp := 1500, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [hopeForEscape.toSet],
                deck := [meteorOfDestruction, ookazi] } { lp }

/-- 对活路的希望抽 2 张，死亡流星、昼夜的大火灾，青眼白龙直接攻击 -/
theorem puzzle197_line :
    (puzzle197 4800).isLethal [.activateSet 0 none, .pass, .pass, .activate 0 none, .pass, .pass, .activate 0 none,
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle197_wins : (puzzle197 4800).Wins := by decide +kernel

theorem puzzle197_lp4801 : ¬ (puzzle197 4801).Wins := by decide +kernel

/-- 对方没有多 1000 以上的话发动不了；支付之后自己 500，抽到死亡流星和昼夜的大火灾；对方 4000 的话只抽 1 张；
卡组只有 1 张的话发动不了（支付之前只相差 3300，只抽 1 张；支付之后相差 4300，要抽 2 张） -/
theorem puzzle197_rules :
    ((puzzle197 2499).run [.activateSet 0 none]).isSome = false ∧
    ((puzzle197 4800).run [.activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.me.hand.map (·.name))) = some (500, ["死亡流星", "昼夜的大火灾"]) ∧
    ((puzzle197 4000).run [.activateSet 0 none, .pass, .pass]).map (fun s => s.me.hand.map (·.name)) =
      some ["死亡流星"] ∧
    ((State.setup { lp := 1500, spellTraps := [hopeForEscape.toSet], deck := [ookazi] } { lp := 4800 }).run
      [.activateSet 0 none]).isSome = false := by
  decide

/-! ## 残局 198：英豪礼物

自己场上有两只青眼白龙（3000 攻）和黑魔术师（2500 攻），盖着英豪礼物（通常陷阱：对方基本分 2000 以下的场合，
对方的基本分变成 8000，自己抽 2 张；1 回合只能发动 1 张），卡组是两张旋风。对手基本分 2000，
盖着神圣防护罩 -反射镜力- 和魔法筒。

直接攻击的话反射镜力把怪兽全破坏。英豪礼物让对方变成 8000、抽 2 张旋风，破坏反射镜力和魔法筒，三只直接攻击：8500。
对方 2001 的话英豪礼物发动不了，赢不了。 -/

def puzzle198 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, blueEyesWhiteDragon.toMonster, darkMagician.toMonster],
                spellTraps := [heroicGift.toSet], deck := [mysticalSpaceTyphoon, mysticalSpaceTyphoon] }
    { lp, spellTraps := [mirrorForce.toSet, magicCylinder.toSet] }

/-- 英豪礼物抽 2 张旋风，破坏反射镜力和魔法筒，三只直接攻击 -/
theorem puzzle198_line :
    (puzzle198 2000).isLethal [.activateSet 0 none, .pass, .pass, .activate 0 (some (.spellTrap .opp 0)), .pass, .pass,
      .activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle198_wins : (puzzle198 2000).Wins := by decide +kernel

theorem puzzle198_lp2001 : ¬ (puzzle198 2001).Wins := by decide +kernel

/-- 对方变成 8000，自己抽 2 张；同一方的身份转换连锁两张只交换一次；双方基本分一样的话身份转换发动不了；卡组只有 1 张的话英豪礼物发动不了 -/
theorem puzzle198_rules :
    ((puzzle198 2000).run [.activateSet 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.hand.length)) = some (8000, 2) ∧
    ((State.setup { lp := 5000, hand := [tradingPlaces, tradingPlaces] } { lp := 1000 }).run
      [.activate 0 none, .pass, .activate 0 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp)) =
      some (1000, 5000) ∧
    ((State.setup { hand := [tradingPlaces] } {}).run [.activate 0 none]).isSome = false ∧
    ((State.setup { spellTraps := [heroicGift.toSet], deck := [hinotama] } { lp := 1000 }).run
      [.activateSet 0 none]).isSome = false := by
  decide

/-! ## 残局 199：伏兵和雷击

手卡是血腥魔兽人（1900 攻）和雷击（对方场上的怪兽全部破坏）。对手场上有青眼白龙（3000 攻），盖着伏兵（通常陷阱：
对方通常召唤、反转召唤怪兽时，从手卡把 1 只 4 星以下的暗属性怪兽特殊召唤），手卡是碎块人（暗属性 4 星，
850 攻 / 1800 守），1900 基本分。

先发动雷击的话，之后召唤血腥魔兽人时对手用伏兵叫出守备表示的碎块人挡住攻击。要先召唤：伏兵只能在召唤成功时发动，
对手这时不发动就没有机会了；发动的话，之后的雷击把青眼白龙和碎块人一起破坏，血腥魔兽人直接攻击：1900。 -/

def puzzle199 (oppSet : List SetCard) (lp : Nat) : State :=
  State.setup { hand := [vorseRaider, raigeki] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], hand := [blocker], spellTraps := oppSet }

/-- 召唤血腥魔兽人，对手发动伏兵、守备表示特殊召唤碎块人；雷击破坏两只，直接攻击 -/
theorem puzzle199_line :
    (puzzle199 [hiddenSoldiers.toSet] 1900).isLethal [.summon 0 [], .pass, .activateSet 0 none, .pass, .pass,
      .choose (some (.hand 0 true)), .activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass] = true := by decide

theorem puzzle199_wins : (puzzle199 [hiddenSoldiers.toSet] 1900).Wins := by decide +kernel

theorem puzzle199_lp1901 : ¬ (puzzle199 [hiddenSoldiers.toSet] 1901).Wins := by decide +kernel

/-- 先发动雷击的话赢不了（对手没有伏兵的话可以） -/
theorem puzzle199_raigeki_first :
    (puzzle199 [hiddenSoldiers.toSet] 1900).hasWinAfter [.activate 1 none, .pass, .pass] = false ∧
    (puzzle199 [] 1900).hasWinAfter [.activate 1 none, .pass, .pass] = true := by decide +kernel

/-- 伏兵结算时对手选碎块人和表示形式；手卡没有能特殊召唤的怪兽的话伏兵不能发动；召唤之前（开放状态）也不能发动 -/
theorem puzzle199_rules :
    ((puzzle199 [hiddenSoldiers.toSet] 1900).run [.summon 0 [], .pass, .activateSet 0 none, .pass, .pass,
      .choose (some (.hand 0 true))]).map (fun s => s.opp.monsters.map fun m => (m.name, m.pos)) =
      some [("青眼白龙", .attack), ("碎块人", .defense)] ∧
    ((State.setup { hand := [vorseRaider] } { spellTraps := [hiddenSoldiers.toSet] }).run
      [.summon 0 [], .pass, .activateSet 0 none]).isSome = false ∧
    ((puzzle199 [hiddenSoldiers.toSet] 1900).run [.toBattle, .pass, .activateSet 0 none]).isSome = false := by
  decide

/-! ## 残局 200：自己的激流葬

自己盖着激流葬（通常陷阱：怪兽召唤·反转召唤·特殊召唤时，场上的怪兽全部破坏），手卡是血腥魔兽人（1900 攻）和
死者苏生。对手场上有青眼白龙（3000 攻）和黑魔术师（2500 攻），3000 基本分。

激流葬哪一方召唤都能发动：召唤血腥魔兽人，自己马上发动激流葬，双方的怪兽全部破坏；再用死者苏生把对手墓地的
青眼白龙特殊召唤，直接攻击：3000。没有怪兽召唤的时候激流葬不能发动，墓地里没有怪兽的时候死者苏生也不能发动。 -/

def puzzle200 (mineSet : List SetCard) (lp : Nat) : State :=
  State.setup { hand := [vorseRaider, monsterReborn], spellTraps := mineSet }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster] }

/-- 召唤血腥魔兽人，发动激流葬；死者苏生特殊召唤对手墓地的青眼白龙，直接攻击 -/
theorem puzzle200_line :
    (puzzle200 [torrentialTribute.toSet] 3000).isLethal [.summon 0 [], .activateSet 0 none, .pass, .pass,
      .activate 0 (some (.grave .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle200_wins : (puzzle200 [torrentialTribute.toSet] 3000).Wins := by decide +kernel

theorem puzzle200_lp3001 : ¬ (puzzle200 [torrentialTribute.toSet] 3001).Wins := by decide +kernel

theorem puzzle200_no_trap : ¬ (puzzle200 [] 1).Wins := by decide +kernel

/-- 召唤之前不能发动；激流葬结算之后双方的怪兽都进了墓地；对手的激流葬也能响应自己的召唤 -/
theorem puzzle200_rules :
    ((puzzle200 [torrentialTribute.toSet] 3000).run [.activateSet 0 none]).isSome = false ∧
    ((puzzle200 [torrentialTribute.toSet] 3000).run [.summon 0 [], .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length, s.me.grave.map (·.name), s.opp.grave.map (·.name))) =
      some (0, 0, ["血腥魔兽人", "激流葬"], ["青眼白龙", "黑魔术师"]) ∧
    ((State.setup { hand := [vorseRaider] } { spellTraps := [torrentialTribute.toSet] }).run
      [.summon 0 [], .pass, .activateSet 0 none, .pass, .pass]).map (fun s => s.me.monsters.length) = some 0 := by
  decide

/-! ## 残局 201：奈落的落穴和灵摆召唤

自己的灵摆区是火蛋白石头龙头领（刻度 0）和迦楼加鲁之尸炼魔（刻度 9），手卡是 2 只血腥魔兽人（1900 攻）。
对手盖着奈落的落穴（通常陷阱：对方把攻击力 1500 以上的怪兽召唤·反转召唤·特殊召唤时，那些攻击力 1500 以上的怪兽
破坏并除外），1900 基本分，场上没有怪兽。

2 只一起灵摆召唤的话，奈落的落穴把 2 只一起除外。分开召唤：先通常召唤 1 只，再灵摆召唤另 1 只，奈落的落穴用在
哪一次都只能除外 1 只，剩下的那只直接攻击：1900。一起灵摆召唤的攻击力不到 1500 的怪兽留在场上；落穴不能响应
灵摆召唤。 -/

def puzzle201 (oppSet : List SetCard) (lp : Nat) : State :=
  State.setup { hand := [vorseRaider, vorseRaider],
                spellTraps := [fireOpalHead.toFaceUp, gallugalludTheEndlessEnigma.toFaceUp] }
    { lp, spellTraps := oppSet }

/-- 通常召唤血腥魔兽人（对手不发动），灵摆召唤另 1 只，对手用奈落的落穴除外它；通常召唤的那只直接攻击 -/
theorem puzzle201_line :
    (puzzle201 [bottomlessTrapHole.toSet] 1900).isLethal [.summon 0 [], .pass, .pass, .pendulum [(0, false)] none,
      .pass, .activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle201_wins : (puzzle201 [bottomlessTrapHole.toSet] 1900).Wins := by decide +kernel

theorem puzzle201_lp1901 : ¬ (puzzle201 [bottomlessTrapHole.toSet] 1901).Wins := by decide +kernel

/-- 2 只一起灵摆召唤的话一点伤害也造成不了 -/
theorem puzzle201_all_at_once :
    (puzzle201 [bottomlessTrapHole.toSet] 1).hasWinAfter [.pendulum [(0, false), (1, false)] none] = false := by
  decide +kernel

/-- 奈落的落穴把一起灵摆召唤的 2 只都除外；攻击力不到 1500 的岩石巨兵（1300 攻）留在场上；落穴不能响应灵摆召唤 -/
theorem puzzle201_rules :
    ((puzzle201 [bottomlessTrapHole.toSet] 1900).run [.pendulum [(0, false), (1, false)] none, .pass,
      .activateSet 0 none, .pass, .pass]).map (fun s => (s.me.monsters.length, s.me.banished.map (·.name))) =
      some (0, ["血腥魔兽人", "血腥魔兽人"]) ∧
    ((State.setup { hand := [vorseRaider, giantSoldierOfStone],
                    spellTraps := [fireOpalHead.toFaceUp, gallugalludTheEndlessEnigma.toFaceUp] }
        { spellTraps := [bottomlessTrapHole.toSet] }).run
      [.pendulum [(0, false), (1, false)] none, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.me.banished.map (·.name))) = some (["岩石巨兵"], ["血腥魔兽人"]) ∧
    ((puzzle201 [trapHole.toSet] 1900).run [.pendulum [(0, false)] none, .pass, .activateSet 0 none]).isSome =
      false := by
  decide

/-- 结算时再看一次：对奈落的落穴、落穴连锁发动月之书，自己的怪兽变成里侧表示，就不被破坏（陷阱卡送去墓地） -/
theorem puzzle201_moon :
    ((State.setup { hand := [vorseRaider, bookOfMoon],
                    spellTraps := [fireOpalHead.toFaceUp, gallugalludTheEndlessEnigma.toFaceUp] }
        { spellTraps := [bottomlessTrapHole.toSet] }).run
      [.pendulum [(0, false)] none, .pass, .activateSet 0 none, .activate 0 (some (.monster .mine 0)), .pass,
        .pass]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.pos)), s.me.banished.length, s.opp.grave.map (·.name))) =
      some ([("血腥魔兽人", .faceDown)], 0, ["奈落的落穴"]) ∧
    ((State.setup { hand := [vorseRaider, bookOfMoon] } { spellTraps := [trapHole.toSet] }).run
      [.summon 0 [], .pass, .activateSet 0 none, .activate 0 (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.pos)), s.opp.grave.map (·.name))) =
      some ([("血腥魔兽人", .faceDown)], ["落穴"]) := by
  decide +kernel

/-! ## 残局 202：对手的激流葬和旋风

自己场上有黑魔术师（2500 攻），手卡是血腥魔兽人（1900 攻）和旋风（魔法与陷阱区的 1 张卡破坏）。
对手盖着激流葬，4400 基本分，场上没有怪兽。

召唤血腥魔兽人的话，对手发动激流葬，黑魔术师也一起被破坏。先用旋风破坏激流葬（激流葬只能在召唤成功时发动，
不能连锁旋风），再召唤血腥魔兽人，两只直接攻击：4400。没有旋风的话只有黑魔术师的 2500。 -/

def puzzle202 (hand : List Card) (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := vorseRaider :: hand }
    { lp, spellTraps := [torrentialTribute.toSet] }

/-- 旋风破坏激流葬，召唤血腥魔兽人，两只直接攻击 -/
theorem puzzle202_line :
    (puzzle202 [mysticalSpaceTyphoon] 4400).isLethal [.activate 1 (some (.spellTrap .opp 0)), .pass, .pass,
      .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle202_wins : (puzzle202 [mysticalSpaceTyphoon] 4400).Wins := by decide +kernel

theorem puzzle202_lp4401 : ¬ (puzzle202 [mysticalSpaceTyphoon] 4401).Wins := by decide +kernel

theorem puzzle202_no_typhoon : (puzzle202 [] 2500).Wins ∧ ¬ (puzzle202 [] 2501).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- 召唤的话激流葬把双方的怪兽全部破坏；激流葬不能连锁旋风 -/
theorem puzzle202_rules :
    ((puzzle202 [mysticalSpaceTyphoon] 4400).run [.summon 0 [], .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.grave.map (·.name))) = some (0, ["黑魔术师", "血腥魔兽人"]) ∧
    ((puzzle202 [mysticalSpaceTyphoon] 4400).run [.activate 1 (some (.spellTrap .opp 0)), .activateSet 0 none]).isSome =
      false := by
  decide


/-! # 第五十九部分：从以下效果选择 1 个发动

「从以下效果选择 1 个发动」的魔法陷阱卡（`Card.alt`）：发动时选一个效果（`Card.pick`）。动作的对象不是
`Target.alt`、`Target.altAt` 的话发动的是第 1 个效果；`.alt k` 是第 `k + 2` 个效果（不取对象），`.altAt k t`
也是它、对象是 `t`。能不能发动、对象合不合适都按选的效果判断，连锁上记着选的那个效果。ygopro 里是发动时的
`Duel.SelectOption`（只列出现在能发动的效果：隐居者的猛毒药、闪电风暴），或者每个效果是一个发动（治安战警队对决：
共用「1 回合 1 张」的次数）。 -/

/-! ## 残局 203：两张隐居者的猛毒药

自己场上有黑魔术师（2500 攻），手卡是隐居者的猛毒药（速攻魔法：从以下效果选择 1 个发动。●自己回复 1200 基本分。
●给与对方 800 伤害）。对手盖着另一张隐居者的猛毒药，场上没有怪兽。

选伤害的效果、再直接攻击：3300。对手可以连锁自己的那张、选回复 1200 基本分，所以对手 2100 基本分以下才赢得了；
对手没有盖着那张的话 3300 以下都赢得了。选回复的效果的话只有 2500。 -/

def puzzle203 (oppSet : List SetCard) (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [poisonOfTheOldMan] } { lp, spellTraps := oppSet }

/-- 选伤害的效果；对手连锁自己的那张、选回复 1200 基本分；再直接攻击 -/
theorem puzzle203_line :
    (puzzle203 [poisonOfTheOldMan.toSet] 2100).isLethal [.activate 0 (some (.alt 0)), .activateSet 0 none, .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle203_wins : (puzzle203 [poisonOfTheOldMan.toSet] 2100).Wins := by decide +kernel

theorem puzzle203_lp2101 : ¬ (puzzle203 [poisonOfTheOldMan.toSet] 2101).Wins := by decide +kernel

theorem puzzle203_no_set : (puzzle203 [] 3300).Wins ∧ ¬ (puzzle203 [] 3301).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- 选回复的效果就赢不了 -/
theorem puzzle203_heal_first : (puzzle203 [] 3300).hasWinAfter [.activate 0 none, .pass, .pass] = false := by
  decide +kernel

/-- 两个效果：回复 1200 基本分、给与对方 800 伤害；只有两个效果，都不取对象。对手连锁时也可以选伤害 -/
theorem puzzle203_rules :
    ((puzzle203 [] 3300).run [.activate 0 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp)) =
      some (9200, 3300) ∧
    ((puzzle203 [] 3300).run [.activate 0 (some (.alt 1))]).isSome = false ∧
    ((puzzle203 [] 3300).run [.activate 0 (some (.altAt 0 (.monster .mine 0)))]).isSome = false ∧
    ((puzzle203 [poisonOfTheOldMan.toSet] 2100).run [.activate 0 (some (.alt 0)), .activateSet 0 (some (.alt 0)),
      .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp)) = some (7200, 1300) := by
  decide

/-! ## 残局 204：闪电风暴

手卡是闪电风暴（通常魔法：自己场上没有表侧表示的卡存在的场合，从以下效果选择 1 个发动。●对方场上的攻击表示怪兽
全部破坏。●对方场上的魔法·陷阱卡全部破坏；1 回合只能发动 1 张）、血腥魔兽人（1900 攻）和旋风。
对手场上有攻击表示的青眼白龙（3000 攻），盖着神圣防护罩 -反射镜力-，1900 基本分。

召唤了血腥魔兽人的话自己场上有表侧表示的怪兽，闪电风暴就发动不了了。所以先发动闪电风暴、选第 1 个效果破坏
青眼白龙，再用旋风破坏反射镜力，召唤血腥魔兽人直接攻击：1900。选第 2 个效果的话青眼白龙还在。 -/

def puzzle204 (hand : List Card) (lp : Nat) : State :=
  State.setup { hand := lightningStorm :: vorseRaider :: hand }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }

/-- 闪电风暴破坏青眼白龙，旋风破坏反射镜力，召唤血腥魔兽人直接攻击 -/
theorem puzzle204_line :
    (puzzle204 [mysticalSpaceTyphoon] 1900).isLethal [.activate 0 none, .pass, .pass,
      .activate 1 (some (.spellTrap .opp 0)), .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle204_wins : (puzzle204 [mysticalSpaceTyphoon] 1900).Wins := by decide +kernel

theorem puzzle204_lp1901 : ¬ (puzzle204 [mysticalSpaceTyphoon] 1901).Wins := by decide +kernel

/-- 没有旋风的话反射镜力挡住攻击 -/
theorem puzzle204_no_typhoon : ¬ (puzzle204 [] 1).Wins := by decide +kernel

/-- 先召唤的话闪电风暴发动不了；选第 2 个效果的话青眼白龙还在 -/
theorem puzzle204_order :
    (puzzle204 [mysticalSpaceTyphoon] 1900).hasWinAfter [.summon 1 [], .pass, .pass] = false ∧
    (puzzle204 [mysticalSpaceTyphoon] 1900).hasWinAfter [.activate 0 (some (.alt 0)), .pass, .pass] = false := by
  decide +kernel

/-- 第 2 个效果只破坏魔法·陷阱卡；里侧表示的怪兽不算表侧表示的卡；守备表示的怪兽不被第 1 个效果破坏，没有攻击表示
怪兽的话第 1 个效果发动不了；1 回合只能发动 1 张；表侧表示的场地魔法也算 -/
theorem puzzle204_rules :
    ((puzzle204 [mysticalSpaceTyphoon] 1900).run [.activate 0 (some (.alt 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.spellTraps.length, s.opp.grave.map (·.name))) =
      some (1, 0, ["神圣防护罩 -反射镜力-"]) ∧
    ((puzzle204 [mysticalSpaceTyphoon] 1900).run [.summon 1 [], .pass, .pass, .activate 0 none]).isSome = false ∧
    ((puzzle204 [mysticalSpaceTyphoon] 1900).run [.set 1 [], .activate 0 none, .pass, .pass]).map
      (fun s => s.opp.monsters.length) = some 0 ∧
    ((State.setup { hand := [lightningStorm] }
        { monsters := [blueEyesWhiteDragon.toMonster .defense], spellTraps := [mirrorForce.toSet] }).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [lightningStorm] }
        { monsters := [blueEyesWhiteDragon.toMonster .defense], spellTraps := [mirrorForce.toSet] }).run
      [.activate 0 (some (.alt 0)), .pass, .pass]).map (fun s => (s.opp.monsters.length, s.opp.spellTraps.length)) =
      some (1, 0) ∧
    ((State.setup { hand := [lightningStorm, lightningStorm] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }).run
      [.activate 0 none, .pass, .pass, .activate 0 (some (.alt 0))]).isSome = false ∧
    ((State.setup { hand := [lightningStorm], spellTraps := [faceUp forest] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run [.activate 0 none]).isSome = false := by
  decide

/-! ## 残局 205：治安战警队对决

治安战警队 拔刃者（S-Force Edge Razor）· 效果怪兽 · 密码 91864689：暗属性 4 星电子界族，1500 攻 / 1300 守。
它的效果（召唤·特殊召唤成功时从手卡把别的「治安战警队」怪兽攻击表示特殊召唤；自己的「治安战警队」怪兽正对面的
对方怪兽不能作为连接 3 以上的怪兽的连接素材）导入不了，这里照着它的数值写：残局 205 里手卡没有别的「治安战警队」
怪兽，也没有连接召唤，用不到它的效果。
差分测试把它当作真卡（`DiffTest.standIns`）。 -/

def sForceEdgeRazor : Card :=
  { name := "治安战警队 拔刃者",
    kind := .monster { level := 4, atk := 1500, dfn := 1300, race := .cyberse, attr := .dark },
    series := ["S-Force"] }

/-! 手卡是治安战警队对决（速攻魔法：从以下效果选择 1 个发动。●从手卡把 1 只「治安战警队」怪兽守备表示特殊召唤。
●以自己墓地 1 只「治安战警队」怪兽为对象，那只怪兽加入手卡；1 回合只能发动 1 张）、治安战警队 拔刃者（1500 攻）
和恶魔召唤（6 星，2500 攻）。对手场上什么都没有。

通常召唤拔刃者直接攻击只有 1500。用治安战警队对决的第 1 个效果把拔刃者守备表示特殊召唤（守备表示不能攻击），
解放它上级召唤恶魔召唤，直接攻击：2500。 -/

def puzzle205 (lp : Nat) : State :=
  State.setup { hand := [sForceShowdown, sForceEdgeRazor, summonedSkull] } { lp }

/-- 第 1 个效果把拔刃者守备表示特殊召唤，解放它上级召唤恶魔召唤，直接攻击 -/
theorem puzzle205_line :
    (puzzle205 2500).isLethal [.activate 0 none, .pass, .pass, .choose (some (.hand 0 true)), .summon 0 [0], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle205_wins : (puzzle205 2500).Wins := by decide +kernel

theorem puzzle205_lp2501 : ¬ (puzzle205 2501).Wins := by decide +kernel

/-- 第 1 个效果只能守备表示特殊召唤；第 2 个效果把墓地的「治安战警队」怪兽加入手卡；手卡没有「治安战警队」怪兽的话
第 1 个效果发动不了，墓地没有的话第 2 个效果发动不了；两个效果共用 1 回合 1 张 -/
theorem puzzle205_rules :
    ((puzzle205 2500).run [.activate 0 none, .pass, .pass, .choose (some (.hand 0 false))]).isSome = false ∧
    ((puzzle205 2500).run [.activate 0 none, .pass, .pass, .choose (some (.hand 0 true))]).map
      (fun s => s.me.monsters.map fun m => (m.name, m.pos)) = some [("治安战警队 拔刃者", .defense)] ∧
    ((State.setup { hand := [sForceShowdown], grave := [sForceEdgeRazor] } {}).run
      [.activate 0 (some (.altAt 0 (.grave .mine 0))), .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.grave.map (·.name))) = some (["治安战警队 拔刃者"], ["治安战警队对决"]) ∧
    ((State.setup { hand := [sForceShowdown], grave := [sForceEdgeRazor] } {}).run [.activate 0 none]).isSome =
      false ∧
    ((State.setup { hand := [sForceShowdown, sForceEdgeRazor] } {}).run
      [.activate 0 (some (.altAt 0 (.grave .mine 0)))]).isSome = false ∧
    ((State.setup { hand := [sForceShowdown, sForceShowdown], grave := [sForceEdgeRazor] } {}).run
      [.activate 0 (some (.altAt 0 (.grave .mine 0))), .pass, .pass, .activate 0 none]).isSome = false := by
  decide


/-! # 第六十部分：把这张卡变成里侧守备表示

「1 回合 1 次：可以把这张卡变成里侧守备表示」的起动效果（`TrigEffect.turnSet`）：这一环记着发动的怪兽自己，结算时
它还表侧表示的话变成里侧守备表示。效果改变表示形式不算改变表示形式（ygopro 不设 `STATUS_CANNOT_CHANGE_FORM`），
所以这回合没有召唤、没有改变过表示形式、没有攻击的话，之后还能反转召唤，「反转召唤成功时」的效果
（`TrigWhen.flipSummoned`）诱发。「1 回合 1 次」变成里侧表示也不重置（`MonsterSpec.keepsOnce`），反转召唤之后
这回合不能再发动。 -/

/-! ## 残局 206：隐形鸟

自己场上有上一回合召唤的隐形鸟（3 星，700 攻 / 1700 守。①：自己主要阶段才能发动。这张卡变成里侧守备表示
（1 回合只有 1 次）。②：这张卡反转召唤成功的场合发动。给与对方 1000 伤害）。对手场上什么都没有。

直接攻击只有 700。先把隐形鸟变成里侧守备表示，再反转召唤：给与对方 1000 伤害，再直接攻击：1700。
对手盖着月之书的话，可以在攻击宣言时把隐形鸟变成里侧表示，只剩 1000；在发动①的时候连锁月之书也没用：
隐形鸟变成了里侧表示，①什么都不做，还是能反转召唤。 -/

def puzzle206 (oppSet : List SetCard) (lp : Nat) : State :=
  State.setup { monsters := [stealthBird.toMonster] } { lp, spellTraps := oppSet }

/-- 变成里侧守备表示，反转召唤（②的效果给与 1000 伤害），直接攻击 -/
theorem puzzle206_line :
    (puzzle206 [] 1700).isLethal [.ignite 0 [] none, .pass, .pass, .changePosition 0, .trigger 0 none, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle206_wins : (puzzle206 [] 1700).Wins := by decide +kernel

theorem puzzle206_lp1701 : ¬ (puzzle206 [] 1701).Wins := by decide +kernel

/-- 对手盖着月之书的话只能赢到 1000 -/
theorem puzzle206_moon : (puzzle206 [bookOfMoon.toSet] 1000).Wins ∧ ¬ (puzzle206 [bookOfMoon.toSet] 1001).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- ①结算之后隐形鸟是里侧守备表示，「1 回合 1 次」用过了；反转召唤之后不能再发动①；在①的时候连锁月之书的话
①什么都不做，「1 回合 1 次」还是用过了，还能反转召唤、②给与 1000 伤害；这回合召唤的隐形鸟变成里侧表示之后不能反转
召唤；被攻击翻开的隐形鸟的②不诱发 -/
theorem puzzle206_rules :
    ((puzzle206 [] 1700).run [.ignite 0 [] none, .pass, .pass]).map
      (fun s => s.me.monsters.map fun m => (m.pos, m.onceUsed)) = some [(.faceDown, true)] ∧
    ((puzzle206 [] 1700).run [.ignite 0 [] none, .pass, .pass, .changePosition 0, .trigger 0 none, .pass, .pass,
      .ignite 0 [] none]).isSome = false ∧
    ((puzzle206 [bookOfMoon.toSet] 8000).run [.ignite 0 [] none, .activateSet 0 (some (.monster .mine 0)), .pass,
      .pass, .changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map fun m => (m.pos, m.onceUsed), s.opp.lp)) = some ([(.attack, true)], 7000) ∧
    ((puzzle206 [bookOfMoon.toSet] 8000).run [.ignite 0 [] none, .activateSet 0 (some (.monster .mine 0)), .pass,
      .pass, .ignite 0 [] none]).isSome = false ∧
    ((State.setup { hand := [stealthBird] } {}).run [.summon 0 [], .pass, .pass, .ignite 0 [] none, .pass, .pass,
      .changePosition 0]).isSome = false ∧
    ((State.setup { monsters := [vorseRaider.toMonster] } { monsters := [stealthBird.toMonster .faceDown] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.opp.lp, s.pending.length, s.opp.grave.map (·.name))) = some (8000, 0, ["隐形鸟"]) := by
  decide +kernel

/-! ## 残局 207：圣甲虫群

自己场上有上一回合召唤的圣甲虫群（3 星，500 攻 / 1000 守。1 回合 1 次可以变回里侧守备表示。这张卡反转召唤成功时，
破坏对方场上 1 只怪兽），手卡是血腥魔兽人（1900 攻）。对手场上有青眼白龙（3000 攻）。

圣甲虫群变成里侧守备表示再反转召唤，破坏青眼白龙；召唤血腥魔兽人，两只直接攻击：2400。 -/

def puzzle207 (lp : Nat) : State :=
  State.setup { monsters := [swarmOfScarabs.toMonster], hand := [vorseRaider] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 变成里侧守备表示，反转召唤破坏青眼白龙，召唤血腥魔兽人，两只直接攻击 -/
theorem puzzle207_line :
    (puzzle207 2400).isLethal [.ignite 0 [] none, .pass, .pass, .changePosition 0,
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle207_wins : (puzzle207 2400).Wins := by decide +kernel

theorem puzzle207_lp2401 : ¬ (puzzle207 2401).Wins := by decide +kernel

/-! ## 残局 208：蝗虫的军势

自己场上有上一回合召唤的蝗虫的军势（3 星，1000 攻 / 500 守。1 回合 1 次可以变回里侧守备表示。这张卡反转召唤成功时，
破坏对方场上 1 张魔法·陷阱卡）和血腥魔兽人（1900 攻）。对手盖着神圣防护罩 -反射镜力-。

直接进入战斗阶段的话，反射镜力把两只都破坏。蝗虫的军势变成里侧守备表示再反转召唤，破坏反射镜力，两只直接攻击：2900。 -/

def puzzle208 (lp : Nat) : State :=
  State.setup { monsters := [swarmOfLocusts.toMonster, vorseRaider.toMonster] }
    { lp, spellTraps := [mirrorForce.toSet] }

/-- 变成里侧守备表示，反转召唤破坏反射镜力，两只直接攻击 -/
theorem puzzle208_line :
    (puzzle208 2900).isLethal [.ignite 0 [] none, .pass, .pass, .changePosition 0,
      .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle208_wins : (puzzle208 2900).Wins := by decide +kernel

theorem puzzle208_lp2901 : ¬ (puzzle208 2901).Wins := by decide +kernel

/-- 直接进入战斗阶段就赢不了 -/
theorem puzzle208_battle_first : (puzzle208 1).hasWinAfter [.toBattle, .pass, .pass] = false := by decide +kernel

/-- 死亡骆驼反转召唤成功时抽 1 张；石像迎击炮只有变成里侧守备表示的效果，反转召唤之后不能再发动；
里侧表示的怪兽不能发动 -/
theorem puzzle208_rules :
    ((State.setup { monsters := [desLacooda.toMonster], deck := [ookazi, ookazi] } {}).run
      [.ignite 0 [] none, .pass, .pass, .changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.deck.length)) = some (["昼夜的大火灾"], 1) ∧
    ((State.setup { monsters := [moaiInterceptorCannons.toMonster] } {}).run
      [.ignite 0 [] none, .pass, .pass, .changePosition 0]).map
      (fun s => (s.me.monsters.map fun m => (m.pos, m.onceUsed), s.pending.length)) = some ([(.attack, true)], 0) ∧
    ((State.setup { monsters := [moaiInterceptorCannons.toMonster] } {}).run
      [.ignite 0 [] none, .pass, .pass, .changePosition 0, .pass, .pass, .ignite 0 [] none]).isSome = false ∧
    ((State.setup { monsters := [moaiInterceptorCannons.toMonster .faceDown] } {}).run [.ignite 0 [] none]).isSome =
      false := by
  decide +kernel


/-! # 第六十一部分：可以作为 2 只的数量解放

「上级召唤满足某种条件的怪兽的场合，这张卡可以作为 2 只的数量解放」（`MonsterSpec.doubleTribute`）：上级召唤、
上级盖放的解放只数不超过要解放的数量，算作的数量合计不少于它（`State.tributeOk`）。效果无效的话只算 1 只，
里侧表示也算 2 只（ygopro 的 `field::get_summon_release_list`：`EFFECT_DOUBLE_TRIBUTE` 是单体效果，不看表示形式，
`STATUS_DISABLED` 的话不适用）。 -/

/-! ## 残局 209：帝王海马

自己场上有帝王海马（4 星，1700 攻。光属性怪兽上级召唤的场合，这张卡可以作为 2 只的数量解放）和血腥魔兽人
（1900 攻），手卡是青眼白龙（光属性，8 星，3000 攻）。对手场上什么都没有。

不召唤直接攻击是 3600；解放两只召唤青眼白龙只有 3000。只解放帝王海马召唤青眼白龙，和血腥魔兽人一起直接攻击：4900。 -/

def puzzle209 (lp : Nat) : State :=
  State.setup { monsters := [kaiserSeaHorse.toMonster, vorseRaider.toMonster], hand := [blueEyesWhiteDragon] } { lp }

/-- 只解放帝王海马召唤青眼白龙，两只直接攻击 -/
theorem puzzle209_line :
    (puzzle209 4900).isLethal [.summon 0 [0], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle209_wins : (puzzle209 4900).Wins := by decide +kernel

theorem puzzle209_lp4901 : ¬ (puzzle209 4901).Wins := by decide +kernel

/-- 帝王海马和别的怪兽一起解放也可以（2 只）；里侧表示的帝王海马也算 2 只，上级盖放也一样；暗属性的黑魔术师不行；
禁忌的圣杯让帝王海马的效果无效之后只算 1 只，要再解放 1 只 -/
theorem puzzle209_rules :
    ((puzzle209 8000).run [.summon 0 [0, 1]]).map (fun s => (s.me.monsters.map (·.name), s.me.grave.length)) =
      some (["青眼白龙"], 2) ∧
    ((State.setup { monsters := [kaiserSeaHorse.toMonster .faceDown], hand := [blueEyesWhiteDragon] } {}).run
      [.summon 0 [0]]).isSome = true ∧
    ((State.setup { monsters := [kaiserSeaHorse.toMonster], hand := [blueEyesWhiteDragon] } {}).run
      [.set 0 [0]]).map (fun s => s.me.monsters.map fun m => (m.name, m.pos)) = some [("青眼白龙", .faceDown)] ∧
    ((State.setup { monsters := [kaiserSeaHorse.toMonster], hand := [darkMagician] } {}).run
      [.summon 0 [0]]).isSome = false ∧
    ((State.setup { monsters := [kaiserSeaHorse.toMonster, vorseRaider.toMonster],
                    hand := [forbiddenChalice, blueEyesWhiteDragon] } {}).run
      [.activate 0 (some (.monster .mine 0)), .pass, .pass, .summon 0 [0]]).isSome = false ∧
    ((State.setup { monsters := [kaiserSeaHorse.toMonster, vorseRaider.toMonster],
                    hand := [forbiddenChalice, blueEyesWhiteDragon] } {}).run
      [.activate 0 (some (.monster .mine 0)), .pass, .pass, .summon 0 [0, 1]]).isSome = true := by
  decide

/-! ## 残局 210：双价体和帝王海马

自己场上有双价体（4 星，1700 攻。暗属性怪兽上级召唤的场合，这张卡可以作为 2 只的数量解放）和帝王海马（1700 攻），
手卡是黑魔术师（暗属性，7 星，2500 攻）和青眼白龙（光属性，8 星，3000 攻）。对手场上什么都没有。

解放双价体召唤黑魔术师是 4200；解放帝王海马召唤青眼白龙，和双价体一起直接攻击：4700。 -/

def puzzle210 (lp : Nat) : State :=
  State.setup { monsters := [doubleCoston.toMonster, kaiserSeaHorse.toMonster],
                hand := [darkMagician, blueEyesWhiteDragon] } { lp }

/-- 解放帝王海马召唤青眼白龙，两只直接攻击 -/
theorem puzzle210_line :
    (puzzle210 4700).isLethal [.summon 1 [1], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle210_wins : (puzzle210 4700).Wins := by decide +kernel

theorem puzzle210_lp4701 : ¬ (puzzle210 4701).Wins := by decide +kernel

/-- 双价体可以单独解放召唤黑魔术师，不能单独解放召唤青眼白龙；帝王海马反过来 -/
theorem puzzle210_rules :
    ((puzzle210 8000).run [.summon 0 [0]]).isSome = true ∧ ((puzzle210 8000).run [.summon 1 [0]]).isSome = false ∧
    ((puzzle210 8000).run [.summon 0 [1]]).isSome = false := by
  decide

/-! ## 残局 211：圣构体

自己场上有圣构体（4 星，1500 攻。光属性的通常怪兽上级召唤的场合，这张卡可以作为 2 只的数量解放）和血腥魔兽人
（1900 攻），手卡是雷魔神-桑迦（光属性的效果怪兽，7 星，2600 攻）和青眼白龙（光属性的通常怪兽，3000 攻）。
对手场上什么都没有。

桑迦不是通常怪兽，要解放两只，只有 2600；解放圣构体召唤青眼白龙，和血腥魔兽人一起直接攻击：4900。 -/

def puzzle211 (lp : Nat) : State :=
  State.setup { monsters := [lightEffigy.toMonster, vorseRaider.toMonster],
                hand := [sangaOfTheThunder, blueEyesWhiteDragon] } { lp }

/-- 解放圣构体召唤青眼白龙，两只直接攻击 -/
theorem puzzle211_line :
    (puzzle211 4900).isLethal [.summon 1 [0], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle211_wins : (puzzle211 4900).Wins := by decide +kernel

theorem puzzle211_lp4901 : ¬ (puzzle211 4901).Wins := by decide +kernel

/-- 圣构体不能单独解放召唤桑迦，和血腥魔兽人一起可以；暗构体可以单独解放召唤黑魔术师 -/
theorem puzzle211_rules :
    ((puzzle211 8000).run [.summon 0 [0]]).isSome = false ∧ ((puzzle211 8000).run [.summon 0 [0, 1]]).isSome = true ∧
    ((State.setup { monsters := [darkEffigy.toMonster], hand := [darkMagician] } {}).run
      [.summon 0 [0]]).isSome = true := by
  decide

/-! # 第六十二部分：可以不用解放作召唤

「……的场合，这张卡可以不用解放作召唤」（`MonsterSpec.freeSummon`）：条件成立、主要怪兽区有空位的话，5 星以上的
这张卡也可以不解放通常召唤（`State.freeSummonOk`）。只是召唤，不能盖放（ygopro 的 `EFFECT_SUMMON_PROC`，没有
`EFFECT_SET_PROC`）；条件不成立的话照常解放。 -/

/-! ## 残局 212：电子鲨

自己场上有里侧守备表示的彩虹鱼（水属性，4 星，1800 攻），手卡是电子鲨（5 星，2100 攻。自己场上有水属性怪兽表侧表示
存在的场合，这张卡可以不用解放作召唤）。对手场上什么都没有。

里侧表示的彩虹鱼不算；解放彩虹鱼召唤电子鲨只有 2100。先反转召唤彩虹鱼，再不解放召唤电子鲨，两只直接攻击：3900。 -/

def puzzle212 (lp : Nat) : State :=
  State.setup { monsters := [c7ColoredFish.toMonster .faceDown], hand := [cyberShark] } { lp }

/-- 反转召唤彩虹鱼，不解放召唤电子鲨，两只直接攻击 -/
theorem puzzle212_line :
    (puzzle212 3900).isLethal [.changePosition 0, .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle212_wins : (puzzle212 3900).Wins := by decide +kernel

theorem puzzle212_lp3901 : ¬ (puzzle212 3901).Wins := by decide +kernel

/-- 彩虹鱼里侧表示时不能不解放召唤，解放它可以；不能不解放盖放；次世代热炉人（场上有表侧表示的次世代控制员）、
星间龙 秒差龙（场上有表侧表示的 8 星怪兽）、光神机-樱火（没有条件）一样；强力侵略者看对方场上的怪兽，里侧表示的也算 -/
theorem puzzle212_rules :
    ((puzzle212 8000).run [.summon 0 []]).isSome = false ∧
    ((puzzle212 8000).run [.summon 0 [0]]).map (fun s => s.me.monsters.map (·.name)) = some ["电子鲨"] ∧
    ((puzzle212 8000).run [.changePosition 0, .pass, .pass, .set 0 []]).isSome = false ∧
    ((State.setup { monsters := [genexController.toMonster], hand := [genexFurnace] } {}).run
      [.summon 0 []]).isSome = true ∧
    ((State.setup { monsters := [genexController.toMonster .faceDown], hand := [genexFurnace] } {}).run
      [.summon 0 []]).isSome = false ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [parsecTheInterstellarDragon] } {}).run
      [.summon 0 []]).isSome = true ∧
    ((State.setup { hand := [majesticMechOhka] } {}).run [.summon 0 []]).isSome = true ∧
    ((State.setup { hand := [mistArchfiend] } {}).run [.set 0 []]).isSome = false ∧
    ((State.setup { hand := [powerInvader] }
        { monsters := [ancientSorcerer.toMonster .faceDown, alligatorsSword.toMonster .faceDown] }).run
      [.summon 0 []]).isSome = true := by
  decide

/-! ## 残局 213：疾风之暗黑骑士 盖亚

自己场上有血腥魔兽人（1900 攻），手卡是突进（速攻魔法，攻击力上升 700）和疾风之暗黑骑士 盖亚（7 星，2300 攻。
这张卡是自己手卡只有 1 张的场合，这张卡可以不用解放作召唤）。对手场上什么都没有。

手卡有 2 张，盖亚不能不解放召唤；解放血腥魔兽人召唤盖亚再用突进只有 3000。先用突进让手卡只剩盖亚，不解放召唤盖亚，
两只直接攻击：4900。 -/

def puzzle213 (lp : Nat) : State :=
  State.setup { monsters := [vorseRaider.toMonster], hand := [rushRecklessly, swiftGaiaTheFierceKnight] } { lp }

/-- 突进加在血腥魔兽人上，不解放召唤盖亚，两只直接攻击 -/
theorem puzzle213_line :
    (puzzle213 4900).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle213_wins : (puzzle213 4900).Wins := by decide +kernel

theorem puzzle213_lp4901 : ¬ (puzzle213 4901).Wins := by decide +kernel

/-- 手卡有 2 张时不能不解放召唤盖亚（7 星要解放 2 只，只解放 1 只也不行）；用了突进之后可以 -/
theorem puzzle213_rules :
    ((puzzle213 8000).run [.summon 1 []]).isSome = false ∧ ((puzzle213 8000).run [.summon 1 [0]]).isSome = false ∧
    ((puzzle213 8000).run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .summon 0 []]).map
      (fun s => s.me.monsters.map (·.name)) = some ["血腥魔兽人", "疾风之暗黑骑士 盖亚"] := by
  decide

/-! ## 残局 214：强力侵略者

自己场上有血腥魔兽人（1900 攻），手卡是强力侵略者（5 星，2200 攻。对方场上有怪兽 2 只以上存在的场合，这张卡可以
不用解放作召唤）和地割（破坏对方场上攻击力最低的 1 只表侧表示怪兽）。对手场上有古代魔导士（1000 攻）和
翼龙战士（1500 攻）。

先用地割的话对方只剩 1 只，强力侵略者要解放才能召唤。先不解放召唤强力侵略者，再用地割破坏古代魔导士，
强力侵略者攻击翼龙战士（700），血腥魔兽人直接攻击：2600。 -/

def puzzle214 (lp : Nat) : State :=
  State.setup { monsters := [vorseRaider.toMonster], hand := [powerInvader, fissure] }
    { lp, monsters := [ancientSorcerer.toMonster, alligatorsSword.toMonster] }

/-- 不解放召唤强力侵略者，地割破坏古代魔导士，强力侵略者攻击翼龙战士，血腥魔兽人直接攻击 -/
theorem puzzle214_line :
    (puzzle214 2600).isLethal [.summon 0 [], .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle214_wins : (puzzle214 2600).Wins := by decide +kernel

theorem puzzle214_lp2601 : ¬ (puzzle214 2601).Wins := by decide +kernel

/-- 地割之后对方只有 1 只，不能不解放召唤强力侵略者，解放血腥魔兽人可以 -/
theorem puzzle214_rules :
    ((puzzle214 8000).run [.activate 1 none, .pass, .pass, .summon 0 []]).isSome = false ∧
    ((puzzle214 8000).run [.activate 1 none, .pass, .pass, .summon 0 [0]]).isSome = true := by
  decide

/-! # 第六十三部分：只在伤害步骤内的攻击力变化

「……的场合，这张卡的攻击力只在伤害步骤内上升（下降）n」（`MonsterSpec.inBattle`）：只在攻击宣言之后的伤害步骤里、
只对进行战斗的两只怪兽算进去（`State.battleMod`）。攻击宣言时发动的陷阱卡（魔法筒）看到的还是原本的攻击力。
条件看这次战斗：是不是这张卡攻击、是不是直接攻击，战斗的对方怪兽的属性、是不是通常怪兽、在不在额外怪兽区。
里侧守备表示的攻击对象先翻开，翻开之后才看它的属性。 -/

/-! ## 残局 215：冲刺战士和魔法筒

自己 1000 基本分，场上有冲刺战士（600 攻。这张卡攻击的场合，伤害步骤内攻击力上升 1200）和电子化明星（1200 攻。
这张卡直接攻击的场合，伤害步骤内攻击力上升 500）。对手场上没有怪兽，盖放着魔法筒（对方怪兽的攻击宣言时，
那次攻击无效，给与对方那只怪兽的攻击力数值的伤害）。

魔法筒在攻击宣言时发动，那时冲刺战士的攻击力还是 600；电子化明星的攻击被弹回的话是 1200，自己就输了。
所以先用冲刺战士攻击：对手不发动魔法筒的话，直接攻击 1800；发动的话自己剩 400，电子化明星再直接攻击 1700。
对手 1700 基本分正好。自己只有 600 基本分的话，冲刺战士被弹回的 600 伤害也受不起。 -/

def puzzle215 (me opp : Nat) : State :=
  State.setup { lp := me, monsters := [dashWarrior.toMonster, etoileCyber.toMonster] }
    { lp := opp, spellTraps := [magicCylinder.toSet] }

/-- 冲刺战士直接攻击，对手用魔法筒弹回（600 伤害），电子化明星直接攻击 -/
theorem puzzle215_line :
    (puzzle215 1000 1700).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle215_wins : (puzzle215 1000 1700).Wins := by decide +kernel

theorem puzzle215_lp1701 : ¬ (puzzle215 1000 1701).Wins := by decide +kernel

/-- 自己的基本分要比冲刺战士原本的攻击力多 -/
theorem puzzle215_my_lp : (puzzle215 601 1700).Wins ∧ ¬ (puzzle215 600 1).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- 魔法筒给与的伤害是攻击宣言时的攻击力：冲刺战士 600，电子化明星 1200；直接攻击的伤害是 1800、1700；
攻击怪兽时电子化明星不上升，冲刺战士上升（古代魔导士 1000 攻：200、800） -/
theorem puzzle215_rules :
    ((puzzle215 1000 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass,
      .pass]).map (·.me.lp) = some 400 ∧
    ((puzzle215 1000 8000).run [.toBattle, .pass, .pass, .attack 1 none, .pass, .activateSet 0 none, .pass,
      .pass]).map (·.me.lp) = some 0 ∧
    ((puzzle215 1000 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map
      (·.opp.lp) = some 6200 ∧
    ((puzzle215 1000 8000).run [.toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass]).map
      (·.opp.lp) = some 6300 ∧
    ((State.setup { monsters := [etoileCyber.toMonster] } { monsters := [ancientSorcerer.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 7800 ∧
    ((State.setup { monsters := [dashWarrior.toMonster] } { monsters := [ancientSorcerer.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 7200 := by
  decide

/-! ## 残局 216：蒸汽机人和正义盟军 风哮怪

自己场上有紫翠玉龙（光属性，2000 攻）和血腥魔兽人（暗属性，1900 攻），手卡是突进（速攻魔法，攻击力上升 700）。
对手场上有蒸汽机人（1800 攻。这张卡攻击对方怪兽的场合，伤害步骤内攻击力上升 500；被对方怪兽攻击的场合，
伤害步骤内攻击力下降 500）和正义盟军 风哮怪（1900 攻。和光属性的表侧表示怪兽战斗的场合，伤害步骤内攻击力上升 700）。

蒸汽机人被攻击时只有 1300；风哮怪被紫翠玉龙攻击时有 2600，被血腥魔兽人攻击时还是 1900。
突进加在血腥魔兽人上攻击风哮怪（2600 - 1900 = 700），紫翠玉龙攻击蒸汽机人（2000 - 1300 = 700）：1400。
突进加在紫翠玉龙上攻击风哮怪只有 100。 -/

def puzzle216 (lp : Nat) : State :=
  State.setup { monsters := [alexandriteDragon.toMonster, vorseRaider.toMonster], hand := [rushRecklessly] }
    { lp, monsters := [steamroid.toMonster, allyOfJusticeRudra.toMonster] }

/-- 突进加在血腥魔兽人上攻击风哮怪，紫翠玉龙攻击蒸汽机人 -/
theorem puzzle216_line :
    (puzzle216 1400).isLethal [.activate 0 (some (.monster .mine 1)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 1), .pass, .pass, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle216_wins : (puzzle216 1400).Wins := by decide +kernel

theorem puzzle216_lp1401 : ¬ (puzzle216 1401).Wins := by decide +kernel

/-- 突进加在紫翠玉龙上攻击风哮怪：2700 - 2600 = 100；不加的话紫翠玉龙被破坏，自己受到 600；
血腥魔兽人攻击风哮怪是同归于尽；血腥魔兽人攻击蒸汽机人：1900 - 1300 = 600 -/
theorem puzzle216_rules :
    ((puzzle216 8000).run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 1), .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 7900 ∧
    ((puzzle216 8000).run [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.lp, s.me.monsters.length)) = some (7400, 1) ∧
    ((puzzle216 8000).run [.toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length)) = some (1, 1) ∧
    ((puzzle216 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass]).map
      (·.opp.lp) = some 7400 := by
  decide

/-! ## 残局 217：人狮兽和复王龙EX

自己场上有人狮兽（1500 攻。和通常怪兽以外的怪兽战斗的场合，伤害步骤内攻击力上升 500）和复王龙EX（1900 攻。
和额外怪兽区的怪兽战斗的场合，伤害步骤内攻击力·守备力上升 800）。对手场上有额外怪兽区的流量幽灵（连接 3，1800 攻）
和暗黑迅猛龙（1800 攻。被对方怪兽攻击的场合，伤害步骤内攻击力下降 400）。

复王龙EX 攻击流量幽灵（2700 - 1800 = 900），人狮兽攻击暗黑迅猛龙（2000 - 1400 = 600）：1500。
反过来只有 500 + 200 = 700；流量幽灵在主要怪兽区的话复王龙EX 不上升，也只有 700。 -/

def puzzle217 (z : Zone) (lp : Nat) : State :=
  State.setup { monsters := [leotaur.toMonster, reEX.toMonster] }
    { lp, monsters := [trafficGhost.toMonster (zone := z), blackVeloci.toMonster] }

/-- 复王龙EX 攻击流量幽灵，人狮兽攻击暗黑迅猛龙 -/
theorem puzzle217_line :
    (puzzle217 (.emz false) 1500).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle217_wins : (puzzle217 (.emz false) 1500).Wins := by decide +kernel

theorem puzzle217_lp1501 : ¬ (puzzle217 (.emz false) 1501).Wins := by decide +kernel

/-- 流量幽灵在主要怪兽区（第 2 格）的话只有 700 -/
theorem puzzle217_main : (puzzle217 (.col 2) 700).Wins ∧ ¬ (puzzle217 (.col 2) 701).Wins :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- 人狮兽攻击流量幽灵（连接怪兽不是通常怪兽）：200；复王龙EX 攻击暗黑迅猛龙：500，攻击主要怪兽区的流量幽灵：100；
人狮兽攻击翼龙战士（通常怪兽，1500 攻）是同归于尽；月之女战士（2100 攻，和光属性的表侧表示怪兽战斗的场合上升 1000）
攻击里侧守备表示的青眼白龙（守备力 2500）：翻开之后是光属性，3100 破坏它；太阳之战士（2100 攻，和暗属性的怪兽战斗的
场合上升 500）攻击血腥魔兽人：700 -/
theorem puzzle217_rules :
    ((puzzle217 (.emz false) 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass]).map (·.opp.lp) = some 7800 ∧
    ((puzzle217 (.emz false) 8000).run [.toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass,
      .pass]).map (·.opp.lp) = some 7500 ∧
    ((puzzle217 (.col 2) 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass,
      .pass]).map (·.opp.lp) = some 7900 ∧
    ((State.setup { monsters := [leotaur.toMonster] } { monsters := [alligatorsSword.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length)) = some (0, 0) ∧
    ((State.setup { monsters := [penumbralSoldierLady.toMonster] }
        { monsters := [blueEyesWhiteDragon.toMonster .faceDown] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.lp, s.opp.monsters.length)) = some (8000, 0) ∧
    ((State.setup { monsters := [luminousSoldier.toMonster] } { monsters := [vorseRaider.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 7300 := by
  decide

/-! # 第六十四部分：按手卡、魔法与陷阱区、除外的卡的张数变化的攻击力

「每有 1 张……，攻击力上升（下降）n」（`MonsterSpec.atkPer`）现在还能数自己的手卡（姆卡姆卡、秒杀之暗杀者）、
自己除外的卡（黄金人工生命体，里侧除外的也算）、自己和对方的魔法与陷阱区的卡（龙脉栖息者、新空间侠·火焰甲虫）；
按张数下降的（`StatPer.down`）和别的修正加在一起之后才取 0（ygopro 的 `card::get_atk_def`）。
连锁上发动的魔法陷阱卡在 ygopro 里还在场上，也要数（`State.chainCards`）：魔法筒结算时自己也算。
另外，旧写法的「全部风属性的怪兽攻击力上升 500，地属性的怪兽攻击力下降 400」（刃蝇、金毛犼、海星小子、见习魔女）
也认作给场上的怪兽加减攻击力（`Boost`）。 -/

/-! ## 残局 218：秒杀之暗杀者和姆卡姆卡

自己场上有秒杀之暗杀者（2000 攻。自己的手卡每有 1 张，攻击力·守备力下降 400）和姆卡姆卡（600 攻。
自己的手卡每有 1 张，攻击力·守备力上升 300），手卡是 1 张突进（速攻魔法，攻击力上升 700）。对手场上没有卡。

手卡有 1 张的时候秒杀之暗杀者是 1600，姆卡姆卡是 900。先用姆卡姆卡直接攻击（900），然后把突进加在秒杀之暗杀者上：
手卡没有了，2000 + 700 = 2700。一共 3600。先用突进的话姆卡姆卡只有 600：3300；先用秒杀之暗杀者攻击、
突进加在姆卡姆卡上：1600 + 1300 = 2900；不用突进只有 2500。 -/

def puzzle218 (lp : Nat) : State :=
  State.setup { monsters := [flashAssailant.toMonster, mukaMuka.toMonster], hand := [rushRecklessly] } { lp }

/-- 姆卡姆卡直接攻击，突进加在秒杀之暗杀者上，秒杀之暗杀者直接攻击 -/
theorem puzzle218_line :
    (puzzle218 3600).isLethal [.toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle218_wins : (puzzle218 3600).Wins := by decide +kernel

theorem puzzle218_lp3601 : ¬ (puzzle218 3601).Wins := by decide +kernel

/-- 开始时秒杀之暗杀者 1600 / 1600，姆卡姆卡 900 / 600；在主要阶段把突进加在姆卡姆卡上：手卡没有了，
秒杀之暗杀者 2000 / 2000，姆卡姆卡 1300 / 300。先用突进再攻击：3300；先用秒杀之暗杀者攻击、突进加在姆卡姆卡上：2900；
不用突进：2500。手卡 7 张时秒杀之暗杀者的攻击力是 0（不是负数），
发动 1 张突进之后是 2000 + 700 - 2400 = 300（ygopro 也是全部加起来之后才取 0），手卡 6 张时是 700。
手卡有 2 张突进时对手连锁突进发动内置式机枪（对方每有 1 张手卡和场上的卡，200 伤害）：手卡 1 张、怪兽 2 只，
还有连锁上的突进（ygopro 里它已经在场上了）：800。再连锁第 2 张突进的话，它先结算、送去墓地，
可是 ygopro 里整个连锁结算完才离场，机枪结算时还要数它（`State.leaving`）：手卡 0 张，还是 800 -/
theorem puzzle218_rules :
    (puzzle218 8000).me.monsters.map (fun m => ((puzzle218 8000).atkOf .mine m, (puzzle218 8000).defOf .mine m)) =
      [(1600, 1600), (900, 600)] ∧
    ((puzzle218 8000).run [.activate 0 (some (.monster .mine 1)), .pass, .pass]).map
      (fun s => s.me.monsters.map fun m => (s.atkOf .mine m, s.defOf .mine m)) = some [(2000, 2000), (1300, 300)] ∧
    ((puzzle218 8000).run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass]).map (·.opp.lp) =
      some 4700 ∧
    ((puzzle218 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .activate 0 (some (.monster .mine 1)), .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass]).map
      (·.opp.lp) = some 5100 ∧
    ((puzzle218 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 5500 ∧
    ((State.setup { monsters := [flashAssailant.toMonster], hand := List.replicate 7 rushRecklessly } {}).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 8000 ∧
    ((State.setup { monsters := [flashAssailant.toMonster], hand := List.replicate 7 rushRecklessly } {}).run
      [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
        .pass, .pass]).map (·.opp.lp) = some 7700 ∧
    ((State.setup { monsters := [flashAssailant.toMonster], hand := List.replicate 6 rushRecklessly } {}).run
      [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
        .pass, .pass]).map (·.opp.lp) = some 7300 ∧
    ((State.setup
        { monsters := [flashAssailant.toMonster, mukaMuka.toMonster], hand := [rushRecklessly, rushRecklessly] }
        { spellTraps := [secretBarrel.toSet] }).run
      [.activate 0 (some (.monster .mine 0)), .activateSet 0 none, .pass, .pass]).map (·.me.lp) = some 7200 ∧
    ((State.setup
        { monsters := [flashAssailant.toMonster, mukaMuka.toMonster], hand := [rushRecklessly, rushRecklessly] }
        { spellTraps := [secretBarrel.toSet] }).run
      [.activate 0 (some (.monster .mine 0)), .activateSet 0 none, .activate 0 (some (.monster .mine 0)), .pass,
        .pass]).map (·.me.lp) = some 7200 := by
  decide

/-! ## 残局 219：见习魔女

自己场上有血腥魔兽人（暗属性，1900 攻）和紫翠玉龙（光属性，2000 攻）。对手场上有见习魔女（暗属性，550 攻。
场上的暗属性怪兽攻击力上升 500，光属性怪兽攻击力下降 400）。

见习魔女也给自己这边的血腥魔兽人加攻击力：2400 攻击见习魔女（1050），1350；见习魔女被破坏之后
紫翠玉龙回到 2000，直接攻击：一共 3350。先用紫翠玉龙（1600）攻击的话只有 550 + 1900 = 2450。 -/

def puzzle219 (lp : Nat) : State :=
  State.setup { monsters := [vorseRaider.toMonster, alexandriteDragon.toMonster] }
    { lp, monsters := [witchsApprentice.toMonster] }

/-- 血腥魔兽人攻击见习魔女，紫翠玉龙直接攻击 -/
theorem puzzle219_line :
    (puzzle219 3350).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle219_wins : (puzzle219 3350).Wins := by decide +kernel

theorem puzzle219_lp3351 : ¬ (puzzle219 3351).Wins := by decide +kernel

/-- 紫翠玉龙先攻击：5550；见习魔女是守备表示（守备力 500）的话 2000；金毛犼（地属性上升 500，风属性下降 400）
和刃蝇（风属性上升 500，地属性下降 400）一起在场上：400 + 700；海星小子（水属性上升 500，炎属性下降 400）
和新空间侠·火焰甲虫（炎属性，500 攻）：1050 + 100 -/
theorem puzzle219_rules :
    ((puzzle219 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 5550 ∧
    ((State.setup { monsters := [vorseRaider.toMonster, alexandriteDragon.toMonster] }
        { monsters := [witchsApprentice.toMonster .defense] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
        .pass]).map (·.opp.lp) = some 6000 ∧
    ((State.setup { monsters := [milusRadiant.toMonster, bladefly.toMonster] } {}).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
        .pass]).map (·.opp.lp) = some 6900 ∧
    ((State.setup { monsters := [starBoy.toMonster, neoSpacianFlareScarab.toMonster] } {}).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
        .pass]).map (·.opp.lp) = some 6850 := by
  decide

/-! ## 残局 220：新空间侠·火焰甲虫和和平使者

自己场上有新空间侠·火焰甲虫（500 攻。对方场上的魔法·陷阱卡每有 1 张，攻击力上升 400），手卡是旋风。
对手场上有表侧表示的和平使者（攻击力 1500 以上的怪兽不能攻击宣言），盖放着魔法筒和黑洞（这回合发动不了）。

盖放的卡也算：火焰甲虫现在是 1700，不能攻击。用旋风破坏和平使者的话是 1300，攻击被魔法筒弹回；
破坏魔法筒的话也是 1300，可以攻击：1300。 -/

def puzzle220 (lp : Nat) : State :=
  State.setup { monsters := [neoSpacianFlareScarab.toMonster], hand := [mysticalSpaceTyphoon] }
    { lp, spellTraps := [messengerOfPeace.toFaceUp, magicCylinder.toSet, darkHole.toSet] }

/-- 旋风破坏魔法筒，火焰甲虫直接攻击 -/
theorem puzzle220_line :
    (puzzle220 1300).isLethal [.activate 0 (some (.spellTrap .opp 1)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle220_wins : (puzzle220 1300).Wins := by decide +kernel

theorem puzzle220_lp1301 : ¬ (puzzle220 1301).Wins := by decide +kernel

/-- 不用旋风不能攻击；旋风破坏和平使者的话，魔法筒给与自己 1300（魔法筒结算时还在场上，火焰甲虫也数它）；
破坏黑洞的话也被弹回。野蛮人1号（1550 攻）和野蛮人2号（1800 攻）互相加 500：2050 + 2300；
野蛮人1号里侧表示的话野蛮人2号是 1800。龙脉栖息者（1500 攻）数自己的魔法与陷阱区的表侧表示的永续魔法：
盖放的混沌护盾不算；表侧表示的混沌护盾和和平使者都算，1500 + 600 = 2100（和平使者让它不能攻击） -/
theorem puzzle220_rules :
    ((puzzle220 8000).run [.toBattle, .pass, .pass, .attack 0 none]).isSome = false ∧
    ((puzzle220 8000).run [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .activateSet 0 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp)) =
      some (6700, 8000) ∧
    ((puzzle220 8000).run [.activate 0 (some (.spellTrap .opp 2)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .activateSet 1 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp)) =
      some (6700, 8000) ∧
    ((State.setup { monsters := [lavaBattleguard.toMonster, swampBattleguard.toMonster] } {}).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
        .pass]).map (·.opp.lp) = some 3650 ∧
    ((State.setup { monsters := [lavaBattleguard.toMonster .faceDown, swampBattleguard.toMonster] } {}).run
      [.toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 6200 ∧
    ((State.setup { monsters := [dwellerInTheDepths.toMonster], spellTraps := [yellowLusterShield.toSet] } {}).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 6500 ∧
    ((State.setup { monsters := [dwellerInTheDepths.toMonster],
                    spellTraps := [yellowLusterShield.toFaceUp, messengerOfPeace.toFaceUp] } {}).run
      [.toBattle, .pass, .pass, .attack 0 none]).isSome = false := by
  decide +kernel

/-! ## 残局 221：黄金人工生命体和强欲而贪欲之壶

自己场上有黄金人工生命体（1500 攻。自己除外的卡每有 1 张，攻击力·守备力上升 300）。手卡是强欲而贪欲之壶，
卡组 12 张：上面 10 张宝贝龙，然后是混沌护盾（永续魔法）和突进。对手场上没有卡。

强欲而贪欲之壶里侧除外卡组上面 10 张（里侧除外的也算）：黄金人工生命体 4500。抽到混沌护盾和突进，
突进再加 700：一共 5200。不用强欲而贪欲之壶只有 1500。 -/

def puzzle221 (lp : Nat) : State :=
  State.setup
    { monsters := [goldenHomunculus.toMonster], hand := [potOfDesires],
      deck := List.replicate 10 babyDragon ++ [yellowLusterShield, rushRecklessly] }
    { lp }

/-- 强欲而贪欲之壶，突进（手卡的第 2 张）加在黄金人工生命体上，直接攻击 -/
theorem puzzle221_line :
    (puzzle221 5200).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .activate 1 (some (.monster .mine 0)), .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle221_wins : (puzzle221 5200).Wins := by decide +kernel

theorem puzzle221_lp5201 : ¬ (puzzle221 5201).Wins := by decide +kernel

/-- 强欲而贪欲之壶之后：除外 10 张，手卡是混沌护盾和突进，黄金人工生命体 4500 / 4500；不用它直接攻击：1500。
场上还有龙脉栖息者（1500 攻。自己的魔法与陷阱区的表侧表示的永续魔法每有 1 张，攻击力上升 300）的话，
发动混沌护盾（守备力上升 300）之后黄金人工生命体 4500 / 4800，龙脉栖息者 1800 / 1000 -/
theorem puzzle221_rules :
    ((puzzle221 8000).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.banished.length, s.me.hand.map (·.name), s.me.monsters.map fun m => (s.atkOf .mine m,
        s.defOf .mine m))) = some (10, ["混沌护盾", "突进"], [(4500, 4500)]) ∧
    ((puzzle221 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map (·.opp.lp) =
      some 6500 ∧
    ((State.setup
        { monsters := [goldenHomunculus.toMonster, dwellerInTheDepths.toMonster], hand := [potOfDesires],
          deck := List.replicate 10 babyDragon ++ [yellowLusterShield, rushRecklessly] } {}).run
      [.activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.monsters.map fun m => (s.atkOf .mine m, s.defOf .mine m))) =
      some (["突进"], [(4500, 4800), (1800, 1000)]) := by
  decide

/-! # 第六十五部分：必须融合召唤的怪兽

「这张卡不用融合召唤不能特殊召唤」（「必须融合召唤」，ygopro 的 `aux.fuslimit`；同调、超量、连接怪兽是
`aux.synlimit`、`aux.xyzlimit`、`aux.linklimit`）的怪兽只能用自己那种召唤从额外卡组特殊召唤：融合召唤照样可以，
可是正规召唤过、送去墓地之后也不能被死者苏生这类效果特殊召唤（`MonsterSpec.noSpecial`，`Card.canSpecial_noSpecial`）。
别的额外卡组的怪兽只要正规召唤过就行（`Card.proper`）。「这张卡的融合召唤不用上记的卡不能进行」不用改什么：
模型里没有融合代替怪兽。另外，元素英雄 新星主战斗破坏对方怪兽时抽 1 张；元素英雄 闪光凤凰人数的是自己墓地的
「元素英雄」卡（魔法、陷阱卡也算，`CardFilter.sort` 是 `.any`）。 -/

/-! ## 残局 222：究极龙骑士和死者苏生

自己场上有青眼究极龙（4500 攻），手卡是死者苏生。自己墓地有正规召唤过的究极龙骑士（5000 攻。必须融合召唤；
自己场上的其他龙族怪兽每有 1 只，攻击力上升 500）、没有正规召唤过的电子双生龙（2800 攻，可以攻击 2 次）和
青眼白龙（3000 攻）。对手场上没有卡。

究极龙骑士正规召唤过也不能被死者苏生（不然 4500 + 5500 = 10000）；电子双生龙没有正规召唤过，也不行
（不然 4500 + 2800 × 2 = 10100）。只能苏生青眼白龙：4500 + 3000 = 7500。 -/

def puzzle222 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesUltimateDragon.toMonster], hand := [monsterReborn],
                grave := [{ dragonMasterKnight with proper := true }, cyberTwinDragon, blueEyesWhiteDragon] } { lp }

/-- 死者苏生墓地的第 2 张（青眼白龙），两只都直接攻击 -/
theorem puzzle222_line :
    (puzzle222 7500).isLethal [.activate 0 (some (.grave .mine 2 .main)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle222_wins : (puzzle222 7500).Wins := by decide +kernel

theorem puzzle222_lp7501 : ¬ (puzzle222 7501).Wins := by decide +kernel

/-- 死者苏生选不了究极龙骑士和没有正规召唤过的电子双生龙；正规召唤过的电子双生龙可以，攻击 2 次：10100。
场上有青眼究极龙、宝贝龙和混沌战士的话，究极龙骑士是 5000 + 500 × 2 = 6000。用融合把手卡的元素英雄 羽翼侠和
元素英雄 爆热女郎融合召唤元素英雄 凤凰人（必须融合召唤）可以 -/
theorem puzzle222_rules :
    (puzzle222 8000).run [.activate 0 (some (.grave .mine 0 .main))] = none ∧
    (puzzle222 8000).run [.activate 0 (some (.grave .mine 1 .main))] = none ∧
    ((State.setup { monsters := [blueEyesUltimateDragon.toMonster], hand := [monsterReborn],
                    grave := [{ cyberTwinDragon with proper := true }] } {}).run
      [.activate 0 (some (.grave .mine 0 .main)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
        .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
        .pass]).map (·.opp.lp) = some 0 ∧
    (let s := State.setup { monsters := [dragonMasterKnight.toMonster, blueEyesUltimateDragon.toMonster,
                                         babyDragon.toMonster, blackLusterSoldier5405694.toMonster] } {}
     s.me.monsters.map (s.atkOf .mine)) = [6000, 4500, 1200, 3000] ∧
    ((State.setup { hand := [polymerization, elementalHEROAvian, elementalHEROBurstinatrix],
                    extra := [elementalHEROPhoenixEnforcer] } {}).run
      [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false))]).map
      (·.me.monsters.map Monster.name) = some ["元素英雄 凤凰人"] := by
  decide

/-! ## 残局 223：元素英雄 荒野翼侠

自己场上有元素英雄 荒野翼侠（1900 攻。丢弃 1 张手卡，以场上 1 张魔法·陷阱卡为对象：破坏；没有次数限制），
手卡是突进（速攻魔法，攻击力上升 700）和宝贝龙。对手场上有表侧表示的和平使者（攻击力 1500 以上的怪兽不能攻击宣言），
盖放着魔法筒。

荒野翼侠的效果用两次，把两张手卡都丢弃，破坏和平使者和魔法筒，直接攻击：1900。留着突进的话只能破坏一张：
留着和平使者不能攻击，留着魔法筒的话攻击被弹回。 -/

def puzzle223 (lp : Nat) : State :=
  State.setup { monsters := [elementalHEROWildWingman.toMonster], hand := [rushRecklessly, babyDragon] }
    { lp, spellTraps := [messengerOfPeace.toFaceUp, magicCylinder.toSet] }

/-- 丢弃宝贝龙（第 1 张手卡）破坏和平使者，丢弃突进破坏魔法筒（这时是对手的第 0 张魔法·陷阱卡），直接攻击 -/
theorem puzzle223_line :
    (puzzle223 1900).isLethal [.ignite 0 [1] (some (.spellTrap .opp 0)), .pass, .pass,
      .ignite 0 [0] (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle223_wins : (puzzle223 1900).Wins := by decide +kernel

theorem puzzle223_lp1901 : ¬ (puzzle223 1901).Wins := by decide +kernel

/-- 和平使者在场上不能攻击；只破坏和平使者、把突进加在荒野翼侠上攻击的话，魔法筒给与自己 2600；
没有手卡的话，对手场上有和平使者也不能发动效果 -/
theorem puzzle223_rules :
    ((puzzle223 8000).run [.toBattle, .pass, .pass, .attack 0 none]).isSome = false ∧
    ((puzzle223 8000).run [.ignite 0 [1] (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass,
      .pass]).map (fun s => (s.me.lp, s.opp.lp)) = some (5400, 8000) ∧
    (State.setup { monsters := [elementalHEROWildWingman.toMonster] }
      { spellTraps := [messengerOfPeace.toFaceUp] }).run [.ignite 0 [] (some (.spellTrap .opp 0))] = none := by
  decide +kernel

/-! ## 残局 224：元素英雄 新星主和元素英雄 闪光凤凰人

自己场上有元素英雄 新星主（2600 攻。战斗破坏对方怪兽时抽 1 张）和元素英雄 闪光凤凰人（2500 攻。自己墓地的
「元素英雄」卡每有 1 张，攻击力上升 300），墓地是元素英雄 羽翼侠、元素英雄 爆热女郎和融合，卡组是突进。
对手场上有宝贝龙（1200 攻）。

闪光凤凰人是 2500 + 300 × 2 = 3100（融合不是「元素英雄」卡）。新星主攻击宝贝龙（1400），抽到突进，
加在闪光凤凰人上直接攻击（3800）：一共 5200。闪光凤凰人先攻击宝贝龙的话新星主没有怪兽可以破坏，只有 1900 + 2600 = 4500。 -/

def puzzle224 (lp : Nat) : State :=
  State.setup { monsters := [elementalHERONovaMaster.toMonster, elementalHEROShiningPhoenixEnforcer.toMonster],
                grave := [elementalHEROAvian, elementalHEROBurstinatrix, polymerization], deck := [rushRecklessly] }
    { lp, monsters := [babyDragon.toMonster] }

/-- 新星主攻击宝贝龙，发动新星主的诱发效果抽突进，突进加在闪光凤凰人上，闪光凤凰人直接攻击 -/
theorem puzzle224_line :
    (puzzle224 5200).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .activate 0 (some (.monster .mine 1)), .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide

theorem puzzle224_wins : (puzzle224 5200).Wins := by decide +kernel

theorem puzzle224_lp5201 : ¬ (puzzle224 5201).Wins := by decide +kernel

/-- 一开始闪光凤凰人 3100；闪光凤凰人先攻击：4500。对手场上是青眼白龙（3000 攻）的话，新星主攻击它被战斗破坏，
送去墓地的新星主也是「元素英雄」卡：闪光凤凰人 3400 -/
theorem puzzle224_rules :
    (puzzle224 8000).me.monsters.map ((puzzle224 8000).atkOf .mine) = [2600, 3100] ∧
    ((puzzle224 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 3500 ∧
    ((State.setup
        { monsters := [elementalHERONovaMaster.toMonster, elementalHEROShiningPhoenixEnforcer.toMonster],
          grave := [elementalHEROAvian, elementalHEROBurstinatrix, polymerization], deck := [rushRecklessly] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.lp, s.me.monsters.map (s.atkOf .mine))) = some (7600, [3400]) := by
  decide

/-! # 第六十六部分：各种时机的检索、特殊召唤

只有一个诱发效果的怪兽，时机（反转、召唤成功时、被战斗破坏送去墓地时、从场上送去墓地时、战斗破坏对方怪兽时……）
和效果（从卡组检索、从手卡·卡组特殊召唤、从卡组送去墓地、抽卡、伤害、回复）任意搭配都能导入了（导入脚本的
`TRIG_WHEN` 和 `TRIG_DOES`），模型不用改。音速鸟检索仪式魔法（`.spell (some .ritual)`）；巴风特召唤·反转召唤时
检索幻兽王 加泽尔；混沌终结王战斗破坏对方怪兽送去墓地时从卡组特殊召唤 5 星以上、攻击力 1600 以下的怪兽；
自然壁、月光蝶从场上送去墓地时从卡组特殊召唤；钥匙鼠、雷-鸣、暗黑界的斥候 斯卡被战斗破坏送去墓地时检索。
「……时，可以」的选发效果会错过时点：被解放上级召唤的自然壁不能发动，「……的场合才能发动」的青龙召唤士可以。 -/

/-! ## 残局 225：音速鸟和混沌的仪式

自己手卡是音速鸟（1400 攻。召唤·反转召唤时：从卡组把 1 张仪式魔法加入手卡）、混沌战士（仪式怪兽，8 星，3000 攻）和
幻兽王 加泽尔（4 星，1500 攻），卡组是混沌-黑魔术的仪式和混沌的仪式。对手场上没有卡。

召唤音速鸟，检索混沌的仪式，解放场上的音速鸟和手卡的加泽尔（4 + 4 = 8 星）仪式召唤混沌战士，直接攻击：3000。
只召唤加泽尔的话 1500。 -/

def puzzle225 (lp : Nat) : State :=
  State.setup { hand := [sonicBird, blackLusterSoldier5405694, gazelleTheKingOfMythicalBeasts],
                deck := [blackMagicRitual, blackLusterRitual] } { lp }

/-- 召唤音速鸟，检索卡组的第 1 张（混沌的仪式），发动它：手卡的第 0 张（混沌战士）仪式召唤，解放手卡的第 1 张
（加泽尔）和场上的第 0 只（音速鸟） -/
theorem puzzle225_line :
    (puzzle225 3000).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false)),
      .activate 2 none, .pass, .pass, .choose (some (.ritual 0 [1] [0] false)), .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle225_wins : (puzzle225 3000).Wins := by decide +kernel

theorem puzzle225_lp3001 : ¬ (puzzle225 3001).Wins := by decide +kernel

/-- 检索之后手卡是混沌战士、加泽尔和混沌的仪式；卡组里只有融合（通常魔法）的话音速鸟的效果不能发动；
上一回合盖放的巴风特反转召唤的话，它的效果把幻兽王 加泽尔加入手卡 -/
theorem puzzle225_rules :
    ((puzzle225 8000).run [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false))]).map
      (·.me.hand.map (·.name)) = some ["混沌战士", "幻兽王 加泽尔", "混沌的仪式"] ∧
    ((State.setup { hand := [sonicBird], deck := [polymerization] } {}).run [.summon 0 [], .trigger 0 none]).isSome =
      false ∧
    ((State.setup { monsters := [berfomet.toMonster .faceDown], deck := [gazelleTheKingOfMythicalBeasts] } {}).run
      [.changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (·.me.hand.map (·.name)) = some ["幻兽王 加泽尔"] := by
  decide

/-! ## 残局 226：混沌终结王

自己场上有混沌终结王（1500 攻。战斗破坏对方怪兽送去墓地时：可以从卡组把 1 只 5 星以上、攻击力 1600 以下的怪兽
特殊召唤），手卡是 2 张恶魔召唤（6 星，2500 攻），卡组是巴风特（5 星，1400 攻）、激昂的姆卡姆卡（5 星，1200 攻。
自己手卡每有 1 张，攻击力上升 400）和恶魔召唤。对手场上有宝贝龙（1200 攻）。

混沌终结王攻击宝贝龙（300），特殊召唤姆卡姆卡（1200 + 400 × 2 = 2000），直接攻击：一共 2300。恶魔召唤攻击力太高，
不能特殊召唤；解放混沌终结王上级召唤恶魔召唤的话，只能攻击宝贝龙：1300。 -/

def puzzle226 (lp : Nat) : State :=
  State.setup { monsters := [chaosEndMaster.toMonster], hand := [summonedSkull, summonedSkull],
                deck := [berfomet, enragedMukaMuka, summonedSkull] } { lp, monsters := [babyDragon.toMonster] }

/-- 混沌终结王攻击宝贝龙，发动它的效果特殊召唤卡组的第 1 张（姆卡姆卡），姆卡姆卡直接攻击 -/
theorem puzzle226_line :
    (puzzle226 2300).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false)), .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle226_wins : (puzzle226 2300).Wins := by decide +kernel

theorem puzzle226_lp2301 : ¬ (puzzle226 2301).Wins := by decide +kernel

/-- 特殊召唤的巴风特不诱发（它的效果只在召唤·反转召唤时）；恶魔召唤选不了；钥匙鼠攻击宝贝龙被战斗破坏，
它的效果诱发 -/
theorem puzzle226_rules :
    ((puzzle226 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.pending.length, s.me.monsters.map Monster.name)) = some (0, ["混沌终结王", "巴风特"]) ∧
    ((puzzle226 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 2 false))]).isSome = false ∧
    ((State.setup { monsters := [keyMouse.toMonster] } { monsters := [babyDragon.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map (·.pending.map (·.name)) =
      some ["钥匙鼠"] := by
  decide

/-! ## 残局 227：自然壁

自己场上有自然壁（1500 攻。从场上送去墓地时：可以从卡组把 1 只 4 星以下的「自然」怪兽攻击表示特殊召唤）和
自然南瓜（1400 攻），手卡是恶魔召唤（6 星，2500 攻），卡组是自然蜻蜓（1200 攻。自己墓地的「自然」怪兽每有 1 只，
攻击力上升 200）。对手场上有幻兽王 加泽尔（1500 攻）。

解放自然南瓜上级召唤恶魔召唤，自然壁攻击加泽尔同归于尽，特殊召唤自然蜻蜓（1200 + 200 × 2 = 1600），
恶魔召唤和自然蜻蜓直接攻击：4100。解放自然壁的话它的效果错过时点（「……时，可以」），恶魔召唤攻击加泽尔、
自然南瓜直接攻击：只有 2400。 -/

def puzzle227 (lp : Nat) : State :=
  State.setup { monsters := [naturiaCliff.toMonster, naturiaPumpkin.toMonster], hand := [summonedSkull],
                deck := [naturiaDragonfly] } { lp, monsters := [gazelleTheKingOfMythicalBeasts.toMonster] }

/-- 解放第 1 只（自然南瓜）上级召唤，自然壁攻击加泽尔，发动自然壁的效果特殊召唤自然蜻蜓，恶魔召唤和自然蜻蜓直接攻击 -/
theorem puzzle227_line :
    (puzzle227 4100).isLethal [.summon 0 [1], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)), .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle227_wins : (puzzle227 4100).Wins := by decide +kernel

theorem puzzle227_lp4101 : ¬ (puzzle227 4101).Wins := by decide +kernel

/-- 自然蜻蜓攻击表示，1600 攻；解放自然壁上级召唤的话它的效果错过时点；解放青龙召唤士（「……的场合才能发动」）的话
它的效果照样发动 -/
theorem puzzle227_rules :
    ((puzzle227 8000).run [.summon 0 [1], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => s.me.monsters.map fun m => (m.name, s.atkOf .mine m, m.pos)) =
      some [("恶魔召唤", 2500, .attack), ("自然蜻蜓", 1600, .attack)] ∧
    ((puzzle227 8000).run [.summon 0 [0]]).map (·.pending.length) = some 0 ∧
    ((State.setup { monsters := [blueDragonSummoner.toMonster], hand := [summonedSkull],
                    deck := [blueEyesWhiteDragon] } {}).run [.summon 0 [0]]).map (·.pending.map (·.name)) =
      some ["青龙召唤士"] := by
  decide

/-! # 第六十七部分：封锁陷阱卡

人造人-念力震慑者（场上有表侧表示的它的话双方都不能发动陷阱卡，场上的陷阱卡的效果无效）、王宫的通告（场上的其他
陷阱卡的效果无效）、漆黑的战士 狼人和幻影之龙（战斗阶段中对方不能发动陷阱卡）。陷阱卡的效果被无效的话：
超重力网、六芒星之咒缚这样的持续效果不适用，发动了的陷阱卡结算时什么也不做（`State.trapNegated`）。
人造人-念力震慑者召唤成功之后才封锁陷阱卡，所以召唤的时候还能用神之宣告无效，落穴不能发动。 -/

/-! ## 残局 228：人造人-念力震慑者

自己场上有紫翠玉龙（4 星，2000 攻）和宝贝龙（3 星，1200 攻），手卡是人造人-念力震慑者（6 星，2400 攻）。对手场上有
表侧表示的超重力网（4 星以上的怪兽不能攻击）和盖放的神圣防护罩 -反射镜力-。

解放宝贝龙上级召唤人造人-念力震慑者：超重力网的效果无效，神圣防护罩 -反射镜力-不能发动，紫翠玉龙和
人造人-念力震慑者直接攻击：4400。不召唤的话只有宝贝龙能攻击，还会被神圣防护罩 -反射镜力-破坏；解放紫翠玉龙的话
只有 3600。 -/

def puzzle228 (lp : Nat) : State :=
  State.setup { hand := [jinzo], monsters := [alexandriteDragon.toMonster, babyDragon.toMonster] }
    { lp, spellTraps := [gravityBind.toFaceUp, mirrorForce.toSet] }

/-- 解放第 1 只（宝贝龙）上级召唤人造人-念力震慑者，紫翠玉龙和人造人-念力震慑者直接攻击 -/
theorem puzzle228_line :
    (puzzle228 4400).isLethal [.summon 0 [1], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle228_wins : (puzzle228 4400).Wins := by decide +kernel

theorem puzzle228_lp4401 : ¬ (puzzle228 4401).Wins := by decide +kernel

/-- 不召唤的话紫翠玉龙不能攻击，宝贝龙攻击的话神圣防护罩 -反射镜力-把两只都破坏；召唤人造人-念力震慑者之后
神圣防护罩 -反射镜力-不能发动；落穴不能对人造人-念力震慑者的召唤发动（恶魔召唤的话可以），神之宣告可以 -/
theorem puzzle228_rules :
    ((puzzle228 8000).run [.toBattle, .pass, .pass, .attack 0 none]).isSome = false ∧
    ((puzzle228 8000).run [.toBattle, .pass, .pass, .attack 1 none, .pass, .activateSet 1 none, .pass, .pass]).map
      (·.me.monsters.length) = some 0 ∧
    ((puzzle228 8000).run [.summon 0 [1], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 1 none]).isSome = false ∧
    ((State.setup { hand := [jinzo], monsters := [babyDragon.toMonster] } { spellTraps := [trapHole.toSet] }).run
      [.summon 0 [0], .pass, .activateSet 0 none]).isSome = false ∧
    ((State.setup { hand := [summonedSkull], monsters := [babyDragon.toMonster] }
      { spellTraps := [trapHole.toSet] }).run [.summon 0 [0], .pass, .activateSet 0 none]).isSome = true ∧
    ((State.setup { hand := [jinzo], monsters := [babyDragon.toMonster] } { spellTraps := [solemnJudgment.toSet] }).run
      [.summon 0 [0], .activateSet 0 none, .pass, .pass]).map (fun s => (s.me.monsters.length, s.opp.lp)) =
      some (0, 4000) := by
  decide

/-! ## 残局 229：王宫的通告

自己场上有紫翠玉龙（2000 攻）、精灵剑士（4 星，1400 攻）和盖放的王宫的通告（场上的其他陷阱卡的效果无效）。
对手场上同样是表侧表示的超重力网和盖放的神圣防护罩 -反射镜力-。

发动王宫的通告：超重力网的效果无效，两只怪兽都能攻击；对手照样可以发动神圣防护罩 -反射镜力-，但是效果无效，
它送去墓地、怪兽不被破坏：3400。不发动的话一只也不能攻击。 -/

def puzzle229 (lp : Nat) : State :=
  State.setup { monsters := [alexandriteDragon.toMonster, celticGuardian.toMonster],
                spellTraps := [royalDecree.toSet] } { lp, spellTraps := [gravityBind.toFaceUp, mirrorForce.toSet] }

/-- 发动王宫的通告，紫翠玉龙和精灵剑士直接攻击 -/
theorem puzzle229_line :
    (puzzle229 3400).isLethal [.activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle229_wins : (puzzle229 3400).Wins := by decide +kernel

theorem puzzle229_lp3401 : ¬ (puzzle229 3401).Wins := by decide +kernel

/-- 不发动王宫的通告的话两只都不能攻击；发动之后神圣防护罩 -反射镜力-还能发动，结算时效果无效：
怪兽还在，它送去墓地 -/
theorem puzzle229_rules :
    ((puzzle229 8000).run [.toBattle, .pass, .pass, .attack 0 none]).isSome = false ∧
    ((puzzle229 8000).run [.toBattle, .pass, .pass, .attack 1 none]).isSome = false ∧
    ((puzzle229 8000).run [.activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 1 none, .pass, .pass]).map (fun s => (s.me.monsters.length, s.opp.grave.map (·.name))) =
      some (2, ["神圣防护罩 -反射镜力-"]) := by
  decide

/-! ## 残局 230：漆黑的战士 狼人

自己场上有精灵剑士（1400 攻），手卡是紫翠玉龙（2000 攻）和漆黑的战士 狼人（4 星，1600 攻。战斗阶段中对方不能发动
陷阱卡）。对手场上盖放着神圣防护罩 -反射镜力-和攻击无力化（对方怪兽的攻击宣言时：无效那次攻击，结束战斗阶段）。

召唤漆黑的战士 狼人，两只怪兽直接攻击：3000，对手的陷阱卡一张也不能发动。召唤攻击力更高的紫翠玉龙的话，第一次攻击
就被攻击无力化或者神圣防护罩 -反射镜力-挡住，一点伤害也打不出来。模型没有「主要阶段 1 结束时」这个时点
（`scripts/difftest/README.md` 的简化）：ygopro 里对手可以在进入战斗阶段之前发动和睦的使者这样的陷阱卡，那时漆黑的战士
狼人还不封锁，所以这里对手的陷阱卡都是攻击宣言时才能发动的。 -/

def puzzle230 (lp : Nat) : State :=
  State.setup { hand := [alexandriteDragon, pitchBlackWarwolf], monsters := [celticGuardian.toMonster] }
    { lp, spellTraps := [mirrorForce.toSet, negateAttack.toSet] }

/-- 召唤手卡的第 1 张（漆黑的战士 狼人），精灵剑士和漆黑的战士 狼人直接攻击 -/
theorem puzzle230_line :
    (puzzle230 3000).isLethal [.summon 1 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle230_wins : (puzzle230 3000).Wins := by decide +kernel

theorem puzzle230_lp3001 : ¬ (puzzle230 3001).Wins := by decide +kernel

/-- 召唤紫翠玉龙的话对手可以发动攻击无力化，神圣防护罩 -反射镜力-把两只都破坏；召唤漆黑的战士 狼人的话两张都不能发动；
幻影之龙也一样；主要阶段 2 召唤的话落穴又能发动了 -/
theorem puzzle230_rules :
    ((puzzle230 8000).run [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 1 none]).isSome = true ∧
    ((puzzle230 8000).run [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 none, .pass, .pass]).map (·.me.monsters.length) = some 0 ∧
    ((puzzle230 8000).run [.summon 1 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 none]).isSome = false ∧
    ((puzzle230 8000).run [.summon 1 [], .pass, .pass, .toBattle, .pass, .pass, .attack 1 none, .pass,
      .activateSet 1 none]).isSome = false ∧
    ((State.setup { monsters := [mirageDragon.toMonster] } { spellTraps := [negateAttack.toSet] }).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none]).isSome = false ∧
    ((State.setup { hand := [alexandriteDragon], monsters := [pitchBlackWarwolf.toMonster] }
      { spellTraps := [trapHole.toSet] }).run [.toBattle, .pass, .pass, .toMain2, .summon 0 [], .pass,
      .activateSet 0 none]).isSome = true := by
  decide

/-! # 第六十八部分：封锁特殊召唤

结界像（双方不是那个属性的怪兽不能特殊召唤）、虚无魔人（双方不能特殊召唤）、虚无之统括者（对方不能特殊召唤）、
曾被称为神的龟和后被称为龟的神（按攻击力）、正义盟军 D.D.阻隔虫（光属性怪兽不能）。场上有表侧表示的它们的话，
被禁止的特殊召唤哪一种都不行（`State.maySpecial`）：死者苏生、活死人的呼声不能以那样的怪兽为对象，同调、超量、连接、
融合、仪式、灵摆召唤和召唤规则的特殊召唤也不行。普通的召唤不受影响，把封锁的怪兽解放掉、破坏掉就解除了。 -/

/-! ## 残局 231：深渊之结界像

自己的手卡是死者苏生和地割（对方场上攻击力最低的 1 只表侧表示怪兽破坏），墓地有青眼白龙（光属性，3000 攻）和
恶魔召唤（暗属性，2500 攻）。对手场上有深渊之结界像（1000 攻。双方不是暗属性怪兽不能特殊召唤）。

先用地割破坏深渊之结界像，再用死者苏生特殊召唤青眼白龙直接攻击：3000。深渊之结界像在场上的时候只能特殊召唤恶魔召唤，
攻击深渊之结界像只有 1500，之后再破坏它也只有 2500 的直接攻击。 -/

def puzzle231 (lp : Nat) : State :=
  State.setup { hand := [monsterReborn, fissure], grave := [blueEyesWhiteDragon, summonedSkull] }
    { lp, monsters := [barrierStatueOfTheAbyss.toMonster] }

/-- 地割破坏深渊之结界像，死者苏生特殊召唤墓地的第 1 张（青眼白龙），直接攻击 -/
theorem puzzle231_line :
    (puzzle231 3000).isLethal [.activate 1 none, .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle231_wins : (puzzle231 3000).Wins := by decide +kernel

theorem puzzle231_lp3001 : ¬ (puzzle231 3001).Wins := by decide +kernel

/-- 封锁的规则检查用的局面：对手场上是守备表示的封锁怪兽，自己的手卡是死者苏生，墓地有青眼白龙（光属性，3000 攻）、
精灵剑士（地属性，1400 攻）和恶魔召唤（暗属性，2500 攻） -/
def lockTest (lock : Card) : State :=
  State.setup { hand := [monsterReborn], grave := [blueEyesWhiteDragon, celticGuardian, summonedSkull] }
    { monsters := [lock.toMonster .defense] }

/-- 深渊之结界像在场上的时候死者苏生不能以青眼白龙为对象，恶魔召唤可以；里侧表示的话不封锁。曾被称为神的龟禁止攻击力
1800 以上的（青眼白龙、恶魔召唤不行，精灵剑士可以），后被称为龟的神禁止 1800 以下的，正义盟军 D.D.阻隔虫禁止光属性的 -/
theorem puzzle231_rules :
    ((puzzle231 8000).run [.activate 0 (some (.grave .mine 0))]).isSome = false ∧
    ((puzzle231 8000).run [.activate 0 (some (.grave .mine 1)), .pass, .pass]).map (·.me.monsters.map (·.name)) =
      some ["恶魔召唤"] ∧
    ((State.setup { hand := [monsterReborn], grave := [blueEyesWhiteDragon] }
      { monsters := [barrierStatueOfTheAbyss.toMonster .faceDown] }).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass]).map (·.me.monsters.map (·.name)) = some ["青眼白龙"] ∧
    ((lockTest testudoEratNumen).run [.activate 0 (some (.grave .mine 0))]).isSome = false ∧
    ((lockTest testudoEratNumen).run [.activate 0 (some (.grave .mine 1)), .pass, .pass]).isSome = true ∧
    ((lockTest testudoEratNumen).run [.activate 0 (some (.grave .mine 2))]).isSome = false ∧
    ((lockTest numenEratTestudo).run [.activate 0 (some (.grave .mine 0)), .pass, .pass]).isSome = true ∧
    ((lockTest numenEratTestudo).run [.activate 0 (some (.grave .mine 1))]).isSome = false ∧
    ((lockTest allyOfJusticeQuarantine).run [.activate 0 (some (.grave .mine 0))]).isSome = false ∧
    ((lockTest allyOfJusticeQuarantine).run [.activate 0 (some (.grave .mine 2)), .pass, .pass]).isSome = true := by
  decide

/-- 深渊之结界像自己作为超量素材也不能超量召唤地属性的宝石骑士·珍珠：能不能特殊召唤看的是素材离场之前的局面。
暗属性的精怪王可以 -/
theorem puzzle231_xyz :
    ((State.setup { monsters := [barrierStatueOfTheAbyss.toMonster, celticGuardian.toMonster],
                    extra := [gemKnightPearl, kingOfTheFeralImps] } {}).run [.extraSummon 0 [0, 1] false]).isSome =
      false ∧
    ((State.setup { monsters := [barrierStatueOfTheAbyss.toMonster, celticGuardian.toMonster],
                    extra := [gemKnightPearl, kingOfTheFeralImps] } {}).run
      [.extraSummon 1 [0, 1] false, .pass, .pass]).map (·.me.monsters.map (·.name)) = some ["精怪王"] := by
  decide

/-! ## 残局 232：虚无魔人

自己场上有虚无魔人（6 星，2400 攻。这张卡不能特殊召唤，双方不能特殊召唤），手卡是死者苏生和恶魔召唤（6 星，2500 攻），
墓地有青眼白龙（3000 攻）。

封锁的是自己：虚无魔人在场上的时候死者苏生不能发动。解放虚无魔人上级召唤恶魔召唤（通常召唤不受影响），再用死者苏生
特殊召唤青眼白龙，两只直接攻击：5500。虚无魔人进了墓地也不能用死者苏生特殊召唤它（这张卡不能特殊召唤）。
不解放的话只有虚无魔人的 2400。 -/

def puzzle232 (lp : Nat) : State :=
  State.setup { hand := [monsterReborn, summonedSkull], monsters := [vanitysFiend.toMonster],
                grave := [blueEyesWhiteDragon] } { lp }

/-- 解放虚无魔人上级召唤恶魔召唤，死者苏生特殊召唤青眼白龙，两只直接攻击 -/
theorem puzzle232_line :
    (puzzle232 5500).isLethal [.summon 1 [0], .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle232_wins : (puzzle232 5500).Wins := by decide +kernel

theorem puzzle232_lp5501 : ¬ (puzzle232 5501).Wins := by decide +kernel

/-- 虚无魔人在场上的时候死者苏生不能发动；解放之后它在墓地的最后，死者苏生也不能以它为对象 -/
theorem puzzle232_rules :
    ((puzzle232 8000).run [.activate 0 (some (.grave .mine 0))]).isSome = false ∧
    ((puzzle232 8000).run [.summon 1 [0], .pass, .pass]).map (·.me.grave.map (·.name)) =
      some ["青眼白龙", "虚无魔人"] ∧
    ((puzzle232 8000).run [.summon 1 [0], .pass, .pass, .activate 0 (some (.grave .mine 1))]).isSome = false := by
  decide

/-! ## 残局 233：虚无之统括者

自己场上有虚无之统括者（8 星，2500 攻。对方不能特殊召唤），手卡是死者苏生。对手的墓地有青眼白龙（3000 攻）和
黑魔术师（2500 攻），盖放着活死人的呼声。

虚无之统括者只封锁对方：自己用死者苏生特殊召唤对手墓地的青眼白龙，对手不能用活死人的呼声特殊召唤黑魔术师挡路，
两只直接攻击：5500。场上是同样 2500 攻的恶魔召唤的话，对手可以连锁活死人的呼声，或者在攻击宣言时发动。
对方场上的虚无之统括者封锁自己：死者苏生不能发动。 -/

def puzzle233 (lp : Nat) : State :=
  State.setup { hand := [monsterReborn], monsters := [vanitysRuler.toMonster] }
    { lp, grave := [blueEyesWhiteDragon, darkMagician], spellTraps := [callOfTheHaunted.toSet] }

/-- 死者苏生特殊召唤对手墓地的第 1 张（青眼白龙），虚无之统括者和青眼白龙直接攻击 -/
theorem puzzle233_line :
    (puzzle233 5500).isLethal [.activate 0 (some (.grave .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle233_wins : (puzzle233 5500).Wins := by decide +kernel

theorem puzzle233_lp5501 : ¬ (puzzle233 5501).Wins := by decide +kernel

/-- 对手不能连锁活死人的呼声，进入战斗阶段、攻击宣言时也不能；场上是恶魔召唤的话可以连锁，黑魔术师先特殊召唤到
对手场上。对方场上的虚无之统括者封锁自己的死者苏生 -/
theorem puzzle233_rules :
    ((puzzle233 8000).run [.activate 0 (some (.grave .opp 0)), .activateSet 0 (some (.grave .opp 1))]).isSome =
      false ∧
    ((puzzle233 8000).run [.toBattle, .pass, .activateSet 0 (some (.grave .opp 1))]).isSome = false ∧
    ((puzzle233 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 (some (.grave .opp 1))]).isSome = false ∧
    ((State.setup { hand := [monsterReborn], monsters := [summonedSkull.toMonster] }
      { grave := [blueEyesWhiteDragon, darkMagician], spellTraps := [callOfTheHaunted.toSet] }).run
      [.activate 0 (some (.grave .opp 0)), .activateSet 0 (some (.grave .opp 1)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.monsters.map (·.name))) =
      some (["恶魔召唤", "青眼白龙"], ["黑魔术师"]) ∧
    ((State.setup { hand := [monsterReborn], grave := [blueEyesWhiteDragon] }
      { monsters := [vanitysRuler.toMonster] }).run [.activate 0 (some (.grave .mine 0))]).isSome = false := by
  decide

/-! # 第六十九部分：召唤成功时陷阱卡不能发动、攻击之后变成守备表示

鹰眼、偷偷靠近的恶魔蝠鲼、华丽的潜入工作员、侵略之炎：这张卡召唤成功时，陷阱卡不能发动（`MonsterSpec.sumNoTraps`，
那时的连锁结束之前 `State.noTrapChain` 封锁双方的陷阱卡，和 ygopro 的连锁限制一样）。速攻魔法和怪兽效果照样可以。
长枪龙、巨斧龙人、光子粉碎者：这张卡攻击的伤害步骤结束时变成守备表示（`defAfterAttack`）。
哥布林突击部队、哥布林精英部队：这张卡攻击的场合，战斗阶段结束时变成守备表示（`defAtBattleEnd`，
`Monster.battled` 记着这个回合进行过战斗）。 -/

/-! ## 残局 234：鹰眼

自己手里有鹰眼（攻 1300）和精灵剑士，对方场上盖着落穴。对手 1300 点生命值。 -/

def puzzle234 (lp : Nat) : State :=
  State.setup { hand := [eagleEye, celticGuardian] } { lp, spellTraps := [trapHole.toSet] }

/-- 召唤鹰眼，对手不能发动落穴，直接攻击 1300 -/
theorem puzzle234_line :
    (puzzle234 1300).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle234_wins : (puzzle234 1300).Wins := by decide +kernel

theorem puzzle234_lp1301 : ¬ (puzzle234 1301).Wins := by decide +kernel

/-- 鹰眼召唤成功时落穴不能发动，精灵剑士的话落穴把它破坏。对手在鹰眼召唤成功时可以发动旋风，
自己却不能连锁魔法干扰阵（也是陷阱卡）；召唤精灵剑士的话可以。连锁结束之后对手的炸裂装甲照样能用 -/
theorem puzzle234_rules :
    ((puzzle234 8000).run [.summon 0 [], .pass, .activateSet 0 none]).isSome = false ∧
    ((puzzle234 8000).run [.summon 1 [], .pass, .activateSet 0 none, .pass, .pass]).map (·.me.monsters.length) =
      some 0 ∧
    ((State.setup { hand := [eagleEye, celticGuardian], spellTraps := [magicJammer.toSet] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] }).run
      [.summon 0 [], .pass, .activateSet 0 (some (.spellTrap .mine 0))]).isSome = true ∧
    ((State.setup { hand := [eagleEye, celticGuardian], spellTraps := [magicJammer.toSet] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] }).run
      [.summon 0 [], .pass, .activateSet 0 (some (.spellTrap .mine 0)), .activateSet 0 none [0]]).isSome = false ∧
    ((State.setup { hand := [eagleEye, celticGuardian], spellTraps := [magicJammer.toSet] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] }).run
      [.summon 1 [], .pass, .activateSet 0 (some (.spellTrap .mine 0)), .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.me.spellTraps.length, s.opp.grave.map (·.name))) = some (0, ["旋风"]) ∧
    ((State.setup { hand := [eagleEye] } { spellTraps := [sakuretsuArmor.toSet] }).run
      [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none,
        .pass, .pass]).map (·.me.monsters.length) = some 0 := by
  decide

/-! ## 残局 235：长枪龙、哥布林突击部队

自己场上有长枪龙（攻 1900，贯穿）和哥布林突击部队（攻 2300），对方场上守备表示的精灵剑士（守 1200）。
对手 3000 点生命值。 -/

def puzzle235 (lp : Nat) : State :=
  State.setup { monsters := [spearDragon.toMonster, goblinAttackForce.toMonster] }
    { lp, monsters := [celticGuardian.toMonster .defense] }

/-- 长枪龙攻击精灵剑士贯穿 700，哥布林突击部队直接攻击 2300 -/
theorem puzzle235_line :
    (puzzle235 3000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle235_wins : (puzzle235 3000).Wins := by decide +kernel

theorem puzzle235_lp3001 : ¬ (puzzle235 3001).Wins := by decide +kernel

/-- 长枪龙攻击之后马上变成守备表示（直接攻击也是），不能再攻击；哥布林突击部队攻击之后还是攻击表示，
战斗阶段结束时才变成守备表示，没攻击的话不变。攻击无力化把战斗阶段结束的时候，攻击被无效的怪兽不变，
已经战斗过的哥布林突击部队变成守备表示 -/
theorem puzzle235_rules :
    ((puzzle235 3000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.pos), s.opp.lp)) = some ([.defense, .attack], 2300) ∧
    ((State.setup { monsters := [spearDragon.toMonster, goblinAttackForce.toMonster] } {}).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.pos), s.opp.lp)) = some ([.defense, .attack], 6100) ∧
    ((State.setup { monsters := [spearDragon.toMonster, goblinAttackForce.toMonster] } {}).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 0 none]).isSome = false ∧
    ((puzzle235 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => s.me.monsters.map (·.pos)) = some [.attack, .attack] ∧
    ((puzzle235 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .toMain2]).map (fun s => s.me.monsters.map (·.pos)) = some [.attack, .defense] ∧
    ((puzzle235 8000).run [.toBattle, .pass, .pass, .toMain2]).map (fun s => s.me.monsters.map (·.pos)) =
      some [.attack, .attack] ∧
    ((State.setup { monsters := [spearDragon.toMonster, goblinAttackForce.toMonster] }
      { monsters := [celticGuardian.toMonster .defense], spellTraps := [negateAttack.toSet] }).run
      [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.pos), s.phase)) = some ([.attack, .attack], .main2) ∧
    ((State.setup { monsters := [spearDragon.toMonster, goblinAttackForce.toMonster] }
      { monsters := [celticGuardian.toMonster .defense], spellTraps := [negateAttack.toSet] }).run
      [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass,
        .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.pos), s.phase)) = some ([.attack, .defense], .main2) := by
  decide

/-! # 第七十部分：从卡组最上面送去墓地

针虫的巢窟（通常陷阱）：自己卡组最上面 5 张送去墓地，卡组不到 5 张不能发动（脚本的 `IsPlayerCanDiscardDeck`）。
针虫（反转）、吸血者（给与对方战斗伤害时）：对方卡组最上面 5 张、1 张送去墓地，是必发效果，
卡组不够的话有多少送多少，空的也照样发动。这三张都是 `Effect.mill`（`TrigEffect.mill`）。
光之援军：代价是自己卡组最上面 3 张送去墓地（`Cost.mill`，卡组不到 3 张不能发动），
从卡组把 1 只 4 星以下的「光道」怪兽加入手卡；卡组里有没有「光道」怪兽是付代价之前看的。 -/

/-! ## 残局 236：针虫的巢窟

自己场上盖着针虫的巢窟，手里有死者苏生和精灵剑士（攻 1400），卡组从上往下是精灵剑士、落穴、青眼白龙、旋风、
巨斧袭击者，墓地是空的。对手 4400 点生命值。 -/

/-- 针虫的巢窟用的卡组：青眼白龙在第 3 张 -/
def nestDeck : List Card := [celticGuardian, trapHole, blueEyesWhiteDragon, mysticalSpaceTyphoon, axeRaider]

def puzzle236 (lp : Nat) (deck : List Card := nestDeck) : State :=
  State.setup { hand := [monsterReborn, celticGuardian], spellTraps := [needlebugNest.toSet], deck } { lp }

/-- 发动针虫的巢窟把青眼白龙送去墓地，死者苏生把它特殊召唤，再召唤精灵剑士，3000 + 1400 -/
theorem puzzle236_line :
    (puzzle236 4400).isLethal [.activateSet 0 none, .pass, .pass, .activate 0 (some (.grave .mine 2)), .pass, .pass,
      .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle236_wins : (puzzle236 4400).Wins := by decide +kernel

theorem puzzle236_lp4401 : ¬ (puzzle236 4401).Wins := by decide +kernel

/-- 卡组只有 4 张的话针虫的巢窟不能发动；有 6 张的话只送最上面 5 张，第 6 张的青眼白龙留在卡组。
对手在自己的召唤成功时发动针虫的巢窟，送去墓地的是对手自己的卡组 -/
theorem puzzle236_rules :
    ((puzzle236 4400 (nestDeck.take 4)).run [.activateSet 0 none]).isSome = false ∧
    ((puzzle236 4400 [celticGuardian, trapHole, axeRaider, mysticalSpaceTyphoon, kozaky, blueEyesWhiteDragon]).run
      [.activateSet 0 none, .pass, .pass]).map (fun s => (s.me.deck.map (·.name), s.me.grave.map (·.name))) =
      some (["青眼白龙"], ["精灵剑士", "落穴", "巨斧袭击者", "旋风", "平庸鬼", "针虫的巢窟"]) ∧
    ((State.setup { hand := [celticGuardian], deck := nestDeck }
      { deck := nestDeck ++ [kozaky], spellTraps := [needlebugNest.toSet] }).run
      [.summon 0 [], .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.deck.length, s.opp.deck.map (·.name), s.opp.grave.length)) = some (5, ["平庸鬼"], 6) := by
  decide

/-- 光之援军：卡组不到 3 张，或者卡组里没有 4 星以下的「光道」怪兽，都不能发动 -/
theorem puzzle236_charge :
    ((State.setup { hand := [chargeOfTheLightBrigade], deck := [celticGuardian, trapHole] } {}).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [chargeOfTheLightBrigade], deck := [celticGuardian, trapHole, axeRaider, kozaky] } {}).run
      [.activate 0 none]).isSome = false := by decide

/-- 只有卡名和数值的光道战士 加洛斯（密码 59019082；4 星光属性战士族，1850 / 1300），只是光之援军检索的对象。
它的效果（自己的「光道」怪兽的效果把卡从卡组送去墓地时再送 2 张、按送去的「光道」怪兽抽卡）模型没有收录，
所以差分测试把它当作假想的卡 -/
def garothStub : Card :=
  { name := "光道战士 加洛斯", kind := .monster { level := 4, atk := 1850, dfn := 1300, race := .warrior, attr := .light },
    series := ["Lightsworn"] }

/-- **光之援军：先把卡组最上面 3 张送去墓地，再检索**。加洛斯在第 4 张的话加入手卡；
在最上面 3 张里的话照样可以发动（付代价之前卡组里有），结算时卡组里没有了，什么也不加入 -/
theorem chargeOfTheLightBrigade_search :
    ((State.setup { hand := [chargeOfTheLightBrigade], deck := [celticGuardian, trapHole, axeRaider, garothStub] }
      {}).run [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.hand.map (·.name), s.me.deck.length, s.me.grave.map (·.name))) =
      some (["光道战士 加洛斯"], 0, ["精灵剑士", "落穴", "巨斧袭击者", "光之援军"]) ∧
    ((State.setup { hand := [chargeOfTheLightBrigade], deck := [celticGuardian, garothStub, axeRaider, kozaky] }
      {}).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.hand.length, s.me.deck.map (·.name), s.me.grave.length, s.window.isNone)) =
      some (0, ["平庸鬼"], 4, true) := by decide

/-! ## 残局 237：针虫

自己场上里侧守备表示的针虫（攻 750），手里有死者苏生。对手卡组从上往下是精灵剑士、落穴、青眼白龙、旋风、
巨斧袭击者、平庸鬼，墓地是空的。对手 3750 点生命值。 -/

/-- 针虫送去墓地的对手卡组：青眼白龙在第 3 张 -/
def wormDeck : List Card := nestDeck ++ [kozaky]

def puzzle237 (lp : Nat) (deck : List Card := wormDeck) : State :=
  State.setup { hand := [monsterReborn], monsters := [needleWorm.toMonster .faceDown] } { lp, deck }

/-- 反转召唤针虫，对手卡组最上面 5 张送去墓地；死者苏生特殊召唤对手墓地的青眼白龙，750 + 3000 -/
theorem puzzle237_line :
    (puzzle237 3750).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass,
      .activate 0 (some (.grave .opp 2)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle237_wins : (puzzle237 3750).Wins := by decide +kernel

theorem puzzle237_lp3751 : ¬ (puzzle237 3751).Wins := by decide +kernel

/-- 针虫的效果不能不发动；对手卡组只有 2 张就送 2 张，空的也照样发动。对手的针虫被攻击翻开的话，
被送去墓地的是攻击的这一边的卡组。吸血者直接攻击之后对手卡组最上面 1 张送去墓地（对手卡组空的也发动），
攻击守备表示的怪兽没有给与伤害就不发动 -/
theorem puzzle237_rules :
    ((puzzle237 3750).run [.changePosition 0, .pass]).isSome = false ∧
    ((puzzle237 8000 [kozaky, blueEyesWhiteDragon]).run [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.opp.deck.length, s.opp.grave.map (·.name))) = some (0, ["平庸鬼", "青眼白龙"]) ∧
    ((puzzle237 8000 []).run [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.opp.grave.length, s.me.monsters.map (·.pos))) = some (0, [.attack]) ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], deck := nestDeck }
      { deck := wormDeck, monsters := [needleWorm.toMonster .faceDown] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.deck.length, s.me.grave.length, s.opp.deck.length, s.opp.grave.map (·.name))) =
      some (0, 5, 6, ["针虫"]) ∧
    ((State.setup { monsters := [bloodSucker.toMonster] } { deck := wormDeck }).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.opp.deck.length, s.opp.grave.map (·.name))) = some (6700, 5, ["精灵剑士"]) ∧
    ((State.setup { monsters := [bloodSucker.toMonster] } {}).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.opp.grave.length)) = some (6700, 0) ∧
    ((State.setup { monsters := [bloodSucker.toMonster] }
      { deck := wormDeck, monsters := [celticGuardian.toMonster .defense] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.opp.lp, s.opp.deck.length, s.opp.grave.map (·.name), s.window.isNone)) =
      some (8000, 6, ["精灵剑士"], true) := by
  decide

/-! # 第七十一部分：任意数量特殊召唤

鬣狗、突击枪犬（被战斗破坏送去墓地时）、英雄小子（特殊召唤成功时）、D少年组（反转）从卡组，首领龟（通常召唤、反转召唤
成功时）从手卡，把同名卡任意数量特殊召唤（`Effect.swarm`）：怪兽区有空位、卡组（手卡）里有同名卡才能发动，结算时选
1 张到空位数那么多张（ygopro：`Duel.SelectMatchingCard(…,1,ft,…)`），选的卡可以是表侧攻击表示或者表侧守备表示
（D少年组只能攻击表示，之后自己受到特殊召唤的只数 × 1000 的伤害）。巨型病毒、迅捷鼯鼠是必发效果：先给与对方 500 伤害、
回复自己 1000 基本分，然后可以选（也可以不选）同名卡攻击表示、里侧守备表示特殊召唤。 -/

/-! ## 残局 238：首领龟

自己手里有 3 张首领龟（攻 1100），场上没有卡。对手 3300 点生命值。 -/

def puzzle238 (lp : Nat) (hand : List Card := [donTurtle, donTurtle, donTurtle]) : State :=
  State.setup { hand } { lp }

/-- 召唤首领龟，诱发效果把手里的另外 2 张特殊召唤，3 只直接攻击，1100 × 3 -/
theorem puzzle238_line :
    (puzzle238 3300).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass,
      .choose (some (.many [(0, false), (1, false)])), .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle238_wins : (puzzle238 3300).Wins := by decide +kernel

theorem puzzle238_lp3301 : ¬ (puzzle238 3301).Wins := by decide +kernel

/-- 首领龟只从手卡特殊召唤：手里没有同名卡的话不能发动（卡组里有也不行）；盖放之后反转召唤也诱发。
特殊召唤的首领龟不诱发（只在通常召唤、反转召唤成功时） -/
theorem puzzle238_rules :
    ((State.setup { hand := [donTurtle], deck := [donTurtle] } {}).run [.summon 0 [], .trigger 0 none]).isSome =
      false ∧
    ((State.setup { hand := [donTurtle], monsters := [donTurtle.toMonster .faceDown] } {}).run
      [.changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.many [(0, true)]))]).map
      (fun s => (s.me.hand.length, s.me.monsters.map (·.pos), s.pending.length)) =
      some (0, [.attack, .defense], 0) := by
  decide

/-! ## 残局 239：鬣狗

自己场上有鬣狗（攻 1000），卡组里还有 2 张鬣狗。对手场上有魔天老（攻 1000）。对手 2000 点生命值。 -/

def puzzle239 (lp : Nat) (mons : List Monster := [hyena.toMonster]) (deck : List Card := [hyena, hyena]) : State :=
  State.setup { monsters := mons, deck } { lp, monsters := [ancientBrain.toMonster] }

/-- 第一只怪兽攻击对手的第一只怪兽，被战斗破坏的怪兽的诱发效果发动，结算到选卡 -/
def tradeLine : List Action :=
  [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]

/-- 鬣狗和魔天老同归于尽，鬣狗的效果把卡组的 2 张鬣狗特殊召唤，2 只直接攻击，1000 × 2 -/
theorem puzzle239_line :
    (puzzle239 2000).isLethal (tradeLine ++ [.choose (some (.many [(0, false), (1, false)])),
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass]) = true := by decide

theorem puzzle239_wins : (puzzle239 2000).Wins := by decide +kernel

theorem puzzle239_lp2001 : ¬ (puzzle239 2001).Wins := by decide +kernel

/-- 鬣狗至少选 1 张，编号要从小到大；可以守备表示；只数不能超过空位：自己场上还有 3 只平庸鬼的话
最多 2 只 -/
theorem puzzle239_rules :
    ((puzzle239 8000).run (tradeLine ++ [.choose (some (.many []))])).isSome = false ∧
    ((puzzle239 8000).run (tradeLine ++ [.choose (some (.many [(1, false), (0, false)]))])).isSome = false ∧
    ((puzzle239 8000).run (tradeLine ++ [.choose (some (.many [(0, true), (1, false)]))])).map
      (fun s => (s.me.monsters.map (·.pos), s.me.deck.length)) = some ([.defense, .attack], 0) ∧
    ((puzzle239 8000 [hyena.toMonster, kozaky.toMonster, kozaky.toMonster, kozaky.toMonster] [hyena, hyena, hyena]).run
      (tradeLine ++ [.choose (some (.many [(0, false), (1, false), (2, false)]))])).isSome = false ∧
    ((puzzle239 8000 [hyena.toMonster, kozaky.toMonster, kozaky.toMonster, kozaky.toMonster] [hyena, hyena, hyena]).run
      (tradeLine ++ [.choose (some (.many [(0, false), (2, false)]))])).map
      (fun s => (s.me.monsters.length, s.me.deck.length)) = some (5, 1) := by
  decide

/-! ## 残局 240：巨型病毒

自己场上有巨型病毒（攻 1000），卡组里还有 2 张巨型病毒。对手场上有魔天老（攻 1000）。对手 2500 点生命值。 -/

def puzzle240 (lp : Nat) (deck : List Card := [giantGerm, giantGerm]) : State :=
  State.setup { monsters := [giantGerm.toMonster], deck } { lp, monsters := [ancientBrain.toMonster] }

/-- 巨型病毒和魔天老同归于尽，巨型病毒的效果给与对手 500 伤害，把卡组的 2 张巨型病毒攻击表示特殊召唤，
2 只直接攻击，500 + 1000 × 2 -/
theorem puzzle240_line :
    (puzzle240 2500).isLethal (tradeLine ++ [.choose (some (.many [(0, false), (1, false)])),
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass]) = true := by decide

theorem puzzle240_wins : (puzzle240 2500).Wins := by decide +kernel

theorem puzzle240_lp2501 : ¬ (puzzle240 2501).Wins := by decide +kernel

/-- 巨型病毒可以不特殊召唤（500 伤害照样给），不能守备表示。迅捷鼯鼠回复 1000 基本分，
特殊召唤的是里侧守备表示（不能攻击表示）。D少年组反转，卡组的 2 张攻击表示特殊召唤，自己受到 2000 伤害。
英雄小子被死者苏生特殊召唤，把卡组的 2 张特殊召唤；这 2 只的效果也诱发，但是卡组里没有了，不能发动 -/
theorem puzzle240_rules :
    ((puzzle240 8000).run (tradeLine ++ [.choose (some (.many []))])).map
      (fun s => (s.opp.lp, s.me.monsters.length, s.me.deck.length)) = some (7500, 0, 2) ∧
    ((puzzle240 8000).run (tradeLine ++ [.choose (some (.many [(0, true)]))])).isSome = false ∧
    ((State.setup { monsters := [nimbleMomonga.toMonster], deck := [nimbleMomonga, nimbleMomonga] }
      { monsters := [ancientBrain.toMonster] }).run (tradeLine ++ [.choose (some (.many [(0, true)]))])).map
      (fun s => (s.me.lp, s.me.monsters.map (·.pos), s.me.deck.length)) = some (9000, [.faceDown], 1) ∧
    ((State.setup { monsters := [nimbleMomonga.toMonster], deck := [nimbleMomonga, nimbleMomonga] }
      { monsters := [ancientBrain.toMonster] }).run (tradeLine ++ [.choose (some (.many [(0, false)]))])).isSome =
      false ∧
    ((State.setup { monsters := [dBoyz.toMonster .faceDown], deck := [dBoyz, dBoyz, kozaky] } {}).run
      [.changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.many [(0, false), (1, false)]))]).map
      (fun s => (s.me.lp, s.me.monsters.map (·.pos), s.me.deck.map (·.name))) =
      some (6000, [.attack, .attack, .attack], ["平庸鬼"]) ∧
    ((State.setup { hand := [monsterReborn], grave := [heroKid], deck := [heroKid, heroKid] } {}).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass,
        .choose (some (.many [(0, false), (1, true)])), .trigger 0 none]).isSome = false ∧
    ((State.setup { hand := [monsterReborn], grave := [heroKid], deck := [heroKid, heroKid] } {}).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass,
        .choose (some (.many [(0, false), (1, true)]))]).map
      (fun s => (s.me.monsters.map (·.pos), s.me.deck.length)) = some ([.attack, .attack, .defense], 0) := by
  decide


/-! # 第七十二部分：场上的这张卡被破坏送去墓地时

「场上的这张卡被破坏送去墓地时」（`TrigWhen.destroyed`）：从场上送去墓地的时候记着原因（`Gone`：被战斗破坏、
被卡的效果破坏、被规则破坏、被解放或者作为素材）。水精鳞-深渊琳德被战斗破坏、被卡的效果破坏都诱发；杀人马铃薯、
暗海救生圈、XX-剑士 加尔塞姆只在被卡的效果破坏时诱发（ygopro：`bit.band(r,0x41)==0x41`）。作为解放送去墓地都不诱发。
效果在墓地里由持有者发动：被夺取控制权的暗海救生圈被破坏，抽卡的是持有者。 -/

/-! ## 残局 241：杀人马铃薯和杀人番茄

自己场上有杀人马铃薯和杀人番茄（都是攻 1400），手卡是黑洞，卡组是人造人7号（攻 500，可以直接攻击）和
恶魔龙（攻 1500，暗属性）。对手场上有青眼白龙（攻 3000）。对手 1500 点生命值。 -/

def puzzle241 (lp : Nat) (deck : List Card := [jinzo7, koumoriDragon]) : State :=
  State.setup { monsters := [mysticPotato.toMonster, mysticTomato.toMonster], hand := [darkHole], deck }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 黑洞破坏双方的怪兽：杀人马铃薯被卡的效果破坏，效果把恶魔龙攻击表示特殊召唤，直接攻击 1500。
杀人番茄只在被战斗破坏时诱发，这里不诱发；让杀人番茄去撞青眼白龙的话只换来人造人7号的 500 -/
theorem puzzle241_line :
    (puzzle241 1500).isLethal [.activate 0 none, .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 1 false)), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle241_wins : (puzzle241 1500).Wins := by decide +kernel

theorem puzzle241_lp1501 : ¬ (puzzle241 1501).Wins := by decide +kernel

/-- 黑洞之后等着发动的只有杀人马铃薯的效果。杀人马铃薯被战斗破坏不诱发（杀人番茄诱发）；作为上级召唤的解放
送去墓地也不诱发。只能攻击表示特殊召唤，不能选卡组里的杀人马铃薯；卡组里没有能特殊召唤的怪兽的话不能发动，
可以不发动 -/
theorem puzzle241_rules :
    ((puzzle241 8000).run [.activate 0 none, .pass, .pass]).map (fun s => s.pending.map (·.name)) =
      some ["杀人马铃薯"] ∧
    ((puzzle241 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map (·.name), s.me.grave.map (·.name))) = some ([], ["杀人马铃薯"]) ∧
    ((puzzle241 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => s.pending.map (·.name)) = some ["杀人番茄"] ∧
    ((State.setup { monsters := [mysticPotato.toMonster], hand := [gatekeeper], deck := [koumoriDragon] } {}).run
      [.summon 0 [0]]).map (fun s => (s.pending.length, s.me.grave.map (·.name))) = some (0, ["杀人马铃薯"]) ∧
    ((puzzle241 8000).run [.activate 0 none, .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 1 true))]).isSome = false ∧
    ((puzzle241 8000 [mysticPotato, koumoriDragon]).run [.activate 0 none, .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false))]).isSome = false ∧
    ((puzzle241 8000 [mysticPotato, blueEyesWhiteDragon]).run
      [.activate 0 none, .pass, .pass, .trigger 0 none]).isSome = false ∧
    ((puzzle241 8000 [mysticPotato, blueEyesWhiteDragon]).run [.activate 0 none, .pass, .pass, .pass]).map
      (fun s => (s.pending.length, s.me.deck.length)) = some (0, 2) := by
  decide

/-! ## 残局 242：XX-剑士 加尔塞姆和暗海救生圈

自己场上有 XX-剑士 加尔塞姆（攻 1400，自己场上每有 1 只「X-剑士」怪兽上升 200）和守备表示的暗海救生圈，手卡是黑洞，
卡组从上往下是 X-剑士 安娜佩瑞拉（攻 1800）、死者苏生。对手场上有青眼白龙（攻 3000）。对手 4800 点生命值。 -/

def puzzle242 (lp : Nat) : State :=
  State.setup
    { monsters := [xXSaberGarsem.toMonster, darkseaFloat.toMonster .defense], hand := [darkHole],
      deck := [xSaberAnuPiranha, monsterReborn] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 黑洞破坏双方的怪兽。加尔塞姆（检索「X-剑士」怪兽）和暗海救生圈（抽 1 张）的效果都是必发效果，连锁的顺序由自己排：
暗海救生圈是连锁 1、加尔塞姆是连锁 2，先结算的加尔塞姆检索安娜佩瑞拉，暗海救生圈再抽到死者苏生。召唤安娜佩瑞拉，
死者苏生把对手墓地的青眼白龙特殊召唤，1800 + 3000 -/
theorem puzzle242_line :
    (puzzle242 4800).isLethal [.activate 0 none, .pass, .pass, .trigger 1 none, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .summon 0 [], .pass, .pass, .activate 0 (some (.grave .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle242_wins : (puzzle242 4800).Wins := by decide +kernel

theorem puzzle242_lp4801 : ¬ (puzzle242 4801).Wins := by decide +kernel

/-- 顺序反过来的话暗海救生圈先结算，抽到安娜佩瑞拉，加尔塞姆结算时卡组里没有「X-剑士」怪兽，什么也不做。
加尔塞姆被战斗破坏不诱发 -/
theorem puzzle242_rules :
    ((puzzle242 8000).run [.activate 0 none, .pass, .pass]).map (fun s => s.pending.map (·.name)) =
      some ["XX-剑士 加尔塞姆", "暗海救生圈"] ∧
    ((puzzle242 8000).run [.activate 0 none, .pass, .pass, .trigger 0 none, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.deck.map (·.name), s.window.isNone)) =
      some (["X-剑士 安娜佩瑞拉"], ["死者苏生"], true) ∧
    ((puzzle242 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.length, s.me.grave.map (·.name))) = some (0, ["XX-剑士 加尔塞姆"]) := by
  decide

/-- 暗海救生圈的效果由持有者发动，抽卡的是持有者：对手的暗海救生圈被黑洞破坏，对手抽卡；被心变夺取了控制权的
暗海救生圈被破坏，也是对手（持有者）在墓地里发动、抽卡。被战斗破坏不诱发 -/
theorem puzzle242_owner :
    ((State.setup { hand := [darkHole] } { monsters := [darkseaFloat.toMonster], deck := [kuriboh] }).run
      [.activate 0 none, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.opp.hand.map (·.name), s.me.hand.length, s.window.isNone)) = some (["栗子球"], 0, true) ∧
    ((State.setup { hand := [changeOfHeart, darkHole] } { monsters := [darkseaFloat.toMonster], deck := [kuriboh] }).run
      [.activate 0 (some (.take .opp 0 .main)), .pass, .pass, .activate 0 none, .pass, .pass]).map
      (fun s => (s.pending.map (·.who), s.actor)) = some ([.opp], .opp) ∧
    ((State.setup { hand := [changeOfHeart, darkHole] } { monsters := [darkseaFloat.toMonster], deck := [kuriboh] }).run
      [.activate 0 (some (.take .opp 0 .main)), .pass, .pass, .activate 0 none, .pass, .pass, .trigger 0 none, .pass,
        .pass]).map (fun s => (s.opp.hand.map (·.name), s.opp.grave.map (·.name))) = some (["栗子球"], ["暗海救生圈"]) ∧
    ((State.setup { monsters := [koumoriDragon.toMonster] }
      { monsters := [darkseaFloat.toMonster .defense], deck := [kuriboh] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.length, s.opp.grave.map (·.name), s.opp.hand.length)) = some (0, ["暗海救生圈"], 0) := by
  decide

/-- 水精鳞-深渊琳德被战斗破坏也诱发（被破坏就行），但是卡组里没有「水精鳞-深渊琳德」以外的「水精鳞」怪兽，
不能发动 -/
theorem puzzle242_abysslinde :
    ((State.setup { monsters := [mermailAbysslinde.toMonster], deck := [mermailAbysslinde] }
      { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map (·.name), (s.step (.trigger 0 none)).isSome)) = some (["水精鳞-深渊琳德"], false) := by
  decide

/-! # 第七十三部分：这张卡被破坏送去墓地时（不限场上）

「这张卡被破坏送去墓地时」不写「场上的」的话（`TrigWhen.destroyed _ false`），ygopro 的脚本只看原因
（`bit.band(r,0x41)==0x41`、`IsReason(REASON_DESTROY)`），不看 `IsPreviousLocation(LOCATION_ONFIELD)`。
通常召唤、特殊召唤被神之宣告、升天之角笛无效并破坏的怪兽还没有召唤成功，不是从场上送去墓地（`STATUS_SUMMON_DISABLED`）：
「场上的这张卡」的效果（杀人马铃薯）不诱发，不看位置的诱发（`TrigEvent.negated`）。小角龙（被卡的效果破坏：
从卡组特殊召唤 1 只 4 星以下的恐龙族怪兽，必发）、死之花、薰风松鼠；重装机甲 装甲车龙（被破坏：以场上 1 张卡为对象
破坏，选发）。 -/

/-! ## 残局 243：小角龙

手卡是小角龙（2 星恐龙族，攻 500）和黑洞，卡组是巨噬者X（4 星恐龙族，攻 2000）。对手场上有青眼白龙（攻 3000），
盖放着升天之角笛（解放自己的 1 只怪兽：怪兽的召唤无效并破坏）。对手 2000 点生命值。

先发动黑洞的话对手场上没有怪兽，升天之角笛发动不了，但是小角龙直接攻击只有 500。先召唤小角龙：对手不无效的话
发动黑洞，小角龙被卡的效果破坏，从卡组特殊召唤巨噬者X 直接攻击；对手解放青眼白龙无效小角龙的召唤的话，小角龙也是被
卡的效果破坏送去墓地（不是从场上），同样特殊召唤巨噬者X：都是 2000。 -/

def puzzle243 (lp : Nat) (deck : List Card := [megalosmasherX]) : State :=
  State.setup { hand := [babycerasaurus, darkHole], deck }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [hornOfHeaven.toSet] }

/-- 通常召唤小角龙，对手解放青眼白龙发动升天之角笛：小角龙的召唤被无效、被破坏送去墓地，效果诱发，
特殊召唤巨噬者X（攻击表示）直接攻击 -/
theorem puzzle243_line :
    (puzzle243 2000).isLethal [.summon 0 [], .activateSet 0 none [0], .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

/-- 对手不无效的话：召唤成功，双方都不响应，发动黑洞 -/
theorem puzzle243_line2 :
    (puzzle243 2000).isLethal [.summon 0 [], .pass, .pass, .pass, .activate 0 none, .pass, .pass, .trigger 0 none,
      .pass, .pass, .choose (some (.deck 0 false)), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle243_wins : (puzzle243 2000).Wins := by decide +kernel

theorem puzzle243_lp2001 : ¬ (puzzle243 2001).Wins := by decide +kernel

/-- 召唤被无效：等着发动的是小角龙的效果，小角龙在墓地，对手的墓地是解放的青眼白龙和升天之角笛。
「场上的这张卡」的杀人马铃薯召唤被无效不诱发。小角龙被黑洞破坏也诱发，被战斗破坏不诱发。
先发动黑洞的话对手没有能解放的怪兽，发动不了升天之角笛。表侧守备表示也可以特殊召唤，4 星以上的不能选；
必发效果能发动的话不能不发动 -/
theorem puzzle243_rules :
    ((puzzle243 8000).run [.summon 0 [], .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.pending.map (·.name), s.me.grave.map (·.name), s.opp.grave.map (·.name))) =
      some (["小角龙"], ["小角龙"], ["青眼白龙", "升天之角笛"]) ∧
    ((State.setup { hand := [mysticPotato] }
      { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [hornOfHeaven.toSet] }).run
      [.summon 0 [], .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.pending.length, s.me.grave.map (·.name))) = some (0, ["杀人马铃薯"]) ∧
    ((puzzle243 8000).run [.summon 0 [], .pass, .pass, .pass, .activate 0 none, .pass, .pass]).map
      (fun s => s.pending.map (·.name)) = some ["小角龙"] ∧
    ((puzzle243 8000).run [.summon 0 [], .pass, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass]).map (fun s => (s.pending.length, s.me.grave.map (·.name))) = some (0, ["小角龙"]) ∧
    ((puzzle243 8000).run [.activate 1 none, .pass, .pass, .summon 0 [], .activateSet 0 none [0]]).isSome = false ∧
    ((puzzle243 8000).run [.summon 0 [], .activateSet 0 none [0], .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 true))]).map (fun s => (s.me.monsters.map (·.name), s.me.deck.length)) =
      some (["巨噬者X"], 0) ∧
    ((puzzle243 8000 [megalosmasherX, blueEyesWhiteDragon]).run [.summon 0 [], .activateSet 0 none [0], .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false))]).isSome = false ∧
    ((puzzle243 8000).run [.summon 0 [], .activateSet 0 none [0], .pass, .pass, .pass]).isSome = false := by
  decide

/-- 卡组里没有 4 星以下的恐龙族怪兽的话不能发动，这时可以不发动 -/
theorem puzzle243_noTarget :
    ((puzzle243 8000 [blueEyesWhiteDragon]).run [.summon 0 [], .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.pending.map (·.name), (s.step (.trigger 0 none)).isSome, (s.step .pass).isSome)) =
      some (["小角龙"], false, true) := by decide

/-! ## 残局 244：重装机甲 装甲车龙

自己场上有基因狼人（攻 2000），手卡是融合、碎块人（机械族，攻 850）和宝贝龙（龙族，攻 1200），额外卡组是
重装机甲 装甲车龙（「机械族怪兽＋龙族怪兽」，攻 1000）。对手场上有青眼白龙（攻 3000）。对手 2000 点生命值。

谁都打不过青眼白龙。融合召唤装甲车龙，让它去攻击青眼白龙被战斗破坏（自己受到 2000 伤害）：「被破坏」就诱发，
以青眼白龙为对象破坏，基因狼人直接攻击。 -/

def puzzle244 (lp : Nat) : State :=
  State.setup { monsters := [geneWarpedWarwolf.toMonster], hand := [polymerization, blocker, babyDragon],
                extra := [panzerDragon] } { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 融合（素材是碎块人和宝贝龙），装甲车龙攻击青眼白龙被破坏，效果以青眼白龙为对象破坏，基因狼人直接攻击 -/
theorem puzzle244_line :
    (puzzle244 2000).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false)), .toBattle,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 (some (.monster .opp 0)), .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle244_wins : (puzzle244 2000).Wins := by decide +kernel

theorem puzzle244_lp2001 : ¬ (puzzle244 2001).Wins := by decide +kernel

/-- 装甲车龙被战斗破坏诱发（自己受到 2000 伤害）；是选发效果，可以不发动；要以场上 1 张卡为对象，自己的卡也可以。
和别的怪兽一起被黑洞破坏的话场上没有卡，不能发动 -/
theorem puzzle244_rules :
    ((puzzle244 8000).run [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false)), .toBattle,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass]).map (fun s => (s.pending.map (·.name), s.me.lp)) =
      some (["重装机甲 装甲车龙"], 6000) ∧
    ((puzzle244 8000).run [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false)), .toBattle,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.length, s.opp.monsters.length)) = some (0, 1) ∧
    ((puzzle244 8000).run [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false)), .toBattle,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none]).isSome = false ∧
    ((puzzle244 8000).run [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false)), .toBattle,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 (some (.monster .mine 0)), .pass,
      .pass]).map (fun s => (s.me.monsters.length, s.opp.monsters.length)) = some (0, 1) ∧
    ((State.setup { monsters := [panzerDragon.toMonster, blocker.toMonster], hand := [darkHole] } {}).run
      [.activate 0 none, .pass, .pass]).map (fun s => (s.pending.map (·.name), (s.step (.trigger 0 none)).isSome)) =
      some (["重装机甲 装甲车龙"], false) := by
  decide

/-! # 第七十四部分：战斗破坏对方怪兽时，按被破坏的怪兽的数值给与伤害、回复基本分

「这张卡战斗破坏怪兽送去墓地时」的伤害、回复的数值来自被破坏的怪兽（`TrigEffect.foe`，诱发时由 `Pend.withFoe`
算出来）：元素英雄 火焰翼侠、闪光火焰翼侠（原本攻击力的伤害）、异色眼龙、强劲战士（原本攻击力一半的伤害）、
KA-2 死亡钳、钢针螯（等级 × 500）、炎狱龙人（等级 × 200）、守护天使 贞德、元素英雄 蒸汽医治者（回复原本攻击力）、
王家骑士（回复守备力）。被破坏的怪兽已经在墓地，ygopro 的 `GetAttack`、`GetLevel` 就是卡上写的数值：超量怪兽的等级是 0，
场上的攻击力变化不算。自己的怪兽也被战斗破坏的话不诱发（`IsRelateToBattle`）；破坏的是衍生物的话没有送去墓地，
只有强劲战士（「战斗破坏对方怪兽的场合」）诱发。 -/

/-- 竹头木屑的植物衍生物（攻 800 / 守 500），守备表示摆在对手场上（不是这回合特殊召唤的） -/
def plantToken : Monster :=
  let t : TokenSpec := { name := "植物衍生物", level := 1, atk := 800, dfn := 500, race := .plant, attr := .earth }
  { t.monster 0 false with attacks := 0, summoned := false }

/-! ## 残局 245：元素英雄 火焰翼侠

手卡是融合、元素英雄 羽翼侠（攻 1000）和元素英雄 爆热女郎（攻 1200），额外卡组是元素英雄 火焰翼侠（攻 2100）。
对手场上有守备表示的包烤蒸骑-汉堡排（攻 2500 / 守 200）和魔法剑士 特兰斯（攻 2600 / 守 200）。对手 2600 点生命值。

对手场上有怪兽，不能直接攻击；攻击守备表示的怪兽也没有战斗伤害。融合召唤火焰翼侠，战斗破坏特兰斯送去墓地：
给与对手特兰斯的原本攻击力 2600 的伤害。破坏汉堡排只有 2500。 -/

def puzzle245 (lp : Nat) : State :=
  State.setup { hand := [polymerization, elementalHEROAvian, elementalHEROBurstinatrix],
                extra := [elementalHEROFlameWingman] }
    { lp, monsters := [steamKnightHamburk.toMonster .defense, tranceTheMagicSwordsman.toMonster .defense] }

/-- 融合（素材是羽翼侠和爆热女郎），火焰翼侠攻击特兰斯，效果给与 2600 伤害 -/
theorem puzzle245_line :
    (puzzle245 2600).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false)), .toBattle,
      .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass] = true := by decide

theorem puzzle245_wins : (puzzle245 2600).Wins := by decide +kernel

theorem puzzle245_lp2601 : ¬ (puzzle245 2601).Wins := by decide +kernel

/-- 破坏汉堡排的话是 2500 伤害（必发效果，不能不发动）。破坏衍生物（没有送去墓地）不诱发，强劲战士诱发，
给与衍生物的原本攻击力一半的伤害。异色眼龙给与特兰斯的原本攻击力一半 1300 的伤害；闪光火焰翼侠（自己墓地有 2 张
「元素英雄」卡，攻击力 3100）战斗破坏青眼白龙：战斗伤害 100，效果伤害 3000 -/
theorem puzzle245_rules :
    ((puzzle245 8000).run [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false)), .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map (·.effect), (s.step .pass).isSome)) = some ([.damage 2500 0], false) ∧
    ((puzzle245 8000).run [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false)), .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.opp.grave.map (·.name))) = some (5500, ["包烤蒸骑-汉堡排"]) ∧
    ((State.setup { monsters := [elementalHEROFlameWingman.toMonster] }
      { monsters := [plantToken] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.length, s.opp.monsters.length)) = some (0, 0) ∧
    ((State.setup { monsters := [mightyWarrior.toMonster] }
      { monsters := [plantToken] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => s.pending.map (·.effect)) = some [.damage 400 0] ∧
    ((State.setup { monsters := [oddEyesDragon.toMonster] }
      { monsters := [tranceTheMagicSwordsman.toMonster .defense] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (·.opp.lp) = some 6700 ∧
    ((State.setup { monsters := [elementalHEROShiningFlareWingman.toMonster],
                    grave := [elementalHEROAvian, elementalHEROBurstinatrix] }
      { monsters := [blueEyesWhiteDragon.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .trigger 0 none, .pass, .pass]).map (·.opp.lp) = some 4900 := by
  decide

/-! ## 残局 246：KA-2 死亡钳和炎狱龙人

自己场上有 KA-2 死亡钳（攻 1000，破坏的怪兽的等级 × 500）和炎狱龙人（攻 1700，等级 × 200）。对手场上有守备表示的
包烤蒸骑-汉堡排（8 星，守 200）和元素英雄 爆热女郎（3 星，守 800）。对手 4600 点生命值。

两只都要用来破坏怪兽，没有直接攻击。KA-2 死亡钳破坏 8 星的汉堡排（4000），炎狱龙人破坏 3 星的爆热女郎（600）；
反过来只有 1500 + 1600。 -/

def puzzle246 (lp : Nat) : State :=
  State.setup { monsters := [kA2DesScissors.toMonster, flamvellGrunika.toMonster] }
    { lp, monsters := [steamKnightHamburk.toMonster .defense, elementalHEROBurstinatrix.toMonster .defense] }

theorem puzzle246_line :
    (puzzle246 4600).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass] = true := by decide

theorem puzzle246_wins : (puzzle246 4600).Wins := by decide +kernel

theorem puzzle246_lp4601 : ¬ (puzzle246 4601).Wins := by decide +kernel

/-- 反过来是 3100 伤害。炎狱龙人和对手的炎狱龙人同归于尽：两只都被破坏，不诱发。炎狱龙人破坏超量怪兽（等级 0）：
诱发，伤害 0。守护天使 贞德攻击汉堡排：战斗伤害 300，回复汉堡排的原本攻击力 2500；王家骑士破坏守备表示的汉堡排，
回复守备力 200 -/
theorem puzzle246_rules :
    ((puzzle246 8000).run [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass, .trigger 0 none,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (·.opp.lp) = some 4900 ∧
    ((State.setup { monsters := [flamvellGrunika.toMonster] } { monsters := [flamvellGrunika.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.length, s.me.grave.map (·.name), s.opp.grave.map (·.name))) =
      some (0, ["炎狱龙人"], ["炎狱龙人"]) ∧
    ((State.setup { monsters := [flamvellGrunika.toMonster] } { monsters := [constellarHyades.toMonster .defense] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => s.pending.map (·.effect)) = some [.damage 0 0] ∧
    ((State.setup { monsters := [guardianAngelJoan.toMonster] } { monsters := [steamKnightHamburk.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.opp.lp)) = some (10500, 7700) ∧
    ((State.setup { monsters := [royalKnight.toMonster] } { monsters := [steamKnightHamburk.toMonster .defense] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.opp.lp)) = some (8200, 8000) := by
  decide

/-! # 第七十五部分：被对方的攻击破坏时、墓地里卡名不同的「熔岩」怪兽、连击

魔装战士 火鸟、朱雀召唤士只在被对方怪兽的攻击破坏时诱发（`TrigCond.attacked`）：模型里只有回合玩家攻击，所以是对手的
这两张卡被自己的怪兽攻击破坏时，对手从卡组特殊召唤 1 只攻击力 1500 以下的魔法师族（战士族）怪兽挡在前面；自己的被反击破坏、
被卡的效果破坏都不诱发。熔岩焚烧者、熔岩风神翼龙在自己墓地有 3 种以上卡名不同的「熔岩」怪兽时能从手卡特殊召唤
（`ProcCond.grave`）。连击战士、连击大师在自己的主要阶段 1 有 2 环以上的连锁发生过的话这回合可以攻击 2 次
（`MonsterSpec.combo`，连锁开始结算时记下：`State.markCombo`）。 -/

/-! ## 残局 247：魔装战士 火鸟

自己场上有黑魔术师（攻 2500）和双生精灵（攻 1900），手卡是地割。对手场上有魔装战士 火鸟（攻 1700）和双生精灵（攻 1900），
卡组里有圣精灵（魔法师族，攻 800）。对手 2500 点生命值。

战斗破坏火鸟的话对手叫出圣精灵挡住直接攻击：黑魔术师破坏火鸟 800，双生精灵破坏圣精灵 1100，一共 1900。用地割破坏
攻击力最低的火鸟（被卡的效果破坏不诱发），黑魔术师破坏双生精灵 600，双生精灵直接攻击 1900，正好 2500。 -/

def puzzle247 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster], hand := [fissure] }
    { lp, monsters := [arnisTheEmpoweredWarrior.toMonster, geminiElf.toMonster], deck := [mysticalElf] }

/-- 地割破坏火鸟，黑魔术师攻击双生精灵，双生精灵直接攻击 -/
theorem puzzle247_line :
    (puzzle247 2500).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle247_wins : (puzzle247 2500).Wins := by decide +kernel

theorem puzzle247_lp2501 : ¬ (puzzle247 2501).Wins := by decide +kernel

/-- 黑魔术师战斗破坏火鸟：对手从卡组攻击表示特殊召唤圣精灵。地割破坏的火鸟什么也不诱发。自己的火鸟攻击双生精灵、
被反击破坏：诱发了也不能发动（条件不成立），只能放弃。对手的朱雀召唤士特殊召唤的是战士族（精灵剑士），不能选圣精灵 -/
theorem puzzle247_rules :
    ((puzzle247 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.opp.monsters.map (fun m => (m.name, m.pos)), s.opp.lp)) =
      some ([("双生精灵", .attack), ("圣精灵", .attack)], 7200) ∧
    ((puzzle247 8000).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.pending.length, s.opp.grave.map (·.name))) =
      some (0, ["魔装战士 火鸟"]) ∧
    ((State.setup { monsters := [arnisTheEmpoweredWarrior.toMonster] } { monsters := [geminiElf.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => ((s.step (.trigger 0 none)).isSome, (s.step .pass).isSome)) = some (false, true) ∧
    ((State.setup { monsters := [darkMagician.toMonster] }
      { monsters := [redSparrowSummoner.toMonster], deck := [mysticalElf, celticGuardian] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => ((s.step (.choose (some (.deck 0 false)))).isSome,
        (s.step (.choose (some (.deck 1 false)))).map (fun t => t.opp.monsters.map (fun m => (m.name, m.pos))))) =
      some (false, some [("精灵剑士", .attack)]) := by
  decide

/-! ## 残局 248：连击战士

自己场上有连击战士（攻 1600），手卡是突进和旋风。对手场上盖着落穴。对手 4600 点生命值。

突进让连击战士变成 2300，只攻击 1 次不够。在主要阶段 1 发动突进，再连锁旋风破坏落穴：2 环的连锁，连击战士这回合
可以攻击 2 次，4600。 -/

def puzzle248 (lp : Nat) : State :=
  State.setup { monsters := [comboFighter.toMonster], hand := [rushRecklessly, mysticalSpaceTyphoon] }
    { lp, spellTraps := [trapHole.toSet] }

/-- 突进以连击战士为对象发动，连锁旋风；进入战斗阶段，直接攻击 2 次 -/
theorem puzzle248_line :
    (puzzle248 4600).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .activate 0 (some (.spellTrap .opp 0)),
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle248_wins : (puzzle248 4600).Wins := by decide +kernel

theorem puzzle248_lp4601 : ¬ (puzzle248 4601).Wins := by decide +kernel

/-- 不连锁的话只能攻击 1 次；在战斗阶段连锁也不行。连击大师连锁突进和禁忌的圣杯：记下了，但效果无效，只能攻击 1 次。
对手连锁（旋风破坏自己盖着的落穴）也算 2 环的连锁 -/
theorem puzzle248_rules :
    ((puzzle248 8000).run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass]).map (fun s => ((s.step (.attack 0 none)).isSome, s.opp.lp)) =
      some (false, 5700) ∧
    ((puzzle248 8000).run [.toBattle, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass,
      .activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, s.opp.lp)) = some (false, 5700) ∧
    ((State.setup { monsters := [comboMaster.toMonster], hand := [rushRecklessly, forbiddenChalice] } {}).run
      [.activate 0 (some (.monster .mine 0)), .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle,
       .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, s.opp.lp, s.me.monsters.map (·.comboed))) =
      some (false, 4700, [true]) ∧
    ((State.setup { monsters := [comboFighter.toMonster], hand := [rushRecklessly], spellTraps := [trapHole.toSet] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] }).run
      [.activate 0 (some (.monster .mine 0)), .activateSet 0 (some (.spellTrap .mine 0)), .pass, .pass, .toBattle,
       .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map
      (·.opp.lp) = some 3400 := by
  decide +kernel

/-! ## 残局 249：熔岩焚烧者

手卡是熔岩焚烧者（5 星，攻 2100）、熔岩风神翼龙（2 星，攻 1300）和愚蠢的埋葬，墓地有熔岩人岩浆炮兵和熔岩炎树海的妖女，
卡组里有熔岩炎树海的妖女和熔岩风神翼龙。对手场上什么也没有，3400 点生命值。

墓地只有 2 种「熔岩」怪兽。愚蠢的埋葬送去墓地的是同名的妖女的话还是 2 种；送去风神翼龙才有 3 种，焚烧者和手卡的
风神翼龙都能特殊召唤，2100 + 1300 = 3400。不然只能把风神翼龙解放、上级召唤焚烧者，2100。 -/

/-- 熔岩人岩浆炮兵（Laval Magma Cannoneer）· 效果怪兽 · 密码 46404281

1 回合最多 2 次：把手卡 1 只炎属性怪兽送去墓地，给与对方 500 伤害。

导入不了（模型没有这种起动效果），这里照着它的数值写：残局 249 里它一直在墓地，用不到它的效果。
差分测试把它当作真卡（`DiffTest.standIns`）。 -/
def lavalMagmaCannoneer : Card :=
  { name := "熔岩人岩浆炮兵", kind := .monster { level := 4, atk := 1700, dfn := 200, race := .pyro, attr := .fire },
    series := ["Laval"] }

def puzzle249 (lp : Nat) : State :=
  State.setup { hand := [lavalBurner, lavalCoatl, foolishBurial], grave := [lavalMagmaCannoneer, lavalForestSprite],
                deck := [lavalForestSprite, lavalCoatl] }
    { lp }

/-- 愚蠢的埋葬送去风神翼龙；特殊召唤焚烧者和风神翼龙，直接攻击 -/
theorem puzzle249_line :
    (puzzle249 3400).isLethal [.activate 2 none, .pass, .pass, .choose (some (.deck 1 false)), .proc 0 false [], .pass,
      .pass, .proc 0 false [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle249_wins : (puzzle249 3400).Wins := by decide +kernel

theorem puzzle249_lp3401 : ¬ (puzzle249 3401).Wins := by decide +kernel

/-- 送去同名的妖女的话还是 2 种，不能特殊召唤。墓地的黑魔术师不是「熔岩」怪兽；2 只风神翼龙只算 1 种；
墓地的熔岩焚烧者也算 -/
theorem puzzle249_rules :
    ((puzzle249 8000).run [.activate 2 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.step (.proc 0 false [])).isSome) = some false ∧
    ((State.setup { hand := [lavalBurner], grave := [lavalCoatl, lavalForestSprite, darkMagician] } {}).run
      [.proc 0 false []]).isSome = false ∧
    ((State.setup { hand := [lavalBurner], grave := [lavalCoatl, lavalCoatl, lavalForestSprite] } {}).run
      [.proc 0 false []]).isSome = false ∧
    ((State.setup { hand := [lavalCoatl], grave := [lavalBurner, lavalCoatl, lavalForestSprite] } {}).run
      [.proc 0 false []]).map (fun s => s.me.monsters.map (fun m => (m.name, m.pos))) =
      some [("熔岩风神翼龙", .attack)] := by
  decide

/-! ## 残局 250：魔术女武神

自己场上有双生精灵（攻 1900）和精灵剑士（攻 1400）。对手场上是攻击表示的魔术女武神（攻 1600）和圣精灵（攻 800）。

魔术女武神在场上时，对手的其他表侧表示的魔法师族怪兽（圣精灵）不能被选择为攻击对象。双生精灵攻击圣精灵（1100）
不行，只能先打倒魔术女武神：双生精灵攻击它（300），精灵剑士再攻击圣精灵（600），900。 -/

def puzzle250 (lp : Nat) : State :=
  State.setup { monsters := [geminiElf.toMonster, celticGuardian.toMonster] }
    { lp, monsters := [magiciansValkyria.toMonster, mysticalElf.toMonster] }

/-- 双生精灵攻击魔术女武神，精灵剑士攻击圣精灵 -/
theorem puzzle250_line :
    (puzzle250 900).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle250_wins : (puzzle250 900).Wins := by decide +kernel

theorem puzzle250_lp901 : ¬ (puzzle250 901).Wins := by decide +kernel

/-- 圣精灵不能被选择为攻击对象，也不能直接攻击。禁忌的圣杯让魔术女武神的效果无效的话可以攻击圣精灵。
石龙只保护表侧表示的龙族怪兽：里侧表示的青眼白龙可以被攻击，它自己也可以 -/
theorem puzzle250_rules :
    ((puzzle250 8000).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 (some 1))).isSome, (s.step (.attack 0 none)).isSome)) = some (false, false) ∧
    ((State.setup { monsters := [geminiElf.toMonster], hand := [forbiddenChalice] }
      { monsters := [magiciansValkyria.toMonster, mysticalElf.toMonster] }).run
      [.toBattle, .pass, .pass, .activate 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.step (.attack 0 (some 1))).isSome) = some true ∧
    ((State.setup { monsters := [geminiElf.toMonster] }
      { monsters := [golemDragon.toMonster .defense, blueEyesWhiteDragon.toMonster .faceDown,
                     blueEyesWhiteDragon.toMonster] }).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 (some 0))).isSome, (s.step (.attack 0 (some 1))).isSome,
        (s.step (.attack 0 (some 2))).isSome)) = some (true, true, false) := by
  decide

/-! ## 残局 251：指挥骑士

自己场上有黑魔术师（攻 2500）和双生精灵（攻 1900）。对手场上是攻击表示的指挥骑士和精灵剑士：指挥骑士让战士族怪兽的
攻击力上升 400，两只都是战士族，各是 1600 和 1800。

对手场上有别的怪兽时，指挥骑士不能被选择为攻击对象。黑魔术师先攻击精灵剑士（700），之后只剩指挥骑士，
双生精灵攻击它（300），1000。（能先攻击指挥骑士的话，精灵剑士就只剩 1400，可以打出 900 + 500。） -/

def puzzle251 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster] }
    { lp, monsters := [commandKnight.toMonster, celticGuardian.toMonster] }

/-- 黑魔术师攻击精灵剑士，双生精灵攻击指挥骑士 -/
theorem puzzle251_line :
    (puzzle251 1000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle251_wins : (puzzle251 1000).Wins := by decide +kernel

theorem puzzle251_lp1001 : ¬ (puzzle251 1001).Wins := by decide +kernel

/-- 指挥骑士不能被选择为攻击对象；精灵剑士被破坏之后可以。里侧表示的怪兽也算「其他怪兽」；只有指挥骑士的话可以攻击它 -/
theorem puzzle251_rules :
    ((puzzle251 8000).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 (some 0))).isSome, (s.step (.attack 0 (some 1))).isSome)) = some (false, true) ∧
    ((puzzle251 8000).run [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass]).map
      (fun s => (s.opp.monsters.map (·.name), s.opp.lp, (s.step (.attack 1 (some 0))).isSome)) =
      some (["指挥骑士"], 7300, true) ∧
    ((State.setup { monsters := [geminiElf.toMonster] }
      { monsters := [commandKnight.toMonster, mysticalElf.toMonster .faceDown] }).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 (some 0))).isSome, (s.step (.attack 0 (some 1))).isSome)) = some (false, true) ∧
    ((State.setup { monsters := [geminiElf.toMonster] } { monsters := [commandKnight.toMonster] }).run
      [.toBattle, .pass, .pass]).map (fun s => (s.step (.attack 0 (some 0))).isSome) = some true := by
  decide

/-! ## 残局 252：两只冲锋陷阵的队长

自己场上有双生精灵（攻 1900）和精灵剑士（攻 1400），手卡是地割。对手场上是 2 只攻击表示的冲锋陷阵的队长（攻 1200）。

每只队长都保护另一只（战士族），两只都不能被选择为攻击对象；它们还在场上，也不能直接攻击。地割破坏 1 只
（攻击力一样，自己选），双生精灵攻击剩下的那只（700），精灵剑士直接攻击（1400），2100。 -/

def puzzle252 (lp : Nat) : State :=
  State.setup { monsters := [geminiElf.toMonster, celticGuardian.toMonster], hand := [fissure] }
    { lp, monsters := [maraudingCaptain.toMonster, maraudingCaptain.toMonster] }

/-- 地割破坏 1 只队长；双生精灵攻击另一只，精灵剑士直接攻击 -/
theorem puzzle252_line :
    (puzzle252 2100).isLethal [.activate 0 none, .pass, .pass, .choose (some (.monster .opp 0)), .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle252_wins : (puzzle252 2100).Wins := by decide +kernel

theorem puzzle252_lp2101 : ¬ (puzzle252 2101).Wins := by decide +kernel

/-- 两只队长都在的话，哪只怪兽都不能攻击 -/
theorem puzzle252_rules :
    ((puzzle252 8000).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 (some 0))).isSome, (s.step (.attack 0 (some 1))).isSome,
        (s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (false, false, false, false) := by
  decide

/-! ## 残局 253：钢钻龙和电子化芭蕾裙

自己场上有钢钻龙（攻 1600）和电子化芭蕾裙（攻 1000），手卡是地割。对手场上是攻击表示的青眼白龙（攻 3000）和
精灵剑士（攻 1400）。

钢钻龙：对方的魔法与陷阱区没有卡、对方的怪兽全是攻击力 1600 以上的表侧表示怪兽的话，可以直接攻击。
电子化芭蕾裙：对方的怪兽全是攻击力比它高的表侧表示怪兽的话，可以直接攻击。精灵剑士只有 1400，钢钻龙不能直接攻击
（攻击精灵剑士只有 200，加上电子化芭蕾裙的 1000 是 1200）。地割破坏攻击力最低的精灵剑士，两只都直接攻击，2600。 -/

def puzzle253 (lp : Nat) : State :=
  State.setup { monsters := [drillago.toMonster, cyberTutu.toMonster], hand := [fissure] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, celticGuardian.toMonster] }

/-- 地割破坏精灵剑士；钢钻龙和电子化芭蕾裙都直接攻击 -/
theorem puzzle253_line :
    (puzzle253 2600).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle253_wins : (puzzle253 2600).Wins := by decide +kernel

theorem puzzle253_lp2601 : ¬ (puzzle253 2601).Wins := by decide +kernel

/-- 精灵剑士在的时候只有电子化芭蕾裙能直接攻击。对方盖放着卡的话钢钻龙不能直接攻击；对方有里侧表示的怪兽的话
两只都不能；对方怪兽的攻击力和电子化芭蕾裙一样（不比它高）的话也不能 -/
theorem puzzle253_rules :
    ((puzzle253 8000).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (false, true) ∧
    ((State.setup { monsters := [drillago.toMonster, cyberTutu.toMonster] }
      { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [darkHole.toSet] }).run
      [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (false, true) ∧
    ((State.setup { monsters := [drillago.toMonster, cyberTutu.toMonster] }
      { monsters := [blueEyesWhiteDragon.toMonster, kozaky.toMonster .faceDown] }).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (false, false) ∧
    ((State.setup { monsters := [cyberTutu.toMonster] } { monsters := [cyberTutu.toMonster] }).run
      [.toBattle, .pass, .pass]).map (fun s => (s.step (.attack 0 none)).isSome) = some false := by
  decide

/-! ## 残局 254：暗之住人 暗影杀手和火箭弹跳手

自己场上有暗之住人 暗影杀手（攻 1400）和火箭弹跳手（攻 1000），手卡是『攻击』封禁和旋风。对手场上是攻击表示的
青眼白龙（攻 3000）和守备表示的千年盾（守 3000），魔法与陷阱区盖放着黑洞。

暗影杀手：对方场上没有攻击表示的怪兽的话，可以直接攻击。火箭弹跳手：对方场上只有守备表示的怪兽
（魔法与陷阱区也没有卡）的话，可以直接攻击。『攻击』封禁把青眼白龙变成守备表示，旋风破坏盖放的黑洞，
两只都直接攻击，2400。只用『攻击』封禁的话只有暗影杀手能直接攻击（1400）。 -/

def puzzle254 (lp : Nat) : State :=
  State.setup { monsters := [shadowslayer.toMonster, rocketJumper.toMonster],
                hand := [blockAttack, mysticalSpaceTyphoon] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, millenniumShield.toMonster .defense],
      spellTraps := [darkHole.toSet] }

/-- 『攻击』封禁把青眼白龙变成守备表示，旋风破坏黑洞；两只都直接攻击 -/
theorem puzzle254_line :
    (puzzle254 2400).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass,
      .activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle254_wins : (puzzle254 2400).Wins := by decide +kernel

theorem puzzle254_lp2401 : ¬ (puzzle254 2401).Wins := by decide +kernel

/-- 青眼白龙攻击表示的时候两只都不能直接攻击；变成守备表示之后，对方还盖放着黑洞，只有暗影杀手能。
里侧表示的怪兽也是守备表示 -/
theorem puzzle254_rules :
    ((puzzle254 8000).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (false, false) ∧
    ((puzzle254 8000).run [.activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (true, false) ∧
    ((State.setup { monsters := [shadowslayer.toMonster, rocketJumper.toMonster] }
      { monsters := [kozaky.toMonster .faceDown] }).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (true, true) := by
  decide

/-! ## 残局 255：元素英雄 水手侠和冰结界的水影

自己场上有元素英雄 水手侠（攻 1400）和冰结界的水影（攻 1200），魔法与陷阱区盖放着月之书。对手场上是攻击表示的
青眼白龙（攻 3000）。

水手侠：自己的魔法与陷阱区有盖放的卡的话，可以直接攻击。冰结界的水影：自己场上表侧表示的怪兽全是 2 星以下的话，
可以直接攻击；5 星的水手侠表侧表示在场上的时候不行。水手侠先直接攻击（1400），之后发动月之书把水手侠变成
里侧守备表示，冰结界的水影再直接攻击（1200），2600。先发动月之书的话，水手侠不能直接攻击（变成里侧表示的话也不能攻击）。 -/

def puzzle255 (lp : Nat) : State :=
  State.setup { monsters := [elementalHEROMariner.toMonster, dewdarkOfTheIceBarrier.toMonster],
                spellTraps := [bookOfMoon.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 水手侠直接攻击；月之书把水手侠变成里侧守备表示，冰结界的水影直接攻击 -/
theorem puzzle255_line :
    (puzzle255 2600).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .activateSet 0 (some (.monster .mine 0)), .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle255_wins : (puzzle255 2600).Wins := by decide +kernel

theorem puzzle255_lp2601 : ¬ (puzzle255 2601).Wins := by decide +kernel

/-- 开始只有水手侠能直接攻击；月之书先用在水手侠身上的话只有冰结界的水影能，用在青眼白龙身上的话两只都不能。
场地魔法卡盖放着不算。永火弓手：没有手卡的话可以直接攻击；6 星，表侧表示在场上的话冰结界的水影不能直接攻击 -/
theorem puzzle255_rules :
    ((puzzle255 8000).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (true, false) ∧
    ((puzzle255 8000).run [.activateSet 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (false, true) ∧
    ((puzzle255 8000).run [.activateSet 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (false, false) ∧
    ((State.setup { monsters := [elementalHEROMariner.toMonster], spellTraps := [forest.toSet] }
      { monsters := [blueEyesWhiteDragon.toMonster] }).run [.toBattle, .pass, .pass]).map
      (fun s => (s.step (.attack 0 none)).isSome) = some false ∧
    ((State.setup { monsters := [infernityArcher.toMonster, dewdarkOfTheIceBarrier.toMonster], hand := [fissure] }
      { monsters := [blueEyesWhiteDragon.toMonster] }).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (false, false) ∧
    ((State.setup { monsters := [infernityArcher.toMonster, dewdarkOfTheIceBarrier.toMonster] }
      { monsters := [blueEyesWhiteDragon.toMonster] }).run [.toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome)) = some (true, false) ∧
    ((State.setup
      { monsters := [dewdarkOfTheIceBarrier.toMonster, kozaky.toMonster, infernityArcher.toMonster .faceDown] }
      { monsters := [blueEyesWhiteDragon.toMonster] }).run [.toBattle, .pass, .pass]).map
      (fun s => (s.step (.attack 0 none)).isSome) = some true := by
  decide +kernel

/-! ## 残局 256：古代的机械巨人和古代的机械士兵

自己场上有古代的机械士兵（攻 1300）和两只平庸鬼，手卡是古代的机械巨人（攻 3000，贯穿）。对手场上是守备表示的
精灵剑士（守 1200），魔法与陷阱区盖放着神圣防护罩 -反射镜力-和炸裂装甲。

古代的机械巨人和古代的机械士兵：这张卡攻击的场合，对方直到伤害步骤结束时魔法·陷阱卡不能发动。
解放两只平庸鬼上级召唤古代的机械巨人，先攻击精灵剑士（贯穿 1800），古代的机械士兵再直接攻击（1300），3100。
古代的机械士兵先攻击精灵剑士的话没有伤害，古代的机械巨人直接攻击也只有 3000；平庸鬼攻击的话对手发动神圣防护罩。 -/

def puzzle256 (lp : Nat) : State :=
  State.setup { monsters := [ancientGearSoldier.toMonster, kozaky.toMonster, kozaky.toMonster],
                hand := [ancientGearGolem] }
    { lp, monsters := [celticGuardian.toMonster .defense],
      spellTraps := [mirrorForce.toSet, sakuretsuArmor.toSet] }

/-- 解放两只平庸鬼召唤古代的机械巨人；巨人贯穿精灵剑士，士兵直接攻击 -/
theorem puzzle256_line :
    (puzzle256 3100).isLethal [.summon 0 [1, 2], .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle256_wins : (puzzle256 3100).Wins := by decide +kernel

theorem puzzle256_lp3101 : ¬ (puzzle256 3101).Wins := by decide +kernel

/-- 古代的机械巨人、古代的机械士兵攻击的时候，对手两张陷阱卡都不能发动；平庸鬼攻击的时候都能。
不能发动只到下一次宣言攻击为止：士兵攻击之后平庸鬼再攻击的话，对手可以发动神圣防护罩 -/
theorem puzzle256_rules :
    ((puzzle256 8000).run [.summon 0 [1, 2], .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass]).map
      (fun s => ((s.step (.activateSet 0 none)).isSome, (s.step (.activateSet 1 none)).isSome)) = some (false, false) ∧
    ((puzzle256 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass]).map
      (fun s => ((s.step (.activateSet 0 none)).isSome, (s.step (.activateSet 1 none)).isSome)) = some (true, true) ∧
    ((puzzle256 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass]).map
      (fun s => ((s.step (.activateSet 0 none)).isSome, (s.step (.activateSet 1 none)).isSome)) = some (false, false) ∧
    ((State.setup { monsters := [ancientGearSoldier.toMonster, kozaky.toMonster] }
      { spellTraps := [mirrorForce.toSet] }).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass]).map (fun s => (s.step (.activateSet 0 none)).isSome) = some true := by
  decide

/-! ## 残局 257：过迟的兽人和巨角猛犸

手卡是过迟的兽人（攻 2200）、死者苏生和地割，墓地里还有一只过迟的兽人。对手场上是表侧表示的巨角猛犸（攻 2000），
基本分 2200。

过迟的兽人：在通常召唤的回合不能攻击（特殊召唤的不受影响）。巨角猛犸：对方场上的怪兽在召唤·反转召唤·特殊召唤的回合
不能攻击。地割破坏巨角猛犸，死者苏生特殊召唤墓地里的过迟的兽人，直接攻击，2200。通常召唤的过迟的兽人不能攻击；
死者苏生特殊召唤巨角猛犸的话只有 2000。 -/

def puzzle257 (lp : Nat) : State :=
  State.setup { hand := [tardyOrc, monsterReborn, fissure], grave := [tardyOrc] }
    { lp, monsters := [bigTuskedMammoth.toMonster] }

/-- 地割破坏巨角猛犸；死者苏生特殊召唤过迟的兽人，直接攻击 -/
theorem puzzle257_line :
    (puzzle257 2200).isLethal [.activate 2 none, .pass, .pass, .activate 1 (some (.grave .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle257_wins : (puzzle257 2200).Wins := by decide +kernel

theorem puzzle257_lp2201 : ¬ (puzzle257 2201).Wins := by decide +kernel

/-- 通常召唤的过迟的兽人不能攻击；巨角猛犸在场上的时候，特殊召唤的过迟的兽人、通常召唤的平庸鬼都不能攻击，
之前的回合就在场上的过迟的兽人可以。巨角猛犸只封锁对方的怪兽：自己特殊召唤的巨角猛犸可以攻击 -/
theorem puzzle257_rules :
    ((State.setup { hand := [tardyOrc] } {}).run [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass]).map
      (fun s => (s.step (.attack 0 none)).isSome) = some false ∧
    ((puzzle257 8000).run [.activate 1 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass]).map
      (fun s => (s.step (.attack 0 (some 0))).isSome) = some false ∧
    ((State.setup { hand := [kozaky] } { monsters := [bigTuskedMammoth.toMonster] }).run
      [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass]).map (fun s => (s.step (.attack 0 (some 0))).isSome) =
      some false ∧
    ((State.setup { monsters := [tardyOrc.toMonster] } { monsters := [bigTuskedMammoth.toMonster] }).run
      [.toBattle, .pass, .pass]).map (fun s => (s.step (.attack 0 (some 0))).isSome) = some true ∧
    ((puzzle257 8000).run [.activate 2 none, .pass, .pass, .activate 1 (some (.grave .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass]).map (fun s => (s.step (.attack 0 none)).isSome) = some true := by
  decide

/-! ## 残局 258：怨灵的湿地带

自己场上有里侧守备表示的宝石骑士·红榴（攻 1900）和表侧守备表示的岩石巨兵（攻 1300），都是之前的回合就在场上的；
手卡是旋风和精灵剑士（攻 1400）。对手场上表侧表示的怨灵的湿地带（永续魔法），魔法与陷阱区还盖放着神圣防护罩
-反射镜力-，没有怪兽，基本分 1300。

怨灵的湿地带：全场的怪兽在召唤·反转召唤·特殊召唤的回合不能攻击。把岩石巨兵变成攻击表示不算召唤，可以攻击；
反转召唤的宝石骑士·红榴、通常召唤的精灵剑士都不能。旋风破坏神圣防护罩，岩石巨兵直接攻击，1300。
旋风破坏怨灵的湿地带的话，三只都能攻击，但是第一次宣言攻击时对手发动神圣防护罩，攻击表示的怪兽全被破坏。 -/

def puzzle258 (lp : Nat) : State :=
  State.setup { monsters := [gemKnightGarnet.toMonster .faceDown, giantSoldierOfStone.toMonster .defense],
                hand := [mysticalSpaceTyphoon, celticGuardian] }
    { lp, spellTraps := [vengefulBogSpirit.toFaceUp, mirrorForce.toSet] }

/-- 旋风破坏神圣防护罩；岩石巨兵变成攻击表示，直接攻击 -/
theorem puzzle258_line :
    (puzzle258 1300).isLethal [.activate 0 (some (.spellTrap .opp 1)), .pass, .pass, .changePosition 1,
      .toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle258_wins : (puzzle258 1300).Wins := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- 按第一步分开检查（`State.no_win_split`）：一次检查整个局面的话内核要约 12.5 GB 内存，分开之后约 4.3 GB -/
theorem puzzle258_lp1301 : ¬ (puzzle258 1301).Wins := by
  refine State.no_win_split [.activate 0 (some (.spellTrap .opp 0)), .activate 0 (some (.spellTrap .opp 1)),
    .summon 1 [], .set 1 [], .changePosition 0, .changePosition 1, .toBattle] ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- 怨灵的湿地带在场上的时候，反转召唤的宝石骑士·红榴和通常召唤的精灵剑士不能攻击，变成攻击表示的岩石巨兵可以；
怨灵的湿地带被破坏之后三只都可以 -/
theorem puzzle258_rules :
    ((puzzle258 8000).run [.activate 0 (some (.spellTrap .opp 1)), .pass, .pass, .changePosition 0, .pass, .pass,
      .changePosition 1, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome,
        (s.step (.attack 2 none)).isSome)) =
      some (false, true, false) ∧
    ((puzzle258 8000).run [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .changePosition 0, .pass, .pass,
      .changePosition 1, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass]).map
      (fun s => ((s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome,
        (s.step (.attack 2 none)).isSome)) =
      some (true, true, true) := by
  decide +kernel

/-! ## 残局 259：因菲尔诺和恶魔铲土虫

手卡是因菲尔诺（攻 1100）和恶魔铲土虫（攻 2800），墓地里有新空间侠·火焰甲虫（炎属性、昆虫族）、昆虫人（昆虫族）
和火焰操纵者（炎属性）。对手场上是表侧守备表示的平庸鬼（守 400），基本分 4300。

两只都不能通常召唤：因菲尔诺从自己墓地把 1 只炎属性怪兽除外特殊召唤，恶魔铲土虫除外 2 只昆虫族怪兽。
新空间侠·火焰甲虫两样都是，给因菲尔诺用的话昆虫族只剩 1 只，恶魔铲土虫出不来。因菲尔诺除外火焰操纵者、
恶魔铲土虫除外另外两只；因菲尔诺战斗破坏平庸鬼，给与 1500 伤害，恶魔铲土虫直接攻击，2800。 -/

def puzzle259 (lp : Nat) : State :=
  State.setup { hand := [inferno, doomDozer], grave := [neoSpacianFlareScarab, basicInsect, flameManipulator] }
    { lp, monsters := [kozaky.toMonster .defense] }

/-- 因菲尔诺除外火焰操纵者、恶魔铲土虫除外另外两只特殊召唤；因菲尔诺战斗破坏平庸鬼（1500），恶魔铲土虫直接攻击 -/
theorem puzzle259_line :
    (puzzle259 4300).isLethal [.proc 0 false [2], .pass, .pass, .proc 0 false [0, 1], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass] = true := by decide

theorem puzzle259_wins : (puzzle259 4300).Wins := by decide +kernel

theorem puzzle259_lp4301 : ¬ (puzzle259 4301).Wins := by decide +kernel

/-- 因菲尔诺不能通常召唤、盖放，要除外炎属性怪兽（昆虫人不行）；除外的卡从墓地到除外区。因菲尔诺除外
新空间侠·火焰甲虫的话，恶魔铲土虫没有 2 只昆虫族可以除外。死者苏生不能特殊召唤恶魔铲土虫（正规召唤过的也不行），
因菲尔诺要正规召唤过才行 -/
theorem puzzle259_rules :
    [((puzzle259 8000).run [.summon 0 []]).isSome, ((puzzle259 8000).run [.set 0 []]).isSome,
      ((puzzle259 8000).run [.proc 0 false [1]]).isSome, ((puzzle259 8000).run [.proc 0 false [0]]).isSome] =
      [false, false, false, true] ∧
    ((puzzle259 8000).run [.proc 0 false [2], .pass, .pass]).map
      (fun s => (s.me.grave.map Card.name, s.me.banished.map Card.name)) =
      some (["新空间侠·火焰甲虫", "昆虫人"], ["火焰操纵者"]) ∧
    ((puzzle259 8000).run [.proc 0 false [0], .pass, .pass]).map
      (fun s => (s.step (.proc 0 false [0, 1])).isSome) = some false ∧
    [((State.setup { hand := [monsterReborn], grave := [{ doomDozer with proper := true }] } {}).run
        [.activate 0 (some (.grave .mine 0))]).isSome,
      ((State.setup { hand := [monsterReborn], grave := [inferno] } {}).run
        [.activate 0 (some (.grave .mine 0))]).isSome,
      ((State.setup { hand := [monsterReborn], grave := [{ inferno with proper := true }] } {}).run
        [.activate 0 (some (.grave .mine 0))]).isSome] = [false, false, true] := by
  decide

/-! ## 残局 260：混沌巫师

手卡是混沌巫师（攻 2300）和死者苏生，墓地里有圣精灵（光属性）、黑魔术师（暗属性）和青眼白龙（光属性）。
对手场上是青眼白龙（攻 3000），基本分 3000。

混沌巫师从自己墓地把光属性和暗属性怪兽各 1 只除外特殊召唤；1 回合 1 次，可以把场上 1 只表侧表示怪兽除外，
这个效果发动的回合它不能攻击。除外圣精灵和黑魔术师特殊召唤混沌巫师，用效果除外对手的青眼白龙，
死者苏生特殊召唤自己墓地的青眼白龙，直接攻击，3000。除外青眼白龙作为代价的话死者苏生只剩圣精灵（800）；
先用死者苏生特殊召唤青眼白龙同归于尽的话，混沌巫师直接攻击只有 2300。 -/

def puzzle260 (lp : Nat) : State :=
  State.setup { hand := [chaosSorcerer, monsterReborn],
                grave := [mysticalElf, darkMagician, blueEyesWhiteDragon] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 除外圣精灵和黑魔术师特殊召唤混沌巫师，用效果除外对手的青眼白龙；死者苏生特殊召唤自己墓地的青眼白龙，直接攻击 -/
theorem puzzle260_line :
    (puzzle260 3000).isLethal [.proc 0 false [0, 1], .pass, .pass, .ignite 0 [] (some (.monster .opp 0)), .pass,
      .pass, .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide

theorem puzzle260_wins : (puzzle260 3000).Wins := by decide +kernel

theorem puzzle260_lp3001 : ¬ (puzzle260 3001).Wins := by decide +kernel

/-- 混沌巫师要光属性和暗属性各 1 只（圣精灵和青眼白龙不行），不能通常召唤；发动效果的回合不能攻击，
攻击过的回合不能发动效果；死者苏生只能特殊召唤正规召唤过的混沌巫师 -/
theorem puzzle260_rules :
    [((puzzle260 8000).run [.proc 0 false [0, 2]]).isSome, ((puzzle260 8000).run [.proc 0 false [1, 2]]).isSome,
      ((puzzle260 8000).run [.summon 0 [0]]).isSome] = [false, true, false] ∧
    ((puzzle260 8000).run [.proc 0 false [0, 1], .pass, .pass, .ignite 0 [] (some (.monster .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass]).map (fun s => (s.step (.attack 0 none)).isSome) = some false ∧
    ((State.setup { hand := [chaosSorcerer], grave := [mysticalElf, darkMagician] }
      { monsters := [kozaky.toMonster] }).run [.proc 0 false [0, 1], .pass, .pass]).map
      (fun s => (s.step (.ignite 0 [] (some (.monster .mine 0)))).isSome) = some true ∧
    ((State.setup { hand := [chaosSorcerer], grave := [mysticalElf, darkMagician] }
      { monsters := [kozaky.toMonster] }).run [.proc 0 false [0, 1], .pass, .pass, .toBattle, .pass, .pass,
        .attack 0 (some 0), .pass, .pass, .pass, .pass, .toMain2]).map
      (fun s => (s.step (.ignite 0 [] (some (.monster .mine 0)))).isSome) = some false ∧
    [((State.setup { hand := [monsterReborn], grave := [chaosSorcerer] } {}).run
        [.activate 0 (some (.grave .mine 0))]).isSome,
      ((State.setup { hand := [monsterReborn], grave := [{ chaosSorcerer with proper := true }] } {}).run
        [.activate 0 (some (.grave .mine 0))]).isSome] = [false, true] := by
  decide

/-! ## 残局 261：辉白龙 暴源翼龙和暗黑龙 坍缩星蛇

手卡是辉白龙 暴源翼龙（光属性，攻 1700）、魔法攻击士（攻 600）和恶魔召唤（6 星，攻 2500），墓地里有黑魔术师
（暗属性）和强欲之壶，卡组里只有暗黑龙 坍缩星蛇（暗属性，攻 1800）。对手场上什么也没有，基本分 4900。

辉白龙 暴源翼龙除外自己墓地 1 只暗属性怪兽、暗黑龙 坍缩星蛇除外 1 只光属性怪兽特殊召唤，都是 1 回合 1 次，
不能通常召唤，也不能用别的方法特殊召唤；从场上送去墓地的话可以从卡组把另一只加入手卡。魔法攻击士除外 1 张魔法卡
特殊召唤（也可以通常召唤）。除外黑魔术师特殊召唤辉白龙，除外强欲之壶特殊召唤魔法攻击士，解放辉白龙上级召唤
恶魔召唤，辉白龙的效果把坍缩星蛇加入手卡，再除外墓地的辉白龙特殊召唤坍缩星蛇，三只直接攻击，2500 + 600 + 1800。
解放魔法攻击士的话只有 4200。 -/

def puzzle261 (lp : Nat) : State :=
  State.setup { hand := [whiteDragonWyverburster, spellStriker, summonedSkull], grave := [darkMagician, potOfGreed],
                deck := [blackDragonCollapserpent] }
    { lp }

/-- 辉白龙、魔法攻击士特殊召唤，解放辉白龙上级召唤恶魔召唤，辉白龙的效果检索坍缩星蛇，除外辉白龙特殊召唤
坍缩星蛇，三只直接攻击 -/
theorem puzzle261_line :
    (puzzle261 4900).isLethal [.proc 0 false [0], .pass, .pass, .proc 0 false [0], .pass, .pass, .summon 0 [0],
      .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)), .proc 0 false [0], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none,
      .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle261_wins : (puzzle261 4900).Wins := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- 按第一步分开检查（`State.no_win_split`）：一次检查整个局面的话内核要约 6.7 GB 内存，分开之后约 2.6 GB -/
theorem puzzle261_lp4901 : ¬ (puzzle261 4901).Wins := by
  refine State.no_win_split [.proc 0 false [0], .proc 0 true [0], .proc 1 false [1], .proc 1 true [1], .summon 1 [],
    .set 1 []] ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- 辉白龙不能通常召唤，要除外暗属性怪兽（强欲之壶不行），魔法攻击士要除外魔法卡（黑魔术师不行），可以通常召唤；
辉白龙的召唤规则 1 回合只能用 1 次；正规召唤过的辉白龙也不能用死者苏生特殊召唤 -/
theorem puzzle261_rules :
    [((puzzle261 8000).run [.summon 0 []]).isSome, ((puzzle261 8000).run [.proc 0 false [1]]).isSome,
      ((puzzle261 8000).run [.proc 1 false [0]]).isSome, ((puzzle261 8000).run [.summon 1 []]).isSome] =
      [false, false, false, true] ∧
    ((State.setup { hand := [whiteDragonWyverburster, whiteDragonWyverburster], grave := [darkMagician, darkMagician] }
      {}).run [.proc 0 false [0], .pass, .pass]).map (fun s => (s.step (.proc 0 false [0])).isSome) = some false ∧
    ((State.setup { hand := [monsterReborn], grave := [{ whiteDragonWyverburster with proper := true }] } {}).run
      [.activate 0 (some (.grave .mine 0))]).isSome = false := by
  decide

/-! ## 残局 262：流星之弓-烨焰和光学迷彩铠甲

自己场上有恶魔召唤（攻 2500），手卡是流星之弓-烨焰、光学迷彩铠甲和平庸鬼（1 星，攻 400）。对手场上有青眼白龙
（攻 3000），基本分 1900。

流星之弓-烨焰：装备怪兽攻击力下降 1000，可以直接攻击。光学迷彩铠甲只能装备 1 星怪兽，装备怪兽可以直接攻击。
召唤平庸鬼，光学迷彩铠甲装备给平庸鬼，流星之弓装备给恶魔召唤，两只都直接攻击，1500 + 400。光学迷彩铠甲不能装备给
恶魔召唤；流星之弓装备给青眼白龙的话，青眼白龙只剩 2000，恶魔召唤打过去只有 500，加平庸鬼 400 也不够。 -/

def puzzle262 (lp : Nat) : State :=
  State.setup { monsters := [summonedSkull.toMonster], hand := [shootingStarBowCeal, optiCamouflageArmor, kozaky] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 召唤平庸鬼，光学迷彩铠甲装备给平庸鬼，流星之弓-烨焰装备给恶魔召唤，两只直接攻击 -/
theorem puzzle262_line :
    (puzzle262 1900).isLethal [.summon 2 [], .pass, .pass, .activate 1 (some (.monster .mine 1)), .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle262_wins : (puzzle262 1900).Wins := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- 按第一步分开检查（`State.no_win_split`）：一次检查整个局面的话内核要约 7.9 GB 内存，分开之后约 3.9 GB -/
theorem puzzle262_lp1901 : ¬ (puzzle262 1901).Wins := by
  refine State.no_win_split [.activate 0 (some (.monster .mine 0)), .activate 0 (some (.monster .opp 0)),
    .summon 2 [], .set 2 [], .toBattle] ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- 光学迷彩铠甲只能装备 1 星怪兽（恶魔召唤不行），流星之弓-烨焰也可以装备给对手的怪兽；没有装备的恶魔召唤不能
直接攻击；对手的流星之弓-烨焰装备在自己的恶魔召唤上的话，攻击力照样下降，可是不能直接攻击（装备怪兽的控制者和装备卡的
控制者一样才可以直接攻击） -/
theorem puzzle262_rules :
    [((puzzle262 8000).run [.activate 1 (some (.monster .mine 0))]).isSome,
      ((puzzle262 8000).run [.activate 0 (some (.monster .opp 0))]).isSome] = [false, true] ∧
    ((puzzle262 8000).run [.toBattle, .pass, .pass]).map (fun s => (s.step (.attack 0 none)).isSome) = some false ∧
    ((State.setup { monsters := [summonedSkull.toMonster] }
      { monsters := [kozaky.toMonster], spellTraps := [{ faceUp shootingStarBowCeal with attached := some 0 }] }).run
      [.toBattle, .pass, .pass]).map (fun s => ((s.step (.attack 0 none)).isSome, s.me.monsters.map (s.atkOf .mine))) =
      some (false, [1500]) := by
  decide

/-! ## 残局 263：麻药和雾状躯体

自己场上有青眼白龙（攻 3000）和精灵剑士（攻 1400），手卡只有旋风。对手场上有圣精灵（攻 800），基本分 2800；对手
的魔法与陷阱区有两张表侧的装备魔法：麻药装备在青眼白龙上（不是机械族的装备怪兽不能攻击），雾状躯体装备在圣精灵上
（装备怪兽不会被战斗破坏）。

旋风破坏麻药，青眼白龙攻击圣精灵，圣精灵不会被破坏，伤害 2200；精灵剑士再攻击圣精灵，伤害 600，一共 2800。旋风
破坏雾状躯体的话，青眼白龙还是不能攻击，精灵剑士战斗破坏圣精灵（600）之后对手场上没有怪兽，可是精灵剑士已经攻击过了，
只有 600。 -/

def puzzle263 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, { celticGuardian.toMonster with id := 1 }],
                hand := [mysticalSpaceTyphoon] }
    { lp, monsters := [{ mysticalElf.toMonster with id := 2 }],
      spellTraps := [{ faceUp paralyzingPotion with attached := some 0 }, { faceUp mistBody with attached := some 2 }] }

/-- 旋风破坏麻药，青眼白龙和精灵剑士先后攻击不会被战斗破坏的圣精灵 -/
theorem puzzle263_line :
    (puzzle263 2800).isLethal [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle263_wins : (puzzle263 2800).Wins := by decide +kernel

theorem puzzle263_lp2801 : ¬ (puzzle263 2801).Wins := by decide +kernel

/-- 麻药只让装备怪兽不能攻击（精灵剑士照样可以攻击），不能装备给机械族怪兽（杂技猴不行，平庸鬼可以）；装备雾状躯体的
圣精灵不会被战斗破坏，战斗伤害照样计算 -/
theorem puzzle263_rules :
    ((puzzle263 8000).run [.toBattle, .pass, .pass]).map
      (fun s => [(s.step (.attack 0 (some 0))).isSome, (s.step (.attack 1 (some 0))).isSome]) = some [false, true] ∧
    [((State.setup { monsters := [acrobatMonkey.toMonster, { kozaky.toMonster with id := 1 }],
                     hand := [paralyzingPotion] } {}).run [.activate 0 (some (.monster .mine 0))]).isSome,
      ((State.setup { monsters := [acrobatMonkey.toMonster, { kozaky.toMonster with id := 1 }],
                      hand := [paralyzingPotion] } {}).run [.activate 0 (some (.monster .mine 1))]).isSome] =
      [false, true] ∧
    ((puzzle263 8000).run [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass]).map (fun s => (s.opp.lp, s.opp.monsters.length)) =
      some (5800, 1) := by
  decide +kernel

/-! ## 残局 264：团结之力和魔导师之力

自己场上有精灵剑士（攻 1400）、里侧守备表示的圣精灵（攻 800）和盖放的神圣防护罩 -反射镜力-，手卡是团结之力和
魔导师之力。对手场上有青眼白龙（攻 3000），基本分 2300。

团结之力：装备怪兽的攻击力·守备力上升自己场上表侧表示怪兽数量 × 800。魔导师之力：上升自己场上魔法·陷阱卡数量 × 500
（里侧的卡和这张卡自己也算）。反转召唤圣精灵，两张都装备给精灵剑士：1400 + 2 × 800 + 3 × 500 = 4500，战斗破坏青眼
白龙（1500），圣精灵直接攻击（800），一共 2300。不反转召唤圣精灵的话，团结之力只算 1 只，精灵剑士 3700，
只有 700。 -/

def puzzle264 (lp : Nat) : State :=
  State.setup { monsters := [celticGuardian.toMonster, mysticalElf.toMonster .faceDown],
                spellTraps := [mirrorForce.toSet], hand := [unitedWeStand, magePower] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

/-- 反转召唤圣精灵，团结之力和魔导师之力都装备给精灵剑士，精灵剑士战斗破坏青眼白龙，圣精灵直接攻击 -/
theorem puzzle264_line :
    (puzzle264 2300).isLethal [.changePosition 1, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle264_wins : (puzzle264 2300).Wins := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- 按第一步分开检查，翻转召唤圣精灵那一支再往下分两层（`State.no_win_split_at`、`State.no_win_opp_at`）：
一次检查整个局面的话内核要 13 GB 以上，只按第一步分开的话翻转召唤那一支要约 10.3 GB，再分开之后约 5.5 GB -/
theorem puzzle264_lp2301 : ¬ (puzzle264 2301).Wins := by
  refine State.no_win_split_at [] [.changePosition 1, .activate 0 (some (.monster .mine 0)),
    .activate 1 (some (.monster .mine 0)), .activate 0 (some (.monster .opp 0)), .activate 1 (some (.monster .opp 0)),
    .toBattle] ?_ ?_ _ rfl
  · decide +kernel
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · -- 翻转召唤之后自己、对手先后让过，回到主要阶段再按下一步分开
    refine State.no_win_split_at _ [.pass] (by decide +kernel) ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    refine State.no_win_opp_at _ .pass (by decide +kernel) ?_
    refine State.no_win_split_at _ [.activate 0 (some (.monster .mine 0)), .activate 0 (some (.monster .mine 1)),
      .activate 0 (some (.monster .opp 0)), .activate 1 (some (.monster .mine 0)),
      .activate 1 (some (.monster .mine 1)), .activate 1 (some (.monster .opp 0)), .changePosition 0, .toBattle]
      (by decide +kernel) ?_
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact State.no_win_after (by decide +kernel)
  all_goals exact State.no_win_after (by decide +kernel)

/-- 团结之力只算表侧表示的怪兽（里侧的圣精灵不算，反转召唤之后才算）；魔导师之力连盖放的卡和自己也算；装备魔法不能
装备给里侧表示的怪兽；电子紧身衣只能装备给鹰身女郎（精灵剑士不行） -/
theorem puzzle264_rules :
    [((puzzle264 8000).run [.activate 0 (some (.monster .mine 0)), .pass, .pass]).map
        (fun s => s.me.monsters.map (s.atkOf .mine)),
      ((puzzle264 8000).run [.activate 1 (some (.monster .mine 0)), .pass, .pass]).map
        (fun s => s.me.monsters.map (s.atkOf .mine)),
      ((puzzle264 8000).run [.changePosition 1, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass]).map
        (fun s => s.me.monsters.map (s.atkOf .mine))] = [some [2200, 800], some [2400, 800], some [3000, 800]] ∧
    ((puzzle264 8000).run [.activate 0 (some (.monster .mine 1))]).isSome = false ∧
    [((State.setup { monsters := [harpieLady.toMonster, { celticGuardian.toMonster with id := 1 }],
                     hand := [cyberShield] } {}).run [.activate 0 (some (.monster .mine 0))]).isSome,
      ((State.setup { monsters := [harpieLady.toMonster, { celticGuardian.toMonster with id := 1 }],
                      hand := [cyberShield] } {}).run [.activate 0 (some (.monster .mine 1))]).isSome] =
      [true, false] := by
  decide

/-! ## 残局 265：奇异三叶草

自己场上有青眼白龙（攻 3000）和精灵剑士（攻 1400），手卡是奇异三叶草和豌豆战士（4 星植物族）。对手场上没有怪兽，
基本分 6000。

奇异三叶草：选择自己场上 1 只表侧表示的怪兽，从手卡把 1 只 4 星植物族怪兽送去墓地发动，选择的怪兽这回合可以攻击
2 次，自己场上别的怪兽不能攻击宣言（ygopro 在选择对象时登记这个限制）。把豌豆战士送去墓地，青眼白龙直接攻击两次，
一共 6000。不发动的话青眼白龙和精灵剑士各攻击一次，再通常召唤豌豆战士也只有 3000 + 1400 + 1400 = 5800。 -/

def puzzle265 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, celticGuardian.toMonster],
                hand := [wonderClover, beanSoldier] }
    { lp }

/-- 奇异三叶草送去豌豆战士，青眼白龙直接攻击两次 -/
theorem puzzle265_line :
    (puzzle265 6000).isLethal [.activate 0 (some (.monster .mine 0)) [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle265_wins : (puzzle265 6000).Wins := by decide +kernel

theorem puzzle265_lp6001 : ¬ (puzzle265 6001).Wins := by decide +kernel

/-- 奇异三叶草之后只有选择的怪兽能攻击（精灵剑士不能攻击宣言），选择的怪兽攻击两次之后不能再攻击；手卡没有 4 星
植物族不能发动，不能选择已经可以攻击 2 次的怪兽（隼骑士），先攻第一回合不能进入战斗阶段也不能发动 -/
theorem puzzle265_rules :
    ((puzzle265 8000).run [.activate 0 (some (.monster .mine 0)) [0], .pass, .pass, .toBattle, .pass, .pass]).map
      (fun s => [(s.step (.attack 0 none)).isSome, (s.step (.attack 1 none)).isSome]) = some [true, false] ∧
    ((puzzle265 8000).run [.activate 0 (some (.monster .mine 0)) [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map
      (fun s => (s.step (.attack 0 none)).isSome) = some false ∧
    [((State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [wonderClover, kozaky] } {}).run
        [.activate 0 (some (.monster .mine 0)) [0]]).isSome,
      ((State.setup { monsters := [hayabusaKnight.toMonster, celticGuardian.toMonster],
                      hand := [wonderClover, beanSoldier] } {}).run [.activate 0 (some (.monster .mine 0)) [0]]).isSome,
      ((State.setup { monsters := [hayabusaKnight.toMonster, celticGuardian.toMonster],
                      hand := [wonderClover, beanSoldier] } {}).run [.activate 0 (some (.monster .mine 1)) [0]]).isSome,
      ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [wonderClover, beanSoldier] } {}
        true).run [.activate 0 (some (.monster .mine 0)) [0]]).isSome] = [false, false, true, false] := by
  decide

/-! ## 残局 266：人鱼骑士和闪光之双剑-雷震

自己场上有人鱼骑士（攻 1500，水族；「海」在场上表侧表示存在时可以攻击 2 次），手卡是海、闪光之双剑-雷震和平庸鬼。
对手场上有双生精灵（攻 1900），基本分 2000。

发动海，人鱼骑士 1700，可以攻击 2 次。闪光之双剑-雷震（从手卡把 1 张卡送去墓地才能装备，装备怪兽攻击力下降 500，
可以攻击 2 次）送去平庸鬼，装备给对手的双生精灵：1400。人鱼骑士战斗破坏双生精灵（300），再直接攻击（1700），一共
2000。雷震装备给人鱼骑士的话只有 1200，打不过双生精灵；不发动海的话人鱼骑士只能攻击 1 次。 -/

def puzzle266 (lp : Nat) : State :=
  State.setup { monsters := [mermaidKnight.toMonster], hand := [umi, twinSwordsOfFlashingLightTryce, kozaky] }
    { lp, monsters := [geminiElf.toMonster] }

/-- 发动海，雷震装备给双生精灵，人鱼骑士战斗破坏双生精灵再直接攻击 -/
theorem puzzle266_line :
    (puzzle266 2000).isLethal [.activate 0 none, .pass, .pass, .activate 0 (some (.monster .opp 0)) [0], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle266_wins : (puzzle266 2000).Wins := by decide +kernel

theorem puzzle266_lp2001 : ¬ (puzzle266 2001).Wins := by decide +kernel

/-- 没有海的话人鱼骑士只能攻击 1 次，自己或对手的海都可以；海和雷震不叠加（还是 2 次）；雷震装备给哪一边的怪兽
都让它攻击力下降 500；手卡没有别的卡付不了代价 -/
theorem puzzle266_rules :
    [((State.setup { monsters := [mermaidKnight.toMonster] } {}).run
        [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map
        (fun s => (s.step (.attack 0 none)).isSome),
      ((State.setup { monsters := [mermaidKnight.toMonster], spellTraps := [faceUp umi] } {}).run
        [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map
        (fun s => (s.step (.attack 0 none)).isSome),
      ((State.setup { monsters := [mermaidKnight.toMonster] } { spellTraps := [faceUp umi] }).run
        [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map
        (fun s => (s.step (.attack 0 none)).isSome),
      ((State.setup { monsters := [mermaidKnight.toMonster],
                      spellTraps := [faceUp umi, { faceUp twinSwordsOfFlashingLightTryce with attached := some 0 }] }
          {}).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass,
            .pass, .pass]).map (fun s => (s.step (.attack 0 none)).isSome)] =
      [some false, some true, some true, some false] ∧
    ((puzzle266 8000).run [.activate 1 (some (.monster .mine 0)) [1], .pass, .pass]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)) = some [1000] ∧
    ((puzzle266 8000).run [.activate 1 (some (.monster .opp 0)) [1], .pass, .pass]).map
      (fun s => s.opp.monsters.map (s.atkOf .opp)) = some [1400] ∧
    ((State.setup { monsters := [mermaidKnight.toMonster], hand := [twinSwordsOfFlashingLightTryce] } {}).run
      [.activate 0 (some (.monster .mine 0))]).isSome = false := by
  decide

/-! ## 残局 267：灰翼龙和暗冥破坏神

自己场上有灰翼龙（攻 1300；主要阶段 1 丢弃 1 张手卡，这回合可以攻击 2 次）和暗冥破坏神（攻 2300，可以攻击 2 次，
贯穿伤害），手卡是闪光之双剑-雷震和豌豆战士（攻 1400）。对手场上有守备表示的鸟嘴蛇（守 900）和平庸鬼（守 400），
基本分 7300。

通常召唤豌豆战士，灰翼龙丢弃雷震。暗冥破坏神攻击鸟嘴蛇（贯穿 1400）、再攻击平庸鬼（贯穿 1900），灰翼龙直接攻击两次
（2600），豌豆战士直接攻击（1400），一共 7300。雷震装备给灰翼龙的话（送去豌豆战士）灰翼龙只有 800，也不能再发动
自己的效果（已经可以攻击 2 次）；装备给暗冥破坏神也不叠加。 -/

def puzzle267 (lp : Nat) : State :=
  State.setup { monsters := [grayWing.toMonster, darknessDestroyer.toMonster],
                hand := [twinSwordsOfFlashingLightTryce, beanSoldier] }
    { lp, monsters := [beakedSnake.toMonster .defense, kozaky.toMonster .defense] }

/-- 召唤豌豆战士，灰翼龙丢弃雷震；暗冥破坏神贯穿两次，灰翼龙直接攻击两次，豌豆战士直接攻击 -/
theorem puzzle267_line :
    (puzzle267 7300).isLethal [.summon 1 [], .pass, .pass, .ignite 0 [0] none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle267_wins : (puzzle267 7300).Wins := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- 按第一步分开检查（`State.no_win_split`）：一次检查整个局面的话内核要约 13.5 GB，分开之后约 3.9 GB -/
theorem puzzle267_lp7301 : ¬ (puzzle267 7301).Wins := by
  refine State.no_win_split [.summon 1 [], .set 1 [], .ignite 0 [0] none, .ignite 0 [1] none,
    .activate 0 (some (.monster .mine 0)) [0], .activate 0 (some (.monster .mine 1)) [0],
    .activate 0 (some (.monster .opp 0)) [0], .activate 0 (some (.monster .opp 1)) [0], .toBattle] ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- 灰翼龙的效果一回合只能发动一次；手卡没有卡、先攻第一回合（不能进入战斗阶段）、已经装备雷震（已经可以攻击
2 次）都不能发动；发动之后灰翼龙攻击过一次还可以再攻击 -/
theorem puzzle267_rules :
    ((puzzle267 8000).run [.ignite 0 [0] none, .pass, .pass]).map
      (fun s => (s.step (.ignite 0 [0] none)).isSome) = some false ∧
    [((State.setup { monsters := [grayWing.toMonster] } {}).run [.ignite 0 [] none]).isSome,
      ((State.setup { monsters := [grayWing.toMonster], hand := [beanSoldier] } {} true).run
        [.ignite 0 [0] none]).isSome,
      ((State.setup { monsters := [grayWing.toMonster],
                      spellTraps := [{ faceUp twinSwordsOfFlashingLightTryce with attached := some 0 }],
                      hand := [beanSoldier] } {}).run [.ignite 0 [0] none]).isSome,
      ((State.setup { monsters := [grayWing.toMonster], hand := [beanSoldier] } {}).run
        [.ignite 0 [0] none]).isSome] = [false, false, false, true] ∧
    ((puzzle267 8000).run [.ignite 0 [0] none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass]).map (fun s => ((s.step (.attack 0 (some 0))).isSome, (s.step (.attack 1 (some 0))).isSome)) =
      some (true, true) := by
  decide

/-! ## 残局 268：闪光防护罩 -光明之力-

自己场上有攻击表示的青眼白龙（攻 3000）、黑魔术师（攻 2500）和精灵剑士（攻 1400）。对手场上没有怪兽，盖放着
闪光防护罩 -光明之力-（对方怪兽的攻击宣言时，对方场上的攻击表示怪兽是 3 只以上的场合才能发动：对方场上的攻击表示
怪兽全部破坏），基本分 5500。

三只一起攻击的话第一次攻击宣言时就全部被破坏。把精灵剑士变成守备表示，攻击表示的只剩 2 只，对手不能发动，
青眼白龙和黑魔术师直接攻击，3000 + 2500 = 5500。 -/

def puzzle268 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster, celticGuardian.toMonster] }
    { lp, spellTraps := [radiantMirrorForce.toSet] }

theorem puzzle268_line :
    (puzzle268 5500).isLethal [.changePosition 2, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle268_wins : (puzzle268 5500).Wins := by decide +kernel

theorem puzzle268_lp5501 : ¬ (puzzle268 5501).Wins := by decide +kernel

/-- 攻击表示的怪兽有 3 只的话可以发动，全部破坏；精灵剑士变成守备表示之后只有 2 只，不能发动 -/
theorem puzzle268_rules :
    ((puzzle268 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.grave.map Card.name)) = some (0, ["青眼白龙", "黑魔术师", "精灵剑士"]) ∧
    ((puzzle268 8000).run [.changePosition 2, .toBattle, .pass, .pass, .attack 0 none, .pass]).map
      (fun s => (s.step (.activateSet 0 none)).isSome) = some false := by
  decide

/-! ## 残局 269：业炎防护罩 -火焰之力-

自己基本分 2000，场上有攻击表示的青眼白龙（攻 3000）和黑魔术师（攻 2500），手卡是精灵剑士（攻 1400）。对手场上没有
怪兽，盖放着业炎防护罩 -火焰之力-（对方怪兽的攻击宣言时才能发动：对方场上的攻击表示怪兽全部破坏，自己受到破坏的
怪兽的原本攻击力合计一半的伤害，然后自己基本分还剩的话对方也受到同样的伤害），基本分 3450。

发动的一方先受到伤害。召唤精灵剑士，三只一起攻击：对手发动的话自己先受到 (3000 + 2500 + 1400) / 2 = 3450 伤害输掉；
不发动的话青眼白龙和黑魔术师的直接攻击就够了。不召唤的话合计一半只有 2750，对手发动之后还剩 700，自己受到 2750
伤害输掉；把怪兽变成守备表示、减少攻击表示怪兽的话对手也会发动。 -/

def puzzle269 (lp : Nat) : State :=
  State.setup { lp := 2000, monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster],
                hand := [celticGuardian] }
    { lp, spellTraps := [blazingMirrorForce.toSet] }

theorem puzzle269_line :
    (puzzle269 3450).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle269_wins : (puzzle269 3450).Wins := by decide +kernel

theorem puzzle269_lp3451 : ¬ (puzzle269 3451).Wins := by decide +kernel

/-- 对手基本分 3450 的话发动之后对手先输，自己不受伤害；3451 的话对手还剩 1，自己受到 3450 伤害输掉。
守备表示的怪兽不破坏，也不算进伤害 -/
theorem puzzle269_rules :
    [((puzzle269 3450).run [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp, s.me.monsters.length)),
      ((puzzle269 3451).run [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
        .activateSet 0 none, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp, s.me.monsters.length))] =
      [some (2000, 0, 0), some (0, 1, 0)] ∧
    ((puzzle269 8000).run [.changePosition 1, .toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none,
      .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp, s.me.monsters.map (·.name))) =
      some (500, 6500, ["黑魔术师"]) := by
  decide

/-! ## 残局 270：分断之壁

自己场上有攻击表示的青眼白龙（攻 3000）、黑魔术师（攻 2500）和精灵剑士（攻 1400），手卡是青眼白龙。对手场上没有
怪兽，盖放着分断之壁（对方怪兽的攻击宣言时才能发动：对方场上的攻击表示怪兽的攻击力下降对方场上的怪兽数量 × 800），
基本分 2800。

三只怪兽的话每只下降 2400，只剩 600 + 100 + 0 = 700；把精灵剑士变成守备表示也还是数 3 只。解放黑魔术师和精灵剑士
上级召唤青眼白龙，只剩 2 只，每只下降 1600，1400 + 1400 = 2800。 -/

def puzzle270 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster, celticGuardian.toMonster],
                hand := [blueEyesWhiteDragon] }
    { lp, spellTraps := [wallOfDisruption.toSet] }

theorem puzzle270_line :
    (puzzle270 2800).isLethal [.summon 0 [1, 2], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle270_wins : (puzzle270 2800).Wins := by decide +kernel

theorem puzzle270_lp2801 : ¬ (puzzle270 2801).Wins := by decide +kernel

/-- 结算时数怪兽（守备表示的也数），只有攻击表示的怪兽攻击力下降 -/
theorem puzzle270_rules :
    [((puzzle270 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)),
      ((puzzle270 8000).run [.changePosition 2, .toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none,
        .pass, .pass]).map (fun s => s.me.monsters.map (s.atkOf .mine)),
      ((puzzle270 8000).run [.summon 0 [1, 2], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
        .activateSet 0 none, .pass, .pass]).map (fun s => s.me.monsters.map (s.atkOf .mine))] =
      [some [600, 100, 0], some [600, 100, 1400], some [1400, 1400]] := by
  decide

/-! ## 残局 271：波塞冬之浪

自己基本分 1600，场上有青眼白龙（攻 3000）和黑魔术师（攻 2500），手卡是雷击。对手场上有守备表示的 3万年的白龟和
岩石龟（都是水族），盖放着波塞冬之浪（对方怪兽的攻击宣言时，以那只攻击怪兽为对象才能发动：那次攻击无效，
然后给与对方自己场上表侧表示的鱼族·海龙族·水族怪兽数量 × 800 伤害），基本分 2500。

直接攻击的话攻击无效，自己受到 1600 伤害输掉。先发动雷击破坏两只水族怪兽，对手的波塞冬之浪只能无效一次攻击，
不给与伤害；对手无效青眼白龙的攻击，黑魔术师直接攻击 2500。 -/

def puzzle271 (lp : Nat) : State :=
  State.setup { lp := 1600, monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster], hand := [raigeki] }
    { lp, monsters := [c30000YearWhiteTurtle.toMonster .defense, boulderTortoise.toMonster .defense],
      spellTraps := [poseidonWave.toSet] }

theorem puzzle271_line :
    (puzzle271 2500).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 none, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle271_wins : (puzzle271 2500).Wins := by decide +kernel

theorem puzzle271_lp2501 : ¬ (puzzle271 2501).Wins := by decide +kernel

/-- 结算时数对手场上表侧表示的水族：2 只的话自己受到 1600 伤害输掉，雷击之后 0 只的话不受伤害；
里侧表示的不算 -/
theorem puzzle271_rules :
    [((puzzle271 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateSet 0 none, .pass, .pass]).map
      (·.me.lp),
      ((puzzle271 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
        .activateSet 0 none, .pass, .pass]).map (·.me.lp),
      ((State.setup { monsters := [blueEyesWhiteDragon.toMonster] }
        { monsters := [c30000YearWhiteTurtle.toMonster .faceDown, boulderTortoise.toMonster .defense],
          spellTraps := [poseidonWave.toSet] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass,
          .activateSet 0 none, .pass, .pass]).map (·.me.lp)] = [some 0, some 1600, some 7200] := by
  decide

/-! ## 残局 272：邪神之大灾害

自己场上有黑魔术师（攻 2500），手卡是过早的埋葬（支付 800 基本分，以自己墓地 1 只怪兽为对象，攻击表示特殊召唤并
装备；这张卡被破坏的话那只怪兽破坏）和恶魔召唤（6 星，攻 2500），墓地有青眼白龙。对手场上没有怪兽，盖放着
邪神之大灾害（对方怪兽的攻击宣言时才能发动：场上的魔法·陷阱卡全部破坏），基本分 5000。

用过早的埋葬特殊召唤青眼白龙去攻击的话，攻击宣言时对手发动邪神之大灾害，过早的埋葬被破坏，青眼白龙也被破坏，
只剩黑魔术师的 2500。特殊召唤青眼白龙之后把它解放，上级召唤恶魔召唤（过早的埋葬也送去墓地），场上只有邪神之大灾害
自己，对手不能发动，恶魔召唤和黑魔术师直接攻击，2500 + 2500 = 5000。 -/

def puzzle272 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [prematureBurial, summonedSkull],
                grave := [blueEyesWhiteDragon] }
    { lp, spellTraps := [malevolentCatastrophe.toSet] }

theorem puzzle272_line :
    (puzzle272 5000).isLethal [.activate 0 (some (.grave .mine 0 .main)), .pass, .pass, .summon 0 [1], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] =
      true := by
  decide

theorem puzzle272_wins : (puzzle272 5000).Wins := by decide +kernel

theorem puzzle272_lp5001 : ¬ (puzzle272 5001).Wins := by decide +kernel

/-- 过早的埋葬被破坏，青眼白龙也被破坏；场上只有邪神之大灾害自己的话不能发动（大风暴也一样） -/
theorem puzzle272_rules :
    ((puzzle272 8000).run [.activate 0 (some (.grave .mine 0 .main)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 none, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.me.grave.map Card.name, s.opp.grave.map Card.name)) =
      some (["黑魔术师"], ["过早的埋葬", "青眼白龙"], ["邪神之大灾害"]) ∧
    ((puzzle272 8000).run [.activate 0 (some (.grave .mine 0 .main)), .pass, .pass, .summon 0 [1], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass]).map (fun s => (s.step (.activateSet 0 none)).isSome) =
      some false ∧
    [((State.setup { spellTraps := [heavyStorm.toSet] } {}).run [.activateSet 0 none]).isSome,
      ((State.setup { spellTraps := [heavyStorm.toSet] } { spellTraps := [mirrorForce.toSet] }).run
        [.activateSet 0 none]).isSome] = [false, true] := by
  decide +kernel

/-! ## 残局 273：英雄标记

自己场上有攻击表示的精灵剑士（攻 1400），盖放着英雄标记（自己场上的怪兽被战斗破坏送去墓地时才能发动：从手卡·卡组
把 1 只 4 星以下的「元素英雄」怪兽特殊召唤），卡组是元素英雄 羽翼侠（攻 1000）和元素英雄 电光侠（攻 1600）。
对手场上有攻击表示的精灵剑士，基本分 1600。

精灵剑士和对手的精灵剑士同归于尽，伤害计算之后（战斗破坏之后的窗口）发动英雄标记，从卡组特殊召唤电光侠，
还没有攻击过，直接攻击 1600。 -/

def puzzle273 (lp : Nat) : State :=
  State.setup { monsters := [celticGuardian.toMonster], spellTraps := [heroSignal.toSet],
                deck := [elementalHEROAvian, elementalHEROSparkman] }
    { lp, monsters := [celticGuardian.toMonster] }

theorem puzzle273_line :
    (puzzle273 1600).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .activateSet 0 none, .pass, .pass, .choose (some (.deck 1 false)), .attack 0 none, .pass, .pass, .pass, .pass] =
      true := by
  decide

theorem puzzle273_wins : (puzzle273 1600).Wins := by decide +kernel

theorem puzzle273_lp1601 : ¬ (puzzle273 1601).Wins := by decide +kernel

/-- 从卡组选电光侠；没有盖放这样的陷阱卡的话不打开窗口。子机猎手回复原本攻击力：元素英雄 炽热侠场上是 1800，
被青眼白龙战斗破坏，自己受到 1200 伤害、回复 1600；被破坏的是对方的怪兽的话不能发动 -/
theorem puzzle273_rules :
    ((puzzle273 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .activateSet 0 none, .pass, .pass, .choose (some (.deck 1 false))]).map
      (fun s => (s.me.monsters.map (·.name), s.me.deck.map Card.name, s.me.grave.map Card.name)) =
      some (["元素英雄 电光侠"], ["元素英雄 羽翼侠"], ["精灵剑士", "英雄标记"]) ∧
    ((State.setup { monsters := [celticGuardian.toMonster] } { monsters := [celticGuardian.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.window.isNone, s.battle.isNone)) = some (true, true) ∧
    [((State.setup { monsters := [elementalHEROHeat.toMonster], spellTraps := [optionHunter.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
        .pass, .pass, .activateSet 0 none, .pass, .pass]).map (·.me.lp),
      ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [optionHunter.toSet] }
        { monsters := [celticGuardian.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
        .pass, .pass]).map (fun s => if s.window.isNone then s.me.lp else 0)] = [some 8400, some 8000] := by
  decide

/-! ## 残局 274：黑翼雷电

自己场上有黑羽-黑枪之布拉斯特（攻 1700）和黑魔术师（攻 2500），盖放着黑翼雷电（自己场上的「黑羽」怪兽被战斗破坏
送去墓地时才能发动：对方场上的卡每有 1 张，给与对方 400 伤害）。对手场上有攻击表示的青眼白龙（攻 3000）和精灵剑士
（攻 1400），盖放着雷击，基本分 2300。

先让布拉斯特攻击青眼白龙被破坏，对方场上还有 3 张卡，1200 伤害；然后黑魔术师攻击精灵剑士，1100。
先攻击精灵剑士的话只剩 2 张，800；黑魔术师（不是「黑羽」）被破坏的话不能发动。 -/

def puzzle274 (lp : Nat) : State :=
  State.setup { monsters := [blackwingBoraTheSpear.toMonster, darkMagician.toMonster],
                spellTraps := [blackThunder.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, celticGuardian.toMonster], spellTraps := [raigeki.toSet] }

theorem puzzle274_line :
    (puzzle274 2300).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .activateSet 0 none, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle274_wins : (puzzle274 2300).Wins := by decide +kernel

theorem puzzle274_lp2301 : ¬ (puzzle274 2301).Wins := by decide +kernel

/-- 结算时数对方场上的卡：先破坏精灵剑士的话只给与 800；黑魔术师被破坏不能发动 -/
theorem puzzle274_rules :
    ((puzzle274 8000).run [.toBattle, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.lp)) = some (6100, 6700) ∧
    ((puzzle274 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.window.isNone, s.me.monsters.map (·.name))) = some (true, ["黑羽-黑枪之布拉斯特"]) := by
  decide

/-! ## 残局 275：对手的英雄标记

自己场上有黑魔术师（攻 2500）和精灵剑士（攻 1400），手卡是雷击。对手场上有攻击表示的元素英雄 羽翼侠（攻 1000），
盖放着英雄标记，卡组是元素英雄 黏土侠（守 2000），基本分 3900。

战斗破坏羽翼侠的话对手发动英雄标记，守备表示特殊召唤黏土侠挡住另一只。雷击破坏的不是战斗破坏，对手不能发动，
两只直接攻击，2500 + 1400 = 3900。 -/

def puzzle275 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, celticGuardian.toMonster], hand := [raigeki] }
    { lp, monsters := [elementalHEROAvian.toMonster], spellTraps := [heroSignal.toSet],
      deck := [elementalHEROClayman] }

theorem puzzle275_line :
    (puzzle275 3900).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle275_wins : (puzzle275 3900).Wins := by decide +kernel

theorem puzzle275_lp3901 : ¬ (puzzle275 3901).Wins := by decide +kernel

/-- 黑魔术师战斗破坏羽翼侠：回合玩家先（不能发动），然后对手发动英雄标记，守备表示特殊召唤黏土侠 -/
theorem puzzle275_rules :
    ((puzzle275 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .pass,
      .activateSet 0 none, .pass, .pass, .choose (some (.deck 0 true))]).map
      (fun s => (s.opp.lp, s.opp.monsters.map (fun m => (m.name, m.pos)), s.opp.grave.map Card.name)) =
      some (6500, [("元素英雄 黏土侠", .defense)], ["元素英雄 羽翼侠", "英雄标记"]) := by
  decide

/-! ## 残局 276：体力增强剂 超级Z

自己场上有黑魔术师（攻 2500）、精灵剑士（攻 1400）和元素英雄 电光侠（攻 1600）。对手场上有攻击表示的精灵剑士，
盖放着体力增强剂 超级Z（自己要受到 2000 以上的战斗伤害的伤害计算时才能发动：自己回复 4000 基本分），基本分 4100。

黑魔术师直接攻击的话对手先回复 4000。让黑魔术师攻击对手的精灵剑士（1100），另外两只直接攻击（1400 + 1600），
每次的伤害都不到 2000，一共 4100。 -/

def puzzle276 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, celticGuardian.toMonster, elementalHEROSparkman.toMonster] }
    { lp, monsters := [celticGuardian.toMonster], spellTraps := [nutrientZ.toSet] }

theorem puzzle276_line :
    (puzzle276 4100).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle276_wins : (puzzle276 4100).Wins := by decide +kernel

theorem puzzle276_lp4101 : ¬ (puzzle276 4101).Wins := by decide +kernel

/-- 黑魔术师直接攻击：对手先回复 4000，8000 + 4000 − 2500 = 9500；1400 的直接攻击不能发动。哪一方的回合都可以：
自己的羽翼侠（攻 1000）攻击青眼白龙要受到 2000 伤害，自己发动，8000 + 4000 − 2000 = 10000；
基本分只有 1000 也能发动（先回复，1000 + 4000 − 2000 = 3000） -/
theorem puzzle276_rules :
    ((State.setup { monsters := [darkMagician.toMonster] } { spellTraps := [nutrientZ.toSet] }).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.opp.grave.map Card.name)) = some (9500, ["体力增强剂 超级Z"]) ∧
    ((State.setup { monsters := [celticGuardian.toMonster] } { spellTraps := [nutrientZ.toSet] }).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass]).map
      (fun s => (s.step (.activateSet 0 none)).isSome) = some false ∧
    [((State.setup { lp := 1000, monsters := [elementalHEROAvian.toMonster], spellTraps := [nutrientZ.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run
        [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .activateSet 0 none, .pass, .pass]).map (·.me.lp),
      ((State.setup { monsters := [elementalHEROAvian.toMonster], spellTraps := [nutrientZ.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run
        [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .activateSet 0 none, .pass, .pass]).map (·.me.lp)] =
      [some 3000, some 10000] := by
  decide

/-! ## 残局 277：护卫防壁

自己场上有青眼白龙（攻 3000）和黑魔术师（攻 2500），盖放着强欲的赠物（对方从卡组抽 2 张卡）。对手场上没有怪兽，
盖放着护卫防壁（对方回合的战斗伤害计算时才能发动：那次战斗自己受到的战斗伤害变成 0，从卡组抽 1 张），
卡组是精灵剑士和元素英雄 黏土侠，基本分 5500。

直接攻击的话对手用护卫防壁挡住青眼白龙的 3000。先发动强欲的赠物让对手把卡组抽光，护卫防壁不能抽卡也就不能发动，
3000 + 2500 = 5500。 -/

def puzzle277 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster],
                spellTraps := [theGiftOfGreed.toSet] }
    { lp, spellTraps := [defenseDraw.toSet], deck := [celticGuardian, elementalHEROClayman] }

theorem puzzle277_line :
    (puzzle277 5500).isLethal [.activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle277_wins : (puzzle277 5500).Wins := by decide +kernel

theorem puzzle277_lp5501 : ¬ (puzzle277 5501).Wins := by decide +kernel

/-- 对手发动护卫防壁：不受伤害，抽 1 张；卡组抽光了的话不能发动；自己的回合自己不能发动；攻击守备表示的怪兽、
对手不受伤害的话也不能发动 -/
theorem puzzle277_rules :
    ((puzzle277 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .activateSet 0 none, .pass,
      .pass]).map (fun s => (s.opp.lp, s.opp.hand.map Card.name, s.opp.deck.map Card.name, s.opp.grave.map Card.name)) =
      some (8000, ["精灵剑士"], ["元素英雄 黏土侠"], ["护卫防壁"]) ∧
    ((puzzle277 8000).run [.activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass]).map (fun s => ((s.step (.activateSet 0 none)).isSome, s.opp.hand.length)) = some (false, 2) ∧
    ((State.setup
        { monsters := [elementalHEROAvian.toMonster], spellTraps := [defenseDraw.toSet], deck := [celticGuardian] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass]).map
      (fun s => (s.step (.activateSet 0 none)).isSome) = some false ∧
    ((State.setup { monsters := [darkMagician.toMonster] }
        { monsters := [elementalHEROClayman.toMonster .defense], spellTraps := [defenseDraw.toSet],
          deck := [celticGuardian] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass]).map
      (fun s => (s.step (.activateSet 0 none)).isSome) = some false := by
  decide

/-! ## 残局 278：半反击

自己场上有青眼白龙（攻 3000）和黑魔术师（攻 2500）。对手场上有攻击表示的精灵剑士（攻 1400），盖放着半反击
（自己场上的怪兽被攻击的伤害计算时，以那只怪兽为对象才能发动：攻击力直到回合结束时上升攻击怪兽的原本攻击力一半的
数值），基本分 2600。

黑魔术师攻击的话精灵剑士变成 1400 + 1250 = 2650，黑魔术师反而被破坏。青眼白龙攻击的话只到 1400 + 1500 = 2900，
精灵剑士被破坏（100），黑魔术师直接攻击 2500。 -/

def puzzle278 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster] }
    { lp, monsters := [celticGuardian.toMonster], spellTraps := [halfCounter.toSet] }

theorem puzzle278_line :
    (puzzle278 2600).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .activateSet 0 (some (.monster .opp 0)), .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle278_wins : (puzzle278 2600).Wins := by decide +kernel

theorem puzzle278_lp2601 : ¬ (puzzle278 2601).Wins := by decide +kernel

/-- 黑魔术师攻击：精灵剑士变成 2650，黑魔术师被破坏，自己受到 150，精灵剑士的攻击力到回合结束都是 2650。
只能以被攻击的那只为对象（攻击的是电光侠的话不能以精灵剑士、自己的怪兽为对象） -/
theorem puzzle278_rules :
    ((puzzle278 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass,
      .activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.me.lp, s.me.monsters.map (·.name), s.opp.monsters.map fun m => (m.name, s.atkOf .opp m))) =
      some (7850, ["青眼白龙"], [("精灵剑士", 2650)]) ∧
    ((State.setup { monsters := [darkMagician.toMonster] }
        { monsters := [celticGuardian.toMonster, elementalHEROSparkman.toMonster],
          spellTraps := [halfCounter.toSet] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass]).map
      (fun s => [0, 1].map (fun i => (s.step (.activateSet 0 (some (.monster .opp i)))).isSome) ++
        [(s.step (.activateSet 0 (some (.monster .mine 0)))).isSome]) = some [false, true, false] := by
  decide

/-! ## 残局 279：摩天楼

自己场上有元素英雄 电光侠（攻 1600）、元素英雄 羽翼侠（攻 1000）和元素英雄 爆热女郎（攻 1200），手卡是摩天楼
（场地魔法：「元素英雄」怪兽攻击攻击力比它高的怪兽的话，只在伤害计算时攻击力上升 1000：`Aura.clash`，
`State.clashMods`）。对手场上有攻击表示的黑魔术师（攻 2500）和精灵剑士（攻 1400），基本分 1900。

要比攻击对象的攻击力低才上升：电光侠攻击精灵剑士的话不上升（1600 > 1400）。发动摩天楼，电光侠攻击黑魔术师
（2600，100），爆热女郎攻击精灵剑士（2200，800），羽翼侠直接攻击（1000），一共 1900。 -/

def puzzle279 (lp : Nat) : State :=
  State.setup { monsters := [elementalHEROSparkman.toMonster, elementalHEROAvian.toMonster,
                  elementalHEROBurstinatrix.toMonster], hand := [skyscraper] }
    { lp, monsters := [darkMagician.toMonster, celticGuardian.toMonster] }

theorem puzzle279_line :
    (puzzle279 1900).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide

theorem puzzle279_wins : (puzzle279 1900).Wins := by decide +kernel

theorem puzzle279_lp1901 : ¬ (puzzle279 1901).Wins := by decide +kernel

/-- 宣言攻击时电光侠还是 1600，伤害计算前的窗口里（`AttackStep.damageCalc`）是 2600，结算完回到 1600；
攻击精灵剑士的话不上升；羽翼侠攻击黑魔术师是 2000，还是被破坏，自己受到 500。
暗黑都市也一样：命运英雄 扣杀人（攻 1200）攻击精灵剑士时是 2200 -/
theorem puzzle279_rules :
    ((puzzle279 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0)]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)) = some [1600, 1000, 1200] ∧
    ((puzzle279 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass]).map (fun s => (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.atkOf .opp))) =
      some ([2600, 1000, 1200], [2500, 1400]) ∧
    ((puzzle279 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (·.name))) =
      some (7900, [1600, 1000, 1200], ["精灵剑士"]) ∧
    ((puzzle279 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 1), .pass,
      .pass]).map (fun s => s.me.monsters.map (s.atkOf .mine)) = some [1600, 1000, 1200] ∧
    ((puzzle279 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass]).map (fun s => (s.me.lp, s.me.monsters.map (·.name))) =
      some (7500, ["元素英雄 电光侠", "元素英雄 爆热女郎"]) ∧
    ((State.setup { monsters := [destinyHERODunker.toMonster], spellTraps := [faceUp darkCity] }
        { monsters := [celticGuardian.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass,
          .pass]).map (fun s => s.me.monsters.map (s.atkOf .mine)) = some [2200] := by
  decide

/-! ## 残局 280：紫炎的霞城

自己场上有青眼白龙（攻 3000）、黑魔术师（攻 2500）和精灵剑士（攻 1400）。对手场上有表侧守备表示的六武众的侍从
（守 2000）和攻击表示的六武众的隐退者（攻 400），场地魔法紫炎的霞城（「六武众」怪兽被攻击的话，攻击的怪兽只在伤害计算时
攻击力下降 500），基本分 3000。

黑魔术师攻击六武众的侍从只有 2000，破坏不了；要用青眼白龙（2500）去破坏它，黑魔术师攻击六武众的隐退者（2000，1600），
精灵剑士直接攻击（1400），一共 3000。 -/

def puzzle280 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster, celticGuardian.toMonster] }
    { lp, monsters := [chamberlainOfTheSixSamurai.toMonster .defense, elderOfTheSixSamurai.toMonster],
      spellTraps := [faceUp shiensCastleOfMist] }

theorem puzzle280_line :
    (puzzle280 3000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle280_wins : (puzzle280 3000).Wins := by decide +kernel

theorem puzzle280_lp3001 : ¬ (puzzle280 3001).Wins := by decide +kernel

/-- 青眼白龙攻击六武众的侍从：伤害计算时 2500，被攻击的侍从的守备力不变；黑魔术师攻击它是 2000 对 2000，
谁都不被破坏；青眼白龙攻击六武众的隐退者给与 2100。攻击的是里侧守备表示的「六武众」怪兽也下降
（ygopro 在伤害计算之前已经把它翻开了，模型在伤害计算里才翻开） -/
theorem puzzle280_rules :
    ((puzzle280 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.defOf .opp))) =
      some ([2500, 2500, 1400], [2000, 0]) ∧
    ((puzzle280 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.lp, s.opp.monsters.map (·.name))) = some (8000, ["六武众的侍从", "六武众的隐退者"]) ∧
    ((puzzle280 8000).run [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass]).map
      (fun s => s.opp.lp) = some 5900 ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster] }
        { monsters := [chamberlainOfTheSixSamurai.toMonster .faceDown], spellTraps := [faceUp shiensCastleOfMist] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)) = some [2500] := by
  decide

/-! ## 残局 281：异界空间-A地带

自己场上有外星人士兵（攻 1900）和精灵剑士（攻 1400），手卡是异界空间-A地带（场地魔法：对方怪兽和自己的「外星」怪兽战斗的话，
那只对方怪兽只在伤害计算时攻击力·守备力下降 300）。对手场上有表侧守备表示的元素英雄 黏土侠（守 2000），基本分 1400。

外星人士兵攻击黏土侠只有 1900，自己反而受到 100。发动异界空间-A地带，黏土侠的守备力变成 1700，被破坏，
精灵剑士直接攻击 1400。 -/

def puzzle281 (lp : Nat) : State :=
  State.setup { monsters := [alienShocktrooper.toMonster, celticGuardian.toMonster], hand := [otherworldTheAZone] }
    { lp, monsters := [elementalHEROClayman.toMonster .defense] }

theorem puzzle281_line :
    (puzzle281 1400).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle281_wins : (puzzle281 1400).Wins := by decide +kernel

theorem puzzle281_lp1401 : ¬ (puzzle281 1401).Wins := by decide +kernel

/-- 外星人士兵攻击黏土侠：伤害计算时黏土侠是攻 500、守 1700；精灵剑士攻击的话不变（守 2000）。
攻击力也下降：攻击基因狼人（攻 2000）时它是 1700；对手的异界空间-A地带不帮自己的外星人士兵，
攻击基因狼人的话外星人士兵被破坏，自己受到 100 -/
theorem puzzle281_rules :
    ((puzzle281 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass]).map (fun s => (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map fun m => (s.atkOf .opp m,
        s.defOf .opp m))) = some ([1900, 1400], [(500, 1700)]) ∧
    ((puzzle281 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass]).map (fun s => s.opp.monsters.map (s.defOf .opp)) = some [2000] ∧
    ((State.setup { monsters := [alienShocktrooper.toMonster], spellTraps := [faceUp otherworldTheAZone] }
        { monsters := [geneWarpedWarwolf.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass,
          .pass]).map (fun s => s.opp.monsters.map (s.atkOf .opp)) = some [1700] ∧
    ((State.setup { monsters := [alienShocktrooper.toMonster] }
        { monsters := [geneWarpedWarwolf.toMonster], spellTraps := [faceUp otherworldTheAZone] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.lp, s.me.monsters.length)) = some (7900, 0) := by
  decide

/-! ## 残局 282：亚马逊的斗志

自己场上有亚马逊圣战士（攻 1700，自己场上每有 1 只「亚马逊」怪兽上升 100：1900）和亚马逊格斗战士（攻 1500），
手卡是亚马逊的斗志（永续魔法：自己的「亚马逊」怪兽攻击攻击力比它高的怪兽的话，只在伤害计算时攻击力上升 1000）。
对手场上有攻击表示的黑魔术师（攻 2500），基本分 1900。

发动亚马逊的斗志，亚马逊圣战士攻击黑魔术师（2900，400），亚马逊格斗战士直接攻击（1500），一共 1900。
亚马逊格斗战士先攻击的话 2500 对 2500 同归于尽，亚马逊圣战士只剩 1800。 -/

def puzzle282 (lp : Nat) : State :=
  State.setup { monsters := [amazonessPaladin.toMonster, amazonessFighter.toMonster],
                hand := [amazonessFightingSpirit] }
    { lp, monsters := [darkMagician.toMonster] }

theorem puzzle282_line :
    (puzzle282 1900).isLethal [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle282_wins : (puzzle282 1900).Wins := by decide +kernel

theorem puzzle282_lp1901 : ¬ (puzzle282 1901).Wins := by decide +kernel

/-- 亚马逊圣战士攻击黑魔术师：伤害计算时 2900；亚马逊格斗战士先攻击的话同归于尽，亚马逊圣战士只剩 1800；
对手的亚马逊的斗志不帮自己的「亚马逊」怪兽（还是 1900） -/
theorem puzzle282_rules :
    ((puzzle282 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass]).map (fun s => s.me.monsters.map (s.atkOf .mine)) = some [2900, 1500] ∧
    ((puzzle282 8000).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.map fun m => (m.name, s.atkOf .mine m), s.opp.monsters.length)) =
      some ([("亚马逊圣战士", 1800)], 0) ∧
    ((State.setup { monsters := [amazonessPaladin.toMonster, amazonessFighter.toMonster] }
        { monsters := [darkMagician.toMonster], spellTraps := [faceUp amazonessFightingSpirit] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)) = some [1900, 1500] := by
  decide

/-! ## 残局 283：陷阱干扰阵

自己场上有青眼白龙（攻 3000），盖放着援军（通常陷阱：1 只怪兽的攻击力直到回合结束时上升 500）。
对手场上有攻击表示的黑魔术师（攻 2500），盖放着陷阱干扰阵（反击陷阱：战斗阶段中，对方发动陷阱卡时，那个发动无效并破坏），
基本分 1000。

在战斗阶段发动援军会被陷阱干扰阵无效，青眼白龙攻击黑魔术师只有 500。主要阶段 1 发动援军，陷阱干扰阵不能响应，
青眼白龙 3500 攻击黑魔术师：1000。 -/

def puzzle283 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [reinforcements.toSet] }
    { lp, monsters := [darkMagician.toMonster], spellTraps := [trapJammer.toSet] }

theorem puzzle283_line :
    (puzzle283 1000).isLethal [.activateSet 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle283_wins : (puzzle283 1000).Wins := by decide +kernel

theorem puzzle283_lp1001 : ¬ (puzzle283 1001).Wins := by decide +kernel

/-- 战斗阶段发动援军：对手用陷阱干扰阵无效，青眼白龙还是 3000，两张卡都去了墓地；主要阶段 1 陷阱干扰阵不能发动；
战斗阶段发动的速攻魔法（突进）它也不能响应。王宫的陷落只无效对方的永续陷阱（活死人的呼声，不能无效援军），
魔力终了宣告只无效对方的永续魔法（和平使者，不能无效昼夜的大火灾） -/
theorem puzzle283_rules :
    ((puzzle283 8000).run [.toBattle, .pass, .pass, .activateSet 0 (some (.monster .mine 0)), .activateSet 0 none,
      .pass, .pass]).map (fun s => (s.me.monsters.map (s.atkOf .mine), s.me.grave.map (·.name),
        s.opp.grave.map (·.name))) = some ([3000], ["援军"], ["陷阱干扰阵"]) ∧
    ((puzzle283 8000).run [.activateSet 0 (some (.monster .mine 0)), .activateSet 0 none]).isSome = false ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [rushRecklessly] }
        { spellTraps := [trapJammer.toSet] }).run [.toBattle, .pass, .pass, .activate 0 (some (.monster .mine 0)),
          .activateSet 0 none]).isSome = false ∧
    ((State.setup { grave := [darkMagician], spellTraps := [callOfTheHaunted.toSet] }
        { spellTraps := [royalSurrender.toSet] }).run [.activateSet 0 (some (.grave .mine 0)), .activateSet 0 none,
          .pass, .pass]).map (fun s => (s.me.monsters.length, s.me.grave.map (·.name))) =
      some (0, ["黑魔术师", "活死人的呼声"]) ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [reinforcements.toSet] }
        { spellTraps := [royalSurrender.toSet] }).run [.activateSet 0 (some (.monster .mine 0)),
          .activateSet 0 none]).isSome = false ∧
    ((State.setup { hand := [messengerOfPeace, ookazi] } { spellTraps := [spellStoppingStatute.toSet] }).run
      [.activate 0 none, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.spellTraps.length, s.me.grave.map (·.name))) = some (0, ["和平使者"]) ∧
    ((State.setup { hand := [messengerOfPeace, ookazi] } { spellTraps := [spellStoppingStatute.toSet] }).run
      [.activate 1 none, .activateSet 0 none]).isSome = false := by
  decide

/-! ## 残局 284：羽翼之风对反击反击

自己手卡是昼夜的大火灾（给与对方 800 伤害），盖放着反击反击（反击陷阱：反击陷阱卡的发动无效并破坏）。
对手场上有表侧表示的元素英雄 羽翼侠，盖放着羽翼之风（反击陷阱：自己场上有表侧表示的「元素英雄 羽翼侠」时，
魔法·陷阱卡的发动无效并破坏），基本分 800。

发动昼夜的大火灾，对手连锁羽翼之风，自己再连锁反击反击：羽翼之风被无效，昼夜的大火灾给与 800。 -/

def puzzle284 (lp : Nat) : State :=
  State.setup { hand := [ookazi], spellTraps := [counterCounter.toSet] }
    { lp, monsters := [elementalHEROAvian.toMonster], spellTraps := [featherWind.toSet] }

theorem puzzle284_line :
    (puzzle284 800).isLethal [.activate 0 none, .activateSet 0 none, .activateSet 0 none, .pass, .pass] = true := by
  decide

theorem puzzle284_wins : (puzzle284 800).Wins := by decide +kernel

theorem puzzle284_lp801 : ¬ (puzzle284 801).Wins := by decide +kernel

/-- 羽翼侠里侧表示的话羽翼之风不能发动；不连锁反击反击的话昼夜的大火灾被无效；反击反击不能响应昼夜的大火灾
（不是反击陷阱）。铠甲破坏无效装备魔法（传说之剑，精灵剑士还是 1400），不能无效通常魔法 -/
theorem puzzle284_rules :
    ((State.setup { hand := [ookazi] }
        { monsters := [elementalHEROAvian.toMonster .faceDown], spellTraps := [featherWind.toSet] }).run
      [.activate 0 none, .activateSet 0 none]).isSome = false ∧
    ((puzzle284 8000).run [.activate 0 none, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.opp.lp, s.me.grave.map (·.name), s.opp.grave.map (·.name))) =
      some (8000, ["昼夜的大火灾"], ["羽翼之风"]) ∧
    ((puzzle284 8000).run [.activate 0 none, .pass, .activateSet 0 none]).isSome = false ∧
    ((State.setup { monsters := [celticGuardian.toMonster], hand := [legendarySword, ookazi] }
        { spellTraps := [armorBreak.toSet] }).run [.activate 0 (some (.monster .mine 0)), .activateSet 0 none, .pass,
          .pass]).map (fun s => (s.me.monsters.map (s.atkOf .mine), s.me.grave.map (·.name))) =
      some ([1400], ["传说之剑"]) ∧
    ((State.setup { monsters := [celticGuardian.toMonster], hand := [legendarySword, ookazi] }
        { spellTraps := [armorBreak.toSet] }).run [.activate 1 none, .activateSet 0 none]).isSome = false := by
  decide

/-! ## 残局 285：威风堂堂对栗子球

自己场上有青眼白龙（攻 3000），盖放着威风堂堂（反击陷阱：战斗阶段中，对方发动怪兽的效果时，那个发动无效并破坏）。
对手场上没有怪兽，手卡有栗子球，基本分 3000。

青眼白龙直接攻击，伤害计算时对手丢弃栗子球，自己连锁威风堂堂：栗子球的效果无效，3000。
反击陷阱在伤害计算时也能发动（陷阱干扰阵除外）。 -/

def puzzle285 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [chivalry.toSet] } { lp, hand := [kuriboh] }

theorem puzzle285_line :
    (puzzle285 3000).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .activate 0 none,
      .activateSet 0 none, .pass, .pass] = true := by
  decide

theorem puzzle285_wins : (puzzle285 3000).Wins := by decide +kernel

theorem puzzle285_lp3001 : ¬ (puzzle285 3001).Wins := by decide +kernel

/-- 不连锁威风堂堂的话栗子球挡下伤害；剑斗兽的战车（反击陷阱：自己场上有「剑斗兽」怪兽时，怪兽的效果的发动无效并破坏）
也能无效栗子球（剑斗兽 独眼斗直接攻击 1900），自己场上没有「剑斗兽」怪兽的话不能发动 -/
theorem puzzle285_rules :
    ((puzzle285 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .activate 0 none,
      .pass, .pass]).map (fun s => s.opp.lp) = some 8000 ∧
    ((State.setup { monsters := [gladiatorBeastAndal.toMonster], spellTraps := [gladiatorBeastWarChariot.toSet] }
        { hand := [kuriboh] }).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .activate 0 none,
          .activateSet 0 none, .pass, .pass]).map (fun s => s.opp.lp) = some 6100 ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [gladiatorBeastWarChariot.toSet] }
        { hand := [kuriboh] }).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .activate 0 none,
          .activateSet 0 none]).isSome = false := by
  decide

/-! ## 残局 286：猛力反击

自己场上有青眼白龙（攻 3000）和燃烧拳击手 击后脑勺拳手（攻 800），盖放着猛力反击（反击陷阱：战斗阶段中，
自己场上有「燃烧拳击手」怪兽时，魔法·陷阱卡或者怪兽的效果发动时，那个发动无效并破坏）。
对手场上有攻击表示的黑魔术师（攻 2500），盖放着魔法筒，基本分 1300。

青眼白龙攻击黑魔术师，对手发动魔法筒，自己连锁猛力反击：500，击后脑勺拳手直接攻击 800。
击后脑勺拳手先攻击黑魔术师的话它被破坏，之后魔法筒就没有办法无效了。 -/

def puzzle286 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, battlinBoxerRabbitPuncher.toMonster],
                spellTraps := [joltCounter.toSet] }
    { lp, monsters := [darkMagician.toMonster], spellTraps := [magicCylinder.toSet] }

theorem puzzle286_line :
    (puzzle286 1300).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateSet 0 none,
      .activateSet 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle286_wins : (puzzle286 1300).Wins := by decide +kernel

theorem puzzle286_lp1301 : ¬ (puzzle286 1301).Wins := by decide +kernel

/-- 击后脑勺拳手先攻击黑魔术师被破坏（自己受到 1700）之后，青眼白龙攻击时对手发动魔法筒，猛力反击不能发动，
自己再受到 3000。主要阶段 1 猛力反击不能发动；战斗阶段中自己发动的卡也会被它无效（突进） -/
theorem puzzle286_rules :
    ((puzzle286 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 (some 0), .pass, .activateSet 0 none, .activateSet 0 none]).isSome = false ∧
    ((puzzle286 8000).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 (some 0), .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.me.monsters.length, s.opp.lp)) = some (3300, 1, 8000) ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster, battlinBoxerRabbitPuncher.toMonster],
                    hand := [rushRecklessly], spellTraps := [joltCounter.toSet] } {}).run
      [.activate 0 (some (.monster .mine 0)), .pass, .activateSet 0 none]).isSome = false ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster, battlinBoxerRabbitPuncher.toMonster],
                    hand := [rushRecklessly], spellTraps := [joltCounter.toSet] } {}).run
      [.toBattle, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .activateSet 0 none, .pass,
        .pass]).map (fun s => (s.me.monsters.map (s.atkOf .mine), s.me.grave.map (·.name))) =
      some ([3000, 800], ["猛力反击", "突进"]) := by
  decide

/-! ## 残局 287：暗黑灭绝切割

自己场上有黑魔术师（攻 2500）和恶魔召唤（攻 2500），手卡是暗黑灭绝切割（通常魔法：自己场上有暗属性怪兽 3 只以上的场合
才能发动，以场上 1 张表侧表示的卡为对象，把它除外）和碎块人（暗属性 4 星，攻 850）。
对手场上没有怪兽，有表侧表示的和平使者（攻击力 1500 以上的怪兽不能攻击宣言），基本分 5850。

只有 2 只暗属性怪兽，暗黑灭绝切割不能发动。先召唤碎块人（3 只），再把和平使者除外，三只直接攻击：5850。
不除外和平使者的话只有碎块人能攻击（850）。 -/

def puzzle287 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, summonedSkull.toMonster], hand := [darkMambele, blocker] }
    { lp, spellTraps := [faceUp messengerOfPeace] }

theorem puzzle287_line :
    (puzzle287 5850).isLethal [.summon 1 [], .pass, .pass, .activate 0 (some (.spellTrap .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle287_wins : (puzzle287 5850).Wins := by decide +kernel

theorem puzzle287_lp5851 : ¬ (puzzle287 5851).Wins := by decide +kernel

/-- 召唤之前只有 2 只暗属性怪兽，暗黑灭绝切割不能发动；把碎块人里侧守备表示盖放也不行（里侧表示的不算）；
对手场上的暗属性怪兽不算；和平使者在场上的话黑魔术师不能攻击宣言 -/
theorem puzzle287_rules :
    ((puzzle287 8000).run [.activate 0 (some (.spellTrap .opp 0))]).isSome = false ∧
    ((puzzle287 8000).run [.set 1 [], .activate 0 (some (.spellTrap .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [blocker.toMonster], hand := [darkMambele] }
        { monsters := [darkMagician.toMonster, summonedSkull.toMonster], spellTraps := [faceUp messengerOfPeace] }).run
      [.activate 0 (some (.spellTrap .opp 0))]).isSome = false ∧
    ((puzzle287 8000).run [.toBattle, .pass, .pass, .attack 0 none]).isSome = false := by
  decide

/-! ## 残局 288：精神同调波

自己场上有游击风筝（调整，4 星，攻 1600。从场上送去墓地的场合，给与对方 500 伤害）和格斗战士 阿提米特（3 星，攻 700），
额外卡组是废铁死亡恶魔（7 星同调怪兽，攻 2700），手卡是精神同调波（通常魔法：自己场上有同调怪兽的场合才能发动，
以对方场上 1 只怪兽为对象破坏）。对手场上有青眼白龙（攻 3000），基本分 3200。

同调召唤废铁死亡恶魔（游击风筝 500），精神同调波破坏青眼白龙，废铁死亡恶魔直接攻击 2700：3200。 -/

def puzzle288 (lp : Nat) : State :=
  State.setup { monsters := [guerillaKite.toMonster, battleWarrior.toMonster], hand := [synchBlastWave],
                extra := [scrapArchfiend] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle288_line :
    (puzzle288 3200).isLethal [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass,
      .activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by
  decide

theorem puzzle288_wins : (puzzle288 3200).Wins := by decide +kernel

theorem puzzle288_lp3201 : ¬ (puzzle288 3201).Wins := by decide +kernel

/-- 同调召唤之前精神同调波不能发动；同调怪兽以外的怪兽（青眼白龙）不算，对手场上的同调怪兽也不算 -/
theorem puzzle288_rules :
    ((puzzle288 8000).run [.activate 0 (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [synchBlastWave] }
        { monsters := [darkMagician.toMonster] }).run [.activate 0 (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster], hand := [synchBlastWave] }
        { monsters := [scrapArchfiend.toMonster] }).run [.activate 0 (some (.monster .opp 0))]).isSome = false := by
  decide

/-! ## 残局 289：永火防护罩

自己场上有永火弓手（攻 2000，自己没有手卡的话可以直接攻击），盖放着永火防护罩（反击陷阱：自己场上有表侧攻击表示的
「永火」怪兽、自己没有手卡的场合，对方发动魔法·陷阱卡、怪兽的效果时，那个发动无效并破坏），没有手卡。
对手场上有黑魔术师（攻 2500），盖放着魔法筒，基本分 2000。

永火弓手直接攻击，对手发动魔法筒，自己连锁永火防护罩：2000。 -/

def puzzle289 (lp : Nat) : State :=
  State.setup { monsters := [infernityArcher.toMonster], spellTraps := [infernityBarrier.toSet] }
    { lp, monsters := [darkMagician.toMonster], spellTraps := [magicCylinder.toSet] }

theorem puzzle289_line :
    (puzzle289 2000).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none,
      .activateSet 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle289_wins : (puzzle289 2000).Wins := by decide +kernel

theorem puzzle289_lp2001 : ¬ (puzzle289 2001).Wins := by decide +kernel

/-- 不连锁的话魔法筒给与自己 2000；永火弓手是守备表示的话（青眼白龙直接攻击）永火防护罩不能发动；
自己有手卡的话也不能；自己发动的卡（援军）它不能无效 -/
theorem puzzle289_rules :
    ((puzzle289 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.opp.lp)) = some (6000, 8000) ∧
    ((State.setup { monsters := [infernityArcher.toMonster .defense, blueEyesWhiteDragon.toMonster],
                    spellTraps := [infernityBarrier.toSet] } { spellTraps := [magicCylinder.toSet] }).run
      [.toBattle, .pass, .pass, .attack 1 none, .pass, .activateSet 0 none, .activateSet 0 none]).isSome = false ∧
    ((State.setup { monsters := [infernityArcher.toMonster, blueEyesWhiteDragon.toMonster], hand := [ookazi],
                    spellTraps := [infernityBarrier.toSet] } { spellTraps := [magicCylinder.toSet] }).run
      [.toBattle, .pass, .pass, .attack 1 none, .pass, .activateSet 0 none, .activateSet 0 none]).isSome = false ∧
    ((State.setup { monsters := [infernityArcher.toMonster], spellTraps := [infernityBarrier.toSet,
                    reinforcements.toSet] } {}).run
      [.activateSet 1 (some (.monster .mine 0)), .pass, .activateSet 0 none]).isSome = false := by
  decide

/-! ## 残局 290：吊顶

自己场上有里侧守备表示的恶魔召唤（攻 2500），盖放着吊顶（通常陷阱：场上有怪兽 4 只以上的场合才能发动，
表侧表示的怪兽全部破坏），手卡是碎块人（4 星，攻 850）。对手场上有青眼白龙（攻 3000）和黑魔术师（攻 2500），基本分 2500。

场上只有 3 只怪兽。召唤碎块人（里侧表示的恶魔召唤也算）发动吊顶，破坏对手的两只（碎块人也被破坏），
再反转召唤恶魔召唤直接攻击：2500。先反转召唤的话恶魔召唤也被破坏。 -/

def puzzle290 (lp : Nat) : State :=
  State.setup { monsters := [summonedSkull.toMonster .faceDown], hand := [blocker],
                spellTraps := [needleCeiling.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster] }

theorem puzzle290_line :
    (puzzle290 2500).isLethal [.summon 0 [], .pass, .pass, .activateSet 0 none, .pass, .pass, .changePosition 0, .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle290_wins : (puzzle290 2500).Wins := by decide +kernel

theorem puzzle290_lp2501 : ¬ (puzzle290 2501).Wins := by decide +kernel

/-- 只有 3 只怪兽的时候吊顶不能发动；先反转召唤恶魔召唤再召唤碎块人的话，吊顶把自己的两只也破坏；
把碎块人盖放也是 4 只，自己的两只都是里侧表示，留在场上 -/
theorem puzzle290_rules :
    ((puzzle290 8000).run [.activateSet 0 none]).isSome = false ∧
    ((puzzle290 8000).run [.changePosition 0, .pass, .pass, .summon 0 [], .pass, .pass, .activateSet 0 none, .pass,
      .pass]).map (fun s => (s.me.monsters.length, s.opp.monsters.length)) = some (0, 0) ∧
    ((puzzle290 8000).run [.set 0 [], .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.monsters.length)) = some (["恶魔召唤", "碎块人"], 0) := by
  decide

/-! ## 残局 291：黄金色的竹光

自己场上有黑魔术师（攻 2500），手卡是黄金色的竹光（通常魔法：自己场上有「竹光」装备魔法卡的场合才能发动，抽 2 张）
和折断的竹光（「竹光」装备魔法），卡组是 2 张昼夜的大火灾（给与对方 800 伤害）。对手场上有青眼白龙（攻 3000），
基本分 1600。

先把折断的竹光装备给黑魔术师，再发动黄金色的竹光抽 2 张，两张昼夜的大火灾：1600。 -/

def puzzle291 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [goldenBambooSword, brokenBambooSword],
                deck := [ookazi, ookazi] } { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle291_line :
    (puzzle291 1600).isLethal [.activate 1 (some (.monster .mine 0)), .pass, .pass, .activate 0 none, .pass, .pass,
      .activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass] = true := by
  decide

theorem puzzle291_wins : (puzzle291 1600).Wins := by decide +kernel

theorem puzzle291_lp1601 : ¬ (puzzle291 1601).Wins := by decide +kernel

/-- 没有装备魔法卡的时候黄金色的竹光不能发动；盖放着的折断的竹光不算（要表侧表示） -/
theorem puzzle291_rules :
    ((puzzle291 8000).run [.activate 0 none]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster], hand := [goldenBambooSword],
                    spellTraps := [brokenBambooSword.toSet], deck := [ookazi, ookazi] } {}).run
      [.activate 0 none]).isSome = false := by
  decide

/-! ## 残局 292：银河旋风

自己场上有黑魔术师（攻 2500），手卡是银河旋风（通常魔法：以场上盖放的 1 张魔法·陷阱卡为对象破坏；
在墓地的场合，送去墓地的回合以外，把这张卡除外，以场上表侧表示的 1 张魔法·陷阱卡为对象破坏，每回合 1 次），
墓地里还有一张银河旋风。对手场上有表侧表示的和平使者（攻击力 1500 以上的怪兽不能攻击宣言）和盖放的魔法筒，
基本分 2500。

先把墓地里那张银河旋风除外，破坏和平使者；再从手卡发动另一张，破坏魔法筒，黑魔术师直接攻击：2500。
手卡的那张这回合送去墓地，墓地的效果这回合用不了。 -/

def puzzle292 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [galaxyCyclone], grave := [galaxyCyclone] }
    { lp, spellTraps := [faceUp messengerOfPeace, magicCylinder.toSet] }

theorem puzzle292_line :
    (puzzle292 2500).isLethal [.activateGrave 0 (some (.spellTrap .opp 0)), .pass, .pass,
      .activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by
  decide +kernel

theorem puzzle292_wins : (puzzle292 2500).Wins := by decide +kernel

theorem puzzle292_lp2501 : ¬ (puzzle292 2501).Wins := by decide +kernel

/-- 这回合送去墓地的银河旋风不能从墓地发动，一开始就在墓地的那张可以；墓地的效果不能以盖放的卡为对象；
每回合只能用 1 次 -/
theorem puzzle292_rules :
    ((puzzle292 8000).run [.activate 0 (some (.spellTrap .opp 1)), .pass, .pass,
      .activateGrave 1 (some (.spellTrap .opp 0))]).isSome = false ∧
    ((puzzle292 8000).run [.activate 0 (some (.spellTrap .opp 1)), .pass, .pass,
      .activateGrave 0 (some (.spellTrap .opp 0))]).isSome = true ∧
    ((puzzle292 8000).run [.activateGrave 0 (some (.spellTrap .opp 1))]).isSome = false ∧
    ((State.setup { grave := [galaxyCyclone, galaxyCyclone] }
        { spellTraps := [faceUp messengerOfPeace, faceUp messengerOfPeace] }).run
      [.activateGrave 0 (some (.spellTrap .opp 0)), .pass, .pass, .activateGrave 0 (some (.spellTrap .opp 0))]).isSome =
      false := by
  decide +kernel

/-! ## 残局 293：马头鬼

自己场上有马头鬼（4 星，攻 1700，不死族：自己主要阶段把墓地的这张卡除外，以自己墓地 1 只不死族怪兽为对象
特殊召唤），手卡是恶魔召唤（6 星，攻 2500），墓地里有僵尸男孩（不死族，攻 2000）。对手场上什么也没有，
基本分 4500。

解放马头鬼上级召唤恶魔召唤，马头鬼刚送去墓地就能除外（它没有「送去墓地的回合以外」的条件），
特殊召唤僵尸男孩：2500 + 2000。 -/

def puzzle293 (lp : Nat) : State :=
  State.setup { monsters := [mezuki.toMonster], hand := [summonedSkull], grave := [zombino] } { lp }

theorem puzzle293_line :
    (puzzle293 4500).isLethal [.summon 0 [0], .pass, .pass, .activateGrave 1 (some (.grave .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide

theorem puzzle293_wins : (puzzle293 4500).Wins := by decide +kernel

theorem puzzle293_lp4501 : ¬ (puzzle293 4501).Wins := by decide +kernel

/-- 马头鬼只能特殊召唤不死族（黑魔术师不行），不能以除外的它自己为对象；墓地的效果只能在主要阶段发动 -/
theorem puzzle293_rules :
    ((State.setup { grave := [mezuki, darkMagician, zombino] } {}).run
      [.activateGrave 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { grave := [mezuki, darkMagician, zombino] } {}).run
      [.activateGrave 0 (some (.grave .mine 1))]).isSome = true ∧
    ((State.setup { grave := [mezuki] } {}).run [.activateGrave 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster], grave := [mezuki, zombino] } {}).run
      [.toBattle, .pass, .pass, .activateGrave 0 (some (.grave .mine 0))]).isSome = false := by
  decide

/-! ## 残局 294：疾行再生

自己手卡是疾行机人 弹珠机卡丁车（4 星，攻 1800），墓地里有疾行再生（通常魔法；在墓地的场合，送去墓地的回合以外，
把这张卡除外，以自己墓地 1 只「疾行机人」怪兽为对象加入手卡）和疾行机人 竹马高跷（4 星，攻 1100：
通常召唤成功时可以从手卡特殊召唤 1 只 4 星以下的「疾行机人」；在墓地的场合，送去墓地的回合以外，
把这张卡除外，从卡组把 1 只风属性怪兽送去墓地），卡组是幻之狮鹫。对手场上什么也没有，基本分 2900。

把疾行再生除外，竹马高跷加入手卡；召唤竹马高跷，特殊召唤弹珠机卡丁车：1100 + 1800。 -/

def puzzle294 (lp : Nat) : State :=
  State.setup { hand := [speedroidPachingoKart], grave := [speedRecovery, speedroidHorseStilts],
                deck := [phantomGryphon] } { lp }

theorem puzzle294_line :
    (puzzle294 2900).isLethal [.activateGrave 0 (some (.grave .mine 0)), .pass, .pass, .summon 1 [], .trigger 0 none,
      .pass, .pass, .choose (some (.hand 0 false)), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle294_wins : (puzzle294 2900).Wins := by decide +kernel

theorem puzzle294_lp2901 : ¬ (puzzle294 2901).Wins := by decide +kernel

/-- 竹马高跷的墓地效果把幻之狮鹫送去墓地，每回合 1 次；疾行再生不能以幻之狮鹫为对象；
这回合发动过的疾行再生不能从墓地发动 -/
theorem puzzle294_rules :
    ((puzzle294 8000).run [.activateGrave 1 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.grave.map (·.name), s.me.banished.map (·.name))) =
      some (["疾行再生", "幻之狮鹫"], ["疾行机人 竹马高跷"]) ∧
    ((State.setup { grave := [speedroidHorseStilts, speedroidHorseStilts], deck := [phantomGryphon, phantomGryphon] }
        {}).run [.activateGrave 0 none, .pass, .pass, .choose (some (.deck 0 false)), .activateGrave 0 none]).isSome =
      false ∧
    ((puzzle294 8000).run [.activateGrave 1 none, .pass, .pass, .choose (some (.deck 0 false)),
      .activateGrave 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { hand := [speedRecovery], grave := [speedroidHorseStilts, speedroidPachingoKart] } {}).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass, .activateGrave 1 (some (.grave .mine 0))]).isSome =
      false := by
  decide

/-! ## 残局 295：技能继承

自己场上有黑魔术师（攻 2500），墓地里有技能继承（通常陷阱；在墓地的场合，送去墓地的回合以外，
自己回合把这张卡除外，以自己场上 1 只怪兽为对象，攻击力上升 800）。对手场上什么也没有，墓地里也有技能继承、
银河旋风和马头鬼，基本分 3300。

黑魔术师直接攻击之后，在伤害步骤之前把墓地的技能继承除外：2500 + 800。墓地的效果算是二速，
战斗阶段也能用；对手墓地里的那三张在自己回合都用不了。 -/

def puzzle295 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], grave := [skillSuccessor] }
    { lp, grave := [skillSuccessor, galaxyCyclone, mezuki] }

theorem puzzle295_line :
    (puzzle295 3300).isLethal [.toBattle, .pass, .pass, .attack 0 none, .activateGrave 0 (some (.monster .mine 0)),
      .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle295_wins : (puzzle295 3300).Wins := by decide +kernel

theorem puzzle295_lp3301 : ¬ (puzzle295 3301).Wins := by decide +kernel

/-- 技能继承除外之后才连锁上去；不能以对手的怪兽为对象；对手回合以外对手不能用它；
墓地里的月华香和无声靴没有能加入手卡的卡，发动不了 -/
theorem puzzle295_rules :
    ((puzzle295 8000).run [.activateGrave 0 (some (.monster .mine 0))]).map
      (fun s => (s.chain.length, s.me.banished.map (·.name))) = some (1, ["技能继承"]) ∧
    ((State.setup { monsters := [darkMagician.toMonster], grave := [skillSuccessor] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.activateGrave 0 (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster] }
        { monsters := [blueEyesWhiteDragon.toMonster], grave := [skillSuccessor] }).run
      [.toBattle, .pass, .activateGrave 0 (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster] }
        { monsters := [blueEyesWhiteDragon.toMonster], grave := [skillSuccessor] }).run
      [.toBattle, .pass, .pass]).isSome = true ∧
    ((State.setup { hand := [ookazi], grave := [lunaLightPerfume] } {}).run
      [.activateGrave 0 none [0]]).isSome = false ∧
    ((State.setup { grave := [thePhantomKnightsOfSilentBoots] } {}).run [.activateGrave 0 none]).isSome = false := by
  decide

/-! ## 残局 296：黑项链

自己场上有黑魔术师（攻 2500），手卡是黑项链（装备魔法：装备怪兽的攻击力上升 500；这张卡从场上送去墓地时，
给与对方 500 伤害）和旋风。对手场上什么也没有，基本分 3500。

把黑项链装备给黑魔术师，直接攻击：3000；战斗阶段里再用旋风破坏自己的黑项链，它的效果诱发：500。
先破坏黑项链再攻击的话只有 500 + 2500。 -/

def puzzle296 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [blackPendant, mysticalSpaceTyphoon] } { lp }

theorem puzzle296_line :
    (puzzle296 3500).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .activate 0 (some (.spellTrap .mine 0)), .pass, .pass,
      .trigger 0 none, .pass, .pass] = true := by
  decide +kernel

theorem puzzle296_wins : (puzzle296 3500).Wins := by decide +kernel

theorem puzzle296_lp3501 : ¬ (puzzle296 3501).Wins := by decide +kernel

/-- 盖放的黑项链被破坏也诱发（不要求表侧表示）；发动被魔法干扰阵无效、破坏的黑项链不当作在场上的卡，
送去墓地也不诱发（差分测试找到的，ygopro 也是这样）；盖放的大日素材被破坏不诱发（要求表侧表示）；
盖放的古代的机械战车被破坏诱发 -/
theorem puzzle296_rules :
    ((State.setup { hand := [mysticalSpaceTyphoon], spellTraps := [blackPendant.toSet] } {}).run
      [.activate 0 (some (.spellTrap .mine 0)), .pass, .pass]).map (·.pending.length) = some 1 ∧
    ((State.setup { monsters := [darkMagician.toMonster], hand := [blackPendant] }
        { spellTraps := [magicJammer.toSet], hand := [ookazi] }).run
      [.activate 0 (some (.monster .mine 0)), .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.pending.length, s.me.grave.map (·.name), s.opp.lp)) = some (0, ["黑项链"], 8000) ∧
    ((State.setup { hand := [mysticalSpaceTyphoon], spellTraps := [vylonMaterial.toSet] } {}).run
      [.activate 0 (some (.spellTrap .mine 0)), .pass, .pass]).map (·.pending.length) = some 0 ∧
    ((State.setup { hand := [mysticalSpaceTyphoon], spellTraps := [ancientGearTank.toSet] } {}).run
      [.activate 0 (some (.spellTrap .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass]).map (·.opp.lp) =
      some 7400 := by
  decide +kernel

/-! ## 残局 297：风魔手里剑与古代的机械战车

自己场上有忍者头领 佐助（攻 1800，「忍者」）和古代的机械士兵（攻 1300，「古代的机械」），手卡是风魔手里剑
（「忍者」怪兽才能装备，攻击力上升 700；从场上送去墓地时给与对方 700 伤害）和古代的机械战车（「古代的机械」怪兽
才能装备，攻击力上升 600；被破坏送去墓地时给与对方 600 伤害）。对手场上有黑魔术师（攻 2500），基本分 2600。

风魔手里剑装备给佐助（2500），古代的机械战车装备给古代的机械士兵（1900）。佐助攻击黑魔术师，同归于尽，
装备的怪兽离场，风魔手里剑也送去墓地：700；古代的机械士兵直接攻击：1900。让古代的机械士兵去撞黑魔术师的话，
古代的机械战车被破坏也有 600，但黑魔术师还在，佐助只能再和它同归于尽：600 + 700。 -/

def puzzle297 (lp : Nat) : State :=
  State.setup { monsters := [ninjaGrandmasterSasuke.toMonster, ancientGearSoldier.toMonster],
                hand := [fuhmaShuriken, ancientGearTank] } { lp, monsters := [darkMagician.toMonster] }

theorem puzzle297_line :
    (puzzle297 2600).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle297_wins : (puzzle297 2600).Wins := by decide +kernel

theorem puzzle297_lp2601 : ¬ (puzzle297 2601).Wins := by decide +kernel

/-- 风魔手里剑不能装备古代的机械士兵，古代的机械战车不能装备佐助；同归于尽之后风魔手里剑和佐助一起送去墓地，
它的效果诱发 -/
theorem puzzle297_rules :
    ((puzzle297 8000).run [.activate 0 (some (.monster .mine 1))]).isSome = false ∧
    ((puzzle297 8000).run [.activate 1 (some (.monster .mine 0))]).isSome = false ∧
    ((puzzle297 8000).run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass]).map (fun s => (s.pending.length, s.me.grave.map (·.name))) =
      some (1, ["忍者头领 佐助", "风魔手里剑"]) := by
  decide

/-! ## 残局 298：魔术咒文书

自己场上有黑魔术师（攻 2500），基本分 8000，手卡是魔术咒文书（「黑魔术师」「黑魔术少女」才能装备，攻击力上升 700；
从场上送去墓地时自己回复 1000 基本分）、旋风和古之叶（自己基本分 9000 以上才能发动：支付 2000 基本分，抽 2 张），
卡组是 2 张昼夜的大火灾（给与对方 800 伤害）。对手场上什么也没有，基本分 4800。

魔术咒文书装备给黑魔术师，直接攻击：3200；然后用旋风破坏魔术咒文书，基本分回复到 9000；主要阶段 2 发动古之叶，
抽到的 2 张昼夜的大火灾：1600。先破坏魔术咒文书再攻击的话只有 2500 + 1600。 -/

def puzzle298 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [magicFormula, mysticalSpaceTyphoon, ancientLeaf],
                deck := [ookazi, ookazi] } { lp }

theorem puzzle298_line :
    (puzzle298 4800).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .activate 0 (some (.spellTrap .mine 0)), .pass, .pass,
      .trigger 0 none, .pass, .pass, .toMain2, .activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass,
      .activate 0 none, .pass, .pass] = true := by
  decide +kernel

theorem puzzle298_wins : (puzzle298 4800).Wins := by decide +kernel

theorem puzzle298_lp4801 : ¬ (puzzle298 4801).Wins := by decide +kernel

/-- 基本分 8000 的时候古之叶不能发动；破坏魔术咒文书回复到 9000 之后可以；魔术咒文书不能装备古代的机械士兵 -/
theorem puzzle298_rules :
    ((puzzle298 8000).run [.activate 2 none]).isSome = false ∧
    ((puzzle298 8000).run [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activate 0 (some (.spellTrap .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.me.hand.map (·.name))) = some (9000, ["古之叶"]) ∧
    ((puzzle298 8000).run [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activate 0 (some (.spellTrap .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass, .activate 0 none]).isSome =
      true ∧
    ((State.setup { monsters := [ancientGearSoldier.toMonster], hand := [magicFormula] } {}).run
      [.activate 0 (some (.monster .mine 0))]).isSome = false := by
  decide +kernel

/-! ## 残局 299：苏生之魂与王宫的通告

自己场上有黑魔术师（攻 2500）和精灵剑士（攻 1400），手卡是旋风。对手场上有用苏生之魂（永续陷阱：以自己墓地
1 只通常怪兽为对象，守备表示特殊召唤；这张卡离场时那只怪兽破坏）特殊召唤的青眼白龙（守 2500）和表侧表示的
王宫的通告（其他的陷阱卡的效果全部无效），基本分 3900。

用旋风破坏苏生之魂：它被王宫的通告无效了，可是 ygopro 的脚本里没有活死人的呼声那样「被无效时不处理」的检查
（`Bond.always`），青眼白龙照样被破坏，两只怪兽直接攻击：3900。换成活死人的呼声的话青眼白龙留在场上；
破坏王宫的通告也没用。 -/

def puzzle299 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, celticGuardian.toMonster], hand := [mysticalSpaceTyphoon] }
    { lp, monsters := [{ blueEyesWhiteDragon.toMonster with id := 7, pos := .defense }],
      spellTraps := [{ faceUp soulResurrection with attached := some 7 }, faceUp royalDecree] }

theorem puzzle299_line :
    (puzzle299 3900).isLethal [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle299_wins : (puzzle299 3900).Wins := by decide +kernel

theorem puzzle299_lp3901 : ¬ (puzzle299 3901).Wins := by decide +kernel

/-- 苏生之魂和青眼白龙一起进了墓地；被王宫的通告无效的活死人的呼声被破坏的话，它的怪兽留在场上；
苏生之魂守备表示特殊召唤 -/
theorem puzzle299_rules :
    ((puzzle299 8000).run [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.grave.map (·.name))) = some (0, ["苏生之魂", "青眼白龙"]) ∧
    ((State.setup { hand := [mysticalSpaceTyphoon] }
        { monsters := [{ blueEyesWhiteDragon.toMonster with id := 7 }],
          spellTraps := [{ faceUp callOfTheHaunted with attached := some 7 }, faceUp royalDecree] }).run
      [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.grave.map (·.name))) = some (1, ["活死人的呼声"]) ∧
    ((State.setup { spellTraps := [soulResurrection.toSet], grave := [blueEyesWhiteDragon] } {}).run
      [.activateSet 0 (some (.grave .mine 0)), .pass, .pass]).map (fun s => s.me.monsters.map (·.pos)) =
      some [.defense] := by
  decide +kernel

/-! ## 残局 300：再融合与契约履行

自己基本分 1700，手卡是再融合（装备魔法：支付 800 基本分，以自己墓地 1 只融合怪兽为对象特殊召唤，装备这张卡；
这张卡被破坏时装备怪兽除外）和契约履行（一样，仪式怪兽），墓地里有正规召唤过的电子双生龙（攻 2800，
能攻击 2 次）和混沌战士（攻 3000）。对手场上什么也没有，基本分 8600。

两张都发动，基本分剩 100：2800 × 2 + 3000。 -/

def puzzle300 (lp : Nat) : State :=
  State.setup { hand := [reFusion, fulfillmentOfTheContract], lp := 1700,
                grave := [{ cyberTwinDragon with proper := true }, { blackLusterSoldier5405694 with proper := true }] }
    { lp }

theorem puzzle300_line :
    (puzzle300 8600).isLethal [.activate 0 (some (.grave .mine 0)), .pass, .pass,
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle300_wins : (puzzle300 8600).Wins := by decide +kernel

theorem puzzle300_lp8601 : ¬ (puzzle300 8601).Wins := by decide +kernel

/-- 契约履行不能以融合怪兽为对象，再融合不能以没有正规召唤过的融合怪兽为对象；再融合被破坏的话电子双生龙除外；
过早的埋葬只在被破坏时才破坏怪兽（`Bond.destroyed`）：被宇宙旋风除外的话黑魔术师留在场上，被旋风破坏的话
一起送去墓地 -/
theorem puzzle300_rules :
    ((puzzle300 8000).run [.activate 1 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { hand := [reFusion], grave := [cyberTwinDragon] } {}).run
      [.activate 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup
        { hand := [mysticalSpaceTyphoon], monsters := [{ cyberTwinDragon.toMonster with id := 7 }],
          spellTraps := [{ faceUp reFusion with attached := some 7 }] } {}).run
      [.activate 0 (some (.spellTrap .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.banished.map (·.name))) = some (0, ["电子双生龙"]) ∧
    ((State.setup
        { hand := [cosmicCyclone, mysticalSpaceTyphoon], monsters := [{ darkMagician.toMonster with id := 7 }],
          spellTraps := [{ faceUp prematureBurial with attached := some 7 }] } {}).run
      [.activate 0 (some (.spellTrap .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.banished.map (·.name))) = some (1, ["过早的埋葬"]) ∧
    ((State.setup
        { hand := [cosmicCyclone, mysticalSpaceTyphoon], monsters := [{ darkMagician.toMonster with id := 7 }],
          spellTraps := [{ faceUp prematureBurial with attached := some 7 }] } {}).run
      [.activate 1 (some (.spellTrap .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.grave.map (·.name))) = some (0, ["过早的埋葬", "黑魔术师", "旋风"]) := by
  decide +kernel

/-! ## 残局 301：正统的血统与天使升降术

自己的魔法与陷阱区盖着正统的血统（永续陷阱：以自己墓地 1 只通常怪兽为对象，攻击表示特殊召唤；
那只怪兽离场时这张卡破坏）和天使升降术（一样，2 星以下的怪兽），墓地里有青眼白龙（通常怪兽，攻 3000）和
栗子球（1 星效果怪兽，攻 300）。对手场上什么也没有，基本分 3300。

正统的血统只能选青眼白龙，天使升降术只能选栗子球；两只都直接攻击。发动之后的卡放到魔法与陷阱区的最后，
所以第二张的编号也是 0。 -/

def puzzle301 (lp : Nat) : State :=
  State.setup { spellTraps := [birthright.toSet, gracefulRevival.toSet], grave := [blueEyesWhiteDragon, kuriboh] }
    { lp }

theorem puzzle301_line :
    (puzzle301 3300).isLethal [.activateSet 0 (some (.grave .mine 0)), .pass, .pass,
      .activateSet 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle301_wins : (puzzle301 3300).Wins := by decide +kernel

theorem puzzle301_lp3301 : ¬ (puzzle301 3301).Wins := by decide +kernel

/-- 正统的血统不能选栗子球，天使升降术不能选青眼白龙；正统的血统的怪兽回到手卡的话正统的血统也送去墓地
（`Bond.strict`），活死人的呼声留在场上 -/
theorem puzzle301_rules :
    ((puzzle301 8000).run [.activateSet 0 (some (.grave .mine 1))]).isSome = false ∧
    ((puzzle301 8000).run [.activateSet 1 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { spellTraps := [compulsoryEvacuationDevice.toSet] }
        { monsters := [{ blueEyesWhiteDragon.toMonster with id := 7 }],
          spellTraps := [{ faceUp birthright with attached := some 7 }] }).run
      [.activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.hand.map (·.name), s.opp.spellTraps.length, s.opp.grave.map (·.name))) =
      some (["青眼白龙"], 0, ["正统的血统"]) ∧
    ((State.setup { spellTraps := [compulsoryEvacuationDevice.toSet] }
        { monsters := [{ blueEyesWhiteDragon.toMonster with id := 7 }],
          spellTraps := [{ faceUp callOfTheHaunted with attached := some 7 }] }).run
      [.activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.hand.map (·.name), s.opp.spellTraps.length)) = some (["青眼白龙"], 1) := by
  decide

/-! ## 残局 302：奇迹之光临与化石岩之解放

自己的魔法与陷阱区盖着奇迹之光临（永续陷阱：以除外的 1 只自己的天使族怪兽为对象，特殊召唤；这张卡离场时
那只怪兽破坏）和化石岩之解放（一样，岩石族），除外状态有青眼白龙、破坏的石人（岩石族，攻 1500）和
女武神（天使族，攻 1800）。对手场上什么也没有，基本分 3300。

两张陷阱分别把女武神和破坏的石人特殊召唤，直接攻击：3300。青眼白龙哪张都选不了。一起连锁发动的话，
先结算的化石岩之解放把除外状态里排在前面的破坏的石人拿走，奇迹之光临的对象女武神的编号跟着变
（`State.banOut`），照样特殊召唤女武神。 -/

def puzzle302 (lp : Nat) : State :=
  State.setup { spellTraps := [miraculousDescent.toSet, releaseFromStone.toSet],
                banished := [blueEyesWhiteDragon, destroyerGolem, darkWitch] } { lp }

theorem puzzle302_line :
    (puzzle302 3300).isLethal [.activateSet 0 (some (.banished .mine 2)), .pass, .pass,
      .activateSet 0 (some (.banished .mine 1)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle302_wins : (puzzle302 3300).Wins := by decide +kernel

theorem puzzle302_lp3301 : ¬ (puzzle302 3301).Wins := by decide +kernel

/-- 奇迹之光临只能选天使族，化石岩之解放只能选岩石族；墓地的天使族、对手除外的天使族都不能选；两张连锁发动的话
两只怪兽都特殊召唤；奇迹之光临被破坏的话那只怪兽破坏送去墓地 -/
theorem puzzle302_rules :
    ((puzzle302 8000).run [.activateSet 0 (some (.banished .mine 0))]).isSome = false ∧
    ((puzzle302 8000).run [.activateSet 0 (some (.banished .mine 1))]).isSome = false ∧
    ((puzzle302 8000).run [.activateSet 1 (some (.banished .mine 2))]).isSome = false ∧
    ((State.setup { spellTraps := [miraculousDescent.toSet], grave := [darkWitch] } {}).run
      [.activateSet 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { spellTraps := [miraculousDescent.toSet] } { banished := [darkWitch] }).run
      [.activateSet 0 (some (.banished .opp 0))]).isSome = false ∧
    ((puzzle302 8000).run [.activateSet 0 (some (.banished .mine 2)), .pass,
      .activateSet 0 (some (.banished .mine 1)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.me.banished.map (·.name))) =
      some (["破坏的石人", "女武神"], ["青眼白龙"]) ∧
    ((State.setup { hand := [mysticalSpaceTyphoon] }
        { monsters := [{ darkWitch.toMonster with id := 7 }],
          spellTraps := [{ faceUp miraculousDescent with attached := some 7 }] }).run
      [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.grave.map (·.name))) = some (0, ["奇迹之光临", "女武神"]) := by
  decide +kernel

/-! ## 残局 303：异次元复活与暗次元之解放

自己手卡是异次元复活（装备魔法：丢弃 1 张手卡，以除外的 1 只自己怪兽为对象，攻击表示特殊召唤，装备这张卡；
这张卡离场时那只怪兽破坏）和栗子球，魔法与陷阱区盖着暗次元之解放（永续陷阱：以除外的 1 只自己的暗属性怪兽
为对象，特殊召唤；这张卡离场时那只怪兽破坏并除外），除外状态有青眼白龙（光属性，攻 3000）和黑魔术师
（暗属性，攻 2500）。对手场上什么也没有，基本分 5500。

丢弃栗子球发动异次元复活特殊召唤青眼白龙，暗次元之解放特殊召唤黑魔术师，直接攻击：5500。 -/

def puzzle303 (lp : Nat) : State :=
  State.setup { hand := [dDRDifferentDimensionReincarnation, kuriboh],
                spellTraps := [escapeFromTheDarkDimension.toSet],
                banished := [blueEyesWhiteDragon, darkMagician] } { lp }

theorem puzzle303_line :
    (puzzle303 5500).isLethal [.activate 0 (some (.banished .mine 0)) [0], .pass, .pass,
      .activateSet 0 (some (.banished .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle303_wins : (puzzle303 5500).Wins := by decide +kernel

theorem puzzle303_lp5501 : ¬ (puzzle303 5501).Wins := by decide +kernel

/-- 异次元复活攻击表示特殊召唤，装备在那只怪兽上；没有别的手卡丢弃的话不能发动；暗次元之解放不能选光属性的
青眼白龙；暗次元之解放被破坏的话黑魔术师破坏并除外；异次元复活被除外（不是被破坏）的话青眼白龙也破坏 -/
theorem puzzle303_rules :
    ((puzzle303 8000).run [.activate 0 (some (.banished .mine 0)) [0], .pass, .pass]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.pos)), s.me.grave.map (·.name),
        s.me.spellTraps.map (·.attached))) = some ([("青眼白龙", .attack)], ["栗子球"], [none, some 1]) ∧
    ((State.setup { hand := [dDRDifferentDimensionReincarnation], banished := [blueEyesWhiteDragon] } {}).run
      [.activate 0 (some (.banished .mine 0)) [0]]).isSome = false ∧
    ((puzzle303 8000).run [.activateSet 0 (some (.banished .mine 0))]).isSome = false ∧
    ((State.setup { hand := [mysticalSpaceTyphoon] }
        { monsters := [{ darkMagician.toMonster with id := 7 }],
          spellTraps := [{ faceUp escapeFromTheDarkDimension with attached := some 7 }] }).run
      [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.banished.map (·.name), s.opp.grave.map (·.name))) =
      some (0, ["黑魔术师"], ["暗次元之解放"]) ∧
    ((State.setup { hand := [cosmicCyclone] }
        { monsters := [{ blueEyesWhiteDragon.toMonster with id := 7 }],
          spellTraps := [{ faceUp dDRDifferentDimensionReincarnation with attached := some 7 }] }).run
      [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.banished.map (·.name), s.opp.grave.map (·.name))) =
      some (0, ["异次元复活"], ["青眼白龙"]) := by
  decide +kernel

/-! ## 残局 304：救援光与牙龙转生

自己手卡是救援光（通常魔法：支付 800 基本分，以除外的 1 只自己的光属性怪兽为对象，加入手卡），魔法与陷阱区
盖着牙龙转生（通常陷阱：以除外的 1 只自己的龙族怪兽为对象，加入手卡），除外状态有元素英雄 电光侠（光属性
战士族，攻 1600）、猎龙（暗属性龙族，攻 1700）和紫翠玉龙（光属性龙族，攻 2000）。对手场上什么也没有，
基本分 2000。

两张卡都能把紫翠玉龙加入手卡，通常召唤，直接攻击：2000。救援光选不了暗属性的猎龙，牙龙转生选不了战士族的
电光侠。 -/

def puzzle304 (lp : Nat) : State :=
  State.setup { hand := [lightOfRedemption], spellTraps := [dragoncarnation.toSet],
                banished := [elementalHEROSparkman, hunterDragon, alexandriteDragon] } { lp }

theorem puzzle304_line :
    (puzzle304 2000).isLethal [.activate 0 (some (.banished .mine 2)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle304_wins : (puzzle304 2000).Wins := by decide +kernel

theorem puzzle304_lp2001 : ¬ (puzzle304 2001).Wins := by decide +kernel

/-- 救援光只能选光属性，牙龙转生只能选龙族；救援光支付 800 基本分，选的怪兽加入手卡；墓地的怪兽、对手除外的
怪兽都不能选；两张卡连锁选同一只的话，后发动先结算的牙龙转生把它加入手卡，救援光什么也不做 -/
theorem puzzle304_rules :
    ((puzzle304 8000).run [.activate 0 (some (.banished .mine 1))]).isSome = false ∧
    ((puzzle304 8000).run [.activateSet 0 (some (.banished .mine 0))]).isSome = false ∧
    ((puzzle304 8000).run [.activate 0 (some (.banished .mine 0)), .pass, .pass]).map
      (fun s => (s.me.lp, s.me.hand.map (·.name), s.me.banished.map (·.name), s.me.grave.map (·.name))) =
      some (7200, ["元素英雄 电光侠"], ["猎龙", "紫翠玉龙"], ["救援光"]) ∧
    ((puzzle304 8000).run [.activateSet 0 (some (.banished .mine 1)), .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.banished.map (·.name))) =
      some (["救援光", "猎龙"], ["元素英雄 电光侠", "紫翠玉龙"]) ∧
    ((State.setup { hand := [lightOfRedemption], grave := [alexandriteDragon] } {}).run
      [.activate 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { hand := [lightOfRedemption] } { banished := [alexandriteDragon] }).run
      [.activate 0 (some (.banished .opp 0))]).isSome = false ∧
    ((puzzle304 8000).run [.activate 0 (some (.banished .mine 2)), .pass,
      .activateSet 0 (some (.banished .mine 2)), .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.banished.map (·.name))) =
      some (["紫翠玉龙"], ["元素英雄 电光侠", "猎龙"]) := by
  decide +kernel

/-! ## 残局 305：混沌之种

自己场上有魔法剑士 尼奥（光属性，攻 1700）和恶魔龙（暗属性，攻 1500），手卡是混沌之种（通常魔法：自己场上
有光属性和暗属性怪兽的场合，以除外的 1 只自己的光属性或暗属性的战士族怪兽为对象，加入手卡；1 回合只能发动
1 张），除外状态有圣骑士 阿托利斯（光属性战士族，攻 1800）、猎龙（暗属性龙族，攻 1700）和魔键铳士-克莱维斯
（暗属性战士族，攻 1900）。对手场上什么也没有，基本分 5100。

混沌之种把克莱维斯加入手卡，通常召唤，三只直接攻击：5100。选阿托利斯只有 5000，猎龙不是战士族，选不了。 -/

def puzzle305 (lp : Nat) : State :=
  State.setup { monsters := [neoTheMagicSwordsman.toMonster, koumoriDragon.toMonster], hand := [chaosSeed],
                banished := [nobleKnightArtorigus, hunterDragon, clavkiysTheMagikeySkyblaster] } { lp }

theorem puzzle305_line :
    (puzzle305 5100).isLethal [.activate 0 (some (.banished .mine 2)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle305_wins : (puzzle305 5100).Wins := by decide +kernel

theorem puzzle305_lp5101 : ¬ (puzzle305 5101).Wins := by decide +kernel

/-- 混沌之种不能选龙族的猎龙；自己场上没有暗属性怪兽、暗属性怪兽里侧表示、暗属性怪兽在对手场上的话都不能
发动；1 回合只能发动 1 张；选阿托利斯的话阿托利斯加入手卡 -/
theorem puzzle305_rules :
    ((puzzle305 8000).run [.activate 0 (some (.banished .mine 1))]).isSome = false ∧
    ((State.setup { monsters := [neoTheMagicSwordsman.toMonster], hand := [chaosSeed],
                    banished := [clavkiysTheMagikeySkyblaster] } {}).run
      [.activate 0 (some (.banished .mine 0))]).isSome = false ∧
    ((State.setup { monsters := [neoTheMagicSwordsman.toMonster, koumoriDragon.toMonster .faceDown],
                    hand := [chaosSeed], banished := [clavkiysTheMagikeySkyblaster] } {}).run
      [.activate 0 (some (.banished .mine 0))]).isSome = false ∧
    ((State.setup { monsters := [neoTheMagicSwordsman.toMonster], hand := [chaosSeed],
                    banished := [clavkiysTheMagikeySkyblaster] } { monsters := [koumoriDragon.toMonster] }).run
      [.activate 0 (some (.banished .mine 0))]).isSome = false ∧
    ((State.setup { monsters := [neoTheMagicSwordsman.toMonster, koumoriDragon.toMonster],
                    hand := [chaosSeed, chaosSeed],
                    banished := [nobleKnightArtorigus, clavkiysTheMagikeySkyblaster] } {}).run
      [.activate 0 (some (.banished .mine 0)), .pass, .pass, .activate 0 (some (.banished .mine 0))]).isSome = false ∧
    ((puzzle305 8000).run [.activate 0 (some (.banished .mine 0)), .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.banished.map (·.name))) =
      some (["圣骑士 阿托利斯"], ["猎龙", "魔键铳士-克莱维斯"]) := by
  decide +kernel

/-! ## 残局 306：紧急物体显形与超越天翔

自己的魔法与陷阱区盖着紧急物体显形（通常陷阱：以自己墓地或除外状态的 1 只 5 星以下的念动力族怪兽为对象，
特殊召唤）和超越天翔（通常陷阱：以双方墓地或除外状态的 1 只恐龙族怪兽为对象，在自己场上特殊召唤；1 回合
只能发动 1 张）。自己墓地有被星杯所选中者（念动力族 3 星，攻 1600）和巨噬者X（恐龙族，攻 2000），除外状态
有PSY骨架驱动者（念动力族 6 星，攻 2500）和机界骑士 亚伯拉姆（念动力族 4 星，攻 2000）；对手墓地有冰霜腕龙
（恐龙族，攻 2600）和机界骑士 亚伯拉姆，除外状态有绝对的王者-大盗掠龙（恐龙族，攻 2000），基本分 4600。

紧急物体显形特殊召唤除外的亚伯拉姆，超越天翔特殊召唤对手墓地的冰霜腕龙，直接攻击：4600。PSY骨架驱动者是
6 星，紧急物体显形选不了；对手墓地的亚伯拉姆也选不了（只能选自己的）。 -/

def puzzle306 (lp : Nat) : State :=
  State.setup { spellTraps := [emergencyApport.toSet, supersoaring.toSet],
                grave := [chosenByTheWorldChalice, megalosmasherX],
                banished := [pSYFrameDriver, mekkKnightAvram] }
    { grave := [frostosaurus, mekkKnightAvram], banished := [absoluteKingMegaplunder], lp }

theorem puzzle306_line :
    (puzzle306 4600).isLethal [.activateSet 0 (some (.banished .mine 1)), .pass, .pass,
      .activateSet 0 (some (.grave .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle306_wins : (puzzle306 4600).Wins := by decide +kernel

theorem puzzle306_lp4601 : ¬ (puzzle306 4601).Wins := by decide +kernel

/-- 紧急物体显形不能选 6 星的PSY骨架驱动者、对手墓地的亚伯拉姆和恐龙族的巨噬者X，超越天翔不能选念动力族；
紧急物体显形从墓地特殊召唤也是攻击表示，卡送去墓地；超越天翔把对手除外的恐龙族特殊召唤到自己场上；两张卡
分别从墓地和除外状态特殊召唤 -/
theorem puzzle306_rules :
    ((puzzle306 8000).run [.activateSet 0 (some (.banished .mine 0))]).isSome = false ∧
    ((puzzle306 8000).run [.activateSet 0 (some (.grave .opp 1))]).isSome = false ∧
    ((puzzle306 8000).run [.activateSet 0 (some (.grave .mine 1))]).isSome = false ∧
    ((puzzle306 8000).run [.activateSet 1 (some (.banished .mine 1))]).isSome = false ∧
    ((puzzle306 8000).run [.activateSet 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.pos)), s.me.grave.map (·.name))) =
      some ([("被星杯所选中者", .attack)], ["巨噬者X", "紧急物体显形"]) ∧
    ((puzzle306 8000).run [.activateSet 1 (some (.banished .opp 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.foreign)), s.opp.banished.length)) =
      some ([("绝对的王者-大盗掠龙", true)], 0) ∧
    ((puzzle306 8000).run [.activateSet 1 (some (.grave .mine 1)), .pass, .pass,
      .activateSet 0 (some (.banished .mine 1)), .pass, .pass]).isSome = true := by
  decide +kernel

/-! ## 残局 307：盾碎与电子化体操员

自己场上有电子化体操员（攻 800。1 回合 1 次，丢弃 1 张手卡，以对手场上 1 只攻击表示怪兽为对象，破坏它），
手卡是盾碎（通常魔法：以场上 1 只守备表示怪兽为对象，破坏它）和宝贝龙。对手场上有守备表示的迷宫壁（守 3000）
和攻击表示的青眼白龙（攻 3000），基本分 800。

盾碎破坏迷宫壁，电子化体操员丢弃宝贝龙破坏青眼白龙，直接攻击：800。盾碎选不了攻击表示的青眼白龙，电子化体操员
选不了守备表示的迷宫壁；丢弃盾碎破坏青眼白龙的话迷宫壁还在。 -/

def puzzle307 (lp : Nat) : State :=
  State.setup { monsters := [cyberGymnast.toMonster], hand := [shieldCrush, babyDragon] }
    { lp, monsters := [labyrinthWall.toMonster .defense, blueEyesWhiteDragon.toMonster] }

/-- 盾碎以迷宫壁为对象，电子化体操员丢弃宝贝龙（这时是第 0 张手卡）以青眼白龙（这时是对手的第 0 只怪兽）为对象 -/
theorem puzzle307_line :
    (puzzle307 800).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass,
      .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle307_wins : (puzzle307 800).Wins := by decide +kernel

theorem puzzle307_lp801 : ¬ (puzzle307 801).Wins := by decide +kernel

/-- 盾碎不能以攻击表示的怪兽为对象，里侧守备表示的、自己的守备表示怪兽可以；电子化体操员不能以守备表示的怪兽、
自己的怪兽为对象，1 回合只能用 1 次，没有手卡不能发动；结算之前重力解除把对象变成了攻击表示（守备表示）的话
不破坏，月之书把它变成里侧守备表示的话还是破坏 -/
theorem puzzle307_rules :
    ((puzzle307 8000).run [.activate 0 (some (.monster .opp 1))]).isSome = false ∧
    ((puzzle307 8000).run [.ignite 0 [1] (some (.monster .opp 0))]).isSome = false ∧
    ((puzzle307 8000).run [.ignite 0 [1] (some (.monster .mine 0))]).isSome = false ∧
    ((puzzle307 8000).run [.ignite 0 [1] (some (.monster .opp 1)), .pass, .pass]).map
      (fun s => (s.opp.monsters.map (·.name), s.me.grave.map (·.name), s.me.hand.map (·.name))) =
      some (["迷宫壁"], ["宝贝龙"], ["盾碎"]) ∧
    ((puzzle307 8000).run [.ignite 0 [1] (some (.monster .opp 1)), .pass, .pass,
      .ignite 0 [0] (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [cyberGymnast.toMonster] } { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.ignite 0 [] (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { hand := [shieldCrush] } { monsters := [labyrinthWall.toMonster .faceDown] }).run
      [.activate 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.grave.map (·.name))) = some (0, ["迷宫壁"]) ∧
    ((State.setup { hand := [shieldCrush], monsters := [labyrinthWall.toMonster .defense] } {}).run
      [.activate 0 (some (.monster .mine 0)), .pass, .pass]).map (fun s => s.me.grave.map (·.name)) =
      some ["迷宫壁", "盾碎"] ∧
    ((State.setup { hand := [shieldCrush] }
        { monsters := [labyrinthWall.toMonster .defense], spellTraps := [zeroGravity.toSet] }).run
      [.activate 0 (some (.monster .opp 0)), .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.opp.monsters.map (fun m => (m.name, m.pos)), s.me.grave.map (·.name))) =
      some ([("迷宫壁", .attack)], ["盾碎"]) ∧
    ((State.setup { monsters := [cyberGymnast.toMonster], hand := [babyDragon] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [zeroGravity.toSet] }).run
      [.ignite 0 [0] (some (.monster .opp 0)), .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.opp.monsters.map (fun m => (m.name, m.pos)), s.me.grave.map (·.name))) =
      some ([("青眼白龙", .defense)], ["宝贝龙"]) ∧
    ((State.setup { hand := [shieldCrush] }
        { monsters := [labyrinthWall.toMonster .defense], spellTraps := [bookOfMoon.toSet] }).run
      [.activate 0 (some (.monster .opp 0)), .activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.opp.grave.map (·.name))) = some (0, ["月之书", "迷宫壁"]) := by
  decide +kernel

/-! ## 残局 308：融合体驱除装置与银河风暴

自己场上有黑魔术师（攻 2500），魔法与陷阱区盖着融合体驱除装置（通常陷阱：破坏场上 1 只表侧表示的融合怪兽），
手卡是银河风暴（速攻魔法：以场上 1 只没有超量素材的超量怪兽为对象，破坏它）。对手场上有青眼究极龙（融合怪兽，
攻 4500）和觉醒的勇士 魔蜥义豪（超量怪兽，攻 2950，没有超量素材），基本分 2500。

融合体驱除装置破坏青眼究极龙，银河风暴破坏魔蜥义豪，直接攻击：2500。两张卡都只能破坏自己那一种怪兽。 -/

def puzzle308 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [galaxyStorm], spellTraps := [antiFusionDevice.toSet] }
    { lp, monsters := [blueEyesUltimateDragon.toMonster, gagagigoTheRisen.toMonster] }

/-- 融合体驱除装置以青眼究极龙为对象，银河风暴以魔蜥义豪（这时是对手的第 0 只怪兽）为对象 -/
theorem puzzle308_line :
    (puzzle308 2500).isLethal [.activateSet 0 (some (.monster .opp 0)), .pass, .pass,
      .activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle308_wins : (puzzle308 2500).Wins := by decide +kernel

theorem puzzle308_lp2501 : ¬ (puzzle308 2501).Wins := by decide +kernel

/-- 融合体驱除装置不能选超量怪兽、里侧表示的融合怪兽，银河风暴不能选融合怪兽、有超量素材的超量怪兽；自己的
融合怪兽也可以破坏；结算之前月之书把对象变成里侧表示的话不破坏 -/
theorem puzzle308_rules :
    ((puzzle308 8000).run [.activateSet 0 (some (.monster .opp 1))]).isSome = false ∧
    ((puzzle308 8000).run [.activate 0 (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { spellTraps := [antiFusionDevice.toSet] }
        { monsters := [blueEyesUltimateDragon.toMonster .faceDown] }).run
      [.activateSet 0 (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { hand := [galaxyStorm] }
        { monsters := [{ gagagigoTheRisen.toMonster with xyzMats := [(gagagigo, false)] }] }).run
      [.activate 0 (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { spellTraps := [antiFusionDevice.toSet], monsters := [blueEyesUltimateDragon.toMonster] } {}).run
      [.activateSet 0 (some (.monster .mine 0)), .pass, .pass]).map (fun s => s.me.grave.map (·.name)) =
      some ["青眼究极龙", "融合体驱除装置"] ∧
    ((State.setup { spellTraps := [antiFusionDevice.toSet] }
        { monsters := [blueEyesUltimateDragon.toMonster], spellTraps := [bookOfMoon.toSet] }).run
      [.activateSet 0 (some (.monster .opp 0)), .activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.map (fun m => (m.name, m.pos)), s.me.grave.map (·.name))) =
      some ([("青眼究极龙", .faceDown)], ["融合体驱除装置"]) ∧
    ((State.setup { hand := [galaxyStorm] }
        { monsters := [gagagigoTheRisen.toMonster], spellTraps := [bookOfMoon.toSet] }).run
      [.activate 0 (some (.monster .opp 0)), .activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.map (fun m => (m.name, m.pos)), s.me.grave.map (·.name))) =
      some ([("觉醒的勇士 魔蜥义豪", .faceDown)], ["银河风暴"]) := by
  decide +kernel

/-! ## 残局 309：白衣忍者与仪式降临封印之书

自己场上有上一回合盖放的白衣忍者（攻 1500。反转：以场上 1 只守备表示怪兽为对象，破坏它）和黑魔术师
（攻 2500），魔法与陷阱区盖着仪式降临封印之书（通常陷阱：破坏场上 1 只表侧表示的仪式怪兽）。对手场上有攻击
表示的混沌战士（仪式怪兽，攻 3000）和守备表示的青眼白龙（通常怪兽，守 2500），基本分 4000。

反转召唤白衣忍者，它的效果破坏守备表示的青眼白龙，仪式降临封印之书破坏混沌战士，两只怪兽直接攻击：4000。白衣
忍者的效果选不了攻击表示的混沌战士，仪式降临封印之书选不了通常怪兽的青眼白龙；反转召唤的白衣忍者是攻击表示，
也选不了自己。守备表示的不用通常怪兽的混沌战士：它没有密码，差分测试按卡名把它摆成仪式怪兽的混沌战士。 -/

def puzzle309 (lp : Nat) : State :=
  State.setup { monsters := [whiteNinja.toMonster .faceDown, darkMagician.toMonster],
                spellTraps := [ritualSealing.toSet] }
    { lp, monsters := [blackLusterSoldier5405694.toMonster, blueEyesWhiteDragon.toMonster .defense] }

theorem puzzle309_line :
    (puzzle309 4000).isLethal [.changePosition 0, .trigger 0 (some (.monster .opp 1)), .pass, .pass,
      .activateSet 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle309_wins : (puzzle309 4000).Wins := by decide +kernel

theorem puzzle309_lp4001 : ¬ (puzzle309 4001).Wins := by decide +kernel

/-- 白衣忍者的效果不能以攻击表示的怪兽为对象，是必发效果（有守备表示的怪兽的话一定要发动）；场上没有守备表示
的怪兽的话不发动（ygopro 的脚本这时也发动，只是没有对象，什么也不做）；仪式降临封印之书不能选通常怪兽、
融合怪兽 -/
theorem puzzle309_rules :
    ((puzzle309 8000).run [.changePosition 0, .trigger 0 (some (.monster .opp 0))]).isSome = false ∧
    ((puzzle309 8000).run [.changePosition 0, .trigger 0 (some (.monster .mine 0))]).isSome = false ∧
    ((puzzle309 8000).run [.changePosition 0, .pass]).isSome = false ∧
    ((State.setup { monsters := [whiteNinja.toMonster .faceDown] } { monsters := [babyDragon.toMonster] }).run
      [.changePosition 0, .pass]).map (fun s => (s.opp.monsters.length, s.pending.length)) = some (1, 0) ∧
    ((puzzle309 8000).run [.activateSet 0 (some (.monster .opp 1))]).isSome = false ∧
    ((State.setup { spellTraps := [ritualSealing.toSet] } { monsters := [blueEyesUltimateDragon.toMonster] }).run
      [.activateSet 0 (some (.monster .opp 0))]).isSome = false := by
  decide +kernel

/-! ## 残局 310：魂之解放与掘墓的食尸鬼

自己场上有黄金人工生命体（攻 1500，除外的自己的卡每有 1 张上升 300），手卡是魂之解放（通常魔法：以双方的墓地的卡
合计最多 5 张为对象，除外）和掘墓的食尸鬼（通常魔法：以对方墓地最多 2 只怪兽为对象，除外），墓地里有月之书。对手
场上有影之食尸鬼（攻 1600，自己墓地的怪兽每有 1 只上升 100），墓地里有黑魔术师和青眼白龙，基本分 500。

先用掘墓的食尸鬼除外对手的两只怪兽（影之食尸鬼 1600），它自己去了墓地，再用魂之解放把它和月之书一起除外（黄金人工
生命体 2100）：500。先用魂之解放把三张都除外的话，掘墓的食尸鬼没有对象了，黄金人工生命体只有 1800：200。 -/

def puzzle310 (lp : Nat) : State :=
  State.setup { monsters := [goldenHomunculus.toMonster], hand := [soulRelease, gravediggerGhoul],
                grave := [bookOfMoon] }
    { lp, monsters := [shadowGhoul.toMonster], grave := [darkMagician, blueEyesWhiteDragon] }

/-- 掘墓的食尸鬼以对方墓地的两只怪兽为对象，魂之解放以自己墓地的月之书和掘墓的食尸鬼为对象 -/
theorem puzzle310_line :
    (puzzle310 500).isLethal [.activate 1 (some (.graves [] [0, 1])), .pass, .pass,
      .activate 0 (some (.graves [0, 1] [])), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle310_wins : (puzzle310 500).Wins := by decide +kernel

theorem puzzle310_lp501 : ¬ (puzzle310 501).Wins := by decide +kernel

/-- 魂之解放可以同时选双方墓地的卡（魔法、陷阱也可以），最多 5 张，至少 1 张；对象按编号从小到大写（反过来
是同样的选法，只留一种）；掘墓的食尸鬼不能选自己墓地的怪兽、对方墓地的魔法，最多 2 只，对方墓地没有怪兽的话不能
发动；对手连锁活死人的呼声把其中一只特殊召唤的话，只除外剩下的 -/
theorem puzzle310_rules :
    ((puzzle310 8000).run [.activate 0 (some (.graves [0] [0, 1])), .pass, .pass]).map
      (fun s => (s.me.banished.map (·.name), s.opp.banished.map (·.name), s.me.grave.map (·.name),
        s.opp.grave.length)) =
      some (["月之书"], ["黑魔术师", "青眼白龙"], ["魂之解放"], 0) ∧
    ((puzzle310 8000).run [.activate 0 (some (.graves [0] [1])), .pass, .pass]).map
      (fun s => (s.me.banished.map (·.name), s.opp.banished.map (·.name), s.opp.grave.map (·.name))) =
      some (["月之书"], ["青眼白龙"], ["黑魔术师"]) ∧
    ((puzzle310 8000).run [.activate 0 (some (.graves [] []))]).isSome = false ∧
    ((puzzle310 8000).run [.activate 1 (some (.graves [] [1, 0]))]).isSome = false ∧
    ((puzzle310 8000).run [.activate 1 (some (.graves [0] [0]))]).isSome = false ∧
    ((State.setup { hand := [soulRelease], grave := [babyDragon, darkMagician, bookOfMoon] }
        { grave := [zeroGravity, petitAngel, cyberDragon] }).run
      [.activate 0 (some (.graves [0, 1, 2] [0, 1, 2]))]).isSome = false ∧
    ((State.setup { hand := [soulRelease], grave := [babyDragon, darkMagician, bookOfMoon] }
        { grave := [zeroGravity, petitAngel, cyberDragon] }).run
      [.activate 0 (some (.graves [0, 2] [0, 1, 2])), .pass, .pass]).map
      (fun s => (s.me.grave.map (·.name), s.me.banished.map (·.name), s.opp.banished.map (·.name))) =
      some (["黑魔术师", "魂之解放"], ["宝贝龙", "月之书"], ["重力解除", "小天使", "电子龙"]) ∧
    ((State.setup { hand := [gravediggerGhoul] } { grave := [babyDragon, petitAngel, cyberDragon] }).run
      [.activate 0 (some (.graves [] [0, 1, 2]))]).isSome = false ∧
    ((State.setup { hand := [gravediggerGhoul], grave := [babyDragon] } { grave := [bookOfMoon] }).run
      [.activate 0 (some (.graves [] [0]))]).isSome = false ∧
    ((State.setup { hand := [gravediggerGhoul], grave := [babyDragon] } { grave := [bookOfMoon] }).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [gravediggerGhoul] }
        { grave := [babyDragon, petitAngel, cyberDragon], spellTraps := [callOfTheHaunted.toSet] }).run
      [.activate 0 (some (.graves [] [0, 2])), .activateSet 0 (some (.grave .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.map (·.name), s.opp.banished.map (·.name), s.opp.grave.map (·.name))) =
      some (["宝贝龙"], ["电子龙"], ["小天使"]) := by
  decide +kernel

/-! ## 残局 311：夜尽巫师与失落

自己场上有正义盟军 灯眼怪（攻 2400，对方墓地的光属性怪兽每有 1 只上升 200），盖着活死人的呼声，墓地里有夜尽巫师
（攻 1300。特殊召唤成功时，可以以对方墓地最多 2 张卡为对象，除外）。对手场上有影之食尸鬼（攻 1600，自己墓地的怪兽
每有 1 只上升 100），墓地里有青眼白龙（光属性）、黑魔术师和宝贝龙，基本分 2200。

活死人的呼声特殊召唤夜尽巫师，除外黑魔术师和宝贝龙，留下青眼白龙：灯眼怪 2600，影之食尸鬼 1700，战斗伤害 900，
夜尽巫师再直接攻击 1300。除外青眼白龙的话灯眼怪少 200，影之食尸鬼只少 100。 -/

def puzzle311 (lp : Nat) : State :=
  State.setup { monsters := [allyOfJusticeLightGazer.toMonster], spellTraps := [callOfTheHaunted.toSet],
                grave := [nightsEndSorcerer] }
    { lp, monsters := [shadowGhoul.toMonster], grave := [blueEyesWhiteDragon, darkMagician, babyDragon] }

theorem puzzle311_line :
    (puzzle311 2200).isLethal [.activateSet 0 (some (.grave .mine 0)), .pass, .pass,
      .trigger 0 (some (.graves [] [1, 2])), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle311_wins : (puzzle311 2200).Wins := by decide +kernel

theorem puzzle311_lp2201 : ¬ (puzzle311 2201).Wins := by decide +kernel

/-- 夜尽巫师的效果可以不发动，最多 2 张，不能选自己墓地的卡，对方墓地没有卡的话不能发动，从手卡通常召唤的话不诱发；
活死人的呼声连锁别的卡发动的话错过时点；失落（通常陷阱：以对方墓地 1 张卡为对象，除外）只能选 1 张，不能选自己
墓地的卡 -/
theorem puzzle311_rules :
    ((puzzle311 8000).run [.activateSet 0 (some (.grave .mine 0)), .pass, .pass, .pass]).map
      (fun s => (s.pending.length, s.opp.grave.length, s.me.monsters.map (·.name))) =
      some (0, 3, ["正义盟军 灯眼怪", "夜尽巫师"]) ∧
    ((puzzle311 8000).run [.activateSet 0 (some (.grave .mine 0)), .pass, .pass,
      .trigger 0 (some (.graves [] [0, 1, 2]))]).isSome = false ∧
    ((puzzle311 8000).run [.activateSet 0 (some (.grave .mine 0)), .pass, .pass,
      .trigger 0 (some (.graves [] [0])), .pass, .pass]).map
      (fun s => (s.opp.banished.map (·.name), s.opp.grave.map (·.name))) =
      some (["青眼白龙"], ["黑魔术师", "宝贝龙"]) ∧
    ((State.setup { spellTraps := [callOfTheHaunted.toSet], grave := [nightsEndSorcerer, babyDragon] } {}).run
      [.activateSet 0 (some (.grave .mine 0)), .pass, .pass, .pass]).map
      (fun s => (s.pending.length, s.me.monsters.map (·.name))) = some (0, ["夜尽巫师"]) ∧
    ((State.setup { spellTraps := [callOfTheHaunted.toSet], grave := [nightsEndSorcerer, babyDragon] }
        { grave := [darkMagician] }).run
      [.activateSet 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 (some (.graves [0] [0]))]).isSome = false ∧
    ((State.setup { hand := [nightsEndSorcerer] } { grave := [darkMagician] }).run
      [.summon 0 [], .trigger 0 (some (.graves [] [0]))]).isSome = false ∧
    ((State.setup { hand := [soulRelease], spellTraps := [callOfTheHaunted.toSet], grave := [nightsEndSorcerer] }
        { grave := [darkMagician, babyDragon] }).run
      [.activate 0 (some (.graves [] [0])), .pass, .activateSet 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.pending.length, s.me.monsters.map (·.name), s.opp.banished.map (·.name))) =
      some (0, ["夜尽巫师"], ["黑魔术师"]) ∧
    ((State.setup { spellTraps := [disappear.toSet], grave := [babyDragon] }
        { grave := [darkMagician, bookOfMoon] }).run
      [.activateSet 0 (some (.grave .opp 1)), .pass, .pass]).map
      (fun s => (s.opp.grave.map (·.name), s.opp.banished.map (·.name), s.me.grave.map (·.name))) =
      some (["黑魔术师"], ["月之书"], ["宝贝龙", "失落"]) ∧
    ((State.setup { spellTraps := [disappear.toSet], grave := [babyDragon] }
        { grave := [darkMagician, bookOfMoon] }).run
      [.activateSet 0 (some (.grave .mine 0))]).isSome = false := by
  decide +kernel

/-! ## 残局 312：正义盟军 周期解读虫

自己场上有黑魔术师（攻 2500），手卡是正义盟军 周期解读虫（自己·对方回合，把这张卡从手卡丢弃，以对方墓地最多 2 只
光属性怪兽为对象，除外）。对手场上有影之食尸鬼（攻 1600，自己墓地的怪兽每有 1 只上升 100），盖着活死人的呼声，
墓地里有青眼白龙和电子龙（都是光属性），基本分 900。

丢弃周期解读虫除外青眼白龙和电子龙，影之食尸鬼变回 1600：900。对手连锁活死人的呼声把青眼白龙特殊召唤的话，还在
墓地里的电子龙照样除外，影之食尸鬼还是 1600，黑魔术师不管青眼白龙，攻击影之食尸鬼。 -/

def puzzle312 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [allyOfJusticeCycleReader] }
    { lp, monsters := [shadowGhoul.toMonster], spellTraps := [callOfTheHaunted.toSet],
          grave := [blueEyesWhiteDragon, cyberDragon] }

/-- 对手连锁活死人的呼声特殊召唤青眼白龙，周期解读虫除外电子龙，黑魔术师攻击影之食尸鬼 -/
theorem puzzle312_line :
    (puzzle312 900).isLethal [.activate 0 (some (.graves [] [0, 1])), .activateSet 0 (some (.grave .opp 0)),
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle312_wins : (puzzle312 900).Wins := by decide +kernel

theorem puzzle312_lp901 : ¬ (puzzle312 901).Wins := by decide +kernel

/-- 周期解读虫不能选光属性以外的怪兽、魔法，对方墓地没有光属性怪兽的话不能发动；对手也可以丢弃它：连锁死者苏生
除外它的对象的话，死者苏生什么都不做；魔弹-舞动之针在自己场上没有「魔弹」怪兽的话不能发动 -/
theorem puzzle312_rules :
    ((State.setup { hand := [allyOfJusticeCycleReader] } { grave := [darkMagician, petitAngel, bookOfMoon] }).run
      [.activate 0 (some (.graves [] [0, 1]))]).isSome = false ∧
    ((State.setup { hand := [allyOfJusticeCycleReader] } { grave := [darkMagician, petitAngel, bookOfMoon] }).run
      [.activate 0 (some (.graves [] [1])), .pass, .pass]).map
      (fun s => (s.opp.banished.map (·.name), s.opp.grave.map (·.name), s.me.grave.map (·.name))) =
      some (["小天使"], ["黑魔术师", "月之书"], ["正义盟军 周期解读虫"]) ∧
    ((State.setup { hand := [allyOfJusticeCycleReader], grave := [petitAngel] } { grave := [darkMagician] }).run
      [.activate 0 (some (.graves [] [0]))]).isSome = false ∧
    ((State.setup { hand := [monsterReborn], grave := [petitAngel, blueEyesWhiteDragon, babyDragon] }
        { hand := [allyOfJusticeCycleReader] }).run
      [.activate 0 (some (.grave .mine 1)), .activate 0 (some (.graves [0, 1] [])), .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.banished.map (·.name), s.me.grave.map (·.name),
        s.opp.grave.map (·.name))) =
      some (0, ["小天使", "青眼白龙"], ["宝贝龙", "死者苏生"], ["正义盟军 周期解读虫"]) ∧
    ((State.setup { hand := [monsterReborn], grave := [petitAngel, blueEyesWhiteDragon, babyDragon] }
        { hand := [allyOfJusticeCycleReader] }).run
      [.activate 0 (some (.grave .mine 2)), .activate 0 (some (.graves [0, 1] [])), .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.me.banished.map (·.name))) =
      some (["宝贝龙"], ["小天使", "青眼白龙"]) ∧
    ((State.setup { spellTraps := [magicalMusketDancingNeedle.toSet], monsters := [babyDragon.toMonster],
                    grave := [petitAngel] } { grave := [darkMagician] }).run
      [.activateSet 0 (some (.graves [0] [0]))]).isSome = false := by
  decide +kernel

/-- 魔弹-舞动之针：自己场上有「魔弹」怪兽的话，双方的墓地合计最多 3 张（模型里还没有「魔弹」怪兽，这里给宝贝龙加上
这个系列；差分测试按卡名摆卡，所以不放在残局 312 的定理里） -/
theorem dancingNeedle_banishes :
    let s := State.setup { spellTraps := [magicalMusketDancingNeedle.toSet],
                           monsters := [{ babyDragon with series := ["Magical Musket"] }.toMonster],
                           grave := [petitAngel, bookOfMoon] } { grave := [darkMagician, cyberDragon] }
    (s.run [.activateSet 0 (some (.graves [0, 1] [1])), .pass, .pass]).map
      (fun s => (s.me.banished.map (·.name), s.opp.banished.map (·.name), s.opp.grave.map (·.name))) =
      some (["小天使", "月之书"], ["电子龙"], ["黑魔术师"]) ∧
    (s.run [.activateSet 0 (some (.graves [0, 1] [0, 1]))]).isSome = false := by
  decide +kernel

/-! ## 残局 313：超量爆发

自己场上有手甲射手（6 阶超量怪兽，攻 2400），手卡是超量爆发（通常魔法：自己场上有 6 阶以上的超量怪兽存在的场合才能
发动，对方场上盖放的卡全部破坏）。对手场上有一只里侧守备表示的怪兽，盖着神圣防护罩 -反射镜力- 和月之书，基本分 2400。

发动超量爆发，盖放的怪兽和陷阱一起破坏，手甲射手直接攻击 2400。对手连锁月之书把手甲射手盖放也没有用：「自己场上
有……」的条件只在发动时看，效果照样处理，之后手甲射手反转召唤再攻击。 -/

def puzzle313 (lp : Nat) : State :=
  State.setup { monsters := [gauntletLauncher.toMonster], hand := [xyzBurst] }
    { lp, monsters := [giantSoldierOfStone.toMonster .faceDown], spellTraps := [mirrorForce.toSet, bookOfMoon.toSet] }

/-- 对手连锁月之书把手甲射手盖放，超量爆发照样处理，手甲射手反转召唤，直接攻击 -/
theorem puzzle313_line :
    (puzzle313 2400).isLethal [.activate 0 none, .activateSet 1 (some (.monster .mine 0)), .pass, .pass,
      .changePosition 0, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle313_wins : (puzzle313 2400).Wins := by decide +kernel

theorem puzzle313_lp2401 : ¬ (puzzle313 2401).Wins := by decide +kernel

/-- 自己场上只有有等级的怪兽（7 星的黑魔术师）的话超量爆发不能发动，对方场上没有盖放的卡也不能；对方表侧表示的卡、自己
盖放的卡留下。扰乱三角飓风！！（通常魔法：自己场上有「扰乱·绿」「扰乱·黄」「扰乱·黑」存在的场合才能发动，对方场上
的卡全部破坏）破坏对方表侧表示、盖放的全部的卡，三只里有一只是里侧表示的话不能发动，发动之后再盖放一只没有关系；
黑·爆·裂·破·魔·导只有黑魔术师、没有黑魔术少女的话不能发动 -/
theorem puzzle313_rules :
    ((State.setup { monsters := [darkMagician.toMonster], hand := [xyzBurst] }
        { spellTraps := [mirrorForce.toSet] }).run [.activate 0 none]).isSome = false ∧
    ((State.setup { monsters := [gauntletLauncher.toMonster], hand := [xyzBurst], spellTraps := [mirrorForce.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [messengerOfPeace.toFaceUp] }).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { monsters := [gauntletLauncher.toMonster], hand := [xyzBurst], spellTraps := [mirrorForce.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster, babyDragon.toMonster .faceDown],
          spellTraps := [messengerOfPeace.toFaceUp, mirrorForce.toSet] }).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.spellTraps.length, s.opp.monsters.map (·.name), s.opp.spellTraps.map (·.card.name))) =
      some (1, ["青眼白龙"], ["和平使者"]) ∧
    ((State.setup { monsters := [ojamaGreen.toMonster, ojamaYellow.toMonster, ojamaBlack.toMonster],
                    hand := [ojamaDeltaHurricane], spellTraps := [mirrorForce.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster],
          spellTraps := [messengerOfPeace.toFaceUp, mirrorForce.toSet] }).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.spellTraps.length, s.opp.monsters.length, s.opp.spellTraps.length)) =
      some (3, 1, 0, 0) ∧
    ((State.setup { monsters := [ojamaGreen.toMonster, ojamaYellow.toMonster, ojamaBlack.toMonster],
                    hand := [ojamaDeltaHurricane] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [bookOfMoon.toSet] }).run
      [.activate 0 none, .activateSet 0 (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.faceUp), s.opp.monsters.length)) = some ([false, true, true], 0) ∧
    ((State.setup { monsters := [ojamaGreen.toMonster, ojamaYellow.toMonster, ojamaBlack.toMonster .faceDown],
                    hand := [ojamaDeltaHurricane] } { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster], hand := [darkBurningMagic] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run [.activate 0 none]).isSome = false := by
  decide +kernel

/-! ## 残局 314：朱罗纪冲击

自己场上有暗黑三角怪鸟龙（恐龙族，攻 2400），盖着朱罗纪冲击（通常陷阱：自己场上有攻击力 2500 以上的恐龙族怪兽存在的
场合才能发动，场上的卡全部破坏），手卡是侏罗纪世界（场地魔法：恐龙族怪兽的攻击力·守备力上升 300）和巨噬者X
（攻 2000）。对手场上有青眼白龙，盖着神圣防护罩 -反射镜力- 和炸裂装甲，基本分 2000。

先发动侏罗纪世界，暗黑三角怪鸟龙的攻击力变成 2700，朱罗纪冲击就能发动了（看的是现在的攻击力）；把场上的卡全部破坏
之后再召唤巨噬者X，直接攻击 2000。先召唤巨噬者X 的话，它会一起被破坏。 -/

def puzzle314 (lp : Nat) : State :=
  State.setup { monsters := [darkDriceratops.toMonster], hand := [jurassicWorld, megalosmasherX],
                spellTraps := [jurracImpact.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet, sakuretsuArmor.toSet] }

theorem puzzle314_line :
    (puzzle314 2000).isLethal [.activate 0 none, .pass, .pass, .activateSet 0 none, .pass, .pass, .summon 0 [],
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle314_wins : (puzzle314 2000).Wins := by decide +kernel

theorem puzzle314_lp2001 : ¬ (puzzle314 2001).Wins := by decide +kernel

/-- 暗黑三角怪鸟龙只有 2400 的时候不能发动；冰霜腕龙（攻 2600）可以，被对方的暗之咒缚下降 700 之后不可以，对方的冰霜腕龙
不算；发动之后对手连锁旋风破坏侏罗纪世界也没有用。最终战争（通常魔法：丢弃 5 张手卡发动，场上的卡全部破坏）另外要有
5 张手卡，里侧表示的怪兽、盖放的卡、表侧表示的永续魔法也都破坏，场上没有别的卡的话不能发动 -/
theorem puzzle314_rules :
    ((puzzle314 8000).run [.activateSet 0 none]).isSome = false ∧
    ((State.setup { monsters := [frostosaurus.toMonster], spellTraps := [jurracImpact.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run [.activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length)) = some (0, 0) ∧
    ((State.setup { monsters := [frostosaurus.toMonster], spellTraps := [jurracImpact.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster],
          spellTraps := [{ shadowSpell.toFaceUp with attached := some 0 }] }).run
      [.activateSet 0 none]).isSome = false ∧
    ((State.setup { spellTraps := [jurracImpact.toSet] } { monsters := [frostosaurus.toMonster] }).run
      [.activateSet 0 none]).isSome = false ∧
    ((State.setup { monsters := [darkDriceratops.toMonster],
                    spellTraps := [jurracImpact.toSet, jurassicWorld.toFaceUp] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] }).run
      [.activateSet 0 none, .activateSet 0 (some (.spellTrap .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.grave.map (·.name), s.opp.monsters.length)) =
      some (0, ["侏罗纪世界", "暗黑三角怪鸟龙", "朱罗纪冲击"], 0) ∧
    ((State.setup { monsters := [darkMagician.toMonster],
                    hand := [finalDestiny, babyDragon, babyDragon, petitAngel, petitAngel] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run [.activate 0 none [0, 1, 2, 3]]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster .faceDown], spellTraps := [mirrorForce.toSet],
                    hand := [finalDestiny, babyDragon, babyDragon, petitAngel, petitAngel, bookOfMoon] }
        { monsters := [blueEyesWhiteDragon.toMonster],
          spellTraps := [messengerOfPeace.toFaceUp, mirrorForce.toSet] }).run
      [.activate 0 none [0, 1, 2, 3, 4], .pass, .pass]).map
      (fun s => (s.me.monsters.length + s.me.spellTraps.length + s.me.hand.length,
        s.opp.monsters.length + s.opp.spellTraps.length)) = some (0, 0) ∧
    ((State.setup { hand := [finalDestiny, babyDragon, babyDragon, petitAngel, petitAngel, bookOfMoon] } {}).run
      [.activate 0 none [0, 1, 2, 3, 4]]).isSome = false := by
  decide +kernel

/-! ## 残局 315：魔力净化与局部性飓风

自己场上有黑魔术师（攻 2500），盖着魔力净化（通常陷阱：丢弃 1 张手卡发动，场上表侧表示的永续魔法卡全部破坏），手卡是
局部性飓风（通常魔法：场上盖放的魔法·陷阱卡全部回到手卡）和宝贝龙。对手场上有和平使者（攻击力 1500 以上的怪兽不能
攻击），盖着神圣防护罩 -反射镜力-，基本分 2500。

先丢弃宝贝龙发动魔力净化破坏和平使者，再用局部性飓风把神圣防护罩送回手卡，黑魔术师直接攻击。先发动局部性飓风的话，
自己盖放的魔力净化也回到手卡，这回合再盖放也不能发动了。 -/

def puzzle315 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [heyTrunade, babyDragon],
                spellTraps := [spellPurification.toSet] }
    { lp, spellTraps := [messengerOfPeace.toFaceUp, mirrorForce.toSet] }

theorem puzzle315_line :
    (puzzle315 2500).isLethal [.activateSet 0 none [1], .pass, .pass, .activate 0 none, .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle315_wins : (puzzle315 2500).Wins := by decide +kernel

theorem puzzle315_lp2501 : ¬ (puzzle315 2501).Wins := by decide +kernel

/-- 局部性飓风把双方盖放的魔法·陷阱卡都送回手卡，表侧表示的留下，场上没有别的盖放的魔法·陷阱卡的话不能发动；魔力净化不
破坏装备魔法、场地魔法和盖放的永续魔法。邪气退散（速攻魔法：丢弃 1 张手卡发动，场上表侧表示的永续陷阱卡全部破坏）
也破坏自己的活死人的呼声，那只怪兽一起被破坏；武装解除（通常陷阱：场上的装备卡全部破坏）连盖放的装备魔法也破坏；
狮鹫的羽毛扫（通常魔法：自己场上的魔法·陷阱卡全部破坏，回复破坏的张数 × 500 基本分）只有它自己的话不能发动 -/
theorem puzzle315_rules :
    ((puzzle315 8000).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.opp.hand.map (·.name), s.opp.spellTraps.map (·.card.name))) =
      some (["宝贝龙", "魔力净化"], ["神圣防护罩 -反射镜力-"], ["和平使者"]) ∧
    ((State.setup { monsters := [darkMagician.toMonster], hand := [babyDragon],
                    spellTraps := [spellPurification.toSet, { bookOfSecretArts.toFaceUp with attached := some 0 },
                      jurassicWorld.toFaceUp] } { spellTraps := [messengerOfPeace.toSet] }).run
      [.activateSet 0 none [0]]).isSome = false ∧
    ((State.setup { hand := [heyTrunade] } { spellTraps := [messengerOfPeace.toFaceUp] }).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { spellTraps := [heyTrunade.toSet] } { spellTraps := [messengerOfPeace.toFaceUp] }).run
      [.activateSet 0 none]).isSome = false ∧
    ((State.setup { spellTraps := [heyTrunade.toSet, insectBarrier.toFaceUp, bookOfMoon.toSet] }
        { spellTraps := [mirrorForce.toSet, gravityBind.toFaceUp] }).run [.activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.spellTraps.map (·.card.name), s.me.hand.map (·.name), s.opp.spellTraps.map (·.card.name),
        s.opp.hand.map (·.name))) = some (["除虫网"], ["月之书"], ["超重力网"], ["神圣防护罩 -反射镜力-"]) ∧
    ((State.setup { monsters := [darkMagician.toMonster], hand := [maliceDispersion, babyDragon],
                    spellTraps := [{ callOfTheHaunted.toFaceUp with attached := some 0 }, mirrorForce.toSet] }
        { spellTraps := [gravityBind.toFaceUp, gravityBind.toSet, messengerOfPeace.toFaceUp] }).run
      [.activate 0 none [0], .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.spellTraps.map (·.card.name), s.opp.spellTraps.map
        fun c => (c.card.name, c.faceUp))) =
      some (0, ["神圣防护罩 -反射镜力-"], [("超重力网", false), ("和平使者", true)]) ∧
    ((State.setup { monsters := [darkMagician.toMonster],
                    spellTraps := [disarmament.toSet, { bookOfSecretArts.toFaceUp with attached := some 0 }] }
        { spellTraps := [beastFangs.toSet, messengerOfPeace.toFaceUp] }).run [.activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.spellTraps.length, s.opp.spellTraps.map (·.card.name))) = some (0, ["和平使者"]) ∧
    ((State.setup { hand := [gryphonsFeatherDuster], spellTraps := [insectBarrier.toFaceUp, mirrorForce.toSet] }
        { spellTraps := [mirrorForce.toSet] }).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.spellTraps.length, s.me.lp, s.opp.spellTraps.length)) = some (0, 9000, 1) ∧
    ((State.setup { spellTraps := [gryphonsFeatherDuster.toSet] } { spellTraps := [mirrorForce.toSet] }).run
      [.activateSet 0 none]).isSome = false := by
  decide +kernel

/-! ## 残局 316：光子翼龙

自己场上有电子龙和宝贝龙，手卡是光子翼龙（7 星，攻 2500：通常召唤、反转召唤成功时，对方场上盖放的卡全部破坏）和电子化
女主角（6 星，攻 2300：上级召唤成功时，场上表侧表示的魔法卡全部破坏）。对手场上有一只里侧守备表示的怪兽，盖着神圣
防护罩 -反射镜力-，基本分 2500。

解放两只怪兽召唤光子翼龙，对方盖放的怪兽和陷阱一起破坏，直接攻击 2500。 -/

def puzzle316 (lp : Nat) : State :=
  State.setup { monsters := [cyberDragon.toMonster, babyDragon.toMonster], hand := [photonWyvern, cyberPrima] }
    { lp, monsters := [giantSoldierOfStone.toMonster .faceDown], spellTraps := [mirrorForce.toSet] }

theorem puzzle316_line :
    (puzzle316 2500).isLethal [.summon 0 [0, 1], .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle316_wins : (puzzle316 2500).Wins := by decide +kernel

theorem puzzle316_lp2501 : ¬ (puzzle316 2501).Wins := by decide +kernel

/-- 光子翼龙是必发效果，不能不发动；盖放的食人虫被效果破坏，反转效果不发动；对方表侧表示的卡、自己盖放的卡留下。
电子化女主角破坏双方表侧表示的魔法卡，灵摆区的卡也当作魔法卡（表侧表示加入额外卡组），陷阱卡和盖放的卡留下；用死者
苏生特殊召唤的话不诱发 -/
theorem puzzle316_rules :
    ((State.setup { monsters := [cyberDragon.toMonster, babyDragon.toMonster], hand := [photonWyvern],
                    spellTraps := [bookOfMoon.toSet] }
        { monsters := [manEaterBug.toMonster .faceDown, blueEyesWhiteDragon.toMonster],
          spellTraps := [messengerOfPeace.toFaceUp, mirrorForce.toSet] }).run
      [.summon 0 [0, 1], .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.spellTraps.length, s.opp.monsters.map (·.name),
        s.opp.spellTraps.map (·.card.name), s.pending.length)) = some (1, 1, ["青眼白龙"], ["和平使者"], 0) ∧
    ((puzzle316 8000).run [.summon 0 [0, 1], .pass]).isSome = false ∧
    ((State.setup { monsters := [babyDragon.toMonster], hand := [cyberPrima],
                    spellTraps := [insectBarrier.toFaceUp, bookOfMoon.toSet, gravityBind.toFaceUp,
                      flashKnight.toFaceUp] }
        { spellTraps := [jurassicWorld.toFaceUp, gravityBind.toFaceUp, bookOfMoon.toSet] }).run
      [.summon 0 [0], .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.spellTraps.map (·.card.name), s.me.extraUp.length, s.opp.spellTraps.map (·.card.name))) =
      some (["月之书", "超重力网"], 1, ["超重力网", "月之书"]) ∧
    ((State.setup { hand := [monsterReborn], grave := [cyberPrima] } { spellTraps := [messengerOfPeace.toFaceUp] }).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.pending.length, s.opp.spellTraps.length)) = some (1, 0, 1) := by
  decide +kernel

/-! ## 残局 317：基冈提斯

自己场上有黑魔术师（攻 2500），被对方的六芒星之咒缚贴着，不能攻击；手卡是基冈提斯（攻 1900：不能通常召唤，从自己墓地
除外 1 只地属性怪兽才能特殊召唤；被战斗破坏送去墓地时，场上的魔法·陷阱卡全部破坏），墓地里有岩石巨兵（地属性）。
对手场上有暗黑骑士 盖亚（攻 2300），基本分 200。

特殊召唤基冈提斯，攻击比它强的暗黑骑士 盖亚：自己受到 400 的战斗伤害，基冈提斯被破坏，六芒星之咒缚跟着破坏，黑魔术师
又能攻击了，打掉盖亚，造成 200。 -/

def puzzle317 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [gigantes], grave := [giantSoldierOfStone] }
    { lp, monsters := [gaiaTheFierceKnight.toMonster],
          spellTraps := [{ spellbindingCircle.toFaceUp with attached := some 0 }] }

theorem puzzle317_line :
    (puzzle317 200).isLethal [.proc 0 false [0], .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0),
      .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] =
      true := by
  decide +kernel

theorem puzzle317_wins : (puzzle317 200).Wins := by decide +kernel

theorem puzzle317_lp201 : ¬ (puzzle317 201).Wins := by decide +kernel

/-- 基冈提斯不能通常召唤，墓地里没有地属性怪兽的话不能特殊召唤；被战斗破坏时双方的魔法·陷阱卡都破坏，盖放的也破坏；
被效果破坏（炸裂装甲）的话不诱发 -/
theorem puzzle317_rules :
    ((puzzle317 8000).run [.summon 0 []]).isSome = false ∧
    ((State.setup { hand := [gigantes], grave := [darkMagician] } {}).run [.proc 0 false [0]]).isSome = false ∧
    ((State.setup { monsters := [gigantes.toMonster], spellTraps := [mirrorForce.toSet, bookOfMoon.toSet] }
        { monsters := [gaiaTheFierceKnight.toMonster], spellTraps := [jurassicWorld.toFaceUp] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.spellTraps.length, s.opp.spellTraps.length, s.me.lp)) =
      some (0, 0, 0, 7600) ∧
    ((State.setup { monsters := [gigantes.toMonster] }
        { monsters := [gaiaTheFierceKnight.toMonster], spellTraps := [sakuretsuArmor.toSet, bookOfMoon.toSet] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateSet 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.pending.length, s.opp.spellTraps.map (·.card.name))) =
      some (0, 0, ["月之书"]) := by
  decide +kernel

/-! ## 残局 318：宝石骑士·紫晶

自己场上有宝石骑士·紫晶（攻 1950 的融合怪兽：从场上送去墓地时，场上盖放的魔法·陷阱卡全部回到手卡），手卡是暗黑三角
怪鸟龙（6 星，攻 2400）。对手盖着神圣防护罩 -反射镜力- 和炸裂装甲，基本分 2400。

解放紫晶召唤暗黑三角怪鸟龙，对手盖放的两张陷阱都回到手卡，直接攻击 2400。 -/

def puzzle318 (lp : Nat) : State :=
  State.setup { monsters := [gemKnightAmethyst.toMonster], hand := [darkDriceratops] }
    { lp, spellTraps := [mirrorForce.toSet, sakuretsuArmor.toSet] }

theorem puzzle318_line :
    (puzzle318 2400).isLethal [.summon 0 [0], .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle318_wins : (puzzle318 2400).Wins := by decide +kernel

theorem puzzle318_lp2401 : ¬ (puzzle318 2401).Wins := by decide +kernel

/-- 紫晶的效果把双方盖放的魔法·陷阱卡都送回手卡，表侧表示的留下；被神圣防护罩破坏也诱发，剩下的炸裂装甲回到手卡。
宝石骑士·光棱晶（1 回合 1 次：从手卡把 1 张「宝石骑士」卡送去墓地，以场上 1 张表侧表示的卡为对象，破坏）不能送别的卡、
不能选盖放的卡；抹杀之圣刻印（通常陷阱：解放 1 只「圣刻」怪兽，以对方场上 1 张卡为对象，除外）只能解放「圣刻」怪兽；
解放埋伏爆发（通常陷阱：解放 1 只「霍普」怪兽，对方场上盖放的魔法·陷阱卡全部破坏）没有「霍普」怪兽的话不能发动 -/
theorem puzzle318_rules :
    ((State.setup { monsters := [gemKnightAmethyst.toMonster], hand := [darkDriceratops],
                    spellTraps := [bookOfMoon.toSet, insectBarrier.toFaceUp] }
        { spellTraps := [mirrorForce.toSet, gravityBind.toFaceUp] }).run
      [.summon 0 [0], .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.spellTraps.map (·.card.name), s.me.hand.map (·.name), s.opp.spellTraps.map (·.card.name),
        s.opp.hand.map (·.name))) = some (["除虫网"], ["月之书"], ["超重力网"], ["神圣防护罩 -反射镜力-"]) ∧
    ((State.setup { monsters := [gemKnightAmethyst.toMonster] }
        { spellTraps := [mirrorForce.toSet, sakuretsuArmor.toSet] }).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass, .pass, .trigger 0 none, .pass,
        .pass]).map (fun s => (s.me.monsters.length, s.opp.spellTraps.length, s.opp.hand.map (·.name))) =
      some (0, 0, ["炸裂装甲"]) ∧
    ((State.setup { monsters := [gemKnightPrismaura.toMonster], hand := [babyDragon, gemKnightGarnet] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }).run
      [.ignite 0 [1] (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.opp.monsters.length, s.opp.spellTraps.length)) =
      some (["宝贝龙"], 0, 1) ∧
    ((State.setup { monsters := [gemKnightPrismaura.toMonster], hand := [babyDragon, gemKnightGarnet] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }).run
      [.ignite 0 [1] (some (.spellTrap .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [gemKnightPrismaura.toMonster], hand := [babyDragon, gemKnightGarnet] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }).run
      [.ignite 0 [0] (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster, hieraticSealOfTheSunDragonOverlord.toMonster],
                    spellTraps := [hieraticSealOfBanishment.toSet] } { spellTraps := [mirrorForce.toSet] }).run
      [.activateSet 0 (some (.spellTrap .opp 0)) [1], .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.banished.map (·.name))) =
      some (["黑魔术师"], ["神圣防护罩 -反射镜力-"]) ∧
    ((State.setup { monsters := [darkMagician.toMonster, hieraticSealOfTheSunDragonOverlord.toMonster],
                    spellTraps := [hieraticSealOfBanishment.toSet] } { spellTraps := [mirrorForce.toSet] }).run
      [.activateSet 0 (some (.spellTrap .opp 0)) [0]]).isSome = false ∧
    ((State.setup { monsters := [darkMagician.toMonster], spellTraps := [releaseReverseBurst.toSet] }
        { spellTraps := [mirrorForce.toSet] }).run [.activateSet 0 none [0]]).isSome = false := by
  decide +kernel

/-! ## 残局 319：简易融合

手卡是简易融合（通常魔法：支付 1000 基本分，从额外卡组特殊召唤 1 只 5 星以下的融合怪兽，这个效果特殊召唤的怪兽不能
攻击）和雷帝 扎博尔格（5 星，攻 2400；上级召唤成功时破坏场上 1 只怪兽）。额外卡组有炎之剑士（攻 1800）和重装机甲
装甲车龙。对手场上有青眼白龙，基本分 2400。

简易融合不用融合素材，特殊召唤出来的怪兽不能攻击，但能作为上级召唤的祭品：解放它召唤雷帝 扎博尔格，破坏青眼白龙，
直接攻击 2400。 -/

def puzzle319 (lp : Nat) : State :=
  State.setup { hand := [instantFusion, zaborgTheThunderMonarch], extra := [flameSwordsman, panzerDragon] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle319_line :
    (puzzle319 2400).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] [] false)), .summon 0 [0],
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by
  decide +kernel

theorem puzzle319_wins : (puzzle319 2400).Wins := by decide +kernel

theorem puzzle319_lp2401 : ¬ (puzzle319 2401).Wins := by decide +kernel

/-- 简易融合出来的怪兽有「不能攻击」的限制，不能宣言攻击；同名的卡 1 回合只能发动 1 张；额外卡组没有 5 星以下的融合怪兽
（或者自己的基本分不足 1000）就不能发动。那只怪兽进墓地之后用死者苏生特殊召唤，是新的一只，可以攻击。简素融合
（6 星以下、没有效果的融合怪兽）不能选重装机甲 装甲车龙（它有效果）。冒牌英雄（从手卡特殊召唤 1 只「元素英雄」怪兽，
不能攻击）、牲祭人偶（解放 1 只怪兽，从手卡特殊召唤 1 只可以通常召唤的 7 星怪兽，不能攻击）也是同样的限制 -/
theorem puzzle319_rules :
    ((puzzle319 8000).run [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] [] false)), .toBattle, .pass,
      .pass]).map (fun s => (s.me.lp, s.me.monsters.map (·.name), s.me.grave.length)) =
      some (7000, ["炎之剑士"], 1) ∧
    ((puzzle319 8000).run [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] [] false)), .toBattle, .pass,
      .pass, .attack 0 (some 0)]).isSome = false ∧
    ((State.setup { hand := [instantFusion, instantFusion], extra := [barox, barox] } {}).run
      [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] [] true)), .activate 0 none]).isSome = false ∧
    ((State.setup { hand := [instantFusion], extra := [cyberTwinDragon] } {}).run [.activate 0 none]).isSome = false ∧
    ((State.setup { lp := 900, hand := [instantFusion], extra := [barox] } {}).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [instantFusion, zaborgTheThunderMonarch, monsterReborn], extra := [barox] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] [] false)), .summon 0 [0],
        .trigger 0 (some (.monster .opp 0)), .pass, .pass, .activate 0 (some (.grave .mine 1)), .pass, .pass,
        .toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.lp)) = some (["雷帝 扎博尔格", "巴洛克斯"], 6620) ∧
    ((State.setup { hand := [readyFusion], extra := [panzerDragon] } {}).run [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [readyFusion], extra := [panzerDragon, flameSwordsman] } {}).run
      [.activate 0 none, .pass, .pass, .choose (some (.fusion 1 [] [] true))]).map
      (fun s => (s.me.lp, s.me.monsters.map (fun m => (m.name, m.pos == .defense)))) =
      some (7000, [("炎之剑士", true)]) ∧
    ((State.setup { hand := [fakeHero, elementalHERONeos, elementalHEROBladedge] } {}).run
      [.activate 0 none, .pass, .pass, .choose (some (.hand 0 false)), .toBattle, .pass, .pass,
        .attack 0 none]).isSome = false ∧
    ((State.setup { monsters := [babyDragon.toMonster], hand := [tributeDoll, elementalHERONeos, darkMagician] }
        {}).run [.activate 0 none [0], .pass, .pass, .choose (some (.hand 1 false))]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.limit == .noAttack)), s.me.grave.map (·.name))) =
      some ([("黑魔术师", true)], ["宝贝龙", "牲祭人偶"]) := by
  decide +kernel

/-! ## 残局 320：沉默的死者

手卡是沉默的死者（通常魔法：以自己墓地 1 只通常怪兽为对象，守备表示特殊召唤，这个效果特殊召唤的怪兽不能攻击）、月之书
和太阳之书（通常魔法：里侧守备表示的怪兽变成表侧攻击表示）。墓地有青眼白龙（攻 3000）和黑魔术师，对手场上没有卡，
基本分 3000。

用沉默的死者特殊召唤青眼白龙，它不能攻击；用月之书变成里侧守备表示，「不能攻击」就没有了，再用太阳之书变成表侧攻击
表示，直接攻击 3000。 -/

def puzzle320 (lp : Nat) : State :=
  State.setup { hand := [silentDoom, bookOfMoon, bookOfTaiyou], grave := [blueEyesWhiteDragon, darkMagician] } { lp }

theorem puzzle320_line :
    (puzzle320 3000).isLethal [.activate 0 (some (.grave .mine 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle320_wins : (puzzle320 3000).Wins := by decide +kernel

theorem puzzle320_lp3001 : ¬ (puzzle320 3001).Wins := by decide +kernel

/-- 沉默的死者只能选自己墓地的通常怪兽，守备表示特殊召唤，这回合不能改变表示形式。钢铁呼唤（自己场上有机械族怪兽存在的
场合，以自己墓地 1 只 4 星以下的机械族怪兽为对象特殊召唤，效果无效）没有「不能攻击」的限制：加农炮兵能攻击，解放电子龙
发动效果也可以，但结算时没有伤害。龙岚还归（通常陷阱：以自己除外状态的 1 只怪兽为对象特殊召唤）、电气看守（通常陷阱：以自己墓地 1 只 4 星以下的
「电气」怪兽为对象特殊召唤）出来的怪兽也能攻击 -/
theorem puzzle320_rules :
    ((puzzle320 8000).run [.activate 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.pos == .defense, m.limit == .noAttack)),
        s.me.grave.map (·.name))) = some ([("青眼白龙", true, true)], ["黑魔术师", "沉默的死者"]) ∧
    ((puzzle320 8000).run [.activate 0 (some (.grave .mine 0)), .pass, .pass, .changePosition 0]).isSome = false ∧
    ((State.setup { hand := [silentDoom], grave := [cyberDragon] } {}).run
      [.activate 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { hand := [silentDoom], grave := [babyDragon] } { grave := [darkMagician] }).run
      [.activate 0 (some (.grave .opp 0))]).isSome = false ∧
    ((State.setup { hand := [ironCall], grave := [cannonSoldier] } {}).run
      [.activate 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { monsters := [cyberDragon.toMonster], hand := [ironCall], grave := [cannonSoldier] } {}).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 1 none, .pass, .pass,
        .pass, .pass]).map (fun s => (s.me.monsters.map (·.name), s.opp.lp)) =
      some (["电子龙", "加农炮兵"], 6600) ∧
    ((State.setup { monsters := [cyberDragon.toMonster], hand := [ironCall], grave := [cannonSoldier] } {}).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass, .ignite 1 [0] none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.lp)) = some (["加农炮兵"], 8000) ∧
    ((State.setup { spellTraps := [stormDragonsReturn.toSet], banished := [darkMagician] } {}).run
      [.activateSet 0 (some (.banished .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
        .pass, .pass]).map (fun s => (s.me.monsters.map (·.name), s.me.banished.length, s.opp.lp)) =
      some (["黑魔术师"], 0, 5500) ∧
    ((State.setup { spellTraps := [wattkeeper.toSet], grave := [wattcobra, wattaildragon] } {}).run
      [.activateSet 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.me.grave.map (·.name))) =
      some (["电气眼镜王蛇"], ["电气尾龙", "电气看守"]) ∧
    ((State.setup { spellTraps := [wattkeeper.toSet], grave := [wattcobra, wattaildragon] } {}).run
      [.activateSet 0 (some (.grave .mine 1))]).isSome = false := by
  decide +kernel

/-! ## 残局 321：电子革命

自己场上有电子龙（攻 2100），盖着电子革命（通常陷阱：解放自己场上 1 只「电子龙」才能发动，从额外卡组特殊召唤 1 只以
「电子龙」怪兽为融合素材的融合怪兽，这个效果特殊召唤的怪兽这回合不能直接攻击）。额外卡组有电子双生龙（攻 2800，
可以攻击 2 次）和电子终结龙（攻 4000，贯穿）。对手场上有攻击表示的圣精灵（攻 800）和守备表示的小天使（守 900），
基本分 4400。

电子龙先攻击圣精灵 1300，战斗阶段中解放它发动电子革命，特殊召唤电子终结龙，攻击守备表示的小天使，贯穿 3100，合计
4400。电子双生龙没有贯穿，也不能直接攻击。 -/

def puzzle321 (lp : Nat) : State :=
  State.setup { monsters := [cyberDragon.toMonster], spellTraps := [cyberneticRevolution.toSet],
                extra := [cyberTwinDragon, cyberEndDragon] }
    { lp, monsters := [mysticalElf.toMonster, petitAngel.toMonster .defense] }

theorem puzzle321_line :
    (puzzle321 4400).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .activateSet 0 none [0], .pass, .pass, .choose (some (.fusion 1 [] [] false)), .attack 0 (some 0), .pass, .pass,
      .pass, .pass] = true := by
  decide +kernel

theorem puzzle321_wins : (puzzle321 4400).Wins := by decide +kernel

theorem puzzle321_lp4401 : ¬ (puzzle321 4401).Wins := by decide +kernel

/-- 电子双生龙可以攻击 2 次，破坏对方的 2 只怪兽之后没有攻击完的话也不能直接攻击；对方场上没有怪兽的话不能攻击。只能
解放「电子龙」，额外卡组没有以「电子龙」为素材的融合怪兽就不能发动 -/
theorem puzzle321_rules :
    ((puzzle321 8000).run [.activateSet 0 none [0], .pass, .pass, .choose (some (.fusion 0 [] [] false)), .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass]).map (fun s => (s.me.monsters.map (·.name), s.me.grave.map (·.name), s.opp.monsters.length, s.opp.lp)) =
      some (["电子双生龙"], ["电子龙", "电子革命"], 0, 6000) ∧
    ((State.setup { monsters := [cyberDragon.toMonster], spellTraps := [cyberneticRevolution.toSet],
                    extra := [cyberTwinDragon] } { monsters := [petitAngel.toMonster] }).run
      [.activateSet 0 none [0], .pass, .pass, .choose (some (.fusion 0 [] [] false)), .toBattle, .pass, .pass,
        .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 0 none]).isSome = false ∧
    ((State.setup { monsters := [cyberDragon.toMonster], spellTraps := [cyberneticRevolution.toSet],
                    extra := [cyberTwinDragon] } {}).run
      [.activateSet 0 none [0], .pass, .pass, .choose (some (.fusion 0 [] [] false)), .toBattle, .pass, .pass,
        .attack 0 none]).isSome = false ∧
    ((State.setup { monsters := [babyDragon.toMonster], spellTraps := [cyberneticRevolution.toSet],
                    extra := [cyberTwinDragon] } {}).run [.activateSet 0 none [0]]).isSome = false ∧
    ((State.setup { monsters := [cyberDragon.toMonster], spellTraps := [cyberneticRevolution.toSet],
                    extra := [barox] } {}).run [.activateSet 0 none [0]]).isSome = false := by
  decide +kernel

/-! ## 残局 322：限定解除

自己场上有弹射龟（攻 1000；1 回合 1 次，解放 1 只怪兽，给对方那只怪兽攻击力一半的伤害），手卡是限定解除（通常魔法：
支付 1000 基本分，从手卡无视召唤条件特殊召唤 1 只仪式怪兽，这个效果特殊召唤的怪兽不能攻击）和两只仪式怪兽：
黑混沌之魔术师（攻 2800）、混沌战士（攻 3000）。对手场上没有卡，基本分 2500。

特殊召唤混沌战士，弹射龟直接攻击 1000，再解放混沌战士造成 1500 伤害，合计 2500。 -/

def puzzle322 (lp : Nat) : State :=
  State.setup { monsters := [catapultTurtle.toMonster],
                hand := [ritualForegone, magicianOfBlackChaos, blackLusterSoldier5405694] } { lp }

theorem puzzle322_line :
    (puzzle322 2500).isLethal [.activate 0 none, .pass, .pass, .choose (some (.hand 1 false)), .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .toMain2, .ignite 0 [1] none, .pass, .pass] = true := by
  decide +kernel

theorem puzzle322_wins : (puzzle322 2500).Wins := by decide +kernel

theorem puzzle322_lp2501 : ¬ (puzzle322 2501).Wins := by decide +kernel

/-- 混沌战士不能攻击；这样特殊召唤不是仪式召唤，之后进墓地，死者苏生不能特殊召唤它。手卡没有仪式怪兽就不能发动，同名的卡
1 回合只能发动 1 张 -/
theorem puzzle322_rules :
    ((puzzle322 8000).run [.activate 0 none, .pass, .pass, .choose (some (.hand 1 false)), .toBattle, .pass, .pass,
      .attack 1 none]).isSome = false ∧
    ((puzzle322 8000).run [.activate 0 none, .pass, .pass, .choose (some (.hand 1 false)), .ignite 0 [1] none, .pass,
      .pass]).map (fun s => (s.me.lp, s.me.monsters.map (·.name), s.me.grave.map (·.name), s.opp.lp)) =
      some (7000, ["弹射龟"], ["限定解除", "混沌战士"], 6500) ∧
    ((State.setup { monsters := [catapultTurtle.toMonster],
                    hand := [ritualForegone, monsterReborn, blackLusterSoldier5405694] } {}).run
      [.activate 0 none, .pass, .pass, .choose (some (.hand 1 false)), .ignite 0 [1] none, .pass, .pass,
        .activate 0 (some (.grave .mine 1))]).isSome = false ∧
    ((State.setup { hand := [ritualForegone, darkMagician] } {}).run [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [ritualForegone, ritualForegone, magicianOfBlackChaos, blackLusterSoldier5405694] }
        {}).run [.activate 0 none, .pass, .pass, .choose (some (.hand 1 false)), .activate 0 none]).isSome = false := by
  decide +kernel

/-! ## 残局 323：铠龙-武装龙-

自己场上有铠龙-武装龙-（攻 1900；战斗破坏怪兽时，可以从手卡·卡组特殊召唤 1 只「铠龙-武装龙-」以外的 5 星以下的
龙族·风属性怪兽，那只怪兽这回合不能直接攻击），手卡是长枪龙（攻 1900，贯穿）和鹦鹉龙（攻 2000）。对手场上有攻击表示的
小天使（攻 600）和守备表示的宝贝龙（守 700），基本分 3300。

召唤长枪龙，铠龙攻击守备表示的宝贝龙，战斗破坏后从手卡特殊召唤鹦鹉龙；鹦鹉龙不能直接攻击，就攻击小天使 1400，长枪龙
直接攻击 1900，合计 3300。 -/

def puzzle323 (lp : Nat) : State :=
  State.setup { monsters := [armedDragonTheArmoredDragon.toMonster], hand := [spearDragon, parrotDragon] }
    { lp, monsters := [petitAngel.toMonster, babyDragon.toMonster .defense] }

theorem puzzle323_line :
    (puzzle323 3300).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass,
      .pass, .pass, .trigger 0 none, .pass, .pass, .choose (some (.hand 0 false)), .attack 2 (some 0), .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle323_wins : (puzzle323 3300).Wins := by decide +kernel

theorem puzzle323_lp3301 : ¬ (puzzle323 3301).Wins := by decide +kernel

/-- 鹦鹉龙可以攻击怪兽，对方场上没有怪兽的话也不能直接攻击。小翼龙被效果破坏送去墓地的场合，从卡组特殊召唤 1 只 4 星
以上的恐龙族怪兽，那只怪兽不能攻击。外星菊石（1 星调整；召唤成功时可以以自己墓地 1 只 4 星以下的「外星」怪兽为对象
特殊召唤）没有限制，特殊召唤出来的外星人士兵可以马上攻击，也可以一起同调召唤。失X-剑士 招来者去除 1 个素材，从卡组
守备表示特殊召唤 1 只 4 星的战士族·兽战士族·地属性怪兽 -/
theorem puzzle323_rules :
    ((puzzle323 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none,
      .pass, .pass, .choose (some (.hand 1 false)), .attack 1 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.limit == .noDirect)), s.opp.monsters.length, s.opp.lp)) =
      some ([("铠龙-武装龙-", false), ("鹦鹉龙", true)], 0, 6700) ∧
    ((State.setup { monsters := [armedDragonTheArmoredDragon.toMonster], hand := [parrotDragon] }
        { monsters := [petitAngel.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
        .choose (some (.hand 0 false)), .attack 1 none]).isSome = false ∧
    ((State.setup { monsters := [petiteranodon.toMonster], hand := [darkHole], deck := [megalosmasherX, petitAngel] }
        { monsters := [petitAngel.toMonster] }).run
      [.activate 0 none, .pass, .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.limit == .noAttack)), s.me.grave.map (·.name))) =
      some ([("巨噬者X", true)], ["小翼龙", "黑洞"]) ∧
    ((State.setup { hand := [alienAmmonite], grave := [alienShocktrooper], extra := [scarredWarrior] } {}).run
      [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 1 none, .pass,
        .pass, .pass, .pass]).map (fun s => (s.me.monsters.map (·.name), s.opp.lp)) =
      some (["外星菊石", "外星人士兵"], 6100) ∧
    ((State.setup { hand := [alienAmmonite], grave := [alienShocktrooper], extra := [scarredWarrior] } {}).run
      [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass, .extraSummon 0 [0, 1] false]).map
      (fun s => (s.me.monsters.map (·.name), s.me.grave.length)) = some (["伤痕战士"], 2) ∧
    ((State.setup { monsters := [{ mXSaberInvoker.toMonster with
                                   xyzMats := [(babyDragon, false), (lizardSoldier, false)] }],
                    deck := [axeRaider, babyDragon] } {}).run
      [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 true))]).map
      (fun s => s.me.monsters.map (fun m => (m.name, m.pos == .defense, m.xyzMats.length))) =
      some [("失X-剑士 招来者", false, 1), ("巨斧袭击者", true, 0)] := by
  decide +kernel

/-! ## 残局 324：炎王的急袭与滑流召唤

自己场上没有怪兽，手卡是炎王的急袭（通常魔法：只有对方场上有怪兽存在的场合才能发动，从卡组特殊召唤 1 只炎属性的
兽族·兽战士族·鸟兽族怪兽，效果无效）和基因狼人（攻 2000），卡组有火翼飞马（攻 2250）和双头猛兽（攻 1700，可以攻击
2 次）。对手场上有小天使（攻 600），盖着滑流召唤（通常陷阱：对方把怪兽召唤·特殊召唤时才能发动，从手卡守备表示特殊召唤
1 只 4 星以下的怪兽），手卡有黑魔术师和宝贝龙，基本分 1650。

先发动炎王的急袭（召唤基因狼人之后就不能发动了），特殊召唤火翼飞马；双头猛兽的效果无效，只能攻击 1 次。召唤基因狼人的
时候对手用滑流召唤特殊召唤宝贝龙，也只是多 1 只守备表示的怪兽：火翼飞马攻击小天使，刚好 1650。（效果的特殊召唤之后
没有召唤成功的窗口，这是模型的简化：滑流召唤本来在火翼飞马特殊召唤的时候也能发动，结论一样。） -/

def puzzle324 (lp : Nat) : State :=
  State.setup { hand := [onslaughtOfTheFireKings, geneWarpedWarwolf], deck := [firewingPegasus, twinheadedBeast] }
    { lp, monsters := [petitAngel.toMonster], hand := [darkMagician, babyDragon], spellTraps := [slipSummon.toSet] }

/-- 对手在召唤基因狼人的时候发动滑流召唤，特殊召唤宝贝龙 -/
theorem puzzle324_line :
    (puzzle324 1650).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)), .summon 0 [], .pass,
      .activateSet 0 none, .pass, .pass, .choose (some (.hand 1 true)), .toBattle, .pass, .pass, .attack 0 (some 0),
      .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle324_wins : (puzzle324 1650).Wins := by decide +kernel

theorem puzzle324_lp1651 : ¬ (puzzle324 1651).Wins := by decide +kernel

/-- 自己场上有怪兽，或者对方场上没有怪兽的话，炎王的急袭不能发动；双头猛兽特殊召唤出来，效果无效，不能攻击 2 次。滑流
召唤在通常召唤的时候也能发动，手卡没有 4 星以下的怪兽就不能发动 -/
theorem puzzle324_rules :
    ((State.setup { monsters := [babyDragon.toMonster], hand := [onslaughtOfTheFireKings], deck := [firewingPegasus] }
        { monsters := [petitAngel.toMonster] }).run [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [onslaughtOfTheFireKings], deck := [firewingPegasus] } {}).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [onslaughtOfTheFireKings], deck := [cyberDragon, twinheadedBeast] }
        { monsters := [petitAngel.toMonster, babyDragon.toMonster] }).run
      [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false)), .toBattle, .pass, .pass, .attack 0 (some 0),
        .pass, .pass, .pass, .pass, .attack 0 (some 0)]).isSome = false ∧
    ((State.setup { hand := [onslaughtOfTheFireKings], deck := [cyberDragon, twinheadedBeast] }
        { monsters := [petitAngel.toMonster, babyDragon.toMonster] }).run
      [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false)), .toBattle, .pass, .pass, .attack 0 (some 0),
        .pass, .pass, .pass, .pass]).map (fun s => (s.me.monsters.map (·.base.isSome), s.opp.lp)) =
      some ([true], 6900) ∧
    ((State.setup { hand := [geneWarpedWarwolf] }
        { hand := [petitAngel, darkMagician], spellTraps := [slipSummon.toSet] }).run
      [.summon 0 [], .pass, .activateSet 0 none, .pass, .pass, .choose (some (.hand 0 true))]).map
      (fun s => (s.opp.monsters.map (fun m => (m.name, m.pos == .defense)), s.opp.hand.map (·.name))) =
      some ([("小天使", true)], ["黑魔术师"]) ∧
    ((State.setup { hand := [geneWarpedWarwolf] }
        { hand := [darkMagician], spellTraps := [slipSummon.toSet] }).run
      [.summon 0 [], .pass, .activateSet 0 none]).isSome = false := by
  decide +kernel

/-! ## 残局 325：八俣大蛇

自己场上有八俣大蛇（攻 2600；给与对方战斗伤害的场合，自己从卡组抽卡直到手卡变成 5 张，必发），手卡是火球（给与对方
500 伤害）和宝贝龙（攻 1200）。卡组从上面开始是小天使、火球、火炎地狱（给与对方 1000 伤害，自己受到 500 伤害）、
黑魔术师、昼夜的大火灾（给与对方 800 伤害）。对手场上有小天使（攻 600），基本分 6000。

手卡越少抽得越多，所以先把手卡用完：发动火球，召唤宝贝龙。八俣大蛇攻击小天使 2000，抽 5 张，宝贝龙直接攻击 1200，
主要阶段 2 再发动抽到的火球、火炎地狱、昼夜的大火灾 2300，加上开始的火球 500，合计 6000。 -/

def puzzle325 (lp : Nat) : State :=
  State.setup { monsters := [yamataDragon.toMonster], hand := [hinotama, babyDragon],
                deck := [petitAngel, hinotama, tremendousFire, darkMagician, ookazi] }
    { lp, monsters := [petitAngel.toMonster] }

theorem puzzle325_line :
    (puzzle325 6000).isLethal [.activate 0 none, .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass, .toMain2, .activate 1 none, .pass, .pass, .activate 1 none, .pass, .pass, .activate 2 none, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle325_wins : (puzzle325 6000).Wins := by decide +kernel

theorem puzzle325_lp6001 : ¬ (puzzle325 6001).Wins := by decide +kernel

/-- 手卡有 2 张的话只抽 3 张；手卡已经有 5 张的话，效果照样发动，不抽卡。必发的效果不能不发动。灵魂怪兽不能特殊召唤：
死者苏生不能以八俣大蛇为对象，活死人的呼声不能以冰结界的神精灵为对象 -/
theorem puzzle325_rules :
    ((puzzle325 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none,
      .pass, .pass]).map (fun s => (s.me.hand.map (·.name), s.me.deck.length, s.opp.lp)) =
      some (["火球", "宝贝龙", "小天使", "火球", "火炎地狱"], 2, 6000) ∧
    ((State.setup { monsters := [yamataDragon.toMonster],
                    hand := [petitAngel, darkMagician, babyDragon, petitAngel, cyberDragon], deck := [hinotama] }
        {}).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .trigger 0 none, .pass,
        .pass]).map (fun s => (s.me.hand.length, s.me.deck.length, s.opp.lp)) = some (5, 1, 5400) ∧
    ((puzzle325 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .pass]).isSome = false ∧
    ((State.setup { hand := [monsterReborn], grave := [yamataDragon] } {}).run
      [.activate 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { spellTraps := [callOfTheHaunted.toSet], grave := [sacredSpiritOfTheIceBarrier] } {}).run
      [.activateSet 0 (some (.grave .mine 0))]).isSome = false := by
  decide +kernel

/-! ## 残局 326：沙尘之恶灵

自己场上有小天使（攻 600）和里侧守备表示的电子龙（攻 2100），手卡是沙尘之恶灵（6 星，攻 2200；召唤·反转时，场上的
这张卡以外的全部表侧表示的怪兽破坏，必发）。对手场上有青眼白龙（攻 3000）和里侧守备表示的圣精灵（守 2000），基本分
2200。

解放小天使召唤沙尘之恶灵，破坏青眼白龙；里侧表示的电子龙不受影响，之后再反转召唤，攻击圣精灵，沙尘之恶灵直接攻击
2200。先反转召唤电子龙的话，它也会被破坏。 -/

def puzzle326 (lp : Nat) : State :=
  State.setup { monsters := [petitAngel.toMonster, cyberDragon.toMonster .faceDown], hand := [darkDustSpirit] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, mysticalElf.toMonster .faceDown] }

theorem puzzle326_line :
    (puzzle326 2200).isLethal [.summon 0 [0], .trigger 0 none, .pass, .pass, .changePosition 0, .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle326_wins : (puzzle326 2200).Wins := by decide +kernel

theorem puzzle326_lp2201 : ¬ (puzzle326 2201).Wins := by decide +kernel

/-- 对手的沙尘之恶灵里侧表示被攻击翻开，也诱发：就算它被战斗破坏了，也破坏场上表侧表示的怪兽。自己反转召唤它，双方里侧
表示的怪兽都留下。连锁月之书变成里侧表示的怪兽不被破坏 -/
theorem puzzle326_rules :
    ((State.setup { monsters := [cyberDragon.toMonster, petitAngel.toMonster .faceDown] }
        { monsters := [darkDustSpirit.toMonster .faceDown, babyDragon.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.monsters.map (·.name), s.opp.grave.map (·.name))) =
      some (["小天使"], [], ["沙尘之恶灵", "宝贝龙"]) ∧
    ((State.setup { monsters := [darkDustSpirit.toMonster .faceDown, babyDragon.toMonster,
                                 petitAngel.toMonster .faceDown] }
        { monsters := [cyberDragon.toMonster, darkMagician.toMonster .faceDown] }).run
      [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.monsters.map (·.name))) =
      some (["沙尘之恶灵", "小天使"], ["黑魔术师"]) ∧
    ((State.setup { monsters := [babyDragon.toMonster], hand := [darkDustSpirit] }
        { monsters := [cyberDragon.toMonster, petitAngel.toMonster], spellTraps := [bookOfMoon.toSet] }).run
      [.summon 0 [0], .trigger 0 none, .activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => s.opp.monsters.map (fun m => (m.name, m.faceUp))) = some [("电子龙", false)] := by
  decide +kernel

/-! ## 残局 327：荒魂与大和神

自己场上有甲虫装甲骑士（昆虫族，攻 1900），手卡是荒魂（攻 800；召唤·反转时，可以从卡组把「荒魂」以外的 1 只灵魂怪兽
加入手卡），墓地有因幡之白兔（灵魂怪兽），卡组有雷帝神和大和神（攻 2200；不能通常召唤，把自己墓地 1 只灵魂怪兽除外才能
特殊召唤，战斗破坏对方怪兽的场合，可以把对方场上 1 张魔法·陷阱卡破坏）。对手场上有宝贝龙（攻 1200），表侧表示的除虫网
（对方的昆虫族怪兽不能攻击宣言）和 1 张盖着的卡，基本分 3700。

召唤荒魂，检索大和神，除外因幡之白兔特殊召唤它，攻击宝贝龙 1000，战斗破坏后破坏除虫网，甲虫装甲骑士就能攻击了：
1900，加上荒魂 800，合计 3700。 -/

def puzzle327 (lp : Nat) : State :=
  State.setup { monsters := [insectKnight.toMonster], hand := [aratama], deck := [susaSoldier, yamatoNoKami],
                grave := [inabaWhiteRabbit] }
    { lp, monsters := [babyDragon.toMonster], spellTraps := [insectBarrier.toFaceUp, hinotama.toSet] }

theorem puzzle327_line :
    (puzzle327 3700).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false)),
      .proc 0 false [0], .pass, .pass, .toBattle, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 (some (.spellTrap .opp 0)), .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none,
      .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle327_wins : (puzzle327 3700).Wins := by decide +kernel

theorem puzzle327_lp3701 : ¬ (puzzle327 3701).Wins := by decide +kernel

/-- 荒魂不能检索「荒魂」，也不能检索灵魂怪兽以外的怪兽；反转召唤也诱发。大和神不能通常召唤，墓地没有灵魂怪兽就不能特殊
召唤，死者苏生也不能特殊召唤它；对方场上没有魔法·陷阱卡的话，它的效果不能发动 -/
theorem puzzle327_rules :
    ((State.setup { hand := [aratama], deck := [aratama, darkMagician] } {}).run
      [.summon 0 [], .trigger 0 none]).isSome = false ∧
    ((State.setup { monsters := [aratama.toMonster .faceDown], deck := [aratama, darkMagician, yataGarasu] } {}).run
      [.changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.deck 2 false))]).map
      (fun s => s.me.hand.map (·.name)) = some ["八汰乌"] ∧
    ((State.setup { monsters := [aratama.toMonster .faceDown], deck := [aratama, darkMagician, yataGarasu] } {}).run
      [.changePosition 0, .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false))]).isSome = false ∧
    ((State.setup { monsters := [babyDragon.toMonster], hand := [yamatoNoKami], grave := [inabaWhiteRabbit] } {}).run
      [.summon 0 [0]]).isSome = false ∧
    ((State.setup { hand := [yamatoNoKami], grave := [babyDragon] } {}).run [.proc 0 false [0]]).isSome = false ∧
    ((State.setup { hand := [monsterReborn], grave := [yamatoNoKami] } {}).run
      [.activate 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { hand := [yamatoNoKami], grave := [inabaWhiteRabbit] }
        { monsters := [babyDragon.toMonster] }).run
      [.proc 0 false [0], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.banished.map (·.name), s.opp.lp, (s.step (.trigger 0 none)).isSome)) =
      some (["因幡之白兔"], 7000, false) := by
  decide +kernel

/-! ## 残局 328：雷霆终结龙

自己场上有 2 只神龙之圣刻印（8 星的通常怪兽，攻 0），额外卡组有雷霆终结龙（阶级 8，攻 3000；用 2 只 8 星的通常怪兽
超量召唤；1 回合 1 次，取除 1 个超量素材，这张卡以外的场上的怪兽全部破坏）。对手场上有电子龙（攻 2100）和里侧守备表示的
黑魔术师，基本分 3000。

超量召唤雷霆终结龙，把对手的怪兽（里侧表示的也算）全部破坏，直接攻击 3000。 -/

def puzzle328 (lp : Nat) : State :=
  State.setup { monsters := [hieraticSealOfTheSunDragonOverlord.toMonster,
                             hieraticSealOfTheSunDragonOverlord.toMonster], extra := [thunderEndDragon] }
    { lp, monsters := [cyberDragon.toMonster, darkMagician.toMonster .faceDown] }

theorem puzzle328_line :
    (puzzle328 3000).isLethal [.extraSummon 0 [0, 1] false, .pass, .pass, .ignite 0 [0] none, .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle328_wins : (puzzle328 3000).Wins := by decide +kernel

theorem puzzle328_lp3001 : ¬ (puzzle328 3001).Wins := by decide +kernel

/-- 场上没有别的怪兽就不能发动；自己别的怪兽也被破坏。对手连锁月之书把雷霆终结龙变成里侧表示，效果照样破坏别的怪兽，
雷霆终结龙自己不被破坏。素材要是通常怪兽：仪式怪兽 混沌战士（8 星）不行 -/
theorem puzzle328_rules :
    ((State.setup { monsters := [{ thunderEndDragon.toMonster with xyzMats := [(blueEyesWhiteDragon, false)] }] }
        {}).run [.ignite 0 [0] none]).isSome = false ∧
    ((State.setup { monsters := [{ thunderEndDragon.toMonster with xyzMats := [(blueEyesWhiteDragon, false)] },
                                 babyDragon.toMonster] } {}).run [.ignite 0 [0] none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.me.grave.map (·.name))) =
      some (["雷霆终结龙"], ["青眼白龙", "宝贝龙"]) ∧
    ((State.setup { monsters := [{ thunderEndDragon.toMonster with xyzMats := [(blueEyesWhiteDragon, false)] },
                                 babyDragon.toMonster] }
        { monsters := [cyberDragon.toMonster], spellTraps := [bookOfMoon.toSet] }).run
      [.ignite 0 [0] none, .activateSet 0 (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (fun m => (m.name, m.faceUp)), s.opp.monsters.length)) =
      some ([("雷霆终结龙", false)], 0) ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster, blackLusterSoldier5405694.toMonster],
                    extra := [thunderEndDragon] } {}).run [.extraSummon 0 [0, 1] false]).isSome = false := by
  decide +kernel

/-! ## 残局 329：不死之炎鸟

自己基本分只有 500。场上有因幡之白兔（攻 700，只能直接攻击），手卡是不死之炎鸟（攻 1200；给与对方战斗伤害的场合，自己
回复那个数值的基本分，必发）、雷帝神（攻 2000，给与对方的战斗伤害变成一半）和火炎地狱（给与对方 1000 伤害，自己受到
500 伤害）。对手场上有小天使（攻 600），基本分 2300。

现在发动火炎地狱，自己的基本分会变成 0。召唤不死之炎鸟攻击小天使 600，回复 600，因幡之白兔直接攻击 700，主要阶段 2
再发动火炎地狱 1000，合计 2300。召唤雷帝神的话只有 700，也不能发动火炎地狱。 -/

def puzzle329 (lp : Nat) : State :=
  State.setup { lp := 500, monsters := [inabaWhiteRabbit.toMonster],
                hand := [fushiNoTori, susaSoldier, tremendousFire] }
    { lp, monsters := [petitAngel.toMonster] }

theorem puzzle329_line :
    (puzzle329 2300).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass,
      .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .toMain2,
      .activate 1 none, .pass, .pass] = true := by
  decide +kernel

theorem puzzle329_wins : (puzzle329 2300).Wins := by decide +kernel

theorem puzzle329_lp2301 : ¬ (puzzle329 2301).Wins := by decide +kernel

/-- 因幡之白兔不能攻击怪兽，对方场上有怪兽也可以直接攻击。雷帝神直接攻击 1000；攻击光子法阵师（自己受到的战斗伤害变成
一半）的话，两边的「变成一半」只算一次，500。电子龙攻击光子法阵师，1100 变成 550；光子法阵师攻击守备力 2000 的圣精灵，
自己受到 1000 的一半 500。吸血树熊和怪兽战斗给与的伤害自己回复，直接攻击不诱发；对方的吸血树熊反过来给与伤害，对方回复 -/
theorem puzzle329_rules :
    ((puzzle329 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0)]).isSome = false ∧
    ((State.setup { monsters := [susaSoldier.toMonster] } {}).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 7000 ∧
    ((State.setup { monsters := [susaSoldier.toMonster, cyberDragon.toMonster] }
        { monsters := [photonCircle.toMonster, photonCircle.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass,
        .pass]).map (·.opp.lp) = some 6950 ∧
    ((State.setup { monsters := [photonCircle.toMonster] } { monsters := [mysticalElf.toMonster .defense] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map (fun s => (s.me.lp, s.opp.lp)) =
      some (7500, 8000) ∧
    ((State.setup { monsters := [vampiricKoala.toMonster, vampiricKoala.toMonster] }
        { monsters := [petitAngel.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
        .attack 1 none, .pass, .pass, .pass, .pass, .toMain2]).map (fun s => (s.me.lp, s.opp.lp)) =
      some (9200, 5000) ∧
    ((State.setup { monsters := [petitAngel.toMonster] } { monsters := [vampiricKoala.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.lp, s.opp.lp)) = some (6800, 9200) := by
  decide +kernel

/-! ## 残局 330：龙宫之姬与凤凰

自己场上有里侧守备表示的龙宫之姬（攻 0；召唤·反转时，可以以对方场上 1 只表侧表示的怪兽为对象，改变表示形式）和电子龙
（攻 2100），手卡是凤凰（6 星，攻 2100；召唤·反转时，对方场上盖放的魔法·陷阱卡全部破坏，必发）。对手场上有恶魔召唤
（攻 2500 / 守 1200），盖着神圣防护罩 -反射镜力-，基本分 2100。

反转召唤龙宫之姬，把恶魔召唤变成守备表示；解放龙宫之姬召唤凤凰，破坏神圣防护罩；一只攻击恶魔召唤，另一只直接攻击
2100。 -/

def puzzle330 (lp : Nat) : State :=
  State.setup { monsters := [otohime.toMonster .faceDown, cyberDragon.toMonster], hand := [fenghuang] }
    { lp, monsters := [summonedSkull.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle330_line :
    (puzzle330 2100).isLethal [.changePosition 0, .trigger 0 (some (.monster .opp 0)), .pass, .pass, .summon 0 [0],
      .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle330_wins : (puzzle330 2100).Wins := by decide +kernel

theorem puzzle330_lp2101 : ¬ (puzzle330 2101).Wins := by decide +kernel

/-- 对手的龙宫之姬被攻击翻开、战斗破坏了，也可以把自己的怪兽改变表示形式；对方场上只有里侧表示的怪兽的话不能发动。凤凰的
效果只破坏盖放的卡，对手可以连锁发动要被破坏的月之书。魔导书士 巴特尔被攻击翻开时检索「魔导书」魔法卡（必发）。磨破罗魏
召唤时、八汰乌给与战斗伤害时的效果都必发，只影响之后的回合 -/
theorem puzzle330_rules :
    ((State.setup { monsters := [babyDragon.toMonster, cyberDragon.toMonster] }
        { monsters := [otohime.toMonster .faceDown] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 (some (.monster .mine 1)),
        .pass, .pass]).map (fun s => (s.me.monsters.map (fun m => (m.name, m.pos == .defense)),
          s.opp.grave.map (·.name))) = some ([("宝贝龙", false), ("电子龙", true)], ["龙宫之姬"]) ∧
    ((State.setup { hand := [otohime] } { monsters := [babyDragon.toMonster .faceDown] }).run
      [.summon 0 [], .trigger 0 (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [petitAngel.toMonster], hand := [fenghuang] }
        { spellTraps := [mirrorForce.toSet, insectBarrier.toFaceUp, bookOfMoon.toSet] }).run
      [.summon 0 [0], .trigger 0 none, .activateSet 2 (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.faceUp), s.opp.spellTraps.map (·.card.name))) =
      some ([false], ["除虫网"]) ∧
    ((State.setup { monsters := [cyberDragon.toMonster] }
        { monsters := [spellbookMagicianOfProphecy.toMonster .faceDown],
          deck := [darkMagician, spellbookOfSecrets] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
        .choose (some (.deck 1 false))]).map (fun s => s.opp.hand.map (·.name)) = some ["奥义之魔导书"] ∧
    ((State.setup { hand := [maharaghi] } {}).run [.summon 0 [], .pass]).isSome = false ∧
    ((State.setup { hand := [maharaghi], monsters := [yataGarasu.toMonster] } {}).run
      [.summon 0 [], .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
        .trigger 0 none, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.lp)) = some (2, 6600) := by
  decide +kernel

/-! ## 残局 331：废品战士

自己场上有数字机灵（2 星，攻 1500），手卡是废品同调士（3 星调整，攻 1300；召唤成功时，以自己墓地 1 只 2 星以下的怪兽为
对象，守备表示特殊召唤，效果无效），墓地有海皇的长枪兵（2 星，攻 1400），额外卡组是废品战士（5 星，攻 2300；同调召唤
成功时，攻击力上升自己场上 2 星以下的怪兽的攻击力合计，必发）。对手场上什么也没有，基本分 5300。

召唤废品同调士，特殊召唤长枪兵。它是守备表示，这回合不能攻击，所以用它做同调素材，把数字机灵留在场上：废品战士
2300 + 1500，数字机灵 1500，合计 5300。用数字机灵做素材的话只有 2300 + 1400。 -/

def puzzle331 (lp : Nat) : State :=
  State.setup { monsters := [digitron.toMonster], hand := [junkSynchron], grave := [atlanteanPikeman],
                extra := [junkWarrior] }
    { lp }

theorem puzzle331_line :
    (puzzle331 5300).isLethal [.summon 0 [], .trigger 0 (some (.grave .mine 0)), .pass, .pass,
      .extraSummon 0 [1, 2] false, .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle331_wins : (puzzle331 5300).Wins := by decide +kernel

theorem puzzle331_lp5301 : ¬ (puzzle331 5301).Wins := by decide +kernel

/-- 只算自己场上表侧表示的怪兽，1 星的也算；必发的效果不能不发动。大薰风飞隼：场上全部「薰风」怪兽（对方的也算，里侧表示的
不算）。X-剑士 韦恩：从手卡特殊召唤 1 只 4 星以下的战士族怪兽。魔轰神 雷吉恩：抽卡直到手卡变成 2 张（手卡已经有 2 张的
话不能发动），用死者苏生特殊召唤的话不诱发。机巧将军 无零的起动效果可以把里侧表示的怪兽变成攻击表示，1 回合 1 次 -/
theorem puzzle331_rules :
    ((State.setup { monsters := [junkSynchron.toMonster, digitron.toMonster, waterSpirit.toMonster,
                      atlanteanPikeman.toMonster .faceDown], extra := [junkWarrior] }
        { monsters := [digitron.toMonster] }).run
      [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass]).map
      (fun s => s.me.monsters.map (fun m => (m.name, s.atkOf .mine m))) =
      some [("水精灵", 400), ("海皇的长枪兵", 1400), ("废品战士", 2700)] ∧
    ((State.setup { monsters := [junkSynchron.toMonster, digitron.toMonster], extra := [junkWarrior] } {}).run
      [.extraSummon 0 [0, 1] false, .pass]).isSome = false ∧
    ((State.setup { monsters := [keyMouse.toMonster, gustoCodor.toMonster, gustoSquirro.toMonster],
                    extra := [daigustoFalcos] }
        { monsters := [gustoGulldo.toMonster, gustoCodor.toMonster .faceDown] }).run
      [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.atkOf .opp))) =
      some ([600, 2000], [1100, 1000]) ∧
    ((State.setup { hand := [darkMagician, xSaberAnuPiranha],
                    monsters := [galaxySerpent.toMonster, silverFang.toMonster], extra := [xSaberWayne] } {}).run
      [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass, .choose (some (.hand 1 false))]).map
      (fun s => s.me.monsters.map (·.name)) = some ["X-剑士 韦恩", "X-剑士 安娜佩瑞拉"] ∧
    ((State.setup { hand := [petitAngel], monsters := [theFabledCatsith.toMonster, insectKnight.toMonster],
                    extra := [fabledRagin], deck := [babyDragon, darkMagician] } {}).run
      [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.hand.map (·.name), s.me.deck.length)) = some (["小天使", "宝贝龙"], 1) ∧
    ((State.setup { hand := [petitAngel, babyDragon], monsters := [theFabledCatsith.toMonster, insectKnight.toMonster],
                    extra := [fabledRagin], deck := [babyDragon, darkMagician] } {}).run
      [.extraSummon 0 [0, 1] false, .trigger 0 none]).isSome = false ∧
    ((State.setup { hand := [monsterReborn], grave := [{ fabledRagin with proper := true }],
                    deck := [babyDragon, darkMagician] } {}).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass]).map (fun s => (s.me.monsters.length, s.pending.length)) =
      some (1, 0) ∧
    ((State.setup { monsters := [genexController.toMonster, dharmaCannon.toMonster,
                      bokoichiTheFreighteningCar.toMonster], extra := [karakuriShogunMdl00Burei] }
        { monsters := [petitAngel.toMonster .faceDown] }).run
      [.extraSummon 0 [0, 1, 2] false, .pass, .pass, .pass, .ignite 0 [] (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.map (·.pos), (s.step (.ignite 0 [] (some (.monster .opp 0)))).isSome)) =
      some ([.attack], false) := by
  decide +kernel

/-! ## 残局 332：XX-剑士 迅雷

自己场上有 X-剑士 安娜佩瑞拉（4 星，攻 1800）和炎龙（2 星调整，攻 1400），额外卡组是 XX-剑士 迅雷（6 星，攻 2300；同调
召唤成功时，可以以场上最多 3 张魔法·陷阱卡为对象，破坏）。对手场上有盖放的神圣防护罩 -反射镜力- 和和平使者（攻击力
1500 以上的怪兽不能攻击），基本分 2300。

同调召唤迅雷，把两张都破坏，直接攻击 2300。只用炎龙攻击的话会被神圣防护罩 -反射镜力- 破坏。 -/

def puzzle332 (lp : Nat) : State :=
  State.setup { monsters := [xSaberAnuPiranha.toMonster, magnaDrago.toMonster], extra := [xXSaberHyunlei] }
    { lp, spellTraps := [mirrorForce.toSet, messengerOfPeace.toFaceUp] }

theorem puzzle332_line :
    (puzzle332 2300).isLethal [.extraSummon 0 [0, 1] false,
      .trigger 0 (some (.cards [⟨.opp, false, 0⟩, ⟨.opp, false, 1⟩])), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle332_wins : (puzzle332 2300).Wins := by decide +kernel

theorem puzzle332_lp2301 : ¬ (puzzle332 2301).Wins := by decide +kernel

/-- 自己的卡也可以作为对象；可以只选 1 张，不能选 4 张；可以不发动。调整以外的素材不是「X-剑士」怪兽的话不能同调召唤。
东方龙：对方场上 1 只同调怪兽除外（不进墓地），必发，不能以融合怪兽为对象 -/
theorem puzzle332_rules :
    (let s := State.setup { monsters := [xSaberAnuPiranha.toMonster, magnaDrago.toMonster],
                            spellTraps := [hinotama.toSet], extra := [xXSaberHyunlei] }
        { spellTraps := [mirrorForce.toSet, messengerOfPeace.toFaceUp, hinotama.toSet, hinotama.toSet] };
      (s.run [.extraSummon 0 [0, 1] false,
        .trigger 0 (some (.cards [⟨.mine, false, 0⟩, ⟨.opp, false, 0⟩, ⟨.opp, false, 1⟩])), .pass, .pass]).map
        (fun s => (s.me.spellTraps.length, s.opp.spellTraps.map (·.card.name))) = some (0, ["火球", "火球"]) ∧
      (s.run [.extraSummon 0 [0, 1] false, .trigger 0 (some (.cards [⟨.opp, false, 1⟩])), .pass, .pass]).map
        (fun s => (s.me.spellTraps.length, s.opp.spellTraps.length)) = some (1, 3) ∧
      (s.run [.extraSummon 0 [0, 1] false, .trigger 0 (some (.cards [⟨.opp, false, 0⟩, ⟨.opp, false, 1⟩,
        ⟨.opp, false, 2⟩, ⟨.opp, false, 3⟩]))]).isSome = false ∧
      (s.run [.extraSummon 0 [0, 1] false, .pass]).isSome) ∧
    ((State.setup { monsters := [insectKnight.toMonster, magnaDrago.toMonster], extra := [xXSaberHyunlei] } {}).run
      [.extraSummon 0 [0, 1] false]).isSome = false ∧
    (let s := State.setup { monsters := [insectKnight.toMonster, magnaDrago.toMonster], extra := [orientDragon] }
        { monsters := [cyberDragon.toMonster, junkWarrior.toMonster, elementalHEROFlameWingman.toMonster] };
      (s.run [.extraSummon 0 [0, 1] false, .trigger 0 (some (.monster .opp 1)), .pass, .pass]).map
        (fun s => (s.opp.monsters.length, s.opp.banished.map (·.name), s.opp.grave.length)) =
        some (2, ["废品战士"], 0) ∧
      (s.run [.extraSummon 0 [0, 1] false, .trigger 0 (some (.monster .opp 2))]).isSome = false ∧
      (s.run [.extraSummon 0 [0, 1] false, .pass]).isSome = false) := by
  decide +kernel

/-! ## 残局 333：元素英雄 电离钳侠

手卡是融合、元素英雄 电光侠（攻 1600）、元素英雄 金刃侠（7 星，攻 2600）、宝贝龙（攻 1200）和黑魔术师，额外卡组是
元素英雄 电离钳侠（电光侠 + 金刃侠，8 星，攻 2600；丢弃 1 张手卡，以对方场上 1 只攻击表示怪兽为对象，破坏）。对手场上有
青眼白龙（攻 3000），基本分 3800。

融合召唤电离钳侠，丢弃不能召唤的黑魔术师破坏青眼白龙，召唤宝贝龙，直接攻击 2600 + 1200。 -/

def puzzle333 (lp : Nat) : State :=
  State.setup { hand := [polymerization, elementalHEROSparkman, elementalHEROBladedge, babyDragon, darkMagician],
                extra := [elementalHEROPlasmaVice] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle333_line :
    (puzzle333 3800).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false)),
      .ignite 0 [1] (some (.monster .opp 0)), .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle333_wins : (puzzle333 3800).Wins := by decide +kernel

theorem puzzle333_lp3801 : ¬ (puzzle333 3801).Wins := by decide +kernel

/-- 1 回合里可以发动几次；不能以守备表示的怪兽为对象，没有手卡丢弃的话不能发动。对象在处理时变成里侧守备表示的话不破坏
（代价照样付了）。只能融合召唤：不能用死者苏生特殊召唤。贯穿伤害 -/
theorem puzzle333_rules :
    ((State.setup { monsters := [elementalHEROPlasmaVice.toMonster], hand := [darkMagician, petitAngel] }
        { monsters := [blueEyesWhiteDragon.toMonster, cyberDragon.toMonster] }).run
      [.ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.length, s.me.grave.map (·.name))) = some (0, ["黑魔术师", "小天使"]) ∧
    ((State.setup { monsters := [elementalHEROPlasmaVice.toMonster], hand := [darkMagician] }
        { monsters := [blueEyesWhiteDragon.toMonster .defense] }).run
      [.ignite 0 [0] (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [elementalHEROPlasmaVice.toMonster] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.ignite 0 [] (some (.monster .opp 0))]).isSome = false ∧
    ((State.setup { monsters := [elementalHEROPlasmaVice.toMonster], hand := [darkMagician] }
        { monsters := [cyberDragon.toMonster], spellTraps := [bookOfMoon.toSet] }).run
      [.ignite 0 [0] (some (.monster .opp 0)), .activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.opp.monsters.map (·.pos), s.me.grave.length)) = some ([.faceDown], 1) ∧
    ((State.setup { hand := [monsterReborn], grave := [{ elementalHEROPlasmaVice with proper := true }] } {}).run
      [.activate 0 (some (.grave .mine 0))]).isSome = false ∧
    ((State.setup { monsters := [elementalHEROPlasmaVice.toMonster] }
        { monsters := [petitAngel.toMonster .defense] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 6300 := by
  decide +kernel

/-! ## 残局 334：No.17 海恶龙和暗黑英雄 尸魔侠

自己场上有 No.17 海恶龙（阶级 3，攻 2000；没有超量素材的话不能直接攻击；1 回合 1 次，取除 1 个超量素材，攻击力上升 500），
有 1 个超量素材，还有暗黑英雄 尸魔侠（攻 2100，不能直接攻击；战斗破坏怪兽的话攻击力下降 200）。对手场上有甲虫装甲骑士
（攻 1900），基本分 2200。

海恶龙的效果不发动：尸魔侠破坏甲虫装甲骑士 200，海恶龙直接攻击 2000。取除素材的话海恶龙有 2500，但是只能攻击甲虫装甲
骑士，尸魔侠又不能直接攻击，只有 600。 -/

def puzzle334 (lp : Nat) : State :=
  State.setup { monsters := [{ number17LeviathanDragon.toMonster with xyzMats := [(babyDragon, false)] },
                  zombyraTheDark.toMonster] }
    { lp, monsters := [insectKnight.toMonster] }

theorem puzzle334_line :
    (puzzle334 2200).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle334_wins : (puzzle334 2200).Wins := by decide +kernel

theorem puzzle334_lp2201 : ¬ (puzzle334 2201).Wins := by decide +kernel

/-- 只有 1 个素材的海恶龙取除之后不能直接攻击，有 2 个的话可以（2500），1 回合只能取除一次。效果无效的海恶龙没有素材也可以
直接攻击；自己的效果上升的攻击力，效果无效、变成里侧表示的话就没有了。尸魔侠不能直接攻击。花花矮蛋反转召唤成功时上升 800。
No.20 蚁岩土 辉蚁：自己场上表侧表示的怪兽全部上升 300。妖精王 阿尔维德：场上地属性以外的怪兽下降 500，没有的话不能发动。
钢铁指猴发动效果的回合不能攻击，但是可以改变表示形式 -/
theorem puzzle334_rules :
    (let d (n : Nat) : Monster :=
        { number17LeviathanDragon.toMonster with xyzMats := List.replicate n (babyDragon, false) };
      ((State.setup { monsters := [d 1] } {}).run
        [.ignite 0 [0] none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none]).isSome = false ∧
      ((State.setup { monsters := [d 2] } {}).run [.ignite 0 [1] none, .pass, .pass, .toBattle, .pass, .pass,
        .attack 0 none, .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 5500 ∧
      ((State.setup { monsters := [d 2] } {}).run
        [.ignite 0 [1] none, .pass, .pass, .ignite 0 [0] none]).isSome = false ∧
      ((State.setup { monsters := [d 0], hand := [forbiddenChalice] } {}).run
        [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
          .pass, .pass]).map (·.opp.lp) = some 5600 ∧
      ((State.setup { monsters := [d 1], hand := [forbiddenChalice] } {}).run
        [.ignite 0 [0] none, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass]).map
        (fun s => s.me.monsters.map (s.atkOf .mine)) = some [2400] ∧
      ((State.setup { monsters := [d 1], hand := [bookOfMoon] } {}).run
        [.ignite 0 [0] none, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass]).map
        (fun s => s.me.monsters.map (s.atkOf .mine)) = some [2000]) ∧
    ((State.setup { monsters := [zombyraTheDark.toMonster] } {}).run
      [.toBattle, .pass, .pass, .attack 0 none]).isSome = false ∧
    ((State.setup { monsters := [humptyGrumpty.toMonster .faceDown] } {}).run
      [.changePosition 0, .trigger 0 none, .pass, .pass]).map (fun s => s.me.monsters.map (s.atkOf .mine)) =
      some [2200] ∧
    ((State.setup { monsters := [{ number20GigaBrilliant.toMonster with xyzMats := [(babyDragon, false)] },
                      petitAngel.toMonster, petitAngel.toMonster .faceDown] }
        { monsters := [petitAngel.toMonster] }).run
      [.ignite 0 [0] none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.atkOf .opp))) =
      some ([2100, 900, 600], [600]) ∧
    ((State.setup { monsters := [{ fairyKingAlbverdich.toMonster with xyzMats := [(babyDragon, false)] },
                      petitAngel.toMonster] }
        { monsters := [summonedSkull.toMonster, cyberDragon.toMonster .faceDown] }).run
      [.ignite 0 [0] none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.atkOf .opp),
        s.opp.monsters.map (s.defOf .opp))) =
      some ([2300, 100], [2000, 2100], [700, 1600]) ∧
    ((State.setup { monsters := [{ fairyKingAlbverdich.toMonster with xyzMats := [(babyDragon, false)] }] }
        { monsters := [cyberDragon.toMonster .faceDown] }).run [.ignite 0 [0] none]).isSome = false ∧
    ((State.setup { monsters := [ayeIron.toMonster] } {}).run [.ignite 0 [] none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine),
        (s.run [.toBattle, .pass, .pass, .attack 0 none]).isSome,
        (s.run [.changePosition 0]).isSome)) = some ([2000], false, true) := by
  decide +kernel

/-! ## 残局 335：笑容世界和百兽大行进

自己场上有战士猿（兽族，攻 1900）和银牙狼（兽族，攻 1200），手卡是笑容世界（场上表侧表示的怪兽的攻击力直到回合结束时
上升场上的怪兽数量 × 100）和百兽大行进（自己场上表侧表示的兽族怪兽的攻击力直到回合结束时上升自己场上的兽族怪兽
数量 × 200）。对手场上有电子龙（攻 2100），基本分 2100。

笑容世界对方的怪兽也上升，两边差不多，但是直接攻击的银牙狼多了 300：战士猿 2600 破坏电子龙（2400）200，银牙狼直接攻击
1900。只用百兽大行进的话是 200 + 1600。 -/

def puzzle335 (lp : Nat) : State :=
  State.setup { monsters := [apeFighter.toMonster, silverFang.toMonster], hand := [smileWorld, theBigMarchOfAnimals] }
    { lp, monsters := [cyberDragon.toMonster] }

theorem puzzle335_line :
    (puzzle335 2100).isLethal [.activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by
  decide +kernel

theorem puzzle335_wins : (puzzle335 2100).Wins := by decide +kernel

theorem puzzle335_lp2101 : ¬ (puzzle335 2101).Wins := by decide +kernel

/-- 笑容世界：里侧表示的怪兽也算数量，自己不上升；场上没有表侧表示的怪兽的话不能发动。百兽大行进只算自己场上表侧表示的兽族。
狂植物的泛滥：自己墓地没有植物族怪兽的话不能发动。我我我组队：1 回合只能发动 1 张。老化的诅咒：对方场上的怪兽下降 500，
要丢弃 1 张手卡。千年蝎战斗破坏对方怪兽时必发，超热血本垒打王可以不发动 -/
theorem puzzle335_rules :
    ((State.setup { hand := [smileWorld], monsters := [petitAngel.toMonster, babyDragon.toMonster .faceDown] }
        { monsters := [cyberDragon.toMonster, babyDragon.toMonster .faceDown] }).run
      [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.atkOf .opp))) =
      some ([1000, 1200], [2500, 1200]) ∧
    ((State.setup { hand := [smileWorld], monsters := [babyDragon.toMonster .faceDown] } {}).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [theBigMarchOfAnimals], monsters := [silverFang.toMonster, silverFang.toMonster .faceDown,
                      cyberDragon.toMonster] } { monsters := [silverFang.toMonster] }).run
      [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.atkOf .opp))) =
      some ([1400, 1200, 2100], [1200]) ∧
    ((State.setup { hand := [ragingMadPlants], monsters := [manEater.toMonster], grave := [petitAngel] } {}).run
      [.activate 0 none]).isSome = false ∧
    ((State.setup { hand := [ragingMadPlants], monsters := [manEater.toMonster, petitAngel.toMonster],
                    grave := [manEater, firegrass, babyDragon] } {}).run [.activate 0 none, .pass, .pass]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)) = some [1400, 600] ∧
    ((State.setup { hand := [gagagatag, gagagatag], monsters := [gagagaClerk.toMonster, gagagaClerk.toMonster,
                      gagagaClerk.toMonster .faceDown] } {}).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), (s.step (.activate 0 none)).isSome)) =
      some ([1400, 1400, 400], false) ∧
    ((State.setup { monsters := [cyberDragon.toMonster] }
        { hand := [petitAngel], spellTraps := [curseOfAging.toSet], monsters := [babyDragon.toMonster] }).run
      [.toBattle, .pass, .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.me.monsters.map (s.defOf .mine),
        s.opp.monsters.map (s.atkOf .opp))) =
      some ([1600], [1100], [1200]) ∧
    ((State.setup { monsters := [cyberDragon.toMonster] } { spellTraps := [curseOfAging.toSet] }).run
      [.toBattle, .pass, .activateSet 0 none]).isSome = false ∧
    ((State.setup { monsters := [millenniumScorpion.toMonster] } { monsters := [babyDragon.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)) = some [2500] ∧
    ((State.setup { monsters := [ultimateBaseballHomerunKing.toMonster] } { monsters := [babyDragon.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .pass]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)) = some [1500] := by
  decide +kernel

/-! ## 残局 336：贯通海鳝和深海大鳗

自己场上有贯通海鳝（鱼族，攻 1500；1 回合 1 次，解放这张卡以外的 1 只鱼族、海龙族、水族怪兽，攻击力上升 600；贯穿伤害）、
深海大鳗（水属性，攻 600；从场上送去墓地时，自己场上表侧表示的水属性怪兽的攻击力直到回合结束时上升 500，必发）和太空
翻车鱼（水属性，攻 1700）。对手场上有守备表示的圣精灵（守 2000），基本分 2800。

解放深海大鳗：贯通海鳝 1500 + 600 + 500，太空翻车鱼 1700 + 500。贯通海鳝攻击圣精灵 600，太空翻车鱼直接攻击 2200。 -/

def puzzle336 (lp : Nat) : State :=
  State.setup { monsters := [piercingMoray.toMonster, deepseaMacrotrema.toMonster, spaceMambo.toMonster] }
    { lp, monsters := [mysticalElf.toMonster .defense] }

theorem puzzle336_line :
    (puzzle336 2800).isLethal [.ignite 0 [1] none, .pass, .pass, .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle336_wins : (puzzle336 2800).Wins := by decide +kernel

theorem puzzle336_lp2801 : ¬ (puzzle336 2801).Wins := by decide +kernel

/-- 贯通海鳝不能解放自己；朱罗纪暴龙可以解放里侧表示的怪兽，1 回合里可以发动几次。用熔岩炎树海的妖女、焰紫龙 巨火虫做同调
素材时效果诱发，被愚蠢的埋葬从卡组送去墓地的话不诱发。天狼王 苍狼星被战斗破坏时，对方 1 只怪兽下降 2400，被解放的话
不诱发。哈·迪斯的使魔以场上另外 1 只恶魔族怪兽为对象，没有的话不能发动 -/
theorem puzzle336_rules :
    ((State.setup { monsters := [piercingMoray.toMonster] } {}).run [.ignite 0 [0] none]).isSome = false ∧
    ((State.setup { monsters := [jurracTyrannus.toMonster, uraby.toMonster .faceDown, sabersaurus.toMonster] }
        { monsters := [babyDragon.toMonster] }).run
      [.ignite 0 [1] none, .pass, .pass, .ignite 0 [1] none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0),
        .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.opp.lp)) = some ([3800], 5700) ∧
    ((State.setup { monsters := [lavalForestSprite.toMonster, insectKnight.toMonster, lavalBurner.toMonster],
                    grave := [lavalCoatl, babyDragon], extra := [flamvellUruquizas] }
        { monsters := [lavalBurner.toMonster] }).run [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.atkOf .opp))) = some ([2500, 2100], [2100]) ∧
    ((State.setup { hand := [foolishBurial], monsters := [lavalBurner.toMonster], deck := [lavalForestSprite] } {}).run
      [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map (·.pending.length) = some 0 ∧
    ((State.setup { monsters := [puralisThePurplePyrotile.toMonster, insectKnight.toMonster],
                    extra := [flamvellUruquizas] }
        { monsters := [cyberDragon.toMonster, mysticalElf.toMonster .faceDown] }).run
      [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.atkOf .opp))) = some ([2100], [1600, 800]) ∧
    ((State.setup { monsters := [celestialWolfLordBlueSirius.toMonster] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 (some (.monster .opp 0)),
        .pass, .pass]).map (fun s => s.opp.monsters.map (s.atkOf .opp)) = some [600] ∧
    ((State.setup { hand := [summonedSkull], monsters := [celestialWolfLordBlueSirius.toMonster] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run [.summon 0 [0]]).map (·.pending.length) = some 0 ∧
    ((State.setup { monsters := [wingedMinion.toMonster, summonedSkull.toMonster] } {}).run
      [.ignite 0 [0] (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.me.monsters.map (s.defOf .mine))) = some ([3200], [1900]) ∧
    ((State.setup { monsters := [wingedMinion.toMonster, babyDragon.toMonster] } {}).run
      [.ignite 0 [0] (some (.monster .mine 0))]).isSome = false := by
  decide +kernel

/-- 炎狱弓手：解放之后自己场上要还有表侧表示的「炎狱」怪兽，对方的不上升；可以解放自己，也可以解放别的炎族。炎狱婴儿：从手卡
送去墓地，自己场上 1 只炎属性怪兽上升 400。星因士 参宿七可以以自己为对象；星圣·柳宿增三被牛宿二特殊召唤时，自己场上的
「星圣」怪兽全部上升 500；暗黑胶体人召唤成功时必须选一只怪兽，场上只有自己的话是自己。逆卷的炎之精灵、钻头藤壶直接攻击给与
战斗伤害时上升 1000，攻击怪兽的话不诱发；炎龙、炎狱魔神给与战斗伤害时都上升。迪米克雷斯异虫反转时攻守上升 300。死镰杀手的
上升到回合结束 -/
theorem puzzle336_more_rules :
    ((State.setup { monsters := [flamvellArcher.toMonster, flamvellFiredog.toMonster] }
        { monsters := [flamvellFiredog.toMonster] }).run [.ignite 0 [0] none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.atkOf .opp))) = some ([2700], [1900]) ∧
    ((State.setup { monsters := [flamvellArcher.toMonster, lavalBurner.toMonster] } {}).run
      [.ignite 0 [1] none, .pass, .pass]).map (fun s => s.me.monsters.map (s.atkOf .mine)) = some [1800] ∧
    ((State.setup { monsters := [flamvellArcher.toMonster, lavalBurner.toMonster] } {}).run
      [.ignite 0 [0] none]).isSome = false ∧
    ((State.setup { hand := [flamvellBaby], monsters := [flamvellFiredog.toMonster] } {}).run
      [.activate 0 (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.me.grave.map (·.name))) = some ([2300], ["炎狱婴儿"]) ∧
    ((State.setup { hand := [satellarknightRigel], monsters := [satellarknightAlsahm.toMonster] } {}).run
      [.summon 0 [], .trigger 0 (some (.monster .mine 1)), .pass, .pass]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)) = some [1400, 2400] ∧
    ((State.setup { hand := [constellarAlgiedi, constellarAcubens] } {}).run
      [.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.hand 0 false)), .trigger 0 none, .pass, .pass]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)) = some [2100, 1300] ∧
    ((State.setup { hand := [darkJeroid] } {}).run
      [.summon 0 [], .trigger 0 (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)) = some [400] ∧
    ((State.setup { monsters := [ragingFlameSprite.toMonster, drillBarnacle.toMonster] }
        { monsters := [cyberDragon.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
        .attack 1 none, .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)) = some [1100, 1300] ∧
    ((State.setup { monsters := [ragingFlameSprite.toMonster] } { monsters := [ojamaBlack.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.length, s.opp.lp)) = some (0, 7900) ∧
    ((State.setup { monsters := [magnaDrago.toMonster, flamvellUruquizas.toMonster] }
        { monsters := [ojamaBlack.toMonster .defense] }).run
      [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
        .attack 0 none, .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.opp.lp)) = some ([1600, 2400], 5500) ∧
    ((State.setup { monsters := [wormDimikles.toMonster .faceDown] } {}).run
      [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.me.monsters.map (s.defOf .mine))) = some ([2000], [1700]) ∧
    ((State.setup { monsters := [dreadscytheHarvester.toMonster, insectKnight.toMonster, bigInsect.toMonster] } {}).run
      [.ignite 0 [1] none, .pass, .pass, .ignite 0 [1] none, .pass, .pass]).map
      (fun s => s.me.monsters.map (s.atkOf .mine)) = some [3300] := by
  decide +kernel

end YuGiOh.Puzzles
