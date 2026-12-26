import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 126～150

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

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

theorem puzzle126_wins : (puzzle126 600).Wins := by win_search

theorem puzzle126_lp601 : ¬ (puzzle126 601).Wins := by no_win_search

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

theorem puzzle127_wins : (puzzle127 [destinyHERODunker, destinyHERODunker] 1900).Wins := by win_search

theorem puzzle127_lp1901 : ¬ (puzzle127 [destinyHERODunker, destinyHERODunker] 1901).Wins := by no_win_search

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

theorem puzzle128_wins : (puzzle128 1800).Wins := by win_search

theorem puzzle128_lp1801 : ¬ (puzzle128 1801).Wins := by no_win_search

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

theorem puzzle129_wins : (puzzle129 [archfiendSoldier] 3500).Wins := by win_search

theorem puzzle129_lp3501 : ¬ (puzzle129 [archfiendSoldier] 3501).Wins := by no_win_search

/-- 卡组没有卡的话不能发动（抽不了卡），只有 3100 -/
theorem puzzle129_noDeck : (puzzle129 [] 3100).Wins ∧ ¬ (puzzle129 [] 3101).Wins := ⟨by win_search, by no_win_search⟩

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

theorem puzzle130_wins : (puzzle130 3800).Wins := by win_search

theorem puzzle130_lp3801 : ¬ (puzzle130 3801).Wins := by no_win_search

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

theorem puzzle131_wins : (puzzle131 3700).Wins := by win_search

theorem puzzle131_lp3701 : ¬ (puzzle131 3701).Wins := by no_win_search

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
  win_search

theorem puzzle132_lp2301 :
    ¬ (puzzle132 [blueEyesWhiteDragon, blueEyesWhiteDragon, blueEyesWhiteDragon] 2301).Wins := by no_win_search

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

theorem puzzle133_wins : (puzzle133 [acrobatMonkey, celticGuardian, potOfGreed, ookazi] 500).Wins := by win_search

theorem puzzle133_lp501 : ¬ (puzzle133 [acrobatMonkey, celticGuardian, potOfGreed, ookazi] 501).Wins := by
  no_win_search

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

theorem puzzle134_wins : (puzzle134 [trapHole.toSet, potOfGreed.toSet, mirrorForce.toSet] 2400).Wins := by win_search

theorem puzzle134_lp2401 : ¬ (puzzle134 [trapHole.toSet, potOfGreed.toSet, mirrorForce.toSet] 2401).Wins := by
  no_win_search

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

theorem puzzle135_wins : (puzzle135 4000).Wins := by win_search

theorem puzzle135_lp4001 : ¬ (puzzle135 4001).Wins := by no_win_search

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

theorem puzzle136_wins : (puzzle136 [ookazi] 3800).Wins := by win_search

theorem puzzle136_lp3801 : ¬ (puzzle136 [ookazi] 3801).Wins := by no_win_search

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
  win_search

theorem puzzle137_lp2801 :
    ¬ (puzzle137 [ookazi, hinotama] [blueEyesWhiteDragon.toMonster, acrobatMonkey.toMonster .faceDown] 2801).Wins := by
  no_win_search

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

theorem puzzle138_wins : (puzzle138 [] [] 4800).Wins := by win_search

theorem puzzle138_lp4801 : ¬ (puzzle138 [] [] 4801).Wins := by no_win_search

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

theorem puzzle139_wins : (puzzle139 [ookazi, hinotama] 2900).Wins := by win_search

theorem puzzle139_lp2901 : ¬ (puzzle139 [ookazi, hinotama] 2901).Wins := by no_win_search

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

theorem puzzle140_wins : (puzzle140 [beanSoldier, wattkid] 2500).Wins := by win_search

theorem puzzle140_lp2501 : ¬ (puzzle140 [beanSoldier, wattkid] 2501).Wins := by no_win_search

/-- 卡组里没有「电气」怪兽的话只有 2000 -/
theorem puzzle140_noWatt : (puzzle140 [beanSoldier] 2000).Wins ∧ ¬ (puzzle140 [beanSoldier] 2001).Wins :=
  ⟨by win_search, by no_win_search⟩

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

/-- 超巨齿鲨攻击杂技猴，效果以青眼白龙为对象破坏（发动的时候杂技猴还在场上：`State.strike`）；基因狼人直接攻击 -/
theorem puzzle141_line :
    (puzzle141 3900).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 (some (.monster .opp 1)), .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle141_wins : (puzzle141 3900).Wins := by win_search

theorem puzzle141_lp3901 : ¬ (puzzle141 3901).Wins := by no_win_search

/-- 选发效果（可以不发动）；不能以自己的怪兽为对象，也不能以要被战斗破坏、还在场上的杂技猴为对象（`State.unaimable`）；里侧表示的怪兽
也可以破坏，杂技猴在这之后才被战斗破坏 -/
theorem puzzle141_rules :
    ((puzzle141 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map Pend.name, (s.step .pass).isSome, s.opp.lp)) =
      some (["古代鲨 超巨齿鲨"], true, 6100) ∧
    (puzzle141 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 (some (.monster .mine 0))] = none ∧
    (puzzle141 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 (some (.monster .opp 0))] = none ∧
    ((State.setup { monsters := [hyperAncientSharkMegalodon.toMonster] }
      { monsters := [acrobatMonkey.toMonster, celticGuardian.toMonster .faceDown] }).run [.toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 (some (.monster .opp 1)), .pass, .pass]).map
      (fun s => s.opp.grave.map Card.name) = some ["精灵剑士", "杂技猴"] := by decide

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

theorem puzzle142_wins : (puzzle142 [kuriboh, acrobatMonkey] 4200).Wins := by win_search

theorem puzzle142_lp4201 : ¬ (puzzle142 [kuriboh, acrobatMonkey] 4201).Wins := by no_win_search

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
  win_search

theorem puzzle143_lp3701 : ¬ (puzzle143 [ookazi] [darkfireSoldier1, potOfGreed, darkfireSoldier2] 3701).Wins := by
  no_win_search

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

theorem puzzle144_wins : (puzzle144 3600).Wins := by win_search

theorem puzzle144_lp3601 : ¬ (puzzle144 3601).Wins := by no_win_search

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

theorem puzzle145_wins : (puzzle145 6400).Wins := by win_search

theorem puzzle145_lp6401 : ¬ (puzzle145 6401).Wins := by no_win_search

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

theorem puzzle146_wins : (puzzle146 2400).Wins := by win_search

theorem puzzle146_lp2401 : ¬ (puzzle146 2401).Wins := by no_win_search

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

theorem puzzle147_wins : (puzzle147 1900).Wins := by win_search

theorem puzzle147_lp1901 : ¬ (puzzle147 1901).Wins := by no_win_search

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

theorem puzzle148_wins : (puzzle148 2600).Wins := by win_search

theorem puzzle148_lp2601 : ¬ (puzzle148 2601).Wins := by no_win_search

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

theorem puzzle149_wins : (puzzle149 2600).Wins := by win_search

theorem puzzle149_lp2601 : ¬ (puzzle149 2601).Wins := by no_win_search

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

theorem puzzle150_wins : (puzzle150 3600).Wins := by win_search

theorem puzzle150_lp3601 : ¬ (puzzle150 3601).Wins := by no_win_search

/-- 战线复归选不了连接怪兽；守备表示特殊召唤的左旗一诱发；死者苏生的话是攻击表示 -/
theorem puzzle150_rules :
    (puzzle150 8000).run [.activateSet 0 (some (.grave .mine 0 (.col 2)))] = none ∧
    ((puzzle150 8000).run [.activateSet 0 (some (.grave .mine 1)), .pass, .pass]).map
      (fun s => (s.me.monsters.map fun m => (m.name, m.pos), s.pending.map Pend.name)) =
      some ([("星因士 左旗一", .defense)], ["星因士 左旗一"]) ∧
    ((puzzle150 8000).run [.activate 0 (some (.grave .mine 1)), .pass, .pass]).map
      (fun s => s.me.monsters.map fun m => (m.name, m.pos)) = some [("星因士 左旗一", .attack)] := by decide

end YuGiOh.Puzzles
