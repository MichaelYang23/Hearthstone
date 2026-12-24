import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 476～500

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 476：真空鼬鼠

自己场上有里侧守备表示的真空鼬鼠（攻 500；反转：这回合对方不能发动魔法·陷阱卡）、血腥魔兽人（攻 1900）和双生精灵（攻 1900）；对手
盖放着神圣防护罩 -反射镜力- 和强制脱出装置，基本分 4300。

反转召唤真空鼬鼠。对手只能趁它的效果还没有处理时连锁强制脱出装置，把 1 只怪兽弹回手卡——这回合还没有通常召唤过，再召唤出来就行；之后
神圣防护罩 -反射镜力- 不能发动，500 + 1900 + 1900 = 4300。 -/

def puzzle476 (lp : Nat) : State :=
  State.setup { monsters := [whirlwindWeasel.toMonster .faceDown, vorseRaider.toMonster, geminiElf.toMonster] }
    { lp, spellTraps := [mirrorForce.toSet, compulsoryEvacuationDevice.toSet] }

theorem puzzle476_line :
    (puzzle476 4300).isLethal [.changePosition 0, .trigger 0 none, .activateSet 1 (some (.monster .mine 1)),
      .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle476_wins : (puzzle476 4300).Wins := by win_search

theorem puzzle476_lp4301 : ¬ (puzzle476 4301).Wins := by no_win_search

/-- 真空鼬鼠：魔法·陷阱卡都不能发动；声波干扰虫只限制魔法卡。对手的真空鼬鼠被攻击而反转的话，是自己这回合不能发动（主要阶段 2 里的
突进）；剧毒木乃伊没有这样的效果。大寒气限制的是发动它的一方，对手照样能发动 -/
theorem puzzle476_rules :
    let s := fun m h o t => State.setup { monsters := m, hand := h } { monsters := o, spellTraps := t };
    let weasel := whirlwindWeasel.toMonster .faceDown;
    let jammer := sonicJammer.toMonster .faceDown;
    let vorse := vorseRaider.toMonster;
    let flip := [Action.changePosition 0, .trigger 0 none, .pass, .pass];
    let up := [Action.toBattle, .pass, .activateSet 0 (some (.monster .mine 0))];
    let hit := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass,
      .pass, .toMain2, .activate 0 (some (.monster .mine 0))];
    let rush := rushRecklessly;
    let dev := [compulsoryEvacuationDevice.toSet];
    ((s [weasel] [] [] dev).run (flip ++ up)).isSome = false ∧
    ((s [weasel] [] [] [rush.toSet]).run (flip ++ up)).isSome = false ∧
    ((s [jammer] [] [] [rush.toSet]).run (flip ++ up)).isSome = false ∧
    ((s [jammer] [] [] dev).run (flip ++ up)).isSome = true ∧
    ((s [vorse] [rush] [weasel] []).run hit).isSome = false ∧
    ((s [vorse] [rush] [poisonMummy.toMonster .faceDown] []).run hit).isSome = true ∧
    ((s [vorse] [coldFeet, rush] [] []).run
      [.activate 0 none, .pass, .pass, .activate 0 (some (.monster .mine 0))]).isSome = false ∧
    ((s [vorse] [coldFeet] [] dev).run ([.activate 0 none, .pass, .pass] ++ up)).isSome = true := by decide +kernel

/-! ## 残局 477：魔钟洞

自己场上有利爪杀手（攻 1000）和血腥魔兽人（攻 1900），手卡有光神机-轰龙（8 星，攻 2900，可以只解放 1 只怪兽召唤，守备贯通）；对手场上
有守备表示的圣精灵（守 2000）和场地魔法魔钟洞（怪兽比对方多的一方不能攻击宣言，也不能发动怪兽的效果），基本分 900。

这次要解放 2 只召唤轰龙：双方各有 1 只怪兽，可以攻击，贯通正好 900。只解放 1 只的话自己有 2 只怪兽，不能攻击。 -/

def puzzle477 (lp : Nat) : State :=
  State.setup { monsters := [clawReacher.toMonster, vorseRaider.toMonster], hand := [majesticMechGoryu] }
    { lp, monsters := [mysticalElf.toMonster .defense], spellTraps := [faceUp mysticMine] }

theorem puzzle477_line :
    (puzzle477 900).isLethal [.summon 0 [0, 1], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0),
      .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle477_wins : (puzzle477 900).Wins := by win_search

theorem puzzle477_lp901 : ¬ (puzzle477 901).Wins := by no_win_search

/-- 魔钟洞：双方怪兽一样多的话可以攻击，打掉 1 只之后自己的怪兽多了，不能再攻击；启动炮司令官的起动效果、对手的栗子球和巨大老鼠也看
发动的时候哪一方的怪兽多。魔钟洞被旋风破坏之后没有限制 -/
theorem puzzle477_rules :
    let s := fun m h o oh => State.setup { monsters := m, hand := h }
      { monsters := o, hand := oh, spellTraps := [faceUp mysticMine], deck := [giantRat] };
    let b : List Action := [.toBattle, .pass, .pass];
    let hit := fun i j => [Action.attack i j, .pass, .pass, .pass, .pass];
    let kuri := [Action.attack 0 (some 0), .pass, .pass, .pass, .activate 0 none];
    let claw := clawReacher.toMonster;
    let vorse := vorseRaider.toMonster;
    let rat := giantRat.toMonster;
    let gun := launcherCommander.toMonster;
    let leo := leotron.toMonster;
    let float := [Action.trigger 0 none];
    let shot := [Action.ignite 0 [1] (some (.monster .opp 0))];
    ((s [vorse, claw] [] [claw] []).run (b ++ [.attack 0 (some 0)])).isSome = false ∧
    ((s [vorse, vorse] [] [claw, claw] []).run (b ++ hit 0 (some 0))).isSome = true ∧
    ((s [vorse, vorse] [] [claw, claw] []).run (b ++ hit 0 (some 0) ++ [.attack 1 (some 0)])).isSome = false ∧
    ((s [gun, leo] [] [vorse] []).run shot).isSome = false ∧
    ((s [gun, leo] [] [vorse, vorse] []).run shot).isSome = true ∧
    ((s [vorse] [] [claw] [kuriboh]).run (b ++ kuri)).isSome = true ∧
    ((s [vorse] [] [claw, claw] [kuriboh]).run (b ++ kuri)).isSome = false ∧
    ((s [vorse] [] [rat, claw] []).run (b ++ hit 0 (some 0) ++ float)).isSome = true ∧
    ((s [vorse] [] [rat, claw, claw] []).run (b ++ hit 0 (some 0) ++ float)).isSome = false ∧
    ((s [vorse, claw] [mysticalSpaceTyphoon] [claw] []).run ([.activate 0 (some (.spellTrap .opp 0)), .pass, .pass] ++
      b ++ [.attack 0 (some 0)])).isSome = true := by decide +kernel

/-! ## 残局 478：魔法族之里

自己场上有利爪杀手（攻 1000）和场地魔法魔法族之里（只有自己有魔法师族怪兽的话对方不能发动魔法卡；自己没有魔法师族怪兽的话自己不能
发动魔法卡），手卡有血腥魔兽人（攻 1900）、双生精灵（魔法师族，攻 1900）和突进（攻击力上升 700）；对手盖放着收缩（原本的攻击力变成
一半），基本分 3600。

召唤双生精灵，这样自己能发动突进，对手的收缩却不能发动：1900 + 700 + 1000 = 3600。召唤血腥魔兽人的话正好反过来。 -/

def puzzle478 (lp : Nat) : State :=
  State.setup { monsters := [clawReacher.toMonster], hand := [vorseRaider, geminiElf, rushRecklessly],
                spellTraps := [faceUp secretVillageOfTheSpellcasters] }
    { lp, spellTraps := [shrink.toSet] }

theorem puzzle478_line :
    (puzzle478 3600).isLethal [.summon 1 [], .pass, .pass, .activate 1 (some (.monster .mine 1)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle478_wins : (puzzle478 3600).Wins := by win_search

theorem puzzle478_lp3601 : ¬ (puzzle478 3601).Wins := by no_win_search

/-- 魔法族之里：双方都有魔法师族怪兽的话都能发动魔法卡，自己没有的话只限制自己；里侧表示的怪兽不算；陷阱卡不受限制 -/
theorem puzzle478_rules :
    let s := fun m o t => State.setup
      { monsters := m, hand := [rushRecklessly], spellTraps := [faceUp secretVillageOfTheSpellcasters] }
      { monsters := o, spellTraps := t };
    let gem := geminiElf.toMonster;
    let vorse := vorseRaider.toMonster;
    let down := geminiElf.toMonster .faceDown;
    let up := [Action.toBattle, .pass, .activateSet 0 (some (.monster .mine 0))];
    let mine := [Action.activate 0 (some (.monster .mine 0))];
    let rush := [rushRecklessly.toSet];
    ((s [gem] [] rush).run up).isSome = false ∧
    ((s [gem] [] rush).run mine).isSome = true ∧
    ((s [gem] [] [compulsoryEvacuationDevice.toSet]).run up).isSome = true ∧
    ((s [vorse] [] rush).run up).isSome = true ∧
    ((s [vorse] [] rush).run mine).isSome = false ∧
    ((s [gem] [gem] rush).run up).isSome = true ∧
    ((s [gem] [gem] rush).run mine).isSome = true ∧
    ((s [vorse] [gem] rush).run mine).isSome = false ∧
    ((s [vorse, down] [] rush).run mine).isSome = false ∧
    ((s [gem] [down] rush).run up).isSome = false := by decide +kernel

/-! ## 残局 479：超次元机器人 银河破坏王

自己场上有超次元机器人 银河破坏王（10 阶，攻 5000，有 1 个超量素材；1 回合 1 次，把 1 个素材取除，对方场上的魔法·陷阱卡全部破坏，
对方不能对应这个效果的发动把魔法·陷阱卡发动），手卡有血腥魔兽人（攻 1900）；对手场上有恶魔召唤（攻 2500），盖放着强制脱出装置和
神圣防护罩 -反射镜力-，基本分 4400。

马上发动银河破坏王的效果：对手不能连锁，两张陷阱卡都被破坏；之后召唤血腥魔兽人，2500 + 1900 = 4400。先召唤的话，对手会趁召唤成功
时把银河破坏王弹回去。 -/

def puzzle479 (lp : Nat) : State :=
  State.setup { monsters := [{ superdimensionalRobotGalaxyDestroyer.toMonster with
                  xyzMats := [(nightExpressKnight, false)] }], hand := [vorseRaider] }
    { lp, monsters := [summonedSkull.toMonster],
      spellTraps := [compulsoryEvacuationDevice.toSet, mirrorForce.toSet] }

theorem puzzle479_line :
    (puzzle479 4400).isLethal [.ignite 0 [0] none, .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle479_wins : (puzzle479 4400).Wins := by win_search

theorem puzzle479_lp4401 : ¬ (puzzle479 4401).Wins := by no_win_search

/-- 超次元机器人 银河破坏王：对手不能用魔法·陷阱卡连锁（天罚也不行），怪兽的效果（D.D.乌鸦）可以；只管下一环，D.D.乌鸦发动之后强制脱出
装置就能连锁在它的上面 -/
theorem puzzle479_rules :
    let s := fun oh t => State.setup
      { monsters := [{ superdimensionalRobotGalaxyDestroyer.toMonster with
          xyzMats := [(nightExpressKnight, false), (nightExpressKnight, false)] }] }
      { hand := oh, spellTraps := t };
    let dev := compulsoryEvacuationDevice.toSet;
    let up := some (Target.monster .mine 0);
    let crow := Action.activate 0 (some (.grave .mine 0 .main));
    ((s [] [dev]).run [.ignite 0 [0] none, .activateSet 0 up]).isSome = false ∧
    ((s [] [rushRecklessly.toSet, dev]).run [.ignite 0 [0] none, .activateSet 0 up]).isSome = false ∧
    ((s [clawReacher] [divineWrath.toSet]).run [.ignite 0 [0] none, .activateSet 0 none [0]]).isSome = false ∧
    ((s [dDCrow] [dev]).run [.ignite 0 [0] none, crow]).isSome = true ∧
    ((s [dDCrow] [dev]).run [.ignite 0 [0] none, crow, .pass, .activateSet 0 up]).isSome = true ∧
    ((s [] [dev, faceUp secretVillageOfTheSpellcasters]).run [.ignite 0 [0] none, .pass, .pass]).map
      (fun s => (s.opp.spellTraps.length, s.me.monsters.map (·.xyzMats.length))) = some (0, [1]) ∧
    ((s [] [dev]).run [.ignite 0 [0] none, .pass, .pass, .ignite 0 [0] none]).isSome = false := by decide +kernel

/-! ## 残局 480：自然竹笋

自己场上有自然壁（「自然」怪兽，攻 1500）和利爪杀手（攻 1000），手卡有自然竹笋（5 星，攻 2000；把「自然」怪兽解放作上级召唤的话，
对方不能发动魔法·陷阱卡）；对手场上没有怪兽，盖放着神圣防护罩 -反射镜力- 和强制脱出装置，基本分 3000。

解放攻击力高的自然壁：2000 + 1000 = 3000，两张陷阱卡都发动不了。解放利爪杀手的话看起来有 3500，但是神圣防护罩会把它们全部破坏。 -/

def puzzle480 (lp : Nat) : State :=
  State.setup { monsters := [naturiaCliff.toMonster, clawReacher.toMonster], hand := [naturiaBambooShoot] }
    { lp, spellTraps := [mirrorForce.toSet, compulsoryEvacuationDevice.toSet] }

theorem puzzle480_line :
    (puzzle480 3000).isLethal [.summon 0 [0], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle480_wins : (puzzle480 3000).Wins := by win_search

theorem puzzle480_lp3001 : ¬ (puzzle480 3001).Wins := by no_win_search

/-- 自然竹笋：解放的不是「自然」怪兽、或者不是上级召唤的话没有限制；召唤成功时激流葬已经不能发动，手卡的栗子球可以。木鳞龙的鳞片（这回合对方
不能发动陷阱卡）和地龟的光藓（这回合对方不能发动怪兽的效果）：自己场上要有「自然」怪兽 -/
theorem puzzle480_rules :
    let s := fun h m oh t => State.setup { monsters := m, hand := h } { hand := oh, spellTraps := t };
    let cliff := naturiaCliff.toMonster;
    let claw := clawReacher.toMonster;
    let vorse := vorseRaider.toMonster;
    let boo := naturiaBambooShoot;
    let tor := torrentialTribute.toSet;
    let dev := compulsoryEvacuationDevice.toSet;
    let up := [Action.toBattle, .pass, .activateSet 0 (some (.monster .mine 0))];
    let kuri := [Action.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .activate 0 none];
    let cast := [Action.activate 0 none, .pass, .pass];
    ((s [boo] [cliff] [] [tor]).run [.summon 0 [0], .pass, .activateSet 0 none]).isSome = false ∧
    ((s [boo] [claw] [] [tor]).run [.summon 0 [0], .pass, .activateSet 0 none]).isSome = true ∧
    ((s [boo] [cliff] [kuriboh] []).run ([.summon 0 [0], .pass, .pass] ++ kuri)).isSome = true ∧
    ((s [] [boo.toMonster] [] [dev]).run up).isSome = true ∧
    ((s [barkionsBark] [cliff] [] [dev]).run (cast ++ up)).isSome = false ∧
    ((s [barkionsBark] [cliff] [] [rushRecklessly.toSet]).run (cast ++ up)).isSome = true ∧
    ((s [barkionsBark] [vorse] [] []).run cast).isSome = false ∧
    ((s [landoisesLuminousMoss] [cliff] [kuriboh] []).run (cast ++ kuri)).isSome = false ∧
    ((s [landoisesLuminousMoss] [cliff] [] [dev]).run (cast ++ up)).isSome = true ∧
    ((s [landoisesLuminousMoss] [vorse] [] []).run cast).isSome = false := by decide +kernel

/-! ## 残局 481：惩罚游戏！

自己场上有血腥魔兽人（攻 1900），手卡有利爪杀手（攻 1000），盖放着强欲的赠物（对方抽 2 张卡）和惩罚游戏！（对方的手卡是 4 张的时候才能
发动，选择「对方下个抽卡阶段不能抽卡」或者「这回合对方不能发动魔法·陷阱卡」）；对手有 2 张手卡，盖放着神圣防护罩 -反射镜力-，
基本分 2900。

先发动强欲的赠物让对手的手卡变成 4 张，惩罚游戏！就能发动了，之后神圣防护罩 -反射镜力- 不能发动，1900 + 1000 = 2900。 -/

def puzzle481 (lp : Nat) : State :=
  State.setup { monsters := [vorseRaider.toMonster], hand := [clawReacher],
                spellTraps := [theGiftOfGreed.toSet, penaltyGame.toSet] }
    { lp, hand := [vorseRaider, vorseRaider], deck := [vorseRaider, vorseRaider, vorseRaider],
      spellTraps := [mirrorForce.toSet] }

theorem puzzle481_line :
    (puzzle481 2900).isLethal [.activateSet 0 none, .pass, .pass, .activateSet 0 (some (.alt 0)), .pass, .pass,
      .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle481_wins : (puzzle481 2900).Wins := by win_search

theorem puzzle481_lp2901 : ¬ (puzzle481 2901).Wins := by no_win_search

/-- 惩罚游戏！：对方的手卡是 3 张、5 张的时候不能发动；选前一个效果的话没有这样的限制；它的发动可以被连锁。静寂之圣者、平稳之贤者的效果从
下个回合开始，这回合什么都没有变 -/
theorem puzzle481_rules :
    let s := fun n m o t => State.setup { monsters := [m], spellTraps := [penaltyGame.toSet] }
      { monsters := o, hand := List.replicate n vorseRaider, spellTraps := t };
    let vorse := vorseRaider.toMonster;
    let claw := [clawReacher.toMonster];
    let lock := [Action.activateSet 0 (some (.alt 0)), .pass, .pass];
    let up := [Action.toBattle, .pass, .activateSet 0 (some (.monster .mine 0))];
    let late := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass,
      .pass, .toMain2];
    let dev := [compulsoryEvacuationDevice.toSet];
    ((s 3 vorse [] dev).run lock).isSome = false ∧
    ((s 5 vorse [] dev).run lock).isSome = false ∧
    ((s 4 vorse [] dev).run lock).isSome = true ∧
    ((s 4 vorse [] dev).run (lock ++ up)).isSome = false ∧
    ((s 4 vorse [] dev).run ([.activateSet 0 none, .pass, .pass] ++ up)).isSome = true ∧
    ((s 4 vorse [] dev).run [.activateSet 0 (some (.alt 0)), .activateSet 0 (some (.monster .mine 0))]).isSome = true ∧
    ((s 0 sageOfSilence.toMonster claw dev).run late).isSome = true ∧
    ((s 0 sageOfStillness.toMonster claw dev).run late).isSome = true := by decide +kernel

end YuGiOh.Puzzles
