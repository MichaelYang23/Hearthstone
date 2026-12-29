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

/-! ## 残局 482：夜摄

自己场上有双生精灵（攻 1900），手卡有夜摄（以对方盖放的 1 张魔法·陷阱卡为对象破坏，对方不能对应这个发动把那张卡发动）、旋风和
昼夜的大火灾（800 伤害）；对手盖放着绒儿的魔法阵（这回合自己不受效果伤害）和炸裂装甲，基本分 2700。

先用夜摄破坏绒儿的魔法阵：它不能连锁发动。用旋风的话对手会连锁把它发动，大火灾就没有用了。之后旋风破坏炸裂装甲，800 + 1900 = 2700。 -/

def puzzle482 (lp : Nat) : State :=
  State.setup { monsters := [geminiElf.toMonster], hand := [nightBeam, mysticalSpaceTyphoon, ookazi] }
    { lp, spellTraps := [pikerusCircleOfEnchantment.toSet, sakuretsuArmor.toSet] }

theorem puzzle482_line :
    (puzzle482 2700).isLethal [.activate 0 (some (.spellTrap .opp 0)), .pass, .pass,
      .activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle482_wins : (puzzle482 2700).Wins := by win_search

theorem puzzle482_lp2701 : ¬ (puzzle482 2701).Wins := by no_win_search

/-- 夜摄：作为对象的那张卡不能连锁，旋风的话可以；这个限制只管紧接着的一环，对手先连锁别的卡，之后那张卡又能发动了；只能以盖放的卡为
对象。绒儿的魔法阵：不受效果伤害，战斗伤害照样受；自己用火炎地狱时自己的 500 伤害也不受 -/
theorem puzzle482_rules :
    let s := fun h t => State.setup { monsters := [geminiElf.toMonster], hand := h } { spellTraps := t };
    let pik := pikerusCircleOfEnchantment.toSet;
    let ced := compulsoryEvacuationDevice.toSet;
    let bar := faceUp spiritBarrier;
    let shot := fun i => [Action.activate 0 (some (.spellTrap .opp i))];
    let lps := fun (o : Option State) => o.map fun t => (t.me.lp, t.opp.lp);
    ((s [nightBeam] [pik]).run (shot 0 ++ [.activateSet 0 none])).isSome = false ∧
    ((s [mysticalSpaceTyphoon] [pik]).run (shot 0 ++ [.activateSet 0 none])).isSome = true ∧
    ((s [nightBeam] [pik, ced]).run (shot 0 ++ [.activateSet 1 (some (.monster .mine 0)), .pass,
      .activateSet 0 none])).isSome = true ∧
    ((s [nightBeam] [bar]).run (shot 0)).isSome = false ∧
    ((s [mysticalSpaceTyphoon] [bar]).run (shot 0)).isSome = true ∧
    lps ((s [ookazi] [pik]).run [.activate 0 none, .activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass]) = some (8000, 6100) ∧
    lps ((State.setup { hand := [tremendousFire], spellTraps := [pik] } {}).run
      [.activateSet 0 none, .pass, .pass, .activate 0 none, .pass, .pass]) = some (8000, 7000) := by decide +kernel

/-- 不受伤害的各种卡。神圣生命防护罩：不受对方的卡造成的伤害，怪兽不会被战斗破坏；羽翼棉花（手卡）、阻碍番茄（墓地，只能在对方回合
发动）：不受效果伤害；武神器-冲津（墓地，把手卡的「武神」怪兽送去墓地）：不受伤害；急袭猛禽-战备要墓地有「急袭猛禽」怪兽；钢铁巨兵：
守备力上升 1000，不受对方的卡的效果伤害 -/
theorem puzzle482_more_rules :
    let s := fun h o m => State.setup { monsters := [geminiElf.toMonster], hand := h } { o with monsters := m };
    let lps := fun (o : Option State) => o.map fun t => (t.me.lp, t.opp.lp);
    let steel := { giantSoldierOfSteel.toMonster .defense with xyzMats := [(giantSoldierOfStone, false)] };
    let fire : List Action := [.activate 0 none];
    let hit := fun (t : Option Nat) =>
      [Action.pass, .pass, .toBattle, .pass, .pass, .attack 0 t, .pass, .pass, .pass, .pass];
    let holy : Player := { spellTraps := [hallowedLifeBarrier.toSet], hand := [clawReacher] };
    let fox : Player := { grave := [bujingiFox], hand := [bujingiWolf] };
    lps ((s [ookazi] holy [clawReacher.toMonster]).run (fire ++ [.activateSet 0 none [0]] ++ hit (some 0))) =
      some (8000, 8000) ∧
    ((s [ookazi] holy [clawReacher.toMonster]).run (fire ++ [.activateSet 0 none [0]] ++ hit (some 0))).map
      (·.opp.monsters.length) = some 1 ∧
    lps ((s [ookazi] { hand := [hanewata] } []).run (fire ++ [.activate 0 none] ++ hit none)) = some (8000, 6100) ∧
    lps ((s [ookazi] { grave := [interceptomato] } []).run (fire ++ [.activateGrave 0 none] ++ hit none)) =
      some (8000, 6100) ∧
    ((State.setup { grave := [interceptomato] } {}).run [.activateGrave 0 none]).isSome = false ∧
    lps ((s [ookazi] fox []).run (fire ++ [.activateGrave 0 none [0]] ++ hit none)) = some (8000, 8000) ∧
    ((s [ookazi] { fox with hand := [clawReacher] } []).run (fire ++ [.activateGrave 0 none [0]])).isSome = false ∧
    ((s [ookazi] { grave := [raidraptorReadiness, clawReacher] } []).run
      (fire ++ [.activateGrave 0 none])).isSome = false ∧
    ((s [ookazi] {} [steel]).run (fire ++ [.quick 0 none [0], .pass, .pass])).map
      (fun t => (t.opp.lp, t.opp.monsters.map (t.defOf .opp ·))) = some (8000, [3000]) := by decide +kernel

/-! ## 残局 483：电力军曹

自己场上有电力军曹（攻 1600；1 回合 1 次，以对方盖放的 1 张魔法·陷阱卡为对象，这张卡表侧表示存在期间那张卡不能发动），手卡有
血腥魔兽人（攻 1900，兽战士族）和炎舞-「玉衡」（以对方盖放的 1 张魔法·陷阱卡为对象发动，对方不能对应这个发动把那张卡发动；这张卡在场上
存在期间那张卡不能发动，自己的兽战士族怪兽攻击力上升 100）；对手盖放着神圣防护罩 -反射镜力- 和强制脱出装置，基本分 3600。

玉衡封住强制脱出装置，电力军曹封住神圣防护罩 -反射镜力-：1600 + 2000 = 3600。反过来的话对手会连锁电力军曹的效果发动强制脱出装置。 -/

def puzzle483 (lp : Nat) : State :=
  State.setup { monsters := [sergeantElectro.toMonster], hand := [vorseRaider, fireFormationGyokkou] }
    { lp, spellTraps := [mirrorForce.toSet, compulsoryEvacuationDevice.toSet] }

theorem puzzle483_line :
    (puzzle483 3600).isLethal [.activate 1 (some (.cards [⟨.opp, false, 1⟩])), .pass, .pass,
      .ignite 0 [] (some (.cards [⟨.opp, false, 0⟩])), .pass, .pass, .summon 0 [], .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle483_wins : (puzzle483 3600).Wins := by win_search

theorem puzzle483_lp3601 : ¬ (puzzle483 3601).Wins := by no_win_search

/-- 电力军曹：作为对象的卡可以连锁发动，处理完之后就不能发动了；电力军曹作为祭品离场的话又能发动。炎舞-「玉衡」：作为对象的卡不能连锁，
兽战士族怪兽的攻击力上升 100；玉衡被旋风破坏的话那张卡又能发动 -/
theorem puzzle483_rules :
    let s := fun h t => State.setup
      { monsters := [sergeantElectro.toMonster, vorseRaider.toMonster], hand := h } { spellTraps := t };
    let ced := compulsoryEvacuationDevice.toSet;
    let one := fun i => some (Target.cards [⟨.opp, false, i⟩]);
    let jam := fun i => Action.ignite 0 [] (one i);
    let gyo := fun i => Action.activate 0 (one i);
    let back := Action.activateSet 0 (some (.monster .mine 0));
    let up := [Action.toBattle, .pass, back];
    let dn := [Action.pass, .pass];
    ((s [] [ced]).run up).isSome = true ∧
    ((s [] [ced]).run ([jam 0] ++ dn ++ up)).isSome = false ∧
    ((s [] [ced]).run [jam 0, back]).isSome = true ∧
    ((s [fireFormationGyokkou] [ced]).run [gyo 0, back]).isSome = false ∧
    ((s [fireFormationGyokkou] [ced]).run ([gyo 0] ++ dn ++ up)).isSome = false ∧
    ((s [fireFormationGyokkou] [ced]).run ([gyo 0] ++ dn)).map (·.atksOf .mine) = some [1600, 2000] ∧
    ((s [fireFormationGyokkou, mysticalSpaceTyphoon] [ced]).run ([gyo 0] ++ dn ++
      [.activate 0 (some (.spellTrap .mine 0))] ++ dn ++ up)).isSome = true ∧
    ((s [summonedSkull] [ced]).run ([jam 0] ++ dn ++ [.summon 0 [0]] ++ dn ++ up)).isSome = true ∧
    ((s [summonedSkull] [ced]).run ([jam 0] ++ dn ++ [.summon 0 [1]] ++ dn ++ up)).isSome = false := by decide +kernel

/-- 电力军曹的对象要在魔法与陷阱区域（盖放的场地魔法卡不行，炎舞-「玉衡」可以），1 回合只能用 1 次，不能以表侧表示的卡为对象 -/
theorem puzzle483_more_rules :
    let s := fun h t => State.setup
      { monsters := [sergeantElectro.toMonster, vorseRaider.toMonster], hand := h } { spellTraps := t };
    let ced := compulsoryEvacuationDevice.toSet;
    let one := fun i => some (Target.cards [⟨.opp, false, i⟩]);
    let jam := fun i => Action.ignite 0 [] (one i);
    ((s [] [mysticMine.toSet]).run [jam 0]).isSome = false ∧
    ((s [fireFormationGyokkou] [mysticMine.toSet]).run [.activate 0 (one 0)]).isSome = true ∧
    ((s [] [ced, ced]).run [jam 0, .pass, .pass]).isSome = true ∧
    ((s [] [ced, ced]).run [jam 0, .pass, .pass, jam 1]).isSome = false ∧
    ((s [] [faceUp spiritBarrier]).run [jam 0]).isSome = false := by decide +kernel

/-! ## 残局 484：心镇壶

自己场上有恶魔召唤（攻 2500），盖放着心镇壶（以场上盖放的 2 张魔法·陷阱卡为对象，这张卡在场上存在期间那些卡不能发动）和心镇壶的
复制品（以场上盖放的 1 张魔法·陷阱卡为对象，双方都不能对应这个发动把卡的效果发动）；对手盖放着神圣防护罩 -反射镜力-、强制脱出装置和
炸裂装甲，基本分 2500。

先用复制品封住强制脱出装置，对手什么都不能连锁；再用心镇壶封住另外两张。 -/

def puzzle484 (lp : Nat) : State :=
  State.setup { monsters := [summonedSkull.toMonster], spellTraps := [xingZhenHu.toSet, xingZhenHuReplica.toSet] }
    { lp, spellTraps := [mirrorForce.toSet, compulsoryEvacuationDevice.toSet, sakuretsuArmor.toSet] }

theorem puzzle484_line :
    (puzzle484 2500).isLethal [.activateSet 1 (some (.cards [⟨.opp, false, 1⟩])), .pass, .pass,
      .activateSet 0 (some (.cards [⟨.opp, false, 0⟩, ⟨.opp, false, 2⟩])), .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle484_wins : (puzzle484 2500).Wins := by win_search

theorem puzzle484_lp2501 : ¬ (puzzle484 2501).Wins := by no_win_search

/-- 心镇壶：对象是双方盖放的 2 张卡（自己的也可以，它自己不行），不够 2 张不能发动；作为对象的卡可以连锁发动，剩下的那张照样被封住；心镇壶
被旋风破坏之后又能发动。心镇壶的复制品：对手不能连锁任何卡，只封住 1 张 -/
theorem puzzle484_rules :
    let s := fun m o h => State.setup
      { monsters := [vorseRaider.toMonster], spellTraps := m, hand := h } { spellTraps := o };
    let ced := compulsoryEvacuationDevice.toSet;
    let jar := xingZhenHu.toSet;
    let rep := xingZhenHuReplica.toSet;
    let foes := [Action.activateSet 0 (some (.cards [⟨.opp, false, 0⟩, ⟨.opp, false, 1⟩]))];
    let both := [Action.activateSet 0 (some (.cards [⟨.mine, false, 1⟩, ⟨.opp, false, 0⟩]))];
    let one := [Action.activateSet 0 (some (.cards [⟨.opp, false, 0⟩]))];
    let back := fun i => [Action.activateSet i (some (.monster .mine 0))];
    let up := fun i => [Action.toBattle, .pass] ++ back i;
    let dn := [Action.pass, .pass];
    ((s [jar] [ced, ced] []).run (foes ++ back 0)).isSome = true ∧
    ((s [jar] [ced, ced] []).run (foes ++ dn ++ up 0)).isSome = false ∧
    ((s [jar] [ced, ced] []).run (foes ++ dn ++ up 1)).isSome = false ∧
    ((s [jar] [ced] []).run one).isSome = false ∧
    ((s [jar, ced] [ced] []).run (both ++ dn ++ back 0)).isSome = false ∧
    ((s [jar, ced] [ced] [mysticalSpaceTyphoon]).run (both ++ dn ++
      [.activate 0 (some (.spellTrap .mine 1))] ++ dn ++ back 0)).isSome = true ∧
    ((s [rep] [ced, ced] []).run (one ++ back 0)).isSome = false ∧
    ((s [jar] [ced, ced, sevenToolsOfTheBandit.toSet] []).run (foes ++ [.activateSet 2 none])).isSome = true ∧
    ((s [rep] [ced, sevenToolsOfTheBandit.toSet] []).run (one ++ [.activateSet 1 none])).isSome = false ∧
    ((s [rep] [ced, ced] []).run (one ++ dn ++ up 0)).isSome = false ∧
    ((s [rep] [ced, ced] []).run (one ++ dn ++ up 1)).isSome = true := by decide +kernel

/-! ## 残局 485：拘束足

自己场上有血腥魔兽人（攻 1900），手卡有死者苏生，墓地有拘束足（召唤·反转·特殊召唤成功时场上盖放的魔法·陷阱卡全部回到手卡；把
墓地的这张卡除外，以对方盖放的 1 张魔法·陷阱卡为对象，这回合那张卡不能发动）和青眼白龙（攻 3000）；对手盖放着神圣防护罩 -反射镜力-，
基本分 4900。

把拘束足从墓地除外封住神圣防护罩，死者苏生留给青眼白龙：1900 + 3000 = 4900。复活拘束足也能让神圣防护罩回到手卡，但是它只有 800 攻击力。 -/

def puzzle485 (lp : Nat) : State :=
  State.setup { monsters := [vorseRaider.toMonster], hand := [monsterReborn],
                grave := [holdingLegs, blueEyesWhiteDragon] }
    { lp, spellTraps := [mirrorForce.toSet] }

theorem puzzle485_line :
    (puzzle485 4900).isLethal [.activateGrave 0 (some (.cards [⟨.opp, false, 0⟩])), .pass, .pass,
      .activate 0 (some (.grave .mine 0 .main)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle485_wins : (puzzle485 4900).Wins := by win_search

theorem puzzle485_lp4901 : ¬ (puzzle485 4901).Wins := by no_win_search

/-- 拘束足：双方盖放的卡都回到手卡，表侧表示的不管；墓地的效果封住的卡这回合都不能发动，那张卡可以连锁发动，不能以表侧表示的卡为对象 -/
theorem puzzle485_rules :
    let s := fun h g m o => State.setup { hand := h, grave := g, spellTraps := m, monsters := [vorseRaider.toMonster] }
      { spellTraps := o };
    let ced := compulsoryEvacuationDevice.toSet;
    let sets := fun (o : Option State) => o.map fun t => (t.me.hand.map (·.name), t.opp.hand.map (·.name),
      t.opp.spellTraps.map (·.card.name));
    let jam := Action.activateGrave 0 (some (.cards [⟨.opp, false, 0⟩]));
    let back := Action.activateSet 0 (some (.monster .mine 0));
    let rise := [Action.trigger 0 none, .pass, .pass];
    sets ((s [monsterReborn] [holdingLegs] [ced] [ced, faceUp spiritBarrier, sakuretsuArmor.toSet]).run
      ([.activate 0 (some (.grave .mine 0 .main)), .pass, .pass] ++ rise)) =
      some (["强制脱出装置"], ["强制脱出装置", "炸裂装甲"], ["灵魂障壁"]) ∧
    sets ((s [holdingLegs] [] [ced] [ced]).run ([.summon 0 []] ++ rise)) =
      some (["强制脱出装置"], ["强制脱出装置"], []) ∧
    ((s [] [holdingLegs] [] [ced]).run [jam, .pass, .pass, .toBattle, .pass, back]).isSome = false ∧
    ((s [] [holdingLegs] [] [ced]).run [jam, back]).isSome = true ∧
    ((s [] [holdingLegs] [] [faceUp spiritBarrier]).run [jam]).isSome = false := by decide +kernel

/-! ## 残局 486：元素英雄 荒野侠

自己场上有血腥魔兽人（攻 1900），手卡有元素英雄 荒野侠（攻 1500；不受陷阱卡的效果影响）、双生精灵（攻 1900）和突进（攻击力上升 700）；
对手盖放着神圣防护罩 -反射镜力- 和强制脱出装置，基本分 2200。

召唤荒野侠，把突进用在它身上：神圣防护罩和强制脱出装置都对它没有作用，1500 + 700 = 2200。 -/

def puzzle486 (lp : Nat) : State :=
  State.setup { monsters := [vorseRaider.toMonster], hand := [elementalHEROWildheart, geminiElf, rushRecklessly] }
    { lp, spellTraps := [mirrorForce.toSet, compulsoryEvacuationDevice.toSet] }

theorem puzzle486_line :
    (puzzle486 2200).isLethal [.summon 0 [], .pass, .pass, .activate 1 (some (.monster .mine 1)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 1 none, .pass, .activateSet 0 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle486_wins : (puzzle486 2200).Wins := by win_search

theorem puzzle486_lp2201 : ¬ (puzzle486 2201).Wins := by no_win_search

/-- 元素英雄 荒野侠：神圣防护罩 -反射镜力-、炸裂装甲、强制脱出装置对它都没有作用（可以以它为对象），魔法卡（收缩、突进）照样有用 -/
theorem puzzle486_rules :
    let s := fun m h o t => State.setup { monsters := m, hand := h } { monsters := o, spellTraps := t };
    let wild := elementalHEROWildheart.toMonster;
    let see := fun (o : Option State) => o.map fun t => (t.opp.lp, t.atksOf .mine);
    let dn := [Action.pass, .pass];
    let hit := [Action.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none] ++ dn ++ dn;
    let up := [Action.toBattle, .pass, .activateSet 0 (some (.monster .mine 0))] ++ dn ++ [.attack 0 none] ++ dn ++ dn;
    see ((s [wild, vorseRaider.toMonster] [] [] [mirrorForce.toSet]).run hit) = some (6500, [1500]) ∧
    see ((s [wild] [] [] [sakuretsuArmor.toSet]).run hit) = some (6500, [1500]) ∧
    see ((s [wild] [] [] [compulsoryEvacuationDevice.toSet]).run up) = some (6500, [1500]) ∧
    see ((s [wild] [] [] [shrink.toSet]).run up) = some (7250, [750]) ∧
    see ((s [wild] [rushRecklessly] [] []).run ([.activate 0 (some (.monster .mine 0))] ++ dn)) =
      some (8000, [2200]) := by decide +kernel

/-- 耳边风风鸟（1 星怪兽 2 只）：不受其他卡的效果影响；1 回合 1 次，去除 2 个超量素材，这回合不会被战斗破坏，那次战斗的战斗伤害变成 0。
雷击、突进对它都没有作用 -/
theorem puzzle486_more_rules :
    let s := fun m h o => State.setup { monsters := m, hand := h } { monsters := o };
    let vorse := vorseRaider.toMonster;
    let bird := { kikinagashiFucho.toMonster with xyzMats := [(kuriboh, false), (kuriboh, false)] };
    let see := fun (o : Option State) => o.map fun t => (t.opp.lp, t.opp.monsters.map (·.name));
    let b := [Action.toBattle, .pass, .pass];
    let guard := [Action.attack 0 (some 0), .pass, .quick 0 none [0, 1], .pass, .pass, .pass, .pass];
    let hit := fun i => [Action.attack i (some 0), .pass, .pass, .pass, .pass];
    see ((s [vorse] [] [bird]).run (b ++ hit 0)) = some (6100, []) ∧
    see ((s [vorse, vorse] [] [bird]).run (b ++ guard ++ hit 1)) = some (8000, ["耳边风风鸟"]) ∧
    see ((s [vorse] [raigeki] [bird, clawReacher.toMonster]).run [.activate 0 none, .pass, .pass]) =
      some (8000, ["耳边风风鸟"]) ∧
    ((s [bird] [rushRecklessly] []).run [.activate 0 (some (.monster .mine 0)), .pass, .pass]).map (·.atksOf .mine) =
      some [0] ∧
    ((State.setup { monsters := [kuriboh.toMonster, flamvellGuard.toMonster], extra := [kikinagashiFucho] } {}).run
      [.extraSummon 0 [0, 1] false .main, .pass, .pass]).map (·.me.monsters.map (·.name)) =
      some ["耳边风风鸟"] := by decide +kernel

/-! ## 残局 487：灵魂障壁

自己场上有血腥魔兽人（攻 1900）、双生精灵（攻 1900）和利爪杀手（攻 1000），手卡有旋风；对手场上有牛头人（攻 1700）和永续陷阱灵魂
障壁（自己场上有怪兽存在，自己受到的战斗伤害变成 0），盖放着神圣防护罩 -反射镜力-，基本分 2900。

旋风破坏的应该是神圣防护罩：牛头人被战斗破坏之后，对手场上没有怪兽，灵魂障壁就没有用了，1900 + 1000 = 2900。 -/

def puzzle487 (lp : Nat) : State :=
  State.setup { monsters := [vorseRaider.toMonster, geminiElf.toMonster, clawReacher.toMonster],
                hand := [mysticalSpaceTyphoon] }
    { lp, monsters := [battleOx.toMonster], spellTraps := [faceUp spiritBarrier, mirrorForce.toSet] }

theorem puzzle487_line :
    (puzzle487 2900).isLethal [.activate 0 (some (.spellTrap .opp 1)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle487_wins : (puzzle487 2900).Wins := by win_search

theorem puzzle487_lp2901 : ¬ (puzzle487 2901).Wins := by no_win_search

/-- 灵魂障壁：打掉最后 1 只怪兽的那次战斗也没有伤害，之后的直接攻击才有；里侧表示的怪兽也算；守备贯通的伤害也没有；效果伤害照样受；可以在
攻击宣言时发动；自己场上的灵魂障壁保护自己 -/
theorem puzzle487_rules :
    let s := fun m h o t => State.setup { monsters := m, hand := h } { monsters := o, spellTraps := t };
    let vorse := vorseRaider.toMonster;
    let claw := clawReacher.toMonster;
    let bar := faceUp spiritBarrier;
    let see := fun (o : Option State) => o.map fun t => (t.me.lp, t.opp.lp, t.opp.monsters.length);
    let b := [Action.toBattle, .pass, .pass];
    let hit := fun i t => [Action.attack i t, .pass, .pass, .pass, .pass];
    see ((s [vorse, vorse] [] [claw] [bar]).run (b ++ hit 0 (some 0))) = some (8000, 8000, 0) ∧
    see ((s [vorse, vorse] [] [claw] [bar]).run (b ++ hit 0 (some 0) ++ hit 1 none)) = some (8000, 6100, 0) ∧
    see ((s [vorse] [ookazi] [clawReacher.toMonster .faceDown] [bar]).run ([.activate 0 none, .pass, .pass] ++ b ++
      hit 0 (some 0))) = some (8000, 7200, 0) ∧
    see ((s [majesticMechGoryu.toMonster] [] [mysticalElf.toMonster .defense] [bar]).run (b ++ hit 0 (some 0))) =
      some (8000, 8000, 0) ∧
    see ((s [vorse] [] [claw] [spiritBarrier.toSet]).run (b ++ [.attack 0 (some 0), .pass, .activateSet 0 none, .pass,
      .pass, .pass, .pass])) = some (8000, 8000, 0) ∧
    see ((State.setup { monsters := [claw], spellTraps := [bar] } { monsters := [vorse] }).run
      (b ++ hit 0 (some 0))) = some (8000, 8000, 1) := by decide +kernel

/-! ## 残局 488：羽翼栗子球

自己场上有血腥魔兽人（攻 1900）和双生精灵（攻 1900），手卡有雷击和心变；对手场上有守备表示的羽翼栗子球（攻 300；场上的这张卡被破坏
送去墓地时，这回合自己受到的战斗伤害变成 0），基本分 4100。

用雷击或者战斗破坏羽翼栗子球的话，这回合再也打不出战斗伤害。用心变把它拿过来，变成攻击表示一起攻击：1900 + 1900 + 300 = 4100。 -/

def puzzle488 (lp : Nat) : State :=
  State.setup { monsters := [vorseRaider.toMonster, geminiElf.toMonster], hand := [raigeki, changeOfHeart] }
    { lp, monsters := [wingedKuriboh.toMonster .defense] }

theorem puzzle488_line :
    (puzzle488 4100).isLethal [.activate 1 (some (.take .opp 0 .main)), .pass, .pass, .changePosition 2,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle488_wins : (puzzle488 4100).Wins := by win_search

theorem puzzle488_lp4101 : ¬ (puzzle488 4101).Wins := by no_win_search

/-- 羽翼栗子球：被战斗、被效果破坏都会诱发，之后没有战斗伤害，效果伤害照样受；被弹回手卡、被拿过来解放的话不会 -/
theorem puzzle488_rules :
    let s := fun m h mt o => State.setup { monsters := m, hand := h, spellTraps := mt } { monsters := [o] };
    let vorse := vorseRaider.toMonster;
    let ball := wingedKuriboh.toMonster;
    let see := fun (o : Option State) => o.map fun t => (t.opp.lp, t.me.monsters.length, t.opp.monsters.length);
    let b := [Action.toBattle, .pass, .pass];
    let hit := fun i t => [Action.attack i t, .pass, .pass, .pass, .pass];
    let shield := [Action.trigger 0 none, .pass, .pass];
    see ((s [vorse, vorse] [ookazi] [] ball).run (b ++ hit 0 (some 0) ++ shield ++ hit 1 none ++
      [.toMain2, .activate 0 none, .pass, .pass])) = some (5600, 2, 0) ∧
    see ((s [vorse] [raigeki] [] ball).run ([.activate 0 none, .pass, .pass] ++ shield ++ b ++ hit 0 none)) =
      some (8000, 1, 0) ∧
    see ((s [vorse] [] [compulsoryEvacuationDevice.toSet] ball).run
      ([.activateSet 0 (some (.monster .opp 0)), .pass, .pass] ++ b ++ hit 0 none)) = some (6100, 1, 0) ∧
    see ((s [vorse] [changeOfHeart, summonedSkull] [] ball).run ([.activate 0 (some (.take .opp 0 .main)), .pass, .pass,
      .summon 0 [1], .pass, .pass] ++ b ++ hit 0 none)) = some (6100, 2, 0) := by decide +kernel

/-- 英豪挑战者 剑盾兵（手卡）：自己场上要有表侧表示的「英豪」怪兽，这回合「英豪」怪兽不会被战斗破坏，自己不受战斗伤害。护罩共鸣者（手卡）：
以自己的调整为对象，那只怪兽不会被战斗破坏，那次战斗的伤害变成 0，别的怪兽照样。调整防护罩：调整不会被战斗和卡的效果破坏，伤害照样受 -/
theorem puzzle488_more_rules :
    let s := fun o oh t => State.setup { monsters := [vorseRaider.toMonster, vorseRaider.toMonster], hand := [raigeki] }
      { monsters := o, hand := oh, spellTraps := t };
    let sword := heroicChallengerSwordshield;
    let claw := clawReacher.toMonster;
    let snake := galaxySerpent.toMonster;
    let see := fun (o : Option State) => o.map fun t => (t.opp.lp, t.opp.monsters.map (·.name));
    let a := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass];
    let dn := [Action.pass, .pass];
    let hit := [Action.attack 1 (some 1), .pass, .pass, .pass, .pass];
    let one := some (Target.monster .opp 0);
    see ((s [sword.toMonster, claw] [sword] []).run (a ++ [.activate 0 none] ++ dn ++ dn ++ hit)) =
      some (8000, ["英豪挑战者 剑盾兵"]) ∧
    ((s [claw] [sword] []).run (a ++ [.activate 0 none])).isSome = false ∧
    ((s [sword.toMonster .faceDown] [sword] []).run (a ++ [.activate 0 none])).isSome = false ∧
    see ((s [snake, claw] [barrierResonator] []).run (a ++ [.activate 0 one] ++ dn ++ dn ++ hit)) =
      some (7100, ["银河海蛇"]) ∧
    ((s [claw, snake] [barrierResonator] []).run (a ++ [.activate 0 one])).isSome = false ∧
    see ((s [snake, claw] [] [tunersBarrier.toSet]).run (a ++ [.activateSet 0 one] ++ dn ++ dn ++
      [.toMain2, .activate 0 none] ++ dn)) = some (7100, ["银河海蛇"]) := by decide +kernel

/-! ## 残局 489：死亡袋熊

自己的基本分是 500，手卡有死亡袋熊（攻 1600；自己不受效果伤害）、2 张火炎地狱（给与对方 1000 伤害，自己受到 500 伤害）和夜摄；对手
盖放着强制脱出装置，基本分 3600。

先用夜摄破坏强制脱出装置（它不能连锁），召唤死亡袋熊之后发动 2 张火炎地狱：自己不受伤害，2000 + 1600 = 3600。 -/

def puzzle489 (lp : Nat) : State :=
  State.setup { lp := 500, hand := [desWombat, tremendousFire, tremendousFire, nightBeam] }
    { lp, spellTraps := [compulsoryEvacuationDevice.toSet] }

theorem puzzle489_line :
    (puzzle489 3600).isLethal [.activate 3 (some (.spellTrap .opp 0)), .pass, .pass, .summon 0 [], .pass, .pass,
      .activate 0 none, .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle489_wins : (puzzle489 3600).Wins := by win_search

theorem puzzle489_lp3601 : ¬ (puzzle489 3601).Wins := by no_win_search

/-- 死亡袋熊：自己不受效果伤害，战斗伤害照样受；效果被禁忌的圣杯无效、连锁中被强制脱出装置弹回手卡的话照样受到伤害 -/
theorem puzzle489_rules :
    let s := fun h o t => State.setup
      { monsters := [desWombat.toMonster], hand := h } { monsters := o, spellTraps := t };
    let see := fun (o : Option State) => o.map fun t => (t.me.lp, t.opp.lp, t.me.monsters.length);
    let dn := [Action.pass, .pass];
    let me := some (Target.monster .mine 0);
    see ((s [tremendousFire] [] []).run ([.activate 0 none] ++ dn)) = some (8000, 7000, 1) ∧
    see ((s [tremendousFire, forbiddenChalice] [] []).run ([.activate 1 me] ++ dn ++ [.activate 0 none] ++ dn)) =
      some (7500, 7000, 1) ∧
    see ((s [tremendousFire] [] [compulsoryEvacuationDevice.toSet]).run ([.activate 0 none, .activateSet 0 me] ++ dn)) =
      some (7500, 7000, 0) ∧
    see ((s [] [vorseRaider.toMonster] []).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]) =
      some (7700, 8000, 0) := by decide +kernel

/-- 甲化铠骨骼：同调召唤成功的回合自己不受伤害，这张卡不会被战斗和卡的效果破坏。同调障壁：把 1 只同调怪兽解放发动，这回合自己不受伤害。死灵防御者
（墓地）：以自己的怪兽（里侧表示的也可以）为对象，它不会被战斗破坏，那次战斗的伤害变成 0，别的怪兽照样 -/
theorem puzzle489_more_rules :
    let see := fun (o : Option State) => o.map fun t => (t.me.lp, t.opp.lp, t.me.monsters.map (·.name));
    let claw := clawReacher.toMonster;
    let vorse := vorseRaider.toMonster;
    let skull := summonedSkull.toMonster;
    let fire := [Action.activate 0 none, .pass, .pass];
    let hit := [Action.attack 0 (some 0), .pass, .pass, .pass, .pass];
    let b := [Action.toBattle, .pass, .pass];
    let bar := fun m => State.setup { monsters := m, hand := [tremendousFire], spellTraps := [synchroBarrier.toSet] }
      { monsters := [vorse] };
    let dead := fun m o => State.setup { monsters := m, grave := [necroDefender] } { monsters := [vorse], grave := o };
    let ward := fun i => [Action.activateGrave 0 (some (.monster .mine i)), .pass, .pass];
    let down := clawReacher.toMonster .faceDown;
    see ((State.setup { monsters := [galaxySerpent.toMonster, geminiElf.toMonster, vorse], hand := [tremendousFire],
                        extra := [poweredInzektron] } { monsters := [skull] }).run
      ([.extraSummon 0 [0, 1] false .main, .trigger 0 none, .pass, .pass] ++ fire ++ b ++ hit ++ hit)) =
      some (8000, 7000, ["甲化铠骨骼"]) ∧
    see ((bar [armadesKeeperOfBoundaries.toMonster, claw]).run ([.activateSet 0 none [0], .pass, .pass] ++ fire ++ b ++
      hit)) = some (8000, 7000, []) ∧
    ((bar [claw]).run [.activateSet 0 none [0]]).isSome = false ∧
    see ((dead [claw, down] []).run (ward 0 ++ b ++ hit)) = some (8000, 8000, ["利爪杀手", "利爪杀手"]) ∧
    see ((dead [claw, down] []).run (ward 1 ++ b ++ hit)) = some (7100, 8000, ["利爪杀手"]) := by decide +kernel

/-! ## 残局 490：土俵间际

自己的基本分是 1500，场上有电气长颈鹿（攻 1200，可以直接攻击），手卡有土俵间际（自己的基本分比对方少的场合，以对方场上 1 只怪兽为
对象发动：给与对方那只怪兽原本攻击力一半的伤害，之后这回合对方受到的伤害变成 0）、火炎地狱（给与对方 1000 伤害，自己受到 500 伤害）和
昼夜的大火灾（800 伤害）；对手场上有恶魔召唤（攻 2500），基本分 4250。

土俵间际要留到最后，而且那时自己的基本分要比对方少：1200 + 800 + 1000 之后对方剩 1250，自己因为火炎地狱剩 1000，正好 1250。对方的
基本分是 4000 的话反而赢不了：最后双方都是 1000，土俵间际不能发动。 -/

def puzzle490 (lp : Nat) : State :=
  State.setup { lp := 1500, monsters := [wattgiraffe.toMonster], hand := [edgeOfTheRing, tremendousFire, ookazi] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle490_line :
    (puzzle490 4250).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .toMain2, .activate 2 none, .pass, .pass, .activate 1 none, .pass, .pass,
      .activate 0 (some (.monster .opp 0)), .pass, .pass] = true := by decide

theorem puzzle490_wins : (puzzle490 4250).Wins := by win_search

theorem puzzle490_lp4251 : ¬ (puzzle490 4251).Wins := by no_win_search

theorem puzzle490_lp4000 : ¬ (puzzle490 4000).Wins := by no_win_search

/-- 土俵间际：自己的基本分和对方一样的话不能发动；原本的攻击力是 0 的怪兽、里侧表示的怪兽不能作为对象；处理完之后对方不受伤害，对象已经离场
（没有伤害）的话也一样；看的是原本的攻击力，收缩之后是一半的一半 -/
theorem puzzle490_rules :
    let s := fun a h o t => State.setup { lp := a, monsters := [vorseRaider.toMonster], hand := edgeOfTheRing :: h }
      { lp := 2000, monsters := [o], spellTraps := t };
    let skull := summonedSkull.toMonster;
    let edge := [Action.activate 0 (some (.monster .opp 0))];
    let fire := [Action.activate 0 none, .pass, .pass];
    let dn := [Action.pass, .pass];
    let lp := fun (o : Option State) => o.map (·.opp.lp);
    lp ((s 1000 [ookazi] skull []).run (edge ++ dn ++ fire)) = some 750 ∧
    ((s 2000 [] skull []).run edge).isSome = false ∧
    ((s 1000 [] heroicChallengerSwordshield.toMonster []).run edge).isSome = false ∧
    ((s 1000 [] (summonedSkull.toMonster .faceDown) []).run edge).isSome = false ∧
    lp ((s 1000 [ookazi] skull [compulsoryEvacuationDevice.toSet]).run (edge ++
      [.activateSet 0 (some (.monster .opp 0))] ++ dn ++ fire ++ [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass])) = some 2000 ∧
    lp ((s 1000 [shrink] skull []).run ([.activate 1 (some (.monster .opp 0))] ++ dn ++ edge ++ dn)) =
      some 1375 := by decide +kernel

/-- 冥王结界波：对方要有能无效的效果怪兽，双方不能连锁怪兽的效果，陷阱卡可以；暗黑共鸣者的效果被无效，对方这回合不受伤害。削命的宝札：抽到
手卡有 3 张为止，对方这回合不受伤害，这回合自己不能特殊召唤（已经特殊召唤过的话不能发动），手卡（除去它自己）已经有 3 张的话不能发动，有 2 张的话抽 1 张 -/
theorem puzzle490_more_rules :
    let s := fun h o t => State.setup { monsters := [vorseRaider.toMonster], hand := darkRulerNoMore :: h }
      { monsters := [o], spellTraps := t };
    let ball := wingedKuriboh.toMonster;
    let orb := maryokutai.toMonster;
    let play := fun i => [Action.activate i none];
    let dn := [Action.pass, .pass];
    let d := fun h => State.setup { hand := cardOfDemise :: h, deck := [ookazi, clawReacher, clawReacher, clawReacher] }
      { grave := [vorseRaider] };
    let back := fun i => [Action.activate i (some (.grave .opp 0 .main))];
    let see := fun (o : Option State) => o.map fun t => (t.opp.lp, t.opp.monsters.length);
    let hit := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let res := darkResonator.toMonster;
    see ((s [ookazi] res []).run (play 0 ++ dn ++ play 0 ++ dn ++ hit)) = some (8000, 0) ∧
    see ((s [ookazi] res []).run (play 1 ++ dn ++ hit)) = some (6600, 1) ∧
    ((s [] clawReacher.toMonster []).run (play 0)).isSome = false ∧
    ((s [ookazi] orb []).run (play 1 ++ [.quick 0 none [0]])).isSome = true ∧
    ((s [] orb []).run (play 0 ++ [.quick 0 none [0]])).isSome = false ∧
    ((s [] ball [compulsoryEvacuationDevice.toSet]).run (play 0 ++
      [.activateSet 0 (some (.monster .mine 0))])).isSome = true ∧
    ((d [monsterReborn]).run (play 0 ++ dn)).map (·.me.hand.map (·.name)) =
      some ["死者苏生", "昼夜的大火灾", "利爪杀手"] ∧
    ((d [ookazi, ookazi]).run (play 0 ++ dn)).map (·.me.hand.map (·.name)) =
      some ["昼夜的大火灾", "昼夜的大火灾", "昼夜的大火灾"] ∧
    ((d [monsterReborn]).run (play 0 ++ dn ++ play 1 ++ dn)).map (·.opp.lp) = some 8000 ∧
    ((d [monsterReborn]).run (play 0 ++ dn ++ back 0)).isSome = false ∧
    ((d [monsterReborn]).run (back 1 ++ dn ++ play 0)).isSome = false ∧
    ((d [ookazi, ookazi, ookazi]).run (play 0)).isSome = false := by decide +kernel

/-! ## 残局 491：圣魔术师

自己场上有里侧守备表示的圣魔术师（攻 300；反转：以自己墓地 1 张魔法卡为对象，加入手卡）和双生精灵（攻 1900），墓地有昼夜的大火灾
（800 伤害）和旋风；对手盖放着炸裂装甲，基本分 2200。

拿回来的应该是旋风：破坏炸裂装甲之后 300 + 1900 = 2200。拿回昼夜的大火灾的话，双生精灵攻击时会被炸裂装甲破坏，只有 800 + 300。 -/

def puzzle491 (lp : Nat) : State :=
  State.setup { monsters := [magicianOfFaith.toMonster .faceDown, geminiElf.toMonster],
                grave := [ookazi, mysticalSpaceTyphoon] }
    { lp, spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle491_line :
    (puzzle491 2200).isLethal [.changePosition 0, .trigger 0 (some (.grave .mine 1)), .pass, .pass,
      .activate 0 (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle491_wins : (puzzle491 2200).Wins := by win_search

theorem puzzle491_lp2201 : ¬ (puzzle491 2201).Wins := by no_win_search

/-- 反转时把自己墓地的卡加入手卡：圣魔术师只能以魔法卡为对象，暗之假面只能以陷阱卡为对象，二足炮台只能以 4 星怪兽为对象。
占术姬 弓箭风精（仪式魔法卡）、占术姬 水晶球水精（仪式怪兽）：卡组和墓地的都能选，没有的话不能发动 -/
theorem puzzle491_rules :
    let s := fun m g d => State.setup { monsters := [Card.toMonster m .faceDown], grave := g, deck := d } {};
    let flip := fun i => [Action.changePosition 0, .trigger 0 (some (.grave .mine i)), .pass, .pass];
    let find := fun c => [Action.changePosition 0, .trigger 0 none, .pass, .pass, .choose (some c)];
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.hand.map (·.name), t.me.deck.length, t.me.grave.length);
    let two := [ookazi, sakuretsuArmor];
    let deck := [ookazi, chakra, blackMagicRitual];
    see (s magicianOfFaith two []) (flip 0) = some (["昼夜的大火灾"], 0, 1) ∧
    ((s magicianOfFaith two []).run (flip 1)).isSome = false ∧
    see (s maskOfDarkness two []) (flip 1) = some (["炸裂装甲"], 0, 1) ∧
    ((s maskOfDarkness two []).run (flip 0)).isSome = false ∧
    see (s dUCKERMobileCannon [geminiElf, clawReacher] []) (flip 0) = some (["双生精灵"], 0, 1) ∧
    ((s dUCKERMobileCannon [geminiElf, clawReacher] []).run (flip 1)).isSome = false ∧
    see (s predictionPrincessArrowsylph [blackLusterRitual] deck) (find (.deck 2 false)) =
      some (["混沌-黑魔术的仪式"], 2, 1) ∧
    see (s predictionPrincessArrowsylph [blackLusterRitual] deck) (find (.gy 0 false)) =
      some (["混沌的仪式"], 3, 0) ∧
    ((s predictionPrincessArrowsylph [blackLusterRitual] deck).run (find (.deck 1 false))).isSome = false ∧
    see (s predictionPrincessCrystaldine [blackLusterRitual] deck) (find (.deck 1 false)) =
      some (["查克拉"], 2, 1) ∧
    ((s predictionPrincessCrystaldine [blackLusterRitual] [ookazi, blackMagicRitual]).run
      [.changePosition 0, .trigger 0 none]).isSome = false := by decide +kernel

/-- 反转时特殊召唤：魔力送葬士（自己墓地 4 星以下的魔法师族怪兽）、呼魂者（自己墓地 3 星以下的通常怪兽，发动时不选对象，处理时才选）；
鼠骨给对手特殊召唤 3 只守备表示的衍生物 -/
theorem puzzle491_more_rules :
    let s := fun m g => State.setup { monsters := [Card.toMonster m .faceDown], grave := g }
      { monsters := [geminiElf.toMonster] };
    let flip := fun i => [Action.changePosition 0, .trigger 0 (some (.grave .mine i)), .pass, .pass];
    let own := fun (a : State) l => (a.run l).map fun t => t.me.monsters.map (·.name);
    own (s magicalUndertaker [geminiElf, summonedSkull, darkMagician]) (flip 0) =
      some ["魔力送葬士", "双生精灵"] ∧
    ((s magicalUndertaker [geminiElf, summonedSkull, darkMagician]).run (flip 1)).isSome = false ∧
    ((s magicalUndertaker [geminiElf, summonedSkull, darkMagician]).run (flip 2)).isSome = false ∧
    own (s spiritCaller [clawReacher, geminiElf, widgetKid]) (flip 0) = some ["呼魂者", "利爪杀手"] ∧
    ((s spiritCaller [clawReacher, geminiElf, widgetKid]).run (flip 1)).isSome = false ∧
    ((s spiritCaller [clawReacher, geminiElf, widgetKid]).run (flip 2)).isSome = false ∧
    ((s chewbone []).run [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun t => t.opp.monsters.map (fun m => (m.name, m.pos))) =
      some [("双生精灵", .attack), ("小鼠骨衍生物", .defense), ("小鼠骨衍生物", .defense),
        ("小鼠骨衍生物", .defense)] := by decide +kernel

/-! ## 残局 492：月读命

自己场上有表侧表示的圣魔术师（攻 300）和双生精灵（攻 1900），手卡有月读命（攻 1100；召唤·反转时以场上 1 只表侧表示怪兽为对象，变成
里侧守备表示），墓地有雷击；对手场上有恶魔召唤（攻 2500）和利爪杀手（攻 1000），基本分 3300。

月读命不要去碰恶魔召唤，把自己的圣魔术师变成里侧守备表示：之后反转召唤，把雷击拿回手卡，对手的怪兽全部破坏，300 + 1900 + 1100 = 3300。 -/

def puzzle492 (lp : Nat) : State :=
  State.setup { monsters := [magicianOfFaith.toMonster, geminiElf.toMonster], hand := [tsukuyomi], grave := [raigeki] }
    { lp, monsters := [summonedSkull.toMonster, clawReacher.toMonster] }

theorem puzzle492_line :
    (puzzle492 3300).isLethal [.summon 0 [], .trigger 0 (some (.monster .mine 0)), .pass, .pass, .changePosition 0,
      .trigger 0 (some (.grave .mine 0)), .pass, .pass, .activate 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass,
      .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle492_wins : (puzzle492 3300).Wins := by win_search

theorem puzzle492_lp3301 : ¬ (puzzle492 3301).Wins := by no_win_search

/-- 月读命：对方的怪兽、自己的怪兽和它自己都能选，已经是里侧表示的怪兽不能选；是必发效果，不能不发动；刚召唤就变成里侧守备表示的月读命
这回合不能再反转召唤。恶魔召唤（守 1200）变成里侧守备表示之后，双生精灵就能把它战斗破坏 -/
theorem puzzle492_rules :
    let s := fun m h o => State.setup { monsters := m, hand := h } { monsters := o };
    let skull := summonedSkull.toMonster;
    let faith := [magicianOfFaith.toMonster, geminiElf.toMonster];
    let moon := fun t => [Action.summon 0 [], .trigger 0 (some t), .pass, .pass];
    let downs := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.pos == .faceDown), t.opp.monsters.map (·.pos == .faceDown));
    downs (s faith [tsukuyomi] [skull]) (moon (.monster .opp 0)) = some ([false, false, false], [true]) ∧
    downs (s faith [tsukuyomi] [skull]) (moon (.monster .mine 0)) = some ([true, false, false], [false]) ∧
    downs (s faith [tsukuyomi] [skull]) (moon (.monster .mine 2)) = some ([false, false, true], [false]) ∧
    ((s faith [tsukuyomi] [skull]).run (moon (.monster .mine 2) ++ [.changePosition 2])).isSome = false ∧
    ((s faith [tsukuyomi] [skull]).run (moon (.monster .mine 0) ++ [.changePosition 0])).isSome = true ∧
    ((s faith [tsukuyomi] [skull]).run [.summon 0 [], .pass]).isSome = false ∧
    ((s faith [tsukuyomi] [skull, summonedSkull.toMonster .faceDown]).run (moon (.monster .opp 1))).isSome = false ∧
    downs (s [tsukuyomi.toMonster .faceDown] [] [skull])
      [.changePosition 0, .trigger 0 (some (.monster .opp 0)), .pass, .pass] = some ([false], [true]) ∧
    ((s [geminiElf.toMonster] [tsukuyomi] [skull]).run (moon (.monster .opp 0) ++ [.toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass])).map (fun t => (t.opp.lp, t.opp.monsters.length)) =
      some (8000, 0) := by decide +kernel

/-- 其他会让局面「变大」的怪兽效果。召唤兽 雷电：自己·对方回合都能把 1 只表侧表示怪兽变成里侧守备表示，1 回合 1 次（正在攻击的怪兽变成
里侧守备表示的话，攻击停止）。夜叉：对方的 1 张魔法·陷阱卡回到手卡，怪兽不能选。入魔巨鹰 赫拉斯：对方 1 张表侧表示的卡回到手卡。
番兵石人：反转召唤时对方 1 只怪兽回到手卡，还能自己变成里侧守备表示，同一回合不能再反转召唤 -/
theorem puzzle492_more_rules :
    let s := fun m h o t => State.setup { monsters := m, hand := h } { monsters := o, spellTraps := t };
    let elf := geminiElf.toMonster;
    let skull := summonedSkull.toMonster;
    let nets := [gravityBind.toSet, faceUp gravityBind];
    let on := fun t => [Action.trigger 0 (some t), .pass, .pass];
    let hands := fun (a : State) l => (a.run l).map fun t => (t.opp.hand.map (·.name), t.opp.monsters.length,
      t.opp.spellTraps.length);
    ((s [invokedRaidjin.toMonster, elf] [] [skull] []).run [.quick 0 (some (.monster .opp 0)), .pass, .pass]).map
      (·.opp.monsters.map (·.pos)) = some [.faceDown] ∧
    ((s [invokedRaidjin.toMonster, elf] [] [skull] []).run [.quick 0 (some (.monster .opp 0)), .pass, .pass,
      .quick 0 (some (.monster .mine 1))]).isSome = false ∧
    ((s [elf] [] [invokedRaidjin.toMonster] []).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .quick 0 (some (.monster .mine 0)), .pass, .pass]).map (fun t => (t.me.lp, t.me.monsters.map (·.pos))) =
      some (8000, [.faceDown]) ∧
    hands (s [] [yaksha] [skull] nets) ([.summon 0 []] ++ on (.spellTrap .opp 1)) = some (["超重力网"], 1, 1) ∧
    hands (s [] [yaksha] [skull] nets) ([.summon 0 []] ++ on (.spellTrap .opp 0)) = some (["超重力网"], 1, 1) ∧
    ((s [] [yaksha] [skull] nets).run ([.summon 0 []] ++ on (.monster .opp 0))).isSome = false ∧
    hands (s [evilswarmHraesvelg.toMonster .faceDown] [] [skull] nets)
      ([.changePosition 0] ++ on (.monster .opp 0)) = some (["恶魔召唤"], 0, 2) ∧
    ((s [evilswarmHraesvelg.toMonster .faceDown] [] [skull] nets).run
      ([.changePosition 0] ++ on (.spellTrap .opp 0))).isSome = false ∧
    hands (s [golemSentry.toMonster .faceDown] [] [skull] []) ([.changePosition 0] ++ on (.monster .opp 0)) =
      some (["恶魔召唤"], 0, 0) ∧
    ((s [golemSentry.toMonster .faceDown] [] [skull] []).run ([.changePosition 0] ++ on (.monster .opp 0) ++
      [.ignite 0 [] none, .pass, .pass])).map (·.me.monsters.map (·.pos)) = some [.faceDown] ∧
    ((s [golemSentry.toMonster .faceDown] [] [skull] []).run ([.changePosition 0] ++ on (.monster .opp 0) ++
      [.ignite 0 [] none, .pass, .pass, .changePosition 0])).isSome = false := by decide +kernel

/-! ## 残局 493：深渊士兵和过早的埋葬

自己场上有深渊士兵（攻 1800；1 回合 1 次，丢弃 1 只水属性怪兽，以场上 1 张卡为对象，回到手卡），手卡有过早的埋葬（支付 800 基本分，
特殊召唤自己墓地 1 只怪兽）和螺旋龙（水属性，攻 2900），墓地有冰霜腕龙（攻 2600）。

对手场上什么都没有的时候：过早的埋葬特殊召唤冰霜腕龙，再丢弃螺旋龙，让过早的埋葬回到手卡（不是破坏，冰霜腕龙留在场上），又用它特殊召唤
螺旋龙：1800 + 2600 + 2900 = 7300。对手盖放着炸裂装甲的时候：丢弃螺旋龙让炸裂装甲回到手卡，过早的埋葬特殊召唤螺旋龙，
1800 + 2900 = 4700。 -/

def puzzle493 (t : List SetCard) (lp : Nat) : State :=
  State.setup { monsters := [abyssSoldier.toMonster], hand := [prematureBurial, spiralSerpent],
                grave := [frostosaurus] }
    { lp, spellTraps := t }

theorem puzzle493_line :
    (puzzle493 [] 7300).isLethal [.activate 0 (some (.grave .mine 0)), .pass, .pass,
      .ignite 0 [0] (some (.spellTrap .mine 0)), .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle493_wins : (puzzle493 [] 7300).Wins := by win_search

theorem puzzle493_lp7301 : ¬ (puzzle493 [] 7301).Wins := by no_win_search

theorem puzzle493_set_line :
    (puzzle493 [sakuretsuArmor.toSet] 4700).isLethal [.ignite 0 [1] (some (.spellTrap .opp 0)), .pass, .pass,
      .activate 0 (some (.grave .mine 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle493_set_wins : (puzzle493 [sakuretsuArmor.toSet] 4700).Wins := by win_search

theorem puzzle493_set_lp4701 : ¬ (puzzle493 [sakuretsuArmor.toSet] 4701).Wins := by no_win_search

/-- 深渊士兵：只能丢弃水属性怪兽，1 回合 1 次，自己的卡（包括它自己）也能选，回到手卡再召唤出来的又能发动 1 次。过早的埋葬：特殊召唤的怪兽
在这张卡回到手卡时留在场上，这张卡被破坏的话怪兽也破坏 -/
theorem puzzle493_rules :
    let s := fun h => State.setup { monsters := [abyssSoldier.toMonster], hand := h, grave := [frostosaurus] }
      { monsters := [mysticalElf.toMonster .defense], spellTraps := [sakuretsuArmor.toSet] };
    let up := fun i t => [Action.ignite 0 [i] (some t), .pass, .pass];
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.me.hand.length, t.opp.monsters.length, t.opp.hand.length);
    let bury := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    see (s [spiralSerpent, geminiElf]) (up 0 (.spellTrap .opp 0)) = some (["深渊士兵"], 1, 1, 1) ∧
    ((s [spiralSerpent, geminiElf]).run (up 1 (.spellTrap .opp 0))).isSome = false ∧
    ((s [spiralSerpent, spiralSerpent]).run (up 0 (.spellTrap .opp 0) ++ up 0 (.monster .opp 0))).isSome = false ∧
    see (s [spiralSerpent, spiralSerpent]) (up 0 (.monster .mine 0) ++ [.summon 1 [], .pass, .pass] ++
      up 0 (.monster .opp 0)) = some (["深渊士兵"], 0, 0, 1) ∧
    see (s [prematureBurial, spiralSerpent]) (bury ++ up 0 (.spellTrap .mine 0)) =
      some (["深渊士兵", "冰霜腕龙"], 1, 1, 0) ∧
    see (s [prematureBurial, mysticalSpaceTyphoon]) (bury ++
      [.activate 0 (some (.spellTrap .mine 0)), .pass, .pass]) = some (["深渊士兵"], 0, 1, 0) := by decide +kernel

/-- 让怪兽回到手卡的其他效果。发条猫咪：只能选对方的怪兽。黄龙召唤士：解放 1 只怪兽（可以是它自己，里侧表示的也可以），场上 1 只怪兽回到
手卡，按卡名 1 回合 1 次。哈尼哈尼：双方的怪兽都能选；守墓的番兵、爆风蜥蜴：只能选对方的怪兽，对方攻击里侧的爆风蜥蜴时也会诱发 -/
theorem puzzle493_more_rules :
    let elf := mysticalElf.toMonster .defense;
    let claw := clawReacher.toMonster;
    let gold := goldenDragonSummoner.toMonster;
    let s := fun m o => State.setup { monsters := m } { monsters := o, spellTraps := [sakuretsuArmor.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.name), t.me.hand.map (·.name), t.opp.hand.map (·.name)];
    let ig := fun c t => [Action.ignite 0 c (some t), .pass, .pass];
    let fl := fun t => [Action.changePosition 0, .trigger 0 (some t), .pass, .pass];
    see (s [windUpKitten.toMonster] [elf]) (ig [] (.monster .opp 0)) = some [["发条猫咪"], [], ["圣精灵"]] ∧
    ((s [windUpKitten.toMonster] [elf]).run (ig [] (.monster .mine 0))).isSome = false ∧
    see (s [gold] [elf]) (ig [0] (.monster .opp 0)) = some [[], [], ["圣精灵"]] ∧
    see (s [gold, clawReacher.toMonster .faceDown] [elf]) (ig [1] (.monster .opp 0)) =
      some [["黄龙召唤士"], [], ["圣精灵"]] ∧
    ((s [gold, gold] [claw, claw]).run (ig [0] (.monster .opp 0) ++ ig [0] (.monster .opp 0))).isSome = false ∧
    see (s [haneHane.toMonster .faceDown, claw] [elf]) (fl (.monster .mine 1)) =
      some [["哈尼哈尼"], ["利爪杀手"], []] ∧
    see (s [gravekeepersGuard.toMonster .faceDown, claw] [elf]) (fl (.monster .opp 0)) =
      some [["守墓的番兵", "利爪杀手"], [], ["圣精灵"]] ∧
    ((s [gravekeepersGuard.toMonster .faceDown, claw] [elf]).run (fl (.monster .mine 1))).isSome = false ∧
    see (s [claw] [galeLizard.toMonster .faceDown]) ([.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .trigger 0 (some (.monster .mine 0)), .pass, .pass]) = some [[], ["利爪杀手"], []] := by
  decide +kernel

/-! ## 残局 494：创造之代行者 维纳斯

自己只剩 1000 基本分，场上有创造之代行者 维纳斯（攻 1600；支付 500 基本分，从手卡·卡组特殊召唤 1 只神圣球体，次数没有限制），手卡有
恶魔召唤（6 星，攻 2500），卡组里有 2 只神圣球体（攻 500）；对手场上什么都没有，基本分 4100。

维纳斯的效果只能用 1 次（再用 1 次基本分就变成 0 了）：神圣球体应该解放掉，用来召唤恶魔召唤，1600 + 2500 = 4100。 -/

def puzzle494 (lp : Nat) : State :=
  State.setup { lp := 1000, monsters := [theAgentOfCreationVenus.toMonster], hand := [summonedSkull],
                deck := [mysticalShineBall, mysticalShineBall] } { lp }

theorem puzzle494_line :
    (puzzle494 4100).isLethal [.ignite 0 [] none, .pass, .pass, .choose (some (.deck 0 false)), .summon 0 [1], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle494_wins : (puzzle494 4100).Wins := by win_search

theorem puzzle494_lp4101 : ¬ (puzzle494 4101).Wins := by no_win_search

/-- 维纳斯：手卡和卡组的神圣球体都能选，次数没有限制（基本分够的话），没有神圣球体的话不能发动，基本分不够 500 也不能发动；这一回合能特殊
召唤 3 只 -/
theorem puzzle494_rules :
    let s := fun lp h d => State.setup
      { lp, monsters := [theAgentOfCreationVenus.toMonster], hand := h, deck := d } {};
    let ball := mysticalShineBall;
    let one := fun c => [Action.ignite 0 [] none, .pass, .pass, .choose (some c)];
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, t.me.monsters.length, t.me.hand.length, t.me.deck.length);
    see (s 1501 [ball] [ball]) (one (.hand 0 true)) = some (1001, 2, 0, 1) ∧
    see (s 1501 [ball] [ball]) (one (.deck 0 false)) = some (1001, 2, 1, 0) ∧
    see (s 8000 [ball] [ball, ball]) (one (.deck 0 false) ++ one (.hand 0 false) ++ one (.deck 0 true)) =
      some (6500, 4, 0, 0) ∧
    ((s 8000 [geminiElf] [geminiElf]).run [.ignite 0 [] none]).isSome = false ∧
    ((s 499 [ball] [ball]).run [.ignite 0 [] none]).isSome = false := by decide +kernel

/-- 从卡组、手卡·墓地特殊召唤的起动效果。毛兽攻击者：丢弃 1 张手卡，从卡组特殊召唤毛扎，卡组里没有的话不能发动（墓地的不算）。星圣·候：
解放自己，从手卡·墓地守备表示特殊召唤 1 只「星圣」怪兽，不能是星圣·候；星圣·心宿二特殊召唤时可以再把墓地的「星圣」怪兽加入手卡 -/
theorem puzzle494_more_rules :
    let s := fun m h g d => State.setup { monsters := [Card.toMonster m], hand := h, grave := g, deck := d } {};
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.me.hand.map (·.name), t.me.grave.map (·.name));
    let go := fun c => [Action.ignite 0 [0] none, .pass, .pass, .choose (some c)];
    let ras := s constellarRasalhague [constellarAntares, constellarRasalhague] [constellarVirgo] [];
    see (s beastStriker [ookazi] [] [moja]) (go (.deck 0 true)) =
      some (["毛兽攻击者", "毛扎"], [], ["昼夜的大火灾"]) ∧
    ((s beastStriker [ookazi] [moja] [geminiElf]).run [.ignite 0 [0] none]).isSome = false ∧
    see ras (go (.gy 0 true)) = some (["星圣·角宿一"], ["星圣·心宿二", "星圣·候"], ["星圣·候"]) ∧
    (ras.run (go (.gy 1 true))).isSome = false ∧
    (ras.run (go (.gy 0 false))).isSome = false ∧
    (ras.run (go (.hand 1 true))).isSome = false ∧
    see ras (go (.hand 0 true) ++ [.trigger 0 (some (.grave .mine 1)), .pass, .pass]) =
      some (["星圣·心宿二"], ["星圣·候", "星圣·候"], ["星圣·角宿一"]) := by decide +kernel

/-! ## 残局 495：喷霞虫

自己场上有横纲犬（调整，1 星，攻 800）、双生精灵（4 星，攻 1900）和血腥魔兽人（4 星，攻 1900），额外卡组有喷霞虫（9 星，攻 2500；同调
召唤时以对方场上最多 3 张卡为对象，回到手卡）；对手场上有守备表示的圣精灵（守 2000）和永续陷阱超重力网（4 星以上的怪兽不能攻击），盖放着
炸裂装甲，基本分 2500。

三只怪兽同调召唤喷霞虫，对手的三张卡全部回到手卡：直接攻击 2500。 -/

def puzzle495 (lp : Nat) : State :=
  State.setup { monsters := [yokotuner.toMonster, geminiElf.toMonster, vorseRaider.toMonster], extra := [mistWurm] }
    { lp, monsters := [mysticalElf.toMonster .defense], spellTraps := [faceUp gravityBind, sakuretsuArmor.toSet] }

theorem puzzle495_line :
    (puzzle495 2500).isLethal [.extraSummon 0 [0, 1, 2] false .main,
      .trigger 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, false, 0⟩, ⟨.opp, false, 1⟩])), .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle495_wins : (puzzle495 2500).Wins := by win_search

theorem puzzle495_lp2501 : ¬ (puzzle495 2501).Wins := by no_win_search

/-- 喷霞虫：对方的 1 到 3 张卡，自己的卡不能选，是必发效果；作为对象的怪兽在连锁中离场的话，剩下的照样回到手卡；额外卡组的怪兽回到额外
卡组 -/
theorem puzzle495_rules :
    let s := fun o t => State.setup
      { monsters := [yokotuner.toMonster, geminiElf.toMonster, vorseRaider.toMonster], extra := [mistWurm] }
      { monsters := o, spellTraps := t };
    let elf := mysticalElf.toMonster .defense;
    let skull := summonedSkull.toMonster;
    let traps := [faceUp gravityBind, sakuretsuArmor.toSet];
    let up := fun l => [Action.extraSummon 0 [0, 1, 2] false .main, .trigger 0 (some (.cards l))];
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.hand.map (·.name), t.opp.extra.length, t.opp.monsters.length, t.opp.spellTraps.length);
    see (s [elf] traps) (up [⟨.opp, true, 0⟩, ⟨.opp, false, 0⟩, ⟨.opp, false, 1⟩] ++ [.pass, .pass]) =
      some (["超重力网", "炸裂装甲", "圣精灵"], 0, 0, 0) ∧
    see (s [elf] traps) (up [⟨.opp, false, 1⟩] ++ [.pass, .pass]) = some (["炸裂装甲"], 0, 1, 1) ∧
    ((s [elf] traps).run (up [⟨.mine, true, 0⟩])).isSome = false ∧
    ((s [elf] traps).run (up [])).isSome = false ∧
    ((s [elf, skull] traps).run (up [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩, ⟨.opp, false, 0⟩, ⟨.opp, false, 1⟩])).isSome =
      false ∧
    ((s [elf] traps).run [.extraSummon 0 [0, 1, 2] false .main, .pass]).isSome = false ∧
    see (s [elf, skull] [compulsoryEvacuationDevice.toSet]) (up [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩] ++
      [.activateSet 0 (some (.monster .opp 1)), .pass, .pass]) = some (["恶魔召唤", "圣精灵"], 0, 0, 0) ∧
    see (s [invokedRaidjin.toMonster, elf] []) (up [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩] ++ [.pass, .pass]) =
      some (["圣精灵"], 1, 0, 0) := by decide +kernel

/-- 企鹅士兵：反转时场上最多 2 只怪兽回到手卡，双方的怪兽（包括它自己）都能选，可以不发动；不受其他卡的效果影响的耳边风风鸟可以作为对象，
但是不会回到额外卡组。回到手卡的企鹅士兵这回合还能通常召唤 -/
theorem puzzle495_more_rules :
    let s := fun o => State.setup { monsters := [penguinSoldier.toMonster .faceDown] } { monsters := o };
    let two := [mysticalElf.toMonster .defense, summonedSkull.toMonster];
    let fl := fun l => [Action.changePosition 0, .trigger 0 (some (.cards l))];
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.length, t.opp.hand.map (·.name), t.opp.monsters.map (·.name));
    see (s two) (fl [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩] ++ [.pass, .pass]) = some (1, ["圣精灵", "恶魔召唤"], []) ∧
    see (s two) (fl [⟨.opp, true, 1⟩] ++ [.pass, .pass]) = some (1, ["恶魔召唤"], ["圣精灵"]) ∧
    see (s two) (fl [⟨.mine, true, 0⟩, ⟨.opp, true, 1⟩] ++ [.pass, .pass]) = some (0, ["恶魔召唤"], ["圣精灵"]) ∧
    see (s two) (fl [⟨.mine, true, 0⟩, ⟨.opp, true, 1⟩] ++ [.pass, .pass, .summon 0 []]) =
      some (1, ["恶魔召唤"], ["圣精灵"]) ∧
    ((s two).run (fl [])).isSome = false ∧
    ((s two).run [.changePosition 0, .pass]).isSome = true ∧
    see (s [kikinagashiFucho.toMonster, summonedSkull.toMonster]) (fl [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩] ++
      [.pass, .pass]) = some (1, ["恶魔召唤"], ["耳边风风鸟"]) := by decide +kernel

/-! ## 残局 496：打捞战士

自己场上有朱罗纪恐兽（调整，3 星，攻 1700）和双生精灵（攻 1900），手卡有打捞战士（5 星，攻 1900；上级召唤成功时，从手卡·墓地特殊召唤
1 只调整），额外卡组有巨人斗士（8 星，攻 2800，双方墓地每有 1 只战士族怪兽攻击力上升 100）；对手场上有恶魔召唤（攻 2500），墓地有精灵剑士
和龙人（都是战士族），基本分 2500。

解放朱罗纪恐兽上级召唤打捞战士，再把它从墓地特殊召唤回来，同调召唤巨人斗士：墓地有 3 只战士族怪兽，攻 3100。3100 - 2500 + 1900 = 2500。 -/

def puzzle496 (lp : Nat) : State :=
  State.setup { monsters := [jurracDino.toMonster, geminiElf.toMonster], hand := [salvageWarrior],
                extra := [colossalFighter] }
    { lp, monsters := [summonedSkull.toMonster], grave := [celticGuardian, dHuman] }

theorem puzzle496_line :
    (puzzle496 2500).isLethal [.summon 0 [0], .trigger 0 none, .pass, .pass, .choose (some (.gy 0 false)),
      .extraSummon 0 [1, 2] false .main, .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle496_wins : (puzzle496 2500).Wins := by win_search

theorem puzzle496_lp2501 : ¬ (puzzle496 2501).Wins := by no_win_search

/-- 从手卡·墓地特殊召唤的召唤诱发效果，处理时才选怪兽。打捞战士：调整（刚解放的也可以），没有的话不能发动；横纲犬：调整，效果无效化；
电池人-单四型：反转时也诱发，只能特殊召唤同名的；齿轮齿轮人 Mk-2：「齿轮齿轮」怪兽，只能守备表示 -/
theorem puzzle496_rules :
    let s := fun m h g => State.setup { monsters := m, hand := h, grave := g } {};
    let dino := jurracDino.toMonster;
    let elf := geminiElf.toMonster;
    let on := fun c => [Action.trigger 0 none, .pass, .pass, .choose (some c)];
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.me.hand.length, t.me.grave.length);
    see (s [dino, elf] [salvageWarrior] []) ([.summon 0 [0]] ++ on (.gy 0 false)) =
      some (["双生精灵", "打捞战士", "朱罗纪恐兽"], 0, 0) ∧
    see (s [dino, elf] [salvageWarrior, yokotuner] []) ([.summon 0 [0]] ++ on (.hand 0 true)) =
      some (["双生精灵", "打捞战士", "横纲犬"], 0, 1) ∧
    ((s [dino, elf] [salvageWarrior, yokotuner] []).run ([.summon 0 [1]] ++ on (.gy 0 false))).isSome = false ∧
    ((s [dino, elf] [salvageWarrior] []).run [.summon 0 [1], .trigger 0 none]).isSome = false ∧
    ((s [] [yokotuner] [junkSynchron, clawReacher]).run ([.summon 0 []] ++ on (.gy 0 false))).map
      (·.me.monsters.map (·.base.isSome)) = some [false, true] ∧
    see (s [batterymanAAA.toMonster .faceDown] [batterymanAAA] [batterymanAAA])
      ([.changePosition 0] ++ on (.gy 0 true)) = some (["电池人-单四型", "电池人-单四型"], 1, 0) ∧
    see (s [] [geargianoMkII, geargiaccelerator] [geargiano]) ([.summon 0 []] ++ on (.gy 0 true)) =
      some (["齿轮齿轮人 Mk-2", "齿轮齿轮人"], 1, 0) ∧
    ((s [] [geargianoMkII, geargiaccelerator] [geargiano]).run ([.summon 0 []] ++ on (.gy 0 false))).isSome =
      false := by decide +kernel

/-- 法老的化身：作为同调素材送去墓地时，特殊召唤自己墓地 1 只 4 星以下的不死族怪兽（它自己也可以）。巨人斗士：被战斗破坏送去墓地时，特殊召唤
双方墓地 1 只战士族怪兽（它自己也可以）。齿轮齿轮加速人：从场上送去墓地时把自己墓地 1 只「齿轮齿轮」怪兽加入手卡，同名的不能选 -/
theorem puzzle496_more_rules :
    let big := blueEyesUltimateDragon.toMonster;
    let col := State.setup { monsters := [colossalFighter.toMonster], grave := [celticGuardian, geminiElf] }
      { monsters := [big], grave := [dHuman] };
    let hit := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let on := fun w i => [Action.trigger 0 (some (.grave w i)), .pass, .pass];
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.me.hand.map (·.name), t.me.grave.length + 10 * t.opp.grave.length);
    see (State.setup { monsters := [beastOfThePharaoh.toMonster, galaxySerpent.toMonster],
                       extra := [armadesKeeperOfBoundaries] } {})
      ([.extraSummon 0 [0, 1] false .main] ++ on .mine 0) = some (["幻层守护者 阿玛迪斯", "法老的化身"], [], 1) ∧
    see col (hit ++ on .mine 0) = some (["精灵剑士"], [], 12) ∧
    see col (hit ++ on .opp 0) = some (["龙人"], [], 3) ∧
    see col (hit ++ on .mine 2) = some (["巨人斗士"], [], 12) ∧
    (col.run (hit ++ on .mine 1)).isSome = false ∧
    see (State.setup { monsters := [geargiaccelerator.toMonster], grave := [geargiano, geargiaccelerator] }
      { monsters := [big] }) (hit ++ on .mine 0) = some ([], ["齿轮齿轮人"], 2) ∧
    ((State.setup { monsters := [geargiaccelerator.toMonster], grave := [geargiano, geargiaccelerator] }
      { monsters := [big] }).run (hit ++ on .mine 1)).isSome = false := by decide +kernel

/-! ## 残局 497：重建鹿

自己场上有重建鹿（攻 1800；战斗破坏对方怪兽时，特殊召唤自己墓地 1 只攻击力 1500 以下的电子界族怪兽）和双生精灵（攻 1900），墓地有
数字机灵（攻 1500）和网络小龙（攻 1400）；对手场上有利爪杀手（攻 1000）和血腥魔兽人（攻 1900），基本分 2300。

重建鹿破坏利爪杀手（800），特殊召唤数字机灵；双生精灵和血腥魔兽人同归于尽，数字机灵直接攻击：800 + 1500 = 2300。 -/

def puzzle497 (lp : Nat) : State :=
  State.setup { monsters := [rebuildeer.toMonster, geminiElf.toMonster], grave := [digitron, draconnet] }
    { lp, monsters := [clawReacher.toMonster, vorseRaider.toMonster] }

theorem puzzle497_line :
    (puzzle497 2300).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 (some (.grave .mine 0)), .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle497_wins : (puzzle497 2300).Wins := by win_search

theorem puzzle497_lp2301 : ¬ (puzzle497 2301).Wins := by no_win_search

/-- 战斗破坏对方怪兽时诱发：重建鹿（攻击力 1500 以下的电子界族怪兽）、薰风的贤者 温达尔（3 星以下的「薰风」怪兽，守备表示）从墓地特殊
召唤；核成十字军把墓地 1 张「核成」卡加入手卡；朱罗纪禽龙让对方 1 张盖放的卡（里侧表示的怪兽也可以）回到手卡 -/
theorem puzzle497_rules :
    let s := fun m g o t => State.setup { monsters := [Card.toMonster m], grave := g }
      { monsters := clawReacher.toMonster :: o, spellTraps := t };
    let on := fun x => [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 (some x), .pass, .pass];
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.name), t.me.hand.map (·.name), t.opp.hand.map (·.name)];
    let skull := summonedSkull.toMonster;
    see (s rebuildeer [digitron, geminiElf] [] []) (on (.grave .mine 0)) = some [["重建鹿", "数字机灵"], [], []] ∧
    ((s rebuildeer [digitron, geminiElf] [] []).run (on (.grave .mine 1))).isSome = false ∧
    ((s windaarSageOfGusto [gustoCodor] [] []).run (on (.grave .mine 0))).map
      (·.me.monsters.map (·.pos)) = some [.attack, .defense] ∧
    see (s koakiMeiruCrusader [koakiMeiruValafar] [] []) (on (.grave .mine 0)) =
      some [["核成十字军"], ["核成魔神 华拉法"], []] ∧
    see (s jurracIguanon [] [summonedSkull.toMonster .faceDown] [mirrorForce.toSet]) (on (.monster .opp 0)) =
      some [["朱罗纪禽龙"], [], ["恶魔召唤"]] ∧
    see (s jurracIguanon [] [skull] [mirrorForce.toSet]) (on (.spellTrap .opp 0)) =
      some [["朱罗纪禽龙"], [], ["神圣防护罩 -反射镜力-"]] ∧
    ((s jurracIguanon [] [skull] [mirrorForce.toSet]).run (on (.monster .opp 0))).isSome = false := by decide +kernel

/-- 小仙人掌斗士：战斗破坏对方怪兽时给对方特殊召唤 1 只守备表示的衍生物（必发）。强壮钓鱼人（直接攻击给与战斗伤害时）从自己墓地守备表示特殊
召唤 1 只怪兽。魔神 大神机（给与战斗伤害时）从手卡·墓地特殊召唤 1 只通常怪兽，处理时才选，可以接着攻击 -/
theorem puzzle497_more_rules :
    let hit := fun i t => [Action.attack i t, .pass, .pass, .pass, .pass];
    let b := [Action.toBattle, .pass, .pass];
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.lp, t.me.monsters.map (·.name), t.opp.monsters.map (·.name));
    let dai := State.setup { monsters := [mekanikalArkfiend.toMonster], hand := [clawReacher],
                             grave := [geminiElf, widgetKid] } {};
    let grab := fun c => [Action.trigger 0 none, .pass, .pass, .choose (some c)];
    see (State.setup { monsters := [cactusFighter.toMonster] } { monsters := [clawReacher.toMonster] })
      (b ++ hit 0 (some 0) ++ [.trigger 0 none, .pass, .pass]) = some (7100, ["小仙人掌斗士"], ["针衍生物"]) ∧
    see (State.setup { monsters := [grapplerAngler.toMonster], grave := [geminiElf] } {})
      (b ++ hit 0 none ++ [.trigger 0 (some (.grave .mine 0)), .pass, .pass]) =
      some (7900, ["强壮钓鱼人", "双生精灵"], []) ∧
    ((State.setup { monsters := [grapplerAngler.toMonster], grave := [geminiElf] } {}).run
      (b ++ hit 0 none ++ [.trigger 0 (some (.grave .mine 0)), .pass, .pass, .attack 1 none])).isSome = false ∧
    see dai (b ++ hit 0 none ++ grab (.gy 0 false) ++ hit 1 none) = some (6000, ["魔神 大神机", "双生精灵"], []) ∧
    see dai (b ++ hit 0 none ++ grab (.hand 0 false) ++ hit 1 none) =
      some (6900, ["魔神 大神机", "利爪杀手"], []) ∧
    (dai.run (b ++ hit 0 none ++ grab (.gy 1 false))).isSome = false := by decide +kernel

/-! ## 残局 498：元素英雄 电流侠

自己场上有元素英雄 电流侠（攻 1000；给与对方战斗伤害时，以除外的自己 1 只「元素英雄」怪兽为对象特殊召唤）和双生精灵（攻 1900），除外状态
有元素英雄 新宇侠（攻 2500）和元素英雄 电光侠（攻 1600）；对手场上有利爪杀手（攻 1000），基本分 4400。

双生精灵先破坏利爪杀手（900），电流侠直接攻击（1000），特殊召唤新宇侠再攻击：900 + 1000 + 2500 = 4400。 -/

def puzzle498 (lp : Nat) : State :=
  State.setup { monsters := [elementalHEROVoltic.toMonster, geminiElf.toMonster],
                banished := [elementalHERONeos, elementalHEROSparkman] }
    { lp, monsters := [clawReacher.toMonster] }

theorem puzzle498_line :
    (puzzle498 4400).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass, .trigger 0 (some (.banished .mine 0)), .pass, .pass, .attack 2 none, .pass, .pass,
      .pass, .pass] = true := by
  decide +kernel

theorem puzzle498_wins : (puzzle498 4400).Wins := by win_search

theorem puzzle498_lp4401 : ¬ (puzzle498 4401).Wins := by no_win_search

/-- 从除外状态特殊召唤。电流侠：只能选「元素英雄」怪兽；熔岩炮手（召唤·反转召唤时）：「熔岩」怪兽；虚空海龙 利维艾尔（去除 1 个素材，
1 回合 1 次）：双方除外的 4 星以下的怪兽都能选；异次元之主：丢弃 1 张魔法卡，不能丢弃怪兽 -/
theorem puzzle498_rules :
    let s := fun m h b => State.setup { monsters := m, hand := h, banished := b } { banished := [vorseRaider] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.me.banished.length, t.opp.banished.length);
    let lev := [{ leviairTheSeaDragon.toMonster with xyzMats := [(clawReacher, false), (clawReacher, false)] }];
    let up := fun c w i => [Action.ignite 0 [c] (some (.banished w i)), .pass, .pass];
    let volt := [Action.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass];
    see (s [elementalHEROVoltic.toMonster] [] [elementalHERONeos, geminiElf])
      (volt ++ [.trigger 0 (some (.banished .mine 0)), .pass, .pass]) =
      some (["元素英雄 电流侠", "元素英雄 新宇侠"], 1, 1) ∧
    ((s [elementalHEROVoltic.toMonster] [] [elementalHERONeos, geminiElf]).run
      (volt ++ [.trigger 0 (some (.banished .mine 1))])).isSome = false ∧
    see (s [] [lavalCannon] [lavalBurner, geminiElf]) [.summon 0 [], .trigger 0 (some (.banished .mine 0)), .pass,
      .pass] = some (["熔岩炮手", "熔岩焚烧者"], 1, 1) ∧
    see (s lev [] [geminiElf, summonedSkull]) (up 0 .mine 0) = some (["虚空海龙 利维艾尔", "双生精灵"], 1, 1) ∧
    see (s lev [] [geminiElf, summonedSkull]) (up 0 .opp 0) = some (["虚空海龙 利维艾尔", "血腥魔兽人"], 2, 0) ∧
    ((s lev [] [geminiElf, summonedSkull]).run (up 0 .mine 1)).isSome = false ∧
    ((s lev [] [geminiElf, summonedSkull]).run (up 0 .opp 0 ++ up 0 .mine 0)).isSome = false ∧
    see (s [dDMDifferentDimensionMaster.toMonster] [ookazi, clawReacher] [blueEyesWhiteDragon]) (up 0 .mine 0) =
      some (["异次元之主", "青眼白龙"], 0, 1) ∧
    ((s [dDMDifferentDimensionMaster.toMonster] [ookazi, clawReacher] [blueEyesWhiteDragon]).run
      (up 1 .mine 0)).isSome = false := by decide +kernel

/-- 把除外的自己的怪兽加入手卡。飞象（被战斗破坏送去墓地时）：3 星以下的兽族·兽战士族·鸟兽族怪兽；熔岩枪杖手（不用解放也能召唤；场上的
这张卡被破坏送去墓地时）：炎属性怪兽，被效果破坏也诱发 -/
theorem puzzle498_more_rules :
    let s := fun m h b => State.setup { monsters := [Card.toMonster m], hand := h, banished := b }
      { monsters := [blueEyesWhiteDragon.toMonster] };
    let hit := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let on := fun i => [Action.trigger 0 (some (.banished .mine i)), .pass, .pass];
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.length, t.me.hand.map (·.name), t.me.banished.length);
    see (s elephun [] [silverFang, geminiElf]) (hit ++ on 0) = some (0, ["银牙狼"], 1) ∧
    ((s elephun [] [silverFang, geminiElf]).run (hit ++ on 1)).isSome = false ∧
    see (s lavalLancelord [] [lavalBurner, geminiElf]) (hit ++ on 0) = some (0, ["熔岩焚烧者"], 1) ∧
    ((s lavalLancelord [] [lavalBurner, geminiElf]).run (hit ++ on 1)).isSome = false ∧
    see (s lavalLancelord [darkHole] [lavalBurner]) ([.activate 0 none, .pass, .pass] ++ on 0) =
      some (0, ["熔岩焚烧者"], 0) ∧
    ((State.setup { hand := [lavalLancelord] } {}).run [.summon 0 []]).isSome = true := by decide +kernel

/-! ## 残局 499：星圣·昴星团

自己场上有星圣·昴星团（5 阶，攻 2500，有 1 个超量素材；自己·对方回合 1 次，去除 1 个超量素材，以场上 1 张卡为对象，回到手卡）和双生精灵
（攻 1900）；对手场上有青眼白龙（攻 3000），盖放着炸裂装甲，基本分 1900。

昴星团让青眼白龙回到手卡，两只怪兽都直接攻击：炸裂装甲破坏昴星团，双生精灵的 1900 照样打到。 -/

def puzzle499 (lp : Nat) : State :=
  State.setup { monsters := [{ constellarPleiades.toMonster with xyzMats := [(cyberDragon, false)] },
                             geminiElf.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle499_line :
    (puzzle499 1900).isLethal [.quick 0 (some (.monster .opp 0)) [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle499_wins : (puzzle499 1900).Wins := by win_search

theorem puzzle499_lp1901 : ¬ (puzzle499 1901).Wins := by no_win_search

/-- 昴星团的诱发即时效果：没有超量素材就不能发动；自己的怪兽（包括它自己，回到额外卡组）也能选；对方回合也能发动，正在攻击的怪兽回到手卡的话
攻击停止；攻击宣言时让攻击对象回到手卡的话，重新选择攻击对象，这时对方场上没有怪兽，可以直接攻击 -/
theorem puzzle499_rules :
    let ple := { constellarPleiades.toMonster with xyzMats := [(cyberDragon, false)] };
    let elf := geminiElf.toMonster;
    let s := fun o => State.setup { monsters := [ple, elf] } { monsters := o };
    let up := fun t => [Action.quick 0 (some t) [0], .pass, .pass];
    let b := [Action.toBattle, .pass, .pass];
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.opp.lp, t.me.monsters.length, t.me.extra.length, t.me.hand.length, t.opp.hand.length];
    see (s [clawReacher.toMonster, vorseRaider.toMonster]) (up (.monster .opp 0)) = some [8000, 2, 0, 0, 1] ∧
    ((s [clawReacher.toMonster, vorseRaider.toMonster]).run (up (.monster .opp 0) ++ up (.monster .opp 0))).isSome =
      false ∧
    see (s []) (up (.monster .mine 0)) = some [8000, 1, 1, 0, 0] ∧
    see (s [clawReacher.toMonster]) (b ++ [.attack 1 (some 0)] ++ up (.monster .opp 0) ++
      [.attack 1 none, .pass, .pass, .pass, .pass]) = some [6100, 2, 0, 0, 1] ∧
    see (State.setup { monsters := [elf] } { monsters := [ple] }) (b ++ [.attack 0 (some 0), .pass] ++
      up (.monster .mine 0)) = some [8000, 0, 0, 1, 0] := by decide +kernel

/-- 被战斗破坏送去墓地时，从自己墓地特殊召唤或者加入手卡。毒根王（必发）：「毒根王」以外的植物族怪兽；赤蚁：5 星怪兽，效果无效化；
毛扎：4 星的兽族怪兽；智天使 哈维斯特：反击陷阱卡 -/
theorem puzzle499_more_rules :
    let s := fun m g => State.setup { monsters := [Card.toMonster m], grave := g }
      { monsters := [blueEyesWhiteDragon.toMonster] };
    let hit := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let on := fun i => [Action.trigger 0 (some (.grave .mine i)), .pass, .pass];
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (fun m => (m.name, m.base.isSome)), t.me.hand.map (·.name));
    see (s lordPoison [angelTrumpeter, geminiElf]) (hit ++ on 0) = some ([("曼陀罗天使号手", false)], []) ∧
    ((s lordPoison [angelTrumpeter, geminiElf]).run (hit ++ on 2)).isSome = false ∧
    ((s lordPoison [angelTrumpeter, geminiElf]).run (hit ++ [.pass])).isSome = false ∧
    see (s fireAntAscator [luminousSoldier, geminiElf]) (hit ++ on 0) = some ([("太阳之战士", true)], []) ∧
    ((s fireAntAscator [luminousSoldier, geminiElf]).run (hit ++ on 1)).isSome = false ∧
    see (s moja [darkRabbit, silverFang]) (hit ++ on 0) = some ([], ["暗黑兔"]) ∧
    ((s moja [darkRabbit, silverFang]).run (hit ++ on 1)).isSome = false ∧
    see (s harvestAngelOfWisdom [chaosTrapHole, sakuretsuArmor]) (hit ++ on 0) = some ([], ["混沌落穴"]) ∧
    ((s harvestAngelOfWisdom [chaosTrapHole, sakuretsuArmor]).run (hit ++ on 1)).isSome = false := by decide +kernel

/-! ## 残局 500：创世之预言者

自己场上有创世之预言者（攻 1800；1 回合 1 次，丢弃 1 张手卡，以自己墓地 1 只 7 星以上的怪兽为对象，加入手卡），手卡有青眼白龙（攻 3000）和
死者苏生，墓地有朱罗纪暴龙（7 星）；对手场上什么都没有，基本分 4800。

先丢弃青眼白龙，把朱罗纪暴龙加入手卡，再用死者苏生特殊召唤青眼白龙：1800 + 3000 = 4800。墓地里没有朱罗纪暴龙的话创世之预言者的效果
根本不能发动（对象要在支付代价之前就有）。 -/

def puzzle500 (lp : Nat) : State :=
  State.setup { monsters := [heraldOfCreation.toMonster], hand := [blueEyesWhiteDragon, monsterReborn],
                grave := [jurracTyrannus] } { lp }

theorem puzzle500_line :
    (puzzle500 4800).isLethal [.ignite 0 [0] (some (.grave .mine 0)), .pass, .pass, .activate 0 (some (.grave .mine 0)),
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by
  decide +kernel

theorem puzzle500_wins : (puzzle500 4800).Wins := by win_search

theorem puzzle500_lp4801 : ¬ (puzzle500 4801).Wins := by no_win_search

/-- 丢弃手卡的代价：支付代价之前墓地里就要有合适的对象（只靠丢弃的那张不行），有的话可以选刚丢弃的那张。创世之预言者：7 星以上的怪兽；
神龙 默示龙：龙族怪兽；魔导剑士 沙里奥：只能丢弃「魔导书」魔法卡；光道召唤师 露米娜丝：特殊召唤 4 星以下的「光道」怪兽 -/
theorem puzzle500_rules :
    let s := fun m h g => State.setup { monsters := [Card.toMonster m], hand := h, grave := g } {};
    let up := fun c i => [Action.ignite 0 [c] (some (.grave .mine i)), .pass, .pass];
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.name), t.me.hand.map (·.name), t.me.grave.map (·.name)];
    ((s heraldOfCreation [blueEyesWhiteDragon] []).run (up 0 0)).isSome = false ∧
    see (s heraldOfCreation [blueEyesWhiteDragon] [jurracTyrannus]) (up 0 0) =
      some [["创世之预言者"], ["朱罗纪暴龙"], ["青眼白龙"]] ∧
    see (s heraldOfCreation [blueEyesWhiteDragon] [jurracTyrannus]) (up 0 1) =
      some [["创世之预言者"], ["青眼白龙"], ["朱罗纪暴龙"]] ∧
    see (s divineDragonApocralyph [ookazi] [blueEyesWhiteDragon]) (up 0 0) = some [["神龙 默示龙"], ["青眼白龙"], ["昼夜的大火灾"]] ∧
    see (s charioteerOfProphecy [spellbookOfSecrets, ookazi] [geminiElf]) (up 0 0) =
      some [["魔导剑士 沙里奥"], ["昼夜的大火灾", "双生精灵"], ["奥义之魔导书"]] ∧
    ((s charioteerOfProphecy [spellbookOfSecrets, ookazi] [geminiElf]).run (up 1 0)).isSome = false ∧
    see (s luminaLightswornSummoner [jainLightswornPaladin] [luminaLightswornSummoner]) (up 0 1) =
      some [["光道召唤师 露米娜丝", "光道圣骑士 简"], [], ["光道召唤师 露米娜丝"]] ∧
    ((s luminaLightswornSummoner [jainLightswornPaladin] [gragonithLightswornDragon]).run (up 0 1)).isSome =
      false := by decide +kernel

/-- 解放怪兽、去除素材的代价也一样（结果里的第二项是效果有没有被无效）。RAM云雄羊：可以解放它自己再把它自己特殊召唤回来，按卡名 1 回合 1 次；朱罗纪异特龙、齿轮齿轮人（效果
无效化）、龙骑兵团-黑枪龙：从墓地特殊召唤；热血兽士 狼吠：不用代价，守备表示，效果无效化；No.55 隆隆隆巨无霸：刚去除的素材也能选 -/
theorem puzzle500_more_rules :
    let s := fun m g => State.setup { monsters := [m], grave := g } {};
    let up := fun c i => [Action.ignite 0 c (some (.grave .mine i)), .pass, .pass];
    let see := fun (a : State) l => (a.run l).map fun t =>
      t.me.monsters.map (fun m => (m.name, m.base.isSome)) ++ t.me.hand.map (fun c => (c.name, false));
    let gol := { number55GogogoGoliath.toMonster with xyzMats := [(alphaTheMagnetWarrior, false)] };
    see (s rAMClouder.toMonster [digitron]) (up [0] 1) = some [("RAM云雄羊", false)] ∧
    ((s rAMClouder.toMonster [digitron]).run (up [0] 1 ++ up [0] 0)).isSome = false ∧
    ((s rAMClouder.toMonster []).run (up [0] 0)).isSome = false ∧
    see (s jurracAeolo.toMonster [jurracDino, jurracTyrannus]) (up [0] 0) = some [("朱罗纪恐兽", false)] ∧
    ((s jurracAeolo.toMonster [jurracDino, jurracTyrannus]).run (up [0] 2)).isSome = false ∧
    see (s geargiano.toMonster [genexNeutron]) (up [0] 0) = some [("次世代中子人", true)] ∧
    see (s dragunityDarkspear.toMonster [blueWingedCrown]) (up [0] 0) = some [("苍翼冠鸟", false)] ∧
    see (s coachSoldierWolfbark.toMonster [steamKnightBULLauncher]) (up [] 0) =
      some [("热血兽士 狼吠", false), ("包烤蒸骑-B公牛枪炮", true)] ∧
    see (s gol [betaTheMagnetWarrior]) (up [0] 1) = some [("No.55 隆隆隆巨无霸", false), ("磁石战士α", false)] ∧
    ((s gol []).run (up [0] 0)).isSome = false := by decide +kernel

end YuGiOh.Puzzles
