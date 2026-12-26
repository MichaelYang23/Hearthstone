import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 326～350

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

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

theorem puzzle326_wins : (puzzle326 2200).Wins := by win_search

theorem puzzle326_lp2201 : ¬ (puzzle326 2201).Wins := by no_win_search

/-- 对手的沙尘之恶灵里侧表示被攻击翻开，也诱发：就算它要被战斗破坏，也破坏场上表侧表示的怪兽，之后才离场。自己反转召唤它，双方里侧
表示的怪兽都留下。连锁月之书变成里侧表示的怪兽不被破坏 -/
theorem puzzle326_rules :
    ((State.setup { monsters := [cyberDragon.toMonster, petitAngel.toMonster .faceDown] }
        { monsters := [darkDustSpirit.toMonster .faceDown, babyDragon.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.name), s.opp.monsters.map (·.name), s.opp.grave.map (·.name))) =
      some (["小天使"], [], ["宝贝龙", "沙尘之恶灵"]) ∧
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

theorem puzzle327_wins : (puzzle327 3700).Wins := by win_search

theorem puzzle327_lp3701 : ¬ (puzzle327 3701).Wins := by no_win_search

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

theorem puzzle328_wins : (puzzle328 3000).Wins := by win_search

theorem puzzle328_lp3001 : ¬ (puzzle328 3001).Wins := by no_win_search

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

theorem puzzle329_wins : (puzzle329 2300).Wins := by win_search

theorem puzzle329_lp2301 : ¬ (puzzle329 2301).Wins := by no_win_search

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

theorem puzzle330_wins : (puzzle330 2100).Wins := by win_search

theorem puzzle330_lp2101 : ¬ (puzzle330 2101).Wins := by no_win_search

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

theorem puzzle331_wins : (puzzle331 5300).Wins := by win_search

theorem puzzle331_lp5301 : ¬ (puzzle331 5301).Wins := by no_win_search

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

theorem puzzle332_wins : (puzzle332 2300).Wins := by win_search

theorem puzzle332_lp2301 : ¬ (puzzle332 2301).Wins := by no_win_search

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

theorem puzzle333_wins : (puzzle333 3800).Wins := by win_search

theorem puzzle333_lp3801 : ¬ (puzzle333 3801).Wins := by no_win_search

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

theorem puzzle334_wins : (puzzle334 2200).Wins := by win_search

theorem puzzle334_lp2201 : ¬ (puzzle334 2201).Wins := by no_win_search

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

theorem puzzle335_wins : (puzzle335 2100).Wins := by win_search

theorem puzzle335_lp2101 : ¬ (puzzle335 2101).Wins := by no_win_search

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

theorem puzzle336_wins : (puzzle336 2800).Wins := by win_search

theorem puzzle336_lp2801 : ¬ (puzzle336 2801).Wins := by no_win_search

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

/-! ## 残局 337：暗叛逆超量龙

自己场上有冥界的番人（4 星，攻 1000）和元素英雄 黏土侠（4 星，攻 800），额外卡组是暗叛逆超量龙（4 阶，攻 2500；取除 2 个
超量素材，对方场上 1 只表侧表示怪兽的攻击力变成一半，这张卡的攻击力上升那个数值）。对手场上有青眼白龙（攻 3000），基本分
2500。

超量召唤暗叛逆超量龙，青眼白龙变成 1500，暗叛逆超量龙变成 4000，战斗伤害 2500。 -/

def puzzle337 (lp : Nat) : State :=
  State.setup { monsters := [guardianOfTheLabyrinth.toMonster, elementalHEROClayman.toMonster],
                extra := [darkRebellionXyzDragon] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle337_line :
    (puzzle337 2500).isLethal [.extraSummon 0 [0, 1] false, .pass, .pass, .ignite 0 [0, 1] (some (.monster .opp 0)),
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle337_wins : (puzzle337 2500).Wins := by win_search

theorem puzzle337_lp2501 : ¬ (puzzle337 2501).Wins := by no_win_search

/-- 一半的小数进位：甲蜂先把 1650 变成 825，再变成一半是 413，暗叛逆超量龙也上升 413。不能以攻击力是 0 的怪兽为对象。
元素英雄 大地侠：融合召唤成功时必发，一样上升失去的数值。元素英雄 大龙卷侠：对方场上表侧表示的怪兽全部攻守变成一半，
里侧表示的不变。零鸟姬 冰鸟女妖：攻击力变成 0，1 回合里可以发动几次，不能再以那只怪兽为对象；混沌死灵师被变成 0 之后墓地的
怪兽增加也还是 0。霞鸟 辉剑鸟：效果也无效 -/
theorem puzzle337_rules :
    (let s := State.setup
        { monsters := [armoredBee.toMonster, { darkRebellionXyzDragon.toMonster with
            xyzMats := [(babyDragon, false), (elementalHEROClayman, false)] }] }
        { monsters := [bottomDweller.toMonster, soulTiger.toMonster] };
      (s.run [.ignite 0 [] (some (.monster .opp 0)), .pass, .pass, .ignite 1 [0, 1] (some (.monster .opp 0)), .pass,
        .pass]).map (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([1600, 2913], [413, 0]) ∧
      (s.run [.ignite 0 [] (some (.monster .opp 0)), .pass, .pass, .ignite 0 [] (some (.monster .opp 0))]).isSome =
        false ∧
      (s.run [.ignite 1 [0, 1] (some (.monster .opp 1))]).isSome = false) ∧
    (let s := State.setup { hand := [polymerization, elementalHEROClayman, giantSoldierOfStone],
                            extra := [elementalHEROGaia] }
        { monsters := [blueEyesWhiteDragon.toMonster, petitAngel.toMonster .faceDown] };
      (s.run [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false)),
        .trigger 0 (some (.monster .opp 0)), .pass, .pass]).map (fun s => (s.atksOf .mine, s.atksOf .opp)) =
        some ([3700], [1500, 600]) ∧
      (s.run [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false)), .pass]).isSome = false ∧
      (s.run [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false)),
        .trigger 0 (some (.monster .opp 1))]).isSome = false) ∧
    ((State.setup { hand := [polymerization, elementalHEROClayman, theDragonDwellingInTheCave],
                    extra := [elementalHEROGreatTornado] }
        { monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster .defense,
                       petitAngel.toMonster .faceDown] }).run
      [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false)), .trigger 0 none, .pass, .pass]).map
      (fun s => (s.atksOf .opp, s.defsOf .opp)) = some ([1500, 1250, 600], [1250, 1050, 900]) ∧
    (let s := State.setup
        { hand := [hinotama], monsters := [{ icePrincessZereort.toMonster with
            xyzMats := [(babyDragon, false), (elementalHEROClayman, false)] }] }
        { monsters := [chaosNecromancer.toMonster, cyberDragon.toMonster], grave := [petitAngel, hinotama],
          spellTraps := [destinySignal.toSet] };
      (s.run [.ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .ignite 0 [0] (some (.monster .opp 1)), .pass,
        .pass]).map (fun s => s.atksOf .opp) = some [0, 0] ∧
      (s.run [.ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .ignite 0 [0] (some (.monster .opp 0))]).isSome =
        false) ∧
    ((State.setup { monsters := [mistBirdClausolas.toMonster], hand := [polymerization] }
        { monsters := [chaosNecromancer.toMonster], grave := [petitAngel, babyDragon] }).run
      [.ignite 0 [] (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.atksOf .opp, s.opp.monsters.map (·.base.isSome))) = some ([0], [true]) := by
  decide +kernel

/-! ## 残局 338：限制解除

自己场上有电子龙（机械族，攻 2100），手卡是限制解除（自己场上的机械族怪兽全部的攻击力直到回合结束变成 2 倍）和突进
（攻击力上升 700）。对手场上什么也没有，基本分 5600。

先发动突进，再发动限制解除：(2100 + 700) × 2 = 5600。反过来只有 2100 × 2 + 700 = 4900。 -/

def puzzle338 (lp : Nat) : State :=
  State.setup { monsters := [cyberDragon.toMonster], hand := [limiterRemoval, rushRecklessly] } { lp }

theorem puzzle338_line :
    (puzzle338 5600).isLethal [.activate 1 (some (.monster .mine 0)), .pass, .pass, .activate 0 none, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle338_wins : (puzzle338 5600).Wins := by win_search

theorem puzzle338_lp5601 : ¬ (puzzle338 5601).Wins := by no_win_search

/-- 变成 2 倍之后的上升照样加上去；机械族以外的怪兽不变；场上没有机械族怪兽的话不能发动。英豪机会：不能直接攻击，可以攻击
怪兽。过度猛拧：攻守都变成 2 倍，1 回合只能发动 1 张。极星宝 梅金吉奥德：原本的 2 倍，之前的上升不算，不能以「极神」「极星」
以外的怪兽为对象。D2护盾：表侧守备表示的怪兽的守备力变成原本的 2 倍。肥大化：对方的怪兽攻守变成 2 倍。狮面草的鬃毛：
变成 3000，效果无效（自然蜻蜓的攻击力上升也没有了）。英雄之心：攻击力变成一半，可以攻击 2 次 -/
theorem puzzle338_rules :
    ((State.setup { monsters := [cyberDragon.toMonster, babyDragon.toMonster],
                    hand := [limiterRemoval, rushRecklessly] } {}).run
      [.activate 0 none, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => s.atksOf .mine) = some [4900, 1200] ∧
    ((State.setup { monsters := [babyDragon.toMonster], hand := [limiterRemoval] }
        { monsters := [cyberDragon.toMonster] }).run [.activate 0 none]).isSome = false ∧
    (let s := State.setup { monsters := [heroicChampionExcalibur.toMonster], hand := [heroicChance] };
      ((s {}).run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
        .attack 0 none]).isSome = false ∧
      ((s { monsters := [blueEyesWhiteDragon.toMonster] }).run [.activate 0 (some (.monster .mine 0)), .pass, .pass,
        .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 7000) ∧
    (let s := State.setup { monsters := [windUpHoneybee.toMonster], spellTraps := [overwind.toSet, overwind.toSet] } {};
      (s.run [.activateSet 0 (some (.monster .mine 0)), .pass, .pass]).map
        (fun s => (s.atksOf .mine, s.defsOf .mine)) = some ([200], [600]) ∧
      (s.run [.activateSet 0 (some (.monster .mine 0)), .pass, .pass,
        .activateSet 0 (some (.monster .mine 0))]).isSome = false) ∧
    (let s := State.setup { monsters := [svartalfOfTheNordicAlfar.toMonster, babyDragon.toMonster],
                            hand := [rushRecklessly], spellTraps := [nordicRelicMegingjord.toSet] } {};
      (s.run [.activate 0 (some (.monster .mine 0)), .pass, .pass, .activateSet 0 (some (.monster .mine 0)), .pass,
        .pass]).map (fun s => (s.atksOf .mine, s.defsOf .mine)) =
        some ([2800, 1200], [3200, 700]) ∧
      (s.run [.activateSet 0 (some (.monster .mine 1))]).isSome = false) ∧
    (let s := State.setup { monsters := [soulTiger.toMonster .defense, babyDragon.toMonster],
                            spellTraps := [d2Shield.toSet, massivemorph.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster] };
      (s.run [.activateSet 0 (some (.monster .mine 0)), .pass, .pass]).map
        (fun s => (s.atksOf .mine, s.defsOf .mine)) = some ([0, 1200], [4200, 700]) ∧
      (s.run [.activateSet 0 (some (.monster .mine 1))]).isSome = false ∧
      (s.run [.activateSet 1 (some (.monster .opp 0)), .pass, .pass]).map
        (fun s => (s.atksOf .opp, s.defsOf .opp)) = some ([6000], [5000]) ∧
      (s.run [.activateSet 1 (some (.monster .mine 0))]).isSome = false) ∧
    ((State.setup { monsters := [naturiaDragonfly.toMonster], hand := [leodrakesMane], grave := [naturiaCliff] } {}).run
      [.activate 0 (some (.monster .mine 0)), .pass, .pass]).map
      (fun s => (s.atksOf .mine, s.me.monsters.map (·.base.isSome))) = some ([3000], [true]) ∧
    ((State.setup { monsters := [elementalHEROClayman.toMonster], hand := [heroHeart] } {}).run
      [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
       .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass]).map (·.opp.lp) = some 7200 := by
  decide +kernel

/-! ## 残局 339：右手持盾左手持剑

手卡是岩石巨兵（3 星，攻 1300 / 守 2000）、右手持盾左手持剑（场上表侧表示的怪兽全部的原本攻击力和守备力直到回合结束交换）
和突进。对手场上有恶魔召唤（攻 2500 / 守 1200），基本分 1500。

召唤岩石巨兵，交换之后岩石巨兵是 2000、恶魔召唤是 1200，再用突进：2700 - 1200 = 1500。 -/

def puzzle339 (lp : Nat) : State :=
  State.setup { hand := [giantSoldierOfStone, shieldSword, rushRecklessly] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle339_line :
    (puzzle339 1500).isLethal [.summon 0 [], .pass, .pass, .activate 0 none, .pass, .pass,
      .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass] = true := by
  decide +kernel

theorem puzzle339_wins : (puzzle339 1500).Wins := by win_search

theorem puzzle339_lp1501 : ¬ (puzzle339 1501).Wins := by no_win_search

/-- 交换的是原本的数值，装备卡的上升照样加在攻击力上，没有守备力的连接怪兽不变。收缩：原本的攻击力变成一半，和突进的先后
没有关系；在限制解除之后发动的话，变成的 2 倍不再算，只剩一半。娱乐伙伴 鞭子蛇：现在的攻守交换（上升也算进去），只能在
主要阶段发动，1 回合 1 次，不能以连接怪兽、里侧表示的怪兽为对象。颠倒眼镜：双方的怪兽全部变成一半。微缩光线：守备力变成 0。
No.94 极冰姬 晶零：取除 1 个超量素材，双方的回合都能发动，自己的怪兽也可以作为对象 -/
theorem puzzle339_rules :
    ((State.setup { monsters := [giantSoldierOfStone.toMonster], hand := [blackPendant, shieldSword] }
        { monsters := [summonedSkull.toMonster .defense, gaiaSaberTheLightningShadow.toMonster,
                       petitAngel.toMonster .faceDown] }).run
      [.activate 0 (some (.monster .mine 0)), .pass, .pass, .activate 0 none, .pass, .pass]).map
      (fun s => (s.atksOf .mine, s.defsOf .mine, s.atksOf .opp)) =
      some ([2500], [1300], [1200, 2600, 600]) ∧
    (let s := State.setup { monsters := [cyberDragon.toMonster], hand := [shrink, rushRecklessly, limiterRemoval] } {};
      let m := some (Target.monster .mine 0);
      (s.run [.activate 0 m, .pass, .pass, .activate 0 m, .pass, .pass]).map (fun s => s.atksOf .mine) = some [1750] ∧
      (s.run [.activate 1 m, .pass, .pass, .activate 0 m, .pass, .pass]).map (fun s => s.atksOf .mine) = some [1750] ∧
      (s.run [.activate 0 m, .pass, .pass, .activate 1 none, .pass, .pass]).map (fun s => s.atksOf .mine) =
        some [2100] ∧
      (s.run [.activate 2 none, .pass, .pass, .activate 0 m, .pass, .pass]).map (fun s => s.atksOf .mine) =
        some [1050]) ∧
    (let s := State.setup { monsters := [performapalWhipSnake.toMonster, summonedSkull.toMonster],
                            hand := [rushRecklessly] }
        { monsters := [gaiaSaberTheLightningShadow.toMonster, petitAngel.toMonster .faceDown] };
      (s.run [.activate 0 (some (.monster .mine 1)), .pass, .pass, .quick 0 (some (.monster .mine 1)), .pass,
        .pass]).map (fun s => (s.atksOf .mine, s.defsOf .mine)) =
        some ([1700, 1200], [900, 3200]) ∧
      (s.run [.quick 0 (some (.monster .mine 1)), .pass, .pass, .quick 0 (some (.monster .mine 1))]).isSome = false ∧
      (s.run [.quick 0 (some (.monster .opp 0))]).isSome = false ∧
      (s.run [.quick 0 (some (.monster .opp 1))]).isSome = false ∧
      (s.run [.toBattle, .pass, .pass, .quick 0 (some (.monster .mine 1))]).isSome = false) ∧
    ((State.setup { monsters := [cyberDragon.toMonster], spellTraps := [reverseGlasses.toSet] }
        { monsters := [blueEyesWhiteDragon.toMonster, babyDragon.toMonster .faceDown] }).run
      [.activateSet 0 none, .pass, .pass]).map (fun s => (s.atksOf .mine, s.atksOf .opp)) =
      some ([1050], [1500, 1200]) ∧
    ((State.setup { spellTraps := [microRay.toSet] } { monsters := [blueEyesWhiteDragon.toMonster .defense] }).run
      [.activateSet 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.atksOf .opp, s.defsOf .opp)) = some ([3000], [0]) ∧
    (let s := State.setup
        { monsters := [cyberDragon.toMonster] }
        { monsters := [{ number94Crystalzero.toMonster with xyzMats := [(babyDragon, false)] }] };
      (s.run [.toBattle, .pass, .quick 0 (some (.monster .mine 0)) [0], .pass, .pass]).map
        (fun s => (s.atksOf .mine, s.opp.grave.length)) = some ([1050], 1) ∧
      (s.run [.toBattle, .pass, .quick 0 (some (.monster .opp 0)) [0], .pass, .pass]).map (fun s => s.atksOf .opp) =
        some [1100]) := by
  decide +kernel

/-! ## 残局 340：英豪冠军 断钢剑王

自己场上有英豪冠军 断钢剑王（4 阶，攻 2000，2 个超量素材；1 回合 1 次，取除 2 个超量素材，这张卡的攻击力变成原本攻击力的
2 倍），手卡是旋风。对手盖放着收缩，基本分 2000。

先对收缩发动旋风，对手只能现在连锁收缩：原本攻击力变成 1000，之后发动断钢剑王的效果，变成它的 2 倍 2000。先发动效果的话，
对手等到最后再发动收缩：原本攻击力变成一半的时候，已经变成 4000 的数值也不再算，只剩 1000。 -/

def puzzle340 (lp : Nat) : State :=
  State.setup { hand := [mysticalSpaceTyphoon],
                monsters := [{ heroicChampionExcalibur.toMonster with
                  xyzMats := [(guardianOfTheLabyrinth, false), (protectorOfTheThrone, false)] }] }
    { lp, spellTraps := [shrink.toSet] }

theorem puzzle340_line :
    (puzzle340 2000).isLethal [.activate 0 (some (.spellTrap .opp 0)), .activateSet 0 (some (.monster .mine 0)),
      .pass, .pass, .ignite 0 [0, 1] none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle340_wins : (puzzle340 2000).Wins := by win_search

theorem puzzle340_lp2001 : ¬ (puzzle340 2001).Wins := by no_win_search

/-- 效果处理之后再发动收缩，攻击力是 1000；禁忌的圣杯让效果无效的话，变成的数值消失，只剩 2000 + 400。连锁发动收缩的话，原本
攻击力先变成 1000，效果处理时变成它的 2 倍。光子充能人：变成 2 倍，这回合不能攻击。疫病狼、空手道家：1 回合 1 次，之前的上升不算。正义盟军 无限虫：把自己解放，「正义盟军」怪兽变成原本的 2 倍。
电控魔术师：丢弃 1 张手卡，变成 2000，不能以攻击力是 2000 的怪兽为对象；以自己为对象的话，自己的
效果被无效时变回原来的数值（No.94 极冰姬 晶零也是）。爬虫妖女·美杜莎：1 张手卡送去墓地，变成 0，不能改变
表示形式。先史遗产 卡布雷拉投石机：把别的「先史遗产」怪兽解放（里侧表示的也可以），不能把自己解放 -/
theorem puzzle340_rules :
    (let s := State.setup
        { hand := [forbiddenChalice, shrink],
          monsters := [{ heroicChampionExcalibur.toMonster with
            xyzMats := [(babyDragon, false), (elementalHEROClayman, false)] }] } {};
      let go := [Action.ignite 0 [0, 1] none, .pass, .pass];
      (s.run (go ++ [.activate 1 (some (.monster .mine 0)), .pass, .pass])).map (fun s => s.atksOf .mine) =
        some [1000] ∧
      (s.run (go ++ [.activate 0 (some (.monster .mine 0)), .pass, .pass])).map (fun s => s.atksOf .mine) =
        some [2400] ∧
      (s.run [.ignite 0 [0, 1] none, .pass, .activate 1 (some (.monster .mine 0)), .pass, .pass]).map
        (fun s => s.atksOf .mine) = some [2000]) ∧
    (let s := State.setup { hand := [rushRecklessly],
                            monsters := [photonChargeman.toMonster, plagueWolf.toMonster, karateMan.toMonster] } {};
      (s.run [.activate 0 (some (.monster .mine 1)), .pass, .pass, .ignite 0 [] none, .pass, .pass, .ignite 1 [] none,
        .pass, .pass, .ignite 2 [] none, .pass, .pass]).map (fun s => s.atksOf .mine) = some [2000, 2000, 2000] ∧
      (s.run [.ignite 1 [] none, .pass, .pass, .ignite 1 [] none]).isSome = false ∧
      (s.run [.ignite 0 [] none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none]).isSome = false ∧
      (s.run [.ignite 1 [] none, .pass, .pass, .toBattle, .pass, .pass, .attack 1 none]).isSome) ∧
    (let s := State.setup { monsters := [allyOfJusticeUnlimiter.toMonster, allyOfJusticeGaradholg.toMonster,
                                         cyberDragon.toMonster] } {};
      (s.run [.ignite 0 [0] (some (.monster .mine 0)), .pass, .pass]).map (fun s => s.atksOf .mine) =
        some [3200, 2100] ∧
      (s.run [.ignite 0 [0] (some (.monster .mine 1))]).isSome = false) ∧
    (let s := State.setup { hand := [petitAngel, babyDragon], monsters := [cyberneticMagician.toMonster] }
        { monsters := [blueEyesWhiteDragon.toMonster] };
      (s.run [.ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .ignite 0 [0] (some (.monster .mine 0)), .pass,
        .pass]).map (fun s => (s.atksOf .mine, s.atksOf .opp, s.me.grave.map (·.name))) =
        some ([2000], [2000], ["小天使", "宝贝龙"]) ∧
      (s.run [.ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .ignite 0 [0] (some (.monster .opp 0))]).isSome =
        false) ∧
    (let s := State.setup
        { hand := [petitAngel, forbiddenChalice, forbiddenChalice],
          monsters := [cyberneticMagician.toMonster,
                       { number94Crystalzero.toMonster with xyzMats := [(babyDragon, false)] }] } {};
      (s.run [.ignite 0 [0] (some (.monster .mine 0)), .pass, .pass, .quick 1 (some (.monster .mine 1)) [0], .pass,
        .pass]).map (fun s => s.atksOf .mine) = some [2000, 1100] ∧
      (s.run [.ignite 0 [0] (some (.monster .mine 0)), .pass, .pass, .quick 1 (some (.monster .mine 1)) [0], .pass,
        .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass, .activate 0 (some (.monster .mine 1)), .pass,
        .pass]).map (fun s => s.atksOf .mine) = some [2800, 2600]) ∧
    ((State.setup { hand := [petitAngel], monsters := [reptilianneMedusa.toMonster] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.ignite 0 [0] (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.atksOf .opp, s.opp.monsters.map (·.posChanged), s.me.grave.length)) = some ([0], [true], 1) ∧
    (let s := State.setup { monsters := [chronomalyCabreraTrebuchet.toMonster .defense,
                                         chronomalyMoai.toMonster .faceDown] }
        { monsters := [blueEyesWhiteDragon.toMonster] };
      (s.run [.ignite 0 [1] (some (.monster .opp 0)), .pass, .pass]).map (fun s => s.atksOf .opp) = some [0] ∧
      (s.run [.ignite 0 [0] (some (.monster .opp 0))]).isSome = false) := by
  decide +kernel

/-! ## 残局 341：黑羽-龙卷之哈里肯

自己场上有废品战士（同调怪兽，攻 2300）和黑羽-龙卷之哈里肯（1 星，攻 0；1 回合 1 次，以场上 1 只同调怪兽为对象，这张卡的
攻击力变成和那只怪兽现在的攻击力一样），手卡是黑项链（装备怪兽攻击力上升 500）。对手场上什么也没有，基本分 5600。

先把黑项链装备给废品战士，再发动哈里肯的效果：两只都是 2800，合计 5600。反过来只有 2300 + 2300 + 500。 -/

def puzzle341 (lp : Nat) : State :=
  State.setup { monsters := [junkWarrior.toMonster, blackwingHurricaneTheTornado.toMonster], hand := [blackPendant] }
    { lp }

theorem puzzle341_line :
    (puzzle341 5600).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .ignite 1 [] (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle341_wins : (puzzle341 5600).Wins := by win_search

theorem puzzle341_lp5601 : ¬ (puzzle341 5601).Wins := by no_win_search

/-- 对方的同调怪兽也可以，同调怪兽以外的不行；哈里肯变成的数值，自己的效果无效的话消失。模仿的幻想师：通常召唤、特殊召唤成功时都必发，
变成对象原本的攻守（突进的上升不算），效果无效的话消失。神圣之铠 -反射镜甲-：被攻击的怪兽变成和攻击怪兽一样的攻击力，两只都
破坏。机皇兵 神陆一型：每有 1 只别的「机皇」怪兽上升 100；召唤成功时可以把对方的怪兽变成一半，也可以不发动 -/
theorem puzzle341_rules :
    (let s := State.setup { monsters := [blackwingHurricaneTheTornado.toMonster], hand := [forbiddenChalice] }
        { monsters := [junkWarrior.toMonster, blueEyesWhiteDragon.toMonster] };
      (s.run [.ignite 0 [] (some (.monster .opp 0)), .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass,
        .pass]).map (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([400], [2300, 3000]) ∧
      (s.run [.ignite 0 [] (some (.monster .opp 1))]).isSome = false) ∧
    (let s := State.setup { hand := [copycat, rushRecklessly, forbiddenChalice] }
        { monsters := [blueEyesWhiteDragon.toMonster] };
      let go := [Action.activate 1 (some (.monster .opp 0)), .pass, .pass, .summon 0 [],
        .trigger 0 (some (.monster .opp 0)), .pass, .pass];
      (s.run go).map (fun s => (s.atksOf .mine, s.defsOf .mine, s.atksOf .opp)) =
        some ([3000], [2500], [3700]) ∧
      (s.run (go ++ [.activate 0 (some (.monster .mine 0)), .pass, .pass])).map (fun s => s.atksOf .mine) =
        some [400] ∧
      (s.run [.summon 0 [], .pass]).isSome = false) ∧
    ((State.setup { hand := [monsterReborn], grave := [copycat] } { monsters := [cyberDragon.toMonster] }).run
      [.activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 (some (.monster .opp 0)), .pass, .pass]).map
      (fun s => (s.atksOf .mine, s.defsOf .mine)) = some ([2100], [1600]) ∧
    ((State.setup { monsters := [blueEyesWhiteDragon.toMonster] }
        { monsters := [babyDragon.toMonster], spellTraps := [mirrorMail.toSet] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateSet 0 none, .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.opp.monsters.length, s.opp.lp)) = some (0, 0, 8000) ∧
    (let s := State.setup { hand := [meklordArmyOfGranel], monsters := [meklordArmyOfSkiel.toMonster] }
        { monsters := [blueEyesWhiteDragon.toMonster] };
      (s.run [.summon 0 [], .trigger 0 (some (.monster .opp 0)), .pass, .pass]).map
        (fun s => (s.atksOf .mine, s.atksOf .opp)) = some ([1400, 1700], [1500]) ∧
      (s.run [.summon 0 [], .pass]).isSome) := by
  decide +kernel

/-! ## 残局 342：狡猾的落穴

自己场上有电子龙（攻 2100），盖放着狡猾的落穴（自己墓地没有陷阱卡的场合，以场上 2 只怪兽为对象，破坏）和自业自得（对方场上
每有 1 只怪兽给与 500 伤害），都不是这回合盖放的。对手场上有青眼白龙和恶魔召唤，基本分 3100。

发动狡猾的落穴，对手不连锁的话自己连锁自业自得：自业自得先处理，给与 1000 伤害，之后两只怪兽都破坏，直接攻击 2100。先发动
自业自得的话，处理之后墓地有陷阱卡，狡猾的落穴不能发动；先破坏怪兽的话，自业自得没有伤害。 -/

def puzzle342 (lp : Nat) : State :=
  State.setup { monsters := [cyberDragon.toMonster],
                spellTraps := [treacherousTrapHole.toSet, justDesserts.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, summonedSkull.toMonster] }

theorem puzzle342_line :
    (puzzle342 3100).isLethal [.activateSet 0 (some (.cards [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩])), .pass,
      .activateSet 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] =
      true := by
  decide +kernel

theorem puzzle342_wins : (puzzle342 3100).Wins := by win_search

theorem puzzle342_lp3101 : ¬ (puzzle342 3101).Wins := by no_win_search

/-- 墓地有陷阱卡的话不能发动，有魔法卡、怪兽的话可以，对方墓地的陷阱卡没有关系；自己的怪兽、里侧表示的怪兽也可以作为对象，
要正好 2 只。墓地墓地的怨恨：对方墓地有 8 张以上的卡（什么卡都算）的场合，对方场上表侧表示的怪兽全部变成 0；只有攻击力是 0 的
怪兽的话不能发动 -/
theorem puzzle342_rules :
    (let s := fun (g h : List Card) => State.setup
        { monsters := [cyberDragon.toMonster], spellTraps := [treacherousTrapHole.toSet], grave := g }
        { monsters := [petitAngel.toMonster .faceDown], grave := h };
      let t := some (Target.cards [⟨.mine, true, 0⟩, ⟨.opp, true, 0⟩]);
      ((s [hinotama, babyDragon] [justDesserts]).run [.activateSet 0 t, .pass, .pass]).map
        (fun s => (s.me.monsters.length, s.opp.monsters.length)) = some (0, 0) ∧
      ((s [justDesserts] []).run [.activateSet 0 t]).isSome = false ∧
      ((s [] []).run [.activateSet 0 (some (.cards [⟨.opp, true, 0⟩]))]).isSome = false) ∧
    (let s := fun (n : Nat) (m : Monster) => State.setup { spellTraps := [ghostOfAGrudge.toSet] }
        { monsters := [m, petitAngel.toMonster .faceDown, soulTiger.toMonster .defense],
          grave := justDesserts :: List.replicate n petitAngel };
      ((s 7 blueEyesWhiteDragon.toMonster).run [.activateSet 0 none, .pass, .pass]).map (fun s => s.atksOf .opp) =
        some [0, 600, 0] ∧
      ((s 6 blueEyesWhiteDragon.toMonster).run [.activateSet 0 none]).isSome = false ∧
      ((s 7 soulTiger.toMonster).run [.activateSet 0 none]).isSome = false) := by
  decide +kernel

/-! ## 残局 343：上弦式神

手卡是上弦式神（8 星，攻 100；不能通常召唤，自己墓地的怪兽只有机械族的场合可以从手卡特殊召唤；1 回合 1 次，对方场上 1 只表侧
表示怪兽的攻击力变成 0）和混沌死灵师（1 星；攻击力是自己墓地的怪兽数量 × 300），墓地有 5 只机械族怪兽。对手场上有青眼白龙，
基本分 1600。

召唤混沌死灵师（攻 1500），特殊召唤上弦式神，青眼白龙的攻击力变成 0。混沌死灵师攻击青眼白龙给与 1500 伤害，上弦式神再直接
攻击 100。 -/

def puzzle343 (lp : Nat) : State :=
  State.setup { hand := [gearspringSpirit, chaosNecromancer],
                grave := [cyberDragon, mechBass, battleFootballer, metalFish, meklordArmyOfSkiel] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle343_line :
    (puzzle343 1600).isLethal [.summon 1 [], .pass, .pass, .proc 0 false [], .pass, .pass,
      .ignite 1 [] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle343_wins : (puzzle343 1600).Wins := by win_search

theorem puzzle343_lp1601 : ¬ (puzzle343 1601).Wins := by no_win_search

/-- 墓地没有怪兽、有机械族以外的怪兽的话不能特殊召唤上弦式神，魔法陷阱卡没有关系；1 回合 1 次，不能以攻击力是 0 的怪兽为对象。
机皇兵 神空一型：被战斗破坏送去墓地时，可以从卡组特殊召唤 1 只「机皇兵」怪兽。黑炎之骑士：战斗中自己不受伤害 -/
theorem puzzle343_rules :
    (let s := fun (g : List Card) => State.setup { hand := [gearspringSpirit], grave := g }
        { monsters := [soulTiger.toMonster, cyberDragon.toMonster, blueEyesWhiteDragon.toMonster] };
      ((s [hinotama]).run [.proc 0 false []]).isSome = false ∧
      ((s [cyberDragon, babyDragon]).run [.proc 0 false []]).isSome = false ∧
      ((s [hinotama, cyberDragon]).run [.proc 0 false [], .pass, .pass, .ignite 0 [] (some (.monster .opp 1)), .pass,
        .pass]).map (fun s => s.atksOf .opp) = some [0, 0, 3000] ∧
      ((s [hinotama, cyberDragon]).run [.proc 0 false [], .pass, .pass,
        .ignite 0 [] (some (.monster .opp 0))]).isSome = false ∧
      ((s [hinotama, cyberDragon]).run [.proc 0 false [], .pass, .pass, .ignite 0 [] (some (.monster .opp 1)), .pass,
        .pass, .ignite 0 [] (some (.monster .opp 2))]).isSome = false) ∧
    ((State.setup { monsters := [meklordArmyOfSkiel.toMonster], deck := [cyberDragon, meklordArmyOfGranel] }
        { monsters := [cyberDragon.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
       .choose (some (.deck 1 false))]).map (fun s => (s.me.lp, s.me.monsters.map (·.name))) =
      some (7100, ["机皇兵 神陆一型"]) ∧
    ((State.setup { monsters := [darkFlareKnight.toMonster] } { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.me.lp, s.me.monsters.length)) = some (8000, 0) := by
  decide +kernel

/-! # 第七十六部分：出场方法决定的原本攻击力、按张数算的「?」

不解放就召唤的炮手龙、用召唤规则特殊召唤的恶龙，原本的攻击力·守备力变成一半（`MonsterSpec.madeStat`、`Monster.made`）；
写着「?」的攻击力按除外的卡、等级、对方的基本分算（`StatPer`、`SetVal.foeLP`）；把原本的攻击力变成 2000 的紫炎、
变成 2 倍的猫鲨；可以从两个系列里选的加速之光（`CardFilter.orSeries`）。 -/

/-! ## 残局 344：可变机兽 炮手龙和禁忌的圣杯

自己场上有元素英雄 黏土侠（攻 800），手卡是可变机兽 炮手龙（7 星，攻 2800；可以不用解放作召唤·盖放，那样的话原本的攻击力·
守备力变成一半）和禁忌的圣杯（攻击力上升 400，效果无效）。对手场上什么也没有，基本分 4000。

不解放召唤炮手龙，攻击力是 1400；对它发动禁忌的圣杯，效果无效了，原本的攻击力变回 2800，再上升 400：3200 + 800 = 4000。 -/

def puzzle344 (lp : Nat) : State :=
  State.setup { monsters := [elementalHEROClayman.toMonster],
                hand := [fusilierDragonTheDualModeBeast, forbiddenChalice] } { lp }

theorem puzzle344_line :
    (puzzle344 4000).isLethal [.summon 0 [], .pass, .pass, .activate 0 (some (.monster .mine 1)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle344_wins : (puzzle344 4000).Wins := by win_search

theorem puzzle344_lp4001 : ¬ (puzzle344 4001).Wins := by no_win_search

/-- 解放 2 只上级召唤的话还是 2800/2000；不解放的话 1400/1000，收缩再变成一半是 700；月之书把它变成里侧守备表示，数值变回去。
盖放也可以不解放。深夜急行骑士：不解放召唤的话攻击力是 0，守备力不变，不能不解放地盖放。地狱大百足：对方场上有怪兽、自己场上
没有的话可以不解放，攻击力是 1300；对方场上没有怪兽的话不行 -/
theorem puzzle344_rules :
    (let s := State.setup { monsters := [elementalHEROClayman.toMonster, babyDragon.toMonster],
                            hand := [fusilierDragonTheDualModeBeast, shrink, bookOfMoon] } {};
      (s.run [.summon 0 [0, 1], .pass, .pass]).map (fun s => (s.atksOf .mine, s.defsOf .mine)) =
        some ([2800], [2000]) ∧
      (s.run [.summon 0 [], .pass, .pass]).map (fun s => (s.atksOf .mine, s.defsOf .mine)) =
        some ([800, 1200, 1400], [2000, 700, 1000]) ∧
      (s.run [.summon 0 [], .pass, .pass, .activate 0 (some (.monster .mine 2)), .pass, .pass]).map
        (fun s => s.atksOf .mine) = some [800, 1200, 700] ∧
      (s.run [.summon 0 [], .pass, .pass, .activate 1 (some (.monster .mine 2)), .pass, .pass]).map
        (fun s => (s.atksOf .mine, s.defsOf .mine)) = some ([800, 1200, 2800], [2000, 700, 2000]) ∧
      (s.run [.set 0 []]).map (fun s => s.me.monsters.map (·.pos)) = some [.attack, .attack, .faceDown] ∧
      (s.run [.summon 0 [0]]).isSome = false) ∧
    (let s := State.setup { hand := [nightExpressKnight, hundredFootedHorror] }
        { monsters := [blueEyesWhiteDragon.toMonster] };
      (s.run [.summon 0 [], .pass, .pass]).map (fun s => (s.atksOf .mine, s.defsOf .mine)) = some ([0], [3000]) ∧
      (s.run [.summon 1 [], .pass, .pass]).map (fun s => (s.atksOf .mine, s.defsOf .mine)) = some ([1300], [1300]) ∧
      (s.run [.set 0 []]).isSome = false ∧ (s.run [.set 1 []]).isSome = false) ∧
    ((State.setup { hand := [nightExpressKnight, hundredFootedHorror] } {}).run [.summon 1 []]).isSome = false := by
  decide +kernel

/-! ## 残局 345：两张恶龙

手卡是 2 张恶龙（5 星，攻 2000；只有对方场上才有怪兽的场合可以从手卡特殊召唤，那样的话原本的攻击力·守备力变成一半）和
地狱大百足（不解放召唤的话攻 1300）。对手场上有血腥魔兽人（攻 1900），基本分 100。

特殊召唤的恶龙只有 1000；把它解放，上级召唤另一张恶龙，这一只是 2000，正好打倒血腥魔兽人，战斗伤害 100。 -/

def puzzle345 (lp : Nat) : State :=
  State.setup { hand := [viceDragon, viceDragon, hundredFootedHorror] } { lp, monsters := [vorseRaider.toMonster] }

theorem puzzle345_line :
    (puzzle345 100).isLethal [.proc 0 false [], .pass, .pass, .summon 0 [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle345_wins : (puzzle345 100).Wins := by win_search

theorem puzzle345_lp101 : ¬ (puzzle345 101).Wins := by no_win_search

/-- 特殊召唤的恶龙是 1000/1200，禁忌的圣杯之后是 2400/2400；自己场上有怪兽的话不能这样特殊召唤。死者苏生特殊召唤的是 2000。
幻奏的歌姬 索萝：一样的特殊召唤，数值不变；被战斗破坏送去墓地时从卡组特殊召唤「幻奏」怪兽，自己除外 -/
theorem puzzle345_rules :
    (let s := State.setup { hand := [viceDragon, forbiddenChalice, viceDragon, monsterReborn], grave := [viceDragon] }
        { monsters := [vorseRaider.toMonster] };
      (s.run [.proc 0 false [], .pass, .pass]).map (fun s => (s.atksOf .mine, s.defsOf .mine)) =
        some ([1000], [1200]) ∧
      (s.run [.proc 0 false [], .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass]).map
        (fun s => (s.atksOf .mine, s.defsOf .mine)) = some ([2400], [2400]) ∧
      (s.run [.proc 0 false [], .pass, .pass, .proc 1 false []]).isSome = false ∧
      (s.run [.activate 3 (some (.grave .mine 0)), .pass, .pass]).map (fun s => s.atksOf .mine) = some [2000]) ∧
    ((State.setup { hand := [viceDragon] } {}).run [.proc 0 false []]).isSome = false ∧
    (let s := State.setup { hand := [soloTheMelodiousSongstress],
                            deck := [soloTheMelodiousSongstress, mozartaTheMelodiousMaestra] }
        { monsters := [blueEyesWhiteDragon.toMonster] };
      let go := [Action.proc 0 false [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
        .pass, .pass, .trigger 0 none, .pass, .pass];
      (s.run (go ++ [.choose (some (.deck 1 false))])).map (fun s => s.atksOf .mine) = some [2600] ∧
      (s.run (go ++ [.choose (some (.deck 0 false))])).isSome = false) := by
  decide +kernel

/-! ## 残局 346：茫漠的死者

自己的基本分是 2500，场上有青眼白龙（攻 3000），手卡是火炎地狱（给与对方 1000 伤害，自己受到 500 伤害）和茫漠的死者
（5 星；自己的基本分在 2000 以下的场合可以从手卡特殊召唤；召唤·特殊召唤成功时，攻击力变成对方基本分的一半）。对手场上什么也
没有，基本分 7001。

先用火炎地狱：对手剩 6001，自己正好剩 2000，可以特殊召唤茫漠的死者，攻击力是 6001 的一半（小数进位）3001：3000 + 3001 =
6001。 -/

def puzzle346 (lp : Nat) : State :=
  State.setup { lp := 2500, monsters := [blueEyesWhiteDragon.toMonster], hand := [tremendousFire, endlessDecay] } { lp }

theorem puzzle346_line :
    (puzzle346 7001).isLethal [.activate 0 none, .pass, .pass, .proc 0 false [], .trigger 0 none, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle346_wins : (puzzle346 7001).Wins := by win_search

theorem puzzle346_lp7002 : ¬ (puzzle346 7002).Wins := by no_win_search

/-- 自己的基本分是 2001 的话不能特殊召唤；上级召唤成功时也变成对方基本分的一半，之后对方的基本分怎么变都不管。效果被无效的话
变成的数值消失 -/
theorem puzzle346_rules :
    (let s := State.setup { lp := 2001, monsters := [babyDragon.toMonster],
                            hand := [endlessDecay, tremendousFire, forbiddenChalice] } { lp := 5001 };
      let go := [Action.summon 0 [0], .trigger 0 none, .pass, .pass];
      (s.run [.proc 0 false []]).isSome = false ∧
      (s.run go).map (fun s => (s.atksOf .mine, s.defsOf .mine)) = some ([2501], [0]) ∧
      (s.run (go ++ [.activate 0 none, .pass, .pass])).map (fun s => (s.atksOf .mine, s.opp.lp)) =
        some ([2501], 4001) ∧
      (s.run (go ++ [.activate 1 (some (.monster .mine 0)), .pass, .pass])).map (fun s => s.atksOf .mine) =
        some [400]) := by
  decide +kernel

/-! ## 残局 347：六武众之影-紫炎

自己场上有六武众之影-紫炎（4 阶，攻 2500，1 个超量素材；1 回合 1 次，取除 1 个超量素材，自己场上 1 只攻击力不满 2000 的
「六武众」怪兽原本的攻击力变成 2000，双方的回合都能发动），手卡是六武众的隐退者（3 星，攻 400）。对手场上什么也没有，基本分
4500。

通常召唤六武众的隐退者，它原本的攻击力变成 2000：2500 + 2000 = 4500。 -/

def shienWith (mats : Nat) : Monster :=
  { shadowOfTheSixSamuraiShien.toMonster with xyzMats := List.replicate mats (chamberlainOfTheSixSamurai, false) }

def puzzle347 (lp : Nat) : State :=
  State.setup { monsters := [shienWith 1], hand := [elderOfTheSixSamurai] } { lp }

theorem puzzle347_line :
    (puzzle347 4500).isLethal [.summon 0 [], .pass, .pass, .quick 0 (some (.monster .mine 1)) [0], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle347_wins : (puzzle347 4500).Wins := by win_search

theorem puzzle347_lp4501 : ¬ (puzzle347 4501).Wins := by no_win_search

/-- 只改原本的攻击力，之前、之后的上升都算：400 + 700 之后变成 2000 + 700；收缩之后变成的还是 2000，之后收缩的话是 1000。
结算时攻击力已经有 2000 的话什么也不做（连锁发动 2 张突进和禁忌的圣杯：400 + 1800 = 2200）。不能以攻击力 2000 以上的自己为
对象，收缩之后可以 -/
theorem puzzle347_rules :
    (let s := State.setup { monsters := [shienWith 1, elderOfTheSixSamurai.toMonster],
                            hand := [rushRecklessly, shrink, rushRecklessly, forbiddenChalice] } {};
      let fx := [Action.quick 0 (some (.monster .mine 1)) [0], .pass, .pass];
      (s.run (Action.activate 0 (some (.monster .mine 1)) :: .pass :: .pass :: fx)).map (fun s => s.atksOf .mine) =
        some [2500, 2700] ∧
      (s.run (Action.activate 1 (some (.monster .mine 1)) :: .pass :: .pass :: fx)).map (fun s => s.atksOf .mine) =
        some [2500, 2000] ∧
      (s.run (fx ++ [.activate 1 (some (.monster .mine 1)), .pass, .pass])).map (fun s => s.atksOf .mine) =
        some [2500, 1000] ∧
      (s.run [.quick 0 (some (.monster .mine 1)) [0], .pass, .activate 0 (some (.monster .mine 1)), .pass,
        .activate 1 (some (.monster .mine 1)), .pass, .activate 1 (some (.monster .mine 1)), .pass, .pass]).map
        (fun s => s.atksOf .mine) = some [2500, 2200] ∧
      (s.run [.quick 0 (some (.monster .mine 0)) [0]]).isSome = false ∧
      (s.run [.activate 1 (some (.monster .mine 0)), .pass, .pass, .quick 0 (some (.monster .mine 0)) [0], .pass,
        .pass]).map (fun s => s.atksOf .mine) = some [2000, 400]) := by
  decide +kernel

/-! ## 残局 348：猫鲨和六武众之影-紫炎

自己场上有猫鲨（2 阶，攻 500，1 个水属性的超量素材；1 回合 1 次，取除 1 个超量素材，自己场上 1 只 4 阶以下的超量怪兽的攻击力·
守备力变成原本的 2 倍，双方的回合都能发动）和没有超量素材的六武众之影-紫炎（4 阶，攻 2500）。对手场上有青眼白龙（攻
3000），基本分 2500。

把紫炎变成 5000，打倒青眼白龙，战斗伤害 2000，猫鲨再直接攻击 500。 -/

def catSharkWith (mats : List Card) : Monster := { catShark.toMonster with xyzMats := mats.map (·, false) }

def puzzle348 (lp : Nat) : State :=
  State.setup { monsters := [catSharkWith [hitodenchak], shienWith 0] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle348_line :
    (puzzle348 2500).isLethal [.quick 0 (some (.monster .mine 1)) [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle348_wins : (puzzle348 2500).Wins := by win_search

theorem puzzle348_lp2501 : ¬ (puzzle348 2501).Wins := by no_win_search

/-- 有原本是水属性的超量素材的猫鲨不会被战斗破坏；没有的话（只有紫炎的足轻，或者取除之后）会被破坏。用海星葵和紫炎的足轻超量
召唤也一样。不能以 6 阶的巡死神 收割者为对象 -/
theorem puzzle348_rules :
    (let s := State.setup { monsters := [catSharkWith [hitodenchak], catSharkWith [shiensFootsoldier],
                                         { pilgrimReaper.toMonster with xyzMats := [(darkMagician, false)] }] }
        { monsters := [blueEyesWhiteDragon.toMonster] };
      let atk := fun i => [Action.attack i (some 0), .pass, .pass, .pass, .pass];
      (s.run ([.toBattle, .pass, .pass] ++ atk 0)).map (fun s => (s.me.monsters.length, s.me.lp)) = some (3, 5500) ∧
      (s.run ([.toBattle, .pass, .pass] ++ atk 1)).map (fun s => (s.me.monsters.length, s.me.lp)) = some (2, 5500) ∧
      (s.run ([.quick 0 (some (.monster .mine 0)) [0], .pass, .pass, .toBattle, .pass, .pass] ++ atk 0)).map
        (fun s => (s.me.monsters.length, s.me.lp)) = some (2, 6000) ∧
      (s.run [.quick 0 (some (.monster .mine 2)) [0]]).isSome = false) ∧
    ((State.setup { monsters := [hitodenchak.toMonster, shiensFootsoldier.toMonster], extra := [catShark] }
        { monsters := [blueEyesWhiteDragon.toMonster] }).run
      [.extraSummon 0 [0, 1] false, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
        .pass]).map (fun s => (s.atksOf .mine, s.me.lp)) = some ([500], 5500) := by
  decide +kernel

/-! ## 残局 349：命运女郎·厄希和命运女郎·沃特莉

自己场上有命运女郎·厄希（6 星；攻击力·守备力是等级 × 400），墓地有命运女郎·沃特莉（4 星；攻击力·守备力是等级 × 300；
自己场上有别的「命运女郎」怪兽存在，这张卡特殊召唤成功时，抽 2 张），手卡是死者苏生，卡组最上面是火炎地狱（给与对方 1000 伤害）
和突进（攻击力上升 700）。对手场上什么也没有，基本分 5300。

死者苏生特殊召唤沃特莉，抽 2 张：2400 + 1200 + 1000 + 700 = 5300。 -/

def puzzle349 (lp : Nat) : State :=
  State.setup { monsters := [fortuneLadyEarth.toMonster], hand := [monsterReborn], grave := [fortuneLadyWater],
                deck := [tremendousFire, rushRecklessly, celticGuardian] } { lp }

theorem puzzle349_line :
    (puzzle349 5300).isLethal [.activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass,
      .activate 0 none, .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle349_wins : (puzzle349 5300).Wins := by win_search

theorem puzzle349_lp5301 : ¬ (puzzle349 5301).Wins := by no_win_search

/-- 沃特莉通常召唤的话不抽卡，场上没有别的「命运女郎」怪兽的话也不抽。命运女郎·埃芙莉：同调召唤（太空咒语兔 1 星 + 厄希
6 星），等级 7 × 400。巡死神 收割者：双方墓地的暗属性怪兽每有 1 只上升 200；取除 1 个超量素材，双方把卡组最上面 5 张送去墓地，
有一方的卡组不够 5 张的话不能发动 -/
theorem puzzle349_rules :
    (let s := State.setup { monsters := [fortuneLadyEarth.toMonster, lunarRabbitOmajinai.toMonster],
                            hand := [fortuneLadyWater, monsterReborn], grave := [fortuneLadyWater],
                            deck := [tremendousFire, rushRecklessly, celticGuardian], extra := [fortuneLadyEvery] } {};
      (s.run [.summon 0 [], .pass, .pass]).map (fun s => (s.atksOf .mine, s.pending.length)) =
        some ([2400, 0, 1200], 0) ∧
      (s.run [.extraSummon 0 [0, 1] false, .pass, .pass]).map (fun s => (s.atksOf .mine, s.defsOf .mine)) =
        some ([2800], [2800])) ∧
    (let s := State.setup { hand := [monsterReborn], grave := [fortuneLadyWater] } {};
      (s.run [.activate 0 (some (.grave .mine 0)), .pass, .pass]).map (fun s => s.atksOf .mine) = some [1200] ∧
      (s.run [.activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none]).isSome = false) ∧
    (let go := fun opp : List Card => (State.setup
        { monsters := [{ pilgrimReaper.toMonster with xyzMats := [(darkMagician, false)] }], grave := [darkMagician],
          deck := [darkMagician, tremendousFire, darkMagician, celticGuardian, vorseRaider, darkMagician] }
        { grave := [darkMagician, celticGuardian], deck := opp }).run [.ignite 0 [0] none, .pass, .pass];
      (go [darkMagician, celticGuardian, hinotama, hinotama, celticGuardian]).map
        (fun s => (s.atksOf .mine, s.me.deck.length, s.opp.deck.length, s.me.grave.length)) =
        some ([1400], 1, 0, 7) ∧
      (go [darkMagician, celticGuardian, hinotama, hinotama]).isSome = false) := by
  decide +kernel

/-! ## 残局 350：玩具骑士和计算器人

手卡是 2 张玩具骑士（4 星，攻 200；对方场上的怪兽比自己多的场合可以从手卡特殊召唤；召唤·特殊召唤成功时可以从手卡把 1 只
「玩具骑士」特殊召唤）和计算器人（2 星；攻击力是自己场上的表侧表示怪兽的等级合计 × 300）。对手场上有海星葵（攻 600），
基本分 2800。

特殊召唤 2 只玩具骑士，再通常召唤计算器人：(4 + 4 + 2) × 300 = 3000。打倒海星葵 2400，两只玩具骑士 200 + 200。 -/

def puzzle350 (lp : Nat) : State :=
  State.setup { hand := [toyKnight, toyKnight, theCalculator] } { lp, monsters := [hitodenchak.toMonster] }

theorem puzzle350_line :
    (puzzle350 2800).isLethal [.proc 0 false [], .trigger 0 none, .pass, .pass, .choose (some (.hand 0 false)), .pass,
      .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle350_wins : (puzzle350 2800).Wins := by win_search

theorem puzzle350_lp2801 : ¬ (puzzle350 2801).Wins := by no_win_search

/-- 计算器人不数里侧表示的怪兽，超量怪兽没有等级。累加器人：场上的连接怪兽的连接标记合计 × 300。测量器人：对方场上的超量怪兽的
阶级合计 × 300。巨大老鼠：攻击力写着「?」的无限恐龙不是攻击力 1500 以下，玩具骑士不能从卡组特殊召唤，只能选精灵剑士。
疾行机人 贝陀螺集合体：自己场上没有怪兽的话可以特殊召唤，成功时检索「疾行机人」怪兽，自己除外 -/
theorem puzzle350_rules :
    (let s := State.setup
        { monsters := [theCalculator.toMonster, blueEyesWhiteDragon.toMonster .faceDown, cyberDragon.toMonster,
                       { shienWith 0 with zone := .emz false }], hand := [theAccumulator, bookOfMoon] }
        { monsters := [{ lANphorhynchus.toMonster with zone := .emz true }] };
      (s.run [.summon 0 [], .pass, .pass]).map (fun s => s.atksOf .mine) = some [2400, 3000, 2100, 2500, 600] ∧
      (s.run [.activate 1 (some (.monster .mine 2)), .pass, .pass]).map (fun s => (s.atksOf .mine).head?) =
        some (some 600)) ∧
    ((State.setup { hand := [theCalibrator] }
        { monsters := [shienWith 0, pilgrimReaper.toMonster, cyberDragon.toMonster] }).run
      [.summon 0 [], .pass, .pass]).map (fun s => s.atksOf .mine) = some [4500] ∧
    (let s := State.setup { monsters := [giantRat.toMonster],
                            deck := [tyrannoInfinity, toyKnight, celticGuardian] }
        { monsters := [blueEyesWhiteDragon.toMonster] };
      let go := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass,
        .pass];
      (s.run (go ++ [.choose (some (.deck 0 false))])).isSome = false ∧
      (s.run (go ++ [.choose (some (.deck 1 false))])).isSome = false ∧
      (s.run (go ++ [.choose (some (.deck 2 false))])).map (fun s => s.atksOf .mine) = some [1400]) ∧
    (let s := State.setup { hand := [speedroidTerrortop], deck := [speedroidTerrortop, speedroidDoubleYoyo] } {};
      let go := [Action.proc 0 false [], .trigger 0 none, .pass, .pass];
      (s.run (go ++ [.choose (some (.deck 0 false))])).isSome = false ∧
      (s.run (go ++ [.choose (some (.deck 1 false))])).map (fun s => s.me.hand.map (·.name)) =
        some ["疾行机人 双球悠悠"]) := by
  decide +kernel

end YuGiOh.Puzzles
