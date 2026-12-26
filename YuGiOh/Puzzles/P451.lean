import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 451～475

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 451：暗黑终结龙、继承之力

自己场上有暗黑终结龙（攻 2600；1 回合 1 次，攻击力·守备力下降 500，把对方场上 1 只怪兽送去墓地）和血腥魔兽人（攻 1900），手卡有继承之力
（把自己场上 1 只怪兽送去墓地，另 1 只的攻击力上升它原本的攻击力）；对手场上有青眼白龙（攻 3000）和恶魔召唤（攻 2500），基本分 2000。

先用暗黑终结龙的效果把青眼白龙送去墓地，它的攻击力只剩 2100；再把它送去墓地发动继承之力，看的是原本的攻击力：血腥魔兽人
1900 + 2600 = 4500，打恶魔召唤 2000。反过来把血腥魔兽人送去墓地的话只有 2100 + 1900 − 2500 = 1500。 -/

def puzzle451 (lp : Nat) : State :=
  State.setup { monsters := [darkEndDragon.toMonster, vorseRaider.toMonster], hand := [giftOfTheMartyr] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, summonedSkull.toMonster] }

theorem puzzle451_line :
    (puzzle451 2000).isLethal [.ignite 0 [] (some (.monster .opp 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 0)) [0], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass] = true := by decide

theorem puzzle451_wins : (puzzle451 2000).Wins := by win_search

theorem puzzle451_lp2001 : ¬ (puzzle451 2001).Wins := by no_win_search

/-- 继承之力：里侧守备表示的怪兽也能送去墓地，不过还要有另 1 只表侧表示的怪兽。暗黑终结龙的效果不是破坏，「不会被效果破坏」的永火守护者
也送去墓地；1 回合 1 次；对手连锁强制脱出装置把暗黑终结龙弹回额外卡组的话，攻击力没有下降，青眼白龙也不送去墓地 -/
theorem puzzle451_rules :
    let s := fun m h o t => State.setup { monsters := m, hand := h } { monsters := o, spellTraps := t };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp);
    let gift := Action.activate 0 (some (.monster .mine 0)) [0];
    let dark := Action.ignite 0 [] (some (.monster .opp 0));
    let blue := blueEyesWhiteDragon.toMonster;
    let vorse := vorseRaider.toMonster;
    let drake := darkEndDragon.toMonster;
    ((s [blueEyesWhiteDragon.toMonster .faceDown, vorse] [giftOfTheMartyr] [] []).run [gift, .pass, .pass]).map f =
      some ([4900], []) ∧
    ((s [vorse] [giftOfTheMartyr] [] []).run [gift]).isSome = false ∧
    ((s [vorse, blueEyesWhiteDragon.toMonster .faceDown] [giftOfTheMartyr] [] []).run [gift]).isSome = false ∧
    ((s [drake] [] [infernityGuardian.toMonster] []).run [dark, .pass, .pass]).map f = some ([2100], []) ∧
    ((s [drake] [] [blue, blue] []).run [dark, .pass, .pass, dark]).isSome = false ∧
    ((s [drake] [] [blue] [compulsoryEvacuationDevice.toSet]).run
      [dark, .activateSet 0 (some (.monster .mine 0)), .pass, .pass]).map f = some ([], [3000]) := by decide +kernel

/-- 即神佛（速攻魔法，把自己场上 1 只怪兽送去墓地）：三眼怪「从场上送去墓地时」的效果诱发；不能以对手的怪兽为对象，对手连锁强制脱出装置
把它弹回手卡的话什么也不做。作为继承之力的代价送去墓地也诱发 -/
theorem puzzle451_more_rules :
    let s := fun h o t => State.setup
      { monsters := [sangan.toMonster, vorseRaider.toMonster], hand := h, deck := [summonedSkull, clawReacher] }
      { monsters := o, spellTraps := t };
    let f := fun s : State => (s.atksOf .mine, s.me.hand.map (·.name));
    let a := Action.activate 0 (some (.monster .mine 0));
    let look := [Action.trigger 0 none, .pass, .pass, .choose (some (.deck 1 false))];
    ((s [selfMummification] [] []).run ([a, .pass, .pass] ++ look)).map f = some ([1900], ["利爪杀手"]) ∧
    ((s [selfMummification] [vorseRaider.toMonster] []).run [.activate 0 (some (.monster .opp 0))]).isSome = false ∧
    ((s [selfMummification] [] [compulsoryEvacuationDevice.toSet]).run
      [a, .activateSet 0 (some (.monster .mine 0)), .pass, .pass]).map f = some ([1900], ["三眼怪"]) ∧
    ((s [giftOfTheMartyr] [] []).run
      ([.activate 0 (some (.monster .mine 0)) [0], .pass, .pass] ++ look)).map f =
        some ([2900], ["利爪杀手"]) := by decide +kernel

/-! ## 残局 452：六武众之理

自己场上有六武众之影-紫炎（攻 2500）和真六武众-阴鬼（攻 200，有别的「六武众」怪兽在自己场上的话上升 1500），墓地有六武众的侍从，手卡有
六武众之理（速攻魔法，把自己场上 1 只表侧表示的「六武众」怪兽送去墓地，以双方墓地 1 只「六武众」怪兽为对象，在自己场上特殊召唤）。
对手场上有守备表示的利爪杀手（守 800），基本分 5000。

阴鬼打倒利爪杀手，紫炎直接攻击 2500；在战斗阶段把紫炎送去墓地发动六武众之理，对象就选刚送去墓地的紫炎，再直接攻击一次。 -/

def puzzle452 (lp : Nat) : State :=
  State.setup { monsters := [shadowOfTheSixSamuraiShien.toMonster, legendarySixSamuraiKageki.toMonster],
                hand := [cunningOfTheSixSamurai], grave := [chamberlainOfTheSixSamurai] }
    { lp, monsters := [clawReacher.toMonster .defense] }

theorem puzzle452_line :
    (puzzle452 5000).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .activate 0 (some (.grave .mine 1 .main)) [0], .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle452_wins : (puzzle452 5000).Wins := by win_search

theorem puzzle452_lp5001 : ¬ (puzzle452 5001).Wins := by no_win_search

/-- 发动时双方的墓地里就要有「六武众」怪兽，只有要送去墓地的那只的话不能发动；对手墓地的也行；送去墓地的要是表侧表示的「六武众」怪兽 -/
theorem puzzle452_rules :
    let s := fun m g o => State.setup { monsters := m, hand := [cunningOfTheSixSamurai], grave := g } { grave := o };
    let f := fun s : State => (s.atksOf .mine, s.me.grave.map (·.name), s.opp.grave.map (·.name));
    let a := fun side i => Action.activate 0 (some (.grave side i .main)) [0];
    let shien := shadowOfTheSixSamuraiShien.toMonster;
    ((s [shien] [] []).run [a .mine 0]).isSome = false ∧
    ((s [shien] [] [legendarySixSamuraiKageki]).run [a .mine 0, .pass, .pass]).map f =
      some ([2500], ["六武众之理"], ["真六武众-阴鬼"]) ∧
    ((s [shien] [] [legendarySixSamuraiKageki]).run [a .opp 0, .pass, .pass]).map f =
      some ([200], ["六武众之影-紫炎", "六武众之理"], []) ∧
    ((s [chamberlainOfTheSixSamurai.toMonster .faceDown] [legendarySixSamuraiKageki] []).run [a .mine 0]).isSome =
      false ∧
    ((s [vorseRaider.toMonster] [legendarySixSamuraiKageki] []).run [a .mine 0]).isSome = false := by decide +kernel

/-- 六武众的影忍术：什么怪兽都能送去墓地，里侧表示的也行，以自己除外的「六武众」怪兽为对象，1 回合只能发动 1 张。马骨的对价：送去墓地的
要是表侧表示的、效果怪兽以外的怪兽；衍生物不能送去墓地 -/
theorem puzzle452_more_rules :
    let s := fun m h b => State.setup
      { monsters := m, hand := h, banished := b, deck := [summonedSkull, clawReacher] } {};
    let f := fun s : State => (s.atksOf .mine, s.me.hand.length);
    let a := Action.activate 0 (some (.banished .mine 0 .main)) [0];
    let w := Action.activate 0 none [0];
    let k := legendarySixSamuraiKageki;
    let skills := secretSkillsOfTheSixSamurai;
    ((s [vorseRaider.toMonster .faceDown] [skills] [k]).run [a, .pass, .pass]).map f = some ([200], 0) ∧
    ((s [vorseRaider.toMonster] [skills, skills] [k, k]).run [a, .pass, .pass, a]).isSome = false ∧
    ((s [vorseRaider.toMonster] [skills] [vorseRaider]).run [a]).isSome = false ∧
    ((s [vorseRaider.toMonster] [whiteElephantsGift] []).run [w, .pass, .pass]).map f = some ([], 2) ∧
    ((s [k.toMonster] [whiteElephantsGift] []).run [w]).isSome = false ∧
    ((s [vorseRaider.toMonster .faceDown] [whiteElephantsGift] []).run [w]).isSome = false ∧
    ((s [] [strayLambs, whiteElephantsGift] []).run [.activate 0 none, .pass, .pass, w]).isSome = false := by
  decide +kernel

/-! ## 残局 453：非常食

自己的基本分 300，手卡有非常食（把自己场上的魔法·陷阱卡任意数量送去墓地，每张回复 1000）和过早的埋葬（支付 800 基本分，墓地 1 只怪兽
特殊召唤），墓地有青眼白龙（攻 3000），场上有装备在对手的恶魔召唤上的黑项链（攻击力上升 500；从场上送去墓地时给与对方 500 伤害）和
盖放的强制脱出装置。对手场上只有恶魔召唤，基本分 3500。

基本分不够发动过早的埋葬。非常食只把黑项链送去墓地：给与 500 伤害，基本分变成 1300，再用过早的埋葬特殊召唤青眼白龙，用强制脱出装置把
恶魔召唤弹回手卡，直接攻击 3000。 -/

def puzzle453 (lp : Nat) : State :=
  State.setup { lp := 300, hand := [emergencyProvisions, prematureBurial], grave := [blueEyesWhiteDragon],
                spellTraps := [blackPendant.toFaceUp (some 7), compulsoryEvacuationDevice.toSet] }
    { lp, monsters := [{ summonedSkull.toMonster with id := 7 }] }

theorem puzzle453_line :
    (puzzle453 3500).isLethal [.activate 0 none [0], .pass, .pass, .trigger 0 none, .pass, .pass,
      .activate 0 (some (.grave .mine 0 .main)), .pass, .pass, .activateSet 0 (some (.monster .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle453_wins : (puzzle453 3500).Wins := by win_search

theorem puzzle453_lp3501 : ¬ (puzzle453 3501).Wins := by no_win_search

/-- 非常食：至少 1 张，送去墓地几张就回复几个 1000，没有别的魔法·陷阱卡的话不能发动。平行龙卷：把自己场上 1 张别的魔法·陷阱卡送去墓地，
再选场上 1 张卡破坏；送去墓地之后场上没有别的卡可以选的话不能发动 -/
theorem puzzle453_rules :
    let s := fun c t m => State.setup { hand := [c], spellTraps := t } { monsters := m };
    let f := fun s : State => (s.me.lp, s.opp.lp, s.me.spellTraps.length, s.opp.monsters.length);
    let a := fun d => [Action.activate 0 none d, .pass, .pass];
    let two := [blackPendant.toFaceUp (some 7), jarOfGreed.toSet];
    let skull := { summonedSkull.toMonster with id := 7 };
    let twist := [Action.activate 0 (some (.monster .opp 0)) [0], .pass, .pass];
    ((s emergencyProvisions two [skull]).run (a [0, 1] ++ [.trigger 0 none, .pass, .pass])).map f =
      some (10000, 7500, 0, 1) ∧
    ((s emergencyProvisions two [skull]).run (a [1])).map f = some (9000, 8000, 1, 1) ∧
    ((s emergencyProvisions two [skull]).run (a [])).isSome = false ∧
    ((s emergencyProvisions [] [skull]).run (a [])).isSome = false ∧
    ((s parallelTwister two [skull]).run (twist ++ [.trigger 0 none, .pass, .pass])).map f =
      some (8000, 7500, 1, 0) ∧
    ((s parallelTwister [] [skull]).run [.activate 0 (some (.monster .opp 0)) []]).isSome = false ∧
    ((s parallelTwister [jarOfGreed.toSet] []).run [.activate 0 (some (.spellTrap .mine 0)) [0]]).isSome = false := by
  decide +kernel

/-! ## 残局 454：魔法花盆

自己场上有用活死人的呼声特殊召唤的恶魔召唤（攻 2500）和血腥魔兽人（攻 1900），魔法与陷阱区有表侧表示的活死人的呼声和超重力网（4 星以上的
怪兽不能攻击），手卡有魔法花盆（把自己场上 1 张表侧表示的永续陷阱卡送去墓地，抽 2 张），卡组是死者苏生和地裂。对手场上有利爪杀手，墓地有
青眼白龙，基本分 7400。

把超重力网送去墓地，抽到死者苏生和地裂：青眼白龙特殊召唤，利爪杀手破坏，3000 + 2500 + 1900 = 7400。把活死人的呼声送去墓地的话，
恶魔召唤破坏，超重力网还在。 -/

def puzzle454 (lp : Nat) : State :=
  State.setup { monsters := [{ summonedSkull.toMonster with id := 7 }, vorseRaider.toMonster], hand := [magicPlanter],
                spellTraps := [callOfTheHaunted.toFaceUp (some 7), gravityBind.toFaceUp],
                deck := [monsterReborn, fissure] }
    { lp, monsters := [clawReacher.toMonster], grave := [blueEyesWhiteDragon] }

theorem puzzle454_line :
    (puzzle454 7400).isLethal [.activate 0 none [1], .pass, .pass, .activate 0 (some (.grave .opp 0 .main)), .pass,
      .pass, .activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle454_wins : (puzzle454 7400).Wins := by win_search

theorem puzzle454_lp7401 : ¬ (puzzle454 7401).Wins := by no_win_search

/-- 把活死人的呼声送去墓地：离场，它的怪兽破坏。盖放的永续陷阱卡、永续魔法卡不能送去墓地；卡组只有 1 张的话不能发动 -/
theorem puzzle454_rules :
    let s := fun t d => State.setup
      { monsters := [{ summonedSkull.toMonster with id := 7 }], hand := [magicPlanter], spellTraps := t, deck := d }
      {};
    let f := fun s : State => (s.atksOf .mine, s.me.hand.length, s.me.grave.map (·.name));
    let a := Action.activate 0 none [0];
    let two := [vorseRaider, clawReacher];
    ((s [callOfTheHaunted.toFaceUp (some 7)] two).run [a, .pass, .pass]).map f =
      some ([], 2, ["活死人的呼声", "恶魔召唤", "魔法花盆"]) ∧
    ((s [gravityBind.toSet] two).run [a]).isSome = false ∧
    ((s [insectBarrier.toFaceUp] two).run [a]).isSome = false ∧
    ((s [gravityBind.toFaceUp] [vorseRaider]).run [a]).isSome = false := by decide +kernel

/-! ## 残局 455：深渊激流

自己场上有人鱼骑士（攻 1500；「海」在场的话可以攻击 2 次）和装备了黑项链的血腥魔兽人（1900 + 500），场地区有海（水族怪兽攻击力
上升 200），盖放着深渊激流（把自己场上表侧表示的「海」送去墓地才能发动，场上的魔法·陷阱卡全部送去墓地）。对手没有怪兽，魔法与陷阱区有
盖放的神圣防护罩 -反射镜力- 和表侧表示的和平使者（攻击力 1500 以上的怪兽不能攻击），基本分 3900。

先发动深渊激流：海、黑项链、对手的两张卡都送去墓地，黑项链给与 500 伤害，再用 1500 + 1900 直接攻击。 -/

def puzzle455 (lp : Nat) : State :=
  State.setup { monsters := [mermaidKnight.toMonster, { vorseRaider.toMonster with id := 7 }],
                spellTraps := [umi.toFaceUp, abyssStrom.toSet, blackPendant.toFaceUp (some 7)] }
    { lp, spellTraps := [mirrorForce.toSet, messengerOfPeace.toFaceUp] }

theorem puzzle455_line :
    (puzzle455 3900).isLethal [.activateSet 1 none [0], .pass, .pass, .trigger 0 none, .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] =
      true := by decide +kernel

theorem puzzle455_wins : (puzzle455 3900).Wins := by win_search

theorem puzzle455_lp3901 : ¬ (puzzle455 3901).Wins := by no_win_search

/-- 没有「海」、「海」是盖放的或者是对手的话不能发动；除了送去墓地的「海」以外场上没有魔法·陷阱卡的话也不能发动；对手的黑项链送去墓地，
由对手给与自己 500 伤害。大气圈外射击：送去墓地的「外星」怪兽要是表侧表示的，破坏场上 1 张魔法·陷阱卡 -/
theorem puzzle455_rules :
    let s := fun c t m o => State.setup { monsters := [m], spellTraps := c :: t }
      { monsters := [{ vorseRaider.toMonster with id := 7 }], spellTraps := o };
    let f := fun s : State => (s.me.lp, s.me.spellTraps.length, s.opp.spellTraps.length);
    let a := Action.activateSet 0 none [0];
    let jar := jarOfGreed.toSet;
    let strom := abyssStrom.toSet;
    let bomb := orbitalBombardment.toSet;
    let claw := clawReacher.toMonster;
    let shot := Action.activateSet 0 (some (.spellTrap .opp 0)) [0];
    ((s strom [umi.toFaceUp] claw [jar, blackPendant.toFaceUp (some 7)]).run
      [a, .pass, .pass, .trigger 0 none, .pass, .pass]).map f = some (7500, 0, 0) ∧
    ((s strom [jar] claw [jar]).run [a]).isSome = false ∧
    ((s strom [umi.toSet] claw [jar]).run [a]).isSome = false ∧
    ((s strom [] claw [umi.toFaceUp]).run [.activateSet 0 none []]).isSome = false ∧
    ((s strom [umi.toFaceUp] claw []).run [a]).isSome = false ∧
    ((s bomb [] alienShocktrooper.toMonster [jar]).run [shot, .pass, .pass]).map f = some (8000, 0, 0) ∧
    ((s bomb [] (alienShocktrooper.toMonster .faceDown) [jar]).run [shot]).isSome = false ∧
    ((s bomb [] claw [jar]).run [shot]).isSome = false := by decide +kernel

/-! ## 残局 456：地磅计量

自己场上有血腥魔兽人（攻 1900），盖放着地磅计量（对方场上的怪兽比自己多 2 只以上的场合，对方把怪兽送去墓地直到只剩 1 只），手卡有心变。
对手场上有青眼白龙（攻 3000）、守备表示的利爪杀手（攻 1000）和恶魔召唤（攻 2500），基本分 2900。

留下哪只由对手选，自己再用心变得到它。对手留下攻击力最低的利爪杀手，把它变成攻击表示，1900 + 1000 = 2900；留下别的话更多。 -/

def puzzle456 (lp : Nat) : State :=
  State.setup { monsters := [vorseRaider.toMonster], hand := [changeOfHeart], spellTraps := [weighbridge.toSet] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, clawReacher.toMonster .defense, summonedSkull.toMonster] }

theorem puzzle456_line :
    (puzzle456 2900).isLethal [.activateSet 0 none, .pass, .pass, .choose (some (.monster .opp 1)),
      .activate 0 (some (.take .opp 0 .main)), .pass, .pass, .changePosition 1, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle456_wins : (puzzle456 2900).Wins := by win_search

theorem puzzle456_lp2901 : ¬ (puzzle456 2901).Wins := by no_win_search

/-- 只多 1 只的话不能发动；对手连锁强制脱出装置，结算时只剩 1 只的话不用选，什么也不做；对手的三眼怪送去墓地，效果诱发 -/
theorem puzzle456_rules :
    let s := fun m o t => State.setup { monsters := m, spellTraps := [weighbridge.toSet] }
      { monsters := o, spellTraps := t, deck := [clawReacher] };
    let f := fun s : State => (s.atksOf .opp, s.opp.grave.map (·.name), s.opp.hand.map (·.name));
    let a := Action.activateSet 0 none;
    let blue := blueEyesWhiteDragon.toMonster;
    let vorse := vorseRaider.toMonster;
    ((s [vorse] [blue, vorse] []).run [a]).isSome = false ∧
    ((s [] [blue, vorse] []).run [a, .pass, .pass, .choose (some (.monster .opp 0))]).map f =
      some ([3000], ["血腥魔兽人"], []) ∧
    ((s [] [blue, vorse] []).run [a, .pass, .pass, .choose (some (.monster .mine 0))]).isSome = false ∧
    ((s [] [blue, vorse] [compulsoryEvacuationDevice.toSet]).run
      [a, .activateSet 0 (some (.monster .opp 1)), .pass, .pass, .toBattle]).map f =
        some ([3000], ["强制脱出装置"], ["血腥魔兽人"]) ∧
    ((s [] [blue, sangan.toMonster] []).run [a, .pass, .pass, .choose (some (.monster .opp 0)), .trigger 0 none,
      .pass, .pass, .choose (some (.deck 0 false))]).map f = some ([3000], ["三眼怪"], ["利爪杀手"]) := by
  decide +kernel

/-! ## 残局 457：陷阱吞噬者

手卡有陷阱吞噬者（4 星调整，攻 1900；不能通常召唤，把对方场上 1 张表侧表示的陷阱卡送去墓地的场合才能特殊召唤）和恶魔士兵（4 星，暗属性，
攻 1900），额外卡组有暗黑终结龙（8 星同调）。对手场上有青眼白龙（攻 3000）和超重力网（4 星以上的怪兽不能攻击），基本分 2100。

把超重力网送去墓地，陷阱吞噬者特殊召唤，恶魔士兵通常召唤，同调召唤暗黑终结龙，把青眼白龙送去墓地，直接攻击 2600 − 500 = 2100。 -/

def puzzle457 (lp : Nat) : State :=
  State.setup { hand := [trapEater, archfiendSoldier], extra := [darkEndDragon] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [gravityBind.toFaceUp] }

theorem puzzle457_line :
    (puzzle457 2100).isLethal [.proc 0 false [0], .pass, .pass, .summon 0 [], .pass, .pass,
      .extraSummon 0 [0, 1] false .main, .pass, .pass, .ignite 0 [] (some (.monster .opp 0)), .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle457_wins : (puzzle457 2100).Wins := by win_search

theorem puzzle457_lp2101 : ¬ (puzzle457 2101).Wins := by no_win_search

/-- 盖放的陷阱卡、表侧表示的魔法卡、自己的陷阱卡都不行；不能通常召唤，也不能用死者苏生特殊召唤；把对手的活死人的呼声送去墓地的话，它的
怪兽破坏 -/
theorem puzzle457_rules :
    let s := fun h m t => State.setup { hand := h, spellTraps := m, grave := [trapEater] }
      { monsters := [{ blueEyesWhiteDragon.toMonster with id := 7 }], spellTraps := t };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, s.opp.grave.map (·.name));
    let p := Action.proc 0 false [0];
    ((s [trapEater] [] [callOfTheHaunted.toFaceUp (some 7)]).run [p, .pass, .pass]).map f =
      some ([1900], [], ["活死人的呼声", "青眼白龙"]) ∧
    ((s [trapEater] [] [gravityBind.toSet]).run [p]).isSome = false ∧
    ((s [trapEater] [] [messengerOfPeace.toFaceUp]).run [p]).isSome = false ∧
    ((s [trapEater] [gravityBind.toFaceUp] []).run [p]).isSome = false ∧
    ((s [trapEater] [] [gravityBind.toFaceUp]).run [.summon 0 []]).isSome = false ∧
    ((s [monsterReborn] [] []).run [.activate 0 (some (.grave .mine 0 .main))]).isSome = false := by decide +kernel

/-! ## 残局 458：No.50 黑玉米号

自己场上有血腥魔兽人和恶魔士兵（都是 4 星，攻 1900），额外卡组有 No.50 黑玉米号（4 星 2 只，攻 2100；1 回合 1 次，取除 1 个超量素材，
对方场上 1 只攻击力在这张卡以下的怪兽送去墓地，给与对方 1000 伤害，这个回合不能攻击）。对手场上有利爪杀手（攻 1000）和紫翠玉龙（攻 2000），
基本分 1900。

黑玉米号用了效果就不能攻击，所以先战斗：血腥魔兽人打利爪杀手 900；在主要阶段 2 再超量召唤，把紫翠玉龙送去墓地，1000 伤害。 -/

def puzzle458 (lp : Nat) : State :=
  State.setup { monsters := [vorseRaider.toMonster, archfiendSoldier.toMonster], extra := [number50BlackshipOfCorn] }
    { lp, monsters := [clawReacher.toMonster, alexandriteDragon.toMonster] }

theorem puzzle458_line :
    (puzzle458 1900).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .toMain2,
      .extraSummon 0 [0, 1] false .main, .pass, .pass, .ignite 0 [0] (some (.monster .opp 0)), .pass,
      .pass] = true := by decide

theorem puzzle458_wins : (puzzle458 1900).Wins := by win_search

theorem puzzle458_lp1901 : ¬ (puzzle458 1901).Wins := by no_win_search

/-- 攻击力比这张卡高的、里侧表示的怪兽不能选；不是破坏，永火守护者也送去墓地；灵摆怪兽去额外卡组，不是墓地，没有伤害；用了效果的回合不能
攻击，攻击宣言过也不能用效果 -/
theorem puzzle458_rules :
    let corn := { number50BlackshipOfCorn.toMonster with xyzMats := [(vorseRaider, false), (clawReacher, false)] };
    let s := fun o => State.setup { monsters := [corn] } { monsters := o };
    let f := fun s : State => (s.atksOf .opp, s.opp.lp, s.opp.grave.map (·.name), s.opp.extraUp.map (·.name));
    let a := Action.ignite 0 [0] (some (.monster .opp 0));
    let b := [Action.toBattle, .pass, .pass, .attack 0 none];
    let claw := clawReacher.toMonster;
    ((s [infernityGuardian.toMonster]).run [a, .pass, .pass]).map f = some ([], 7000, ["永火守护者"], []) ∧
    ((s [gallugalludTheEndlessEnigma.toMonster]).run [a, .pass, .pass]).map f =
      some ([], 8000, [], ["迦楼加鲁之尸炼魔"]) ∧
    ((s [blueEyesWhiteDragon.toMonster]).run [a]).isSome = false ∧
    ((s [clawReacher.toMonster .faceDown]).run [a]).isSome = false ∧
    ((s [claw]).run ([a, .pass, .pass] ++ b)).isSome = false ∧
    ((s [claw, claw]).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .toMain2,
      a]).isSome = false := by decide +kernel

/-! ## 残局 459：超热血球儿

自己场上有超热血球儿（攻 500；场上每有 1 只别的炎属性怪兽上升 1000；把这张卡以外的自己 1 只炎属性怪兽送去墓地，给与对方 500 伤害）、
死神回力镖（攻 1000）和炎之魔神（攻 1300），都是炎属性。对手场上有火焰操纵者（炎属性，攻 900），基本分 5900。

趁火焰操纵者还在，由超热血球儿打它：500 + 3000 − 900 = 2600；另外两只直接攻击，2300；到主要阶段 2 再把它们送去墓地，500 × 2。 -/

def puzzle459 (lp : Nat) : State :=
  State.setup { monsters := [ultimateBaseballKid.toMonster, dokuroyaiba.toMonster, fireyarou.toMonster] }
    { lp, monsters := [flameManipulator.toMonster] }

theorem puzzle459_line :
    (puzzle459 5900).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass, .toMain2,
      .ignite 0 [1] none, .pass, .pass, .ignite 0 [1] none, .pass, .pass] = true := by decide

theorem puzzle459_wins : (puzzle459 5900).Wins := by win_search

theorem puzzle459_lp5901 : ¬ (puzzle459 5901).Wins := by no_win_search

/-- 送去墓地的不能是这张卡自己、里侧表示的或者别的属性的怪兽。盟军·次世代冷冻兵：要表侧表示的水属性「次世代」怪兽，光属性的次世代中子人不行 -/
theorem puzzle459_rules :
    let s := fun m => State.setup { monsters := m, deck := [vorseRaider, clawReacher] }
      { monsters := [flameManipulator.toMonster] };
    let f := fun s : State => (s.atksOf .mine, s.opp.lp);
    let kid := ultimateBaseballKid.toMonster;
    let c := [Action.ignite 0 [1] none, .pass, .pass];
    ((s [kid, dokuroyaiba.toMonster, fireyarou.toMonster]).run []).map f = some ([3500, 1000, 1300], 8000) ∧
    ((s [kid, dokuroyaiba.toMonster, fireyarou.toMonster]).run (c ++ c)).map f = some ([1500], 7000) ∧
    ((s [kid, fireyarou.toMonster]).run [.ignite 0 [0] none]).isSome = false ∧
    ((s [kid, fireyarou.toMonster .faceDown]).run [.ignite 0 [1] none]).isSome = false ∧
    ((s [kid, vorseRaider.toMonster]).run [.ignite 0 [1] none]).isSome = false ∧
    ((s [genexAllySolid.toMonster, genexNeutron.toMonster]).run [.ignite 0 [1] none]).isSome = false := by
  decide +kernel

/-! ## 残局 460：链·射击手

自己场上有 2 只链·射击手（攻 1100；1 回合 1 次，把自己场上 1 只「链」怪兽送去墓地，给与对方 800 伤害）。对手场上有火眼（攻 800），
基本分 3000。

先用两只攻击：300 + 1100。主要阶段 2 里，第一只把它自己送去墓地，第二只也把自己送去墓地，800 × 2；把另一只送去墓地的话，只能用 1 次。 -/

def puzzle460 (lp : Nat) : State :=
  State.setup { monsters := [ironChainBlaster.toMonster, ironChainBlaster.toMonster] }
    { lp, monsters := [fireEye.toMonster] }

theorem puzzle460_line :
    (puzzle460 3000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .toMain2, .ignite 0 [0] none, .pass, .pass, .ignite 0 [0] none, .pass,
      .pass] = true := by decide

theorem puzzle460_wins : (puzzle460 3000).Wins := by win_search

theorem puzzle460_lp3001 : ¬ (puzzle460 3001).Wins := by no_win_search

/-- 「链」怪兽要是表侧表示的，每只 1 回合 1 次 -/
theorem puzzle460_rules :
    let s := fun m => State.setup { monsters := m } { monsters := [clawReacher.toMonster] };
    let f := fun s : State => (s.me.monsters.length, s.opp.lp, s.me.grave.map (·.name));
    let b := ironChainBlaster.toMonster;
    let fire := fun i => [Action.ignite 0 [i] none, .pass, .pass];
    ((s [b, b, b]).run (fire 1)).map f = some (2, 7200, ["链·射击手"]) ∧
    ((s [b, b, b]).run (fire 1 ++ [.ignite 0 [1] none])).isSome = false ∧
    ((s [b, vorseRaider.toMonster]).run [.ignite 0 [1] none]).isSome = false ∧
    ((s [b, ironChainBlaster.toMonster .faceDown]).run [.ignite 0 [1] none]).isSome = false := by decide +kernel

/-- 黑翼射击：从手卡把 1 只「黑羽」怪兽送去墓地，对方场上 1 只守备表示的怪兽送去墓地，里侧表示的也行，攻击表示的不行；「不受魔法卡的效果
影响」的荷鲁斯之黑炎龙 LV6 不送去墓地，代价照样支付 -/
theorem puzzle460_more_rules :
    let s := fun h o => State.setup { hand := h } { monsters := [o] };
    let f := fun s : State => (s.me.grave.map (·.name), s.opp.grave.map (·.name));
    let shoot := Action.activate 0 (some (.monster .opp 0)) [0];
    let h := [blackWingedStrafe, blackwingShuraTheBlueFlame];
    ((s h (blueEyesWhiteDragon.toMonster .faceDown)).run [shoot, .pass, .pass]).map f =
      some (["黑羽-苍炎之修罗", "黑翼射击"], ["青眼白龙"]) ∧
    ((s h (horusTheBlackFlameDragonLV6.toMonster .defense)).run [shoot, .pass, .pass]).map f =
      some (["黑羽-苍炎之修罗", "黑翼射击"], []) ∧
    ((s h clawReacher.toMonster).run [shoot]).isSome = false ∧
    ((s [blackWingedStrafe, vorseRaider] (clawReacher.toMonster .defense)).run [shoot]).isSome = false := by
  decide +kernel

/-- 送去墓地不是解放：精神操作得到控制权的怪兽这回合不能解放，不过能送去墓地，黑龙之雏把自己送去墓地，从手卡特殊召唤真红眼黑龙（手卡里没有
的话不能发动）；加农炮兵不能解放自己，用心变得到控制权的话可以 -/
theorem puzzle460_send_rules :
    let s := fun h m => State.setup { hand := h } { monsters := [m] };
    let f := fun s : State => (s.atksOf .mine, s.opp.lp, s.opp.grave.map (·.name));
    let take := [Action.activate 0 (some (.take .opp 0 .main)), .pass, .pass];
    let go := [Action.ignite 0 [0] none, .pass, .pass];
    let chick := blackDragonsChick.toMonster;
    let cannon := cannonSoldier.toMonster;
    ((s [mindControl, redEyesBlackDragon] chick).run (take ++ go ++ [.choose (some (.hand 0 false))])).map f =
      some ([2400], 8000, ["黑龙之雏"]) ∧
    ((s [mindControl] chick).run (take ++ go)).isSome = false ∧
    ((s [mindControl] cannon).run (take ++ go)).isSome = false ∧
    ((s [changeOfHeart] cannon).run (take ++ go)).map f = some ([], 7500, ["加农炮兵"]) := by decide +kernel

/-- 彼岸的沉溺（把自己场上 2 只表侧表示的「彼岸」怪兽送去墓地，选场上最多 3 张卡破坏）。卡池里还没有「彼岸」怪兽，这里给血腥魔兽人加上这个
系列（所以不是差分测试的用例）：对象在支付代价之后选，要送去墓地 2 只 -/
theorem fireLakeOfTheBurningAbyss_rules :
    let abyss := { vorseRaider.toMonster with series := ["Burning Abyss"] };
    let s := fun m => State.setup { monsters := m, spellTraps := [fireLakeOfTheBurningAbyss.toSet] }
      { monsters := [blueEyesWhiteDragon.toMonster, clawReacher.toMonster], spellTraps := [mirrorForce.toSet] };
    let f := fun s : State => (s.atksOf .mine, s.opp.grave.map (·.name));
    let all := Target.cards [⟨.opp, true, 0⟩, ⟨.opp, true, 1⟩, ⟨.opp, false, 0⟩];
    ((s [abyss, vorseRaider.toMonster, abyss]).run [.activateSet 0 (some all) [0, 2], .pass, .pass]).map f =
      some ([1900], ["青眼白龙", "利爪杀手", "神圣防护罩 -反射镜力-"]) ∧
    ((s [abyss, vorseRaider.toMonster]).run [.activateSet 0 (some all) [0]]).isSome = false ∧
    ((s [abyss, vorseRaider.toMonster]).run [.activateSet 0 (some all) [0, 1]]).isSome = false := by decide +kernel

/-! ## 残局 461：光神机-轰龙

自己场上有利爪杀手（攻 1000）和血腥魔兽人（攻 1900），手卡有光神机-轰龙（8 星，攻 2900，可以把 1 只怪兽解放作上级召唤，守备贯通）；
对手场上有守备表示的圣精灵（守 2000），基本分 2800。

只解放利爪杀手 1 只召唤轰龙，打圣精灵贯通 900，血腥魔兽人再直接攻击 1900，正好 2800。像平时那样解放 2 只的话只有 900。 -/

def puzzle461 (lp : Nat) : State :=
  State.setup { monsters := [clawReacher.toMonster, vorseRaider.toMonster], hand := [majesticMechGoryu] }
    { lp, monsters := [mysticalElf.toMonster .defense] }

theorem puzzle461_line :
    (puzzle461 2800).isLethal [.summon 0 [0], .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle461_wins : (puzzle461 2800).Wins := by win_search

theorem puzzle461_lp2801 : ¬ (puzzle461 2801).Wins := by no_win_search

/-- 光神机-轰龙和炎神机-紫龙：解放 1 只、2 只都能召唤，里侧表示的怪兽也能解放，不解放不行；只解放 1 只的话不能盖放。没有这种效果的
青眼白龙要解放 2 只；邪心英雄 恶刃魔要对手场上有怪兽 -/
theorem puzzle461_rules :
    let s := fun c m o => State.setup { monsters := m, hand := [c] } { monsters := o };
    let f := fun s : State => (s.atksOf .mine, s.me.grave.map (·.name));
    let claw := clawReacher.toMonster;
    let down := vorseRaider.toMonster .faceDown;
    ((s majesticMechGoryu [claw, down] []).run [.summon 0 [1]]).map f = some ([1000, 2900], ["血腥魔兽人"]) ∧
    ((s majesticMechGoryu [claw, claw] []).run [.summon 0 [0, 1]]).map f = some ([2900], ["利爪杀手", "利爪杀手"]) ∧
    ((s pyrotechMechShiryu [claw, down] []).run [.summon 0 [0]]).map f = some ([1900, 2900], ["利爪杀手"]) ∧
    ((s majesticMechGoryu [claw, claw] []).run [.summon 0 []]).isSome = false ∧
    ((s majesticMechGoryu [claw, claw] []).run [.set 0 [0]]).isSome = false ∧
    ((s majesticMechGoryu [claw, claw] []).run [.set 0 [0, 1]]).isSome = true ∧
    ((s blueEyesWhiteDragon [claw, claw] []).run [.summon 0 [0]]).isSome = false ∧
    ((s evilHEROMaliciousEdge [claw, claw] []).run [.summon 0 [0]]).isSome = false ∧
    ((s evilHEROMaliciousEdge [claw, claw] [claw]).run [.summon 0 [0]]).map f = some ([1000, 2600], ["利爪杀手"]) := by
  decide +kernel

/-! ## 残局 462：上级召唤力

自己场上有恶魔召唤（6 星，攻 2500）和神力女武神（攻 1800），手卡有上级召唤力（永续魔法，7 星以上的怪兽可以把 1 只 5 星以上的怪兽解放作
上级召唤）和青眼白龙（攻 3000）；对手场上有恶魔召唤（攻 2500），基本分 2300。

发动上级召唤力，只解放恶魔召唤召唤青眼白龙，500 + 1800 = 2300。神力女武神只有 4 星，不能单独解放它。 -/

def puzzle462 (lp : Nat) : State :=
  State.setup { monsters := [summonedSkull.toMonster, dunamesDarkWitch.toMonster],
                hand := [advanceForce, blueEyesWhiteDragon] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle462_line :
    (puzzle462 2300).isLethal [.activate 0 none, .pass, .pass, .summon 0 [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle462_wins : (puzzle462 2300).Wins := by win_search

theorem puzzle462_lp2301 : ¬ (puzzle462 2301).Wins := by no_win_search

/-- 上级召唤力：盖放也可以，里侧表示的 5 星以上怪兽也能解放；4 星的不行，对手的上级召唤力没有用。对手连锁旋风把它破坏的话，也不能只解放
1 只了。光神机-轰龙自己的效果不能盖放，用上级召唤力就可以 -/
theorem puzzle462_rules :
    let s := fun h m t => State.setup { monsters := m, hand := h } { spellTraps := t };
    let on := fun c m => State.setup { monsters := m, hand := [c], spellTraps := [faceUp advanceForce] } {};
    let blue := blueEyesWhiteDragon;
    let f := fun s : State => (s.atksOf .mine, s.me.grave.map (·.name));
    let skull := summonedSkull.toMonster;
    let vorse := vorseRaider.toMonster;
    ((on blue [vorse, skull]).run [.set 0 [1]]).map f = some ([1900, 3000], ["恶魔召唤"]) ∧
    ((on blue [vorse, summonedSkull.toMonster .faceDown]).run [.summon 0 [1]]).map f =
      some ([1900, 3000], ["恶魔召唤"]) ∧
    ((on blue [vorse, skull]).run [.summon 0 [0]]).isSome = false ∧
    ((on blue [vorse, vorse]).run [.summon 0 [0, 1]]).map f = some ([3000], ["血腥魔兽人", "血腥魔兽人"]) ∧
    ((on majesticMechGoryu [vorse, skull]).run [.summon 0 [1]]).map f = some ([1900, 2900], ["恶魔召唤"]) ∧
    ((on majesticMechGoryu [vorse, skull]).run [.summon 0 [0]]).map f = some ([2500, 2900], ["血腥魔兽人"]) ∧
    ((on majesticMechGoryu [vorse, skull]).run [.set 0 [1]]).map f = some ([1900, 2900], ["恶魔召唤"]) ∧
    ((on majesticMechGoryu [vorse, skull]).run [.set 0 [0]]).isSome = false ∧
    ((s [blue] [vorse, skull] [faceUp advanceForce]).run [.summon 0 [1]]).isSome = false ∧
    ((s [advanceForce, blue] [vorse, skull] [mysticalSpaceTyphoon.toSet]).run
      [.activate 0 none, .activateSet 0 (some (.spellTrap .mine 0)), .pass, .pass, .summon 0 [1]]).isSome = false := by
  decide +kernel

/-- 只能解放某一种怪兽的卡：核成魔神 华拉法（「核成」）、异虫王（爬虫类族「异虫」，针虫是昆虫族，不行）、凛天使 蔷薇之女王（植物族，只能
召唤）、堕天使 杰拉特（暗属性，自己墓地要有 4 种卡名以上的暗属性怪兽）、堕天使 迪赛尔（天使族，盖放也可以） -/
theorem puzzle462_more_rules :
    let s := fun c m g => State.setup { monsters := [m, vorseRaider.toMonster], hand := [c], grave := g } {};
    let one := fun c m => ((s c m []).run [.summon 0 [0]]).isSome;
    let dark := [vorseRaider, clawReacher, summonedSkull];
    one koakiMeiruValafar koakiMeiruGuardian.toMonster = true ∧
    one koakiMeiruValafar clawReacher.toMonster = false ∧
    one wormKing wormBarses.toMonster = true ∧
    one wormKing needleWorm.toMonster = false ∧
    one queenAngelOfRoses (abyssFlower.toMonster .faceDown) = true ∧
    ((s queenAngelOfRoses abyssFlower.toMonster []).run [.set 0 [0]]).isSome = false ∧
    one darklordDesire dunamesDarkWitch.toMonster = true ∧
    ((s darklordDesire dunamesDarkWitch.toMonster []).run [.set 0 [0]]).isSome = true ∧
    one darklordDesire clawReacher.toMonster = false ∧
    ((s darklordZerato clawReacher.toMonster (dark ++ [redEyesBlackDragon])).run [.summon 0 [0]]).isSome = true ∧
    ((s darklordZerato clawReacher.toMonster (dark ++ [vorseRaider])).run [.summon 0 [0]]).isSome = false ∧
    ((s darklordZerato mysticalElf.toMonster (dark ++ [redEyesBlackDragon])).run [.summon 0 [0]]).isSome = false := by
  decide +kernel

/-! ## 残局 463：战甲机人 铠电合

自己场上有单车机人（攻 800，「机人」）、利爪杀手（攻 1000）、血腥魔兽人（攻 1900），手卡有战甲机人 铠电合（8 星，攻 2700；把「机人」怪兽
解放作上级召唤的话，场上的魔法陷阱卡全部除外）；对手场上没有怪兽，盖着神圣防护罩 -反射镜力-，基本分 4600。

解放单车机人和利爪杀手：神圣防护罩被除外，2700 + 1900 = 4600。只解放别的 2 只的话，神圣防护罩还在。 -/

def puzzle463 (lp : Nat) : State :=
  State.setup { monsters := [cycroid.toMonster, clawReacher.toMonster, vorseRaider.toMonster], hand := [armoroid] }
    { lp, spellTraps := [mirrorForce.toSet] }

theorem puzzle463_line :
    (puzzle463 4600).isLethal [.summon 0 [0, 1], .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true :=
    by decide +kernel

theorem puzzle463_wins : (puzzle463 4600).Wins := by win_search

theorem puzzle463_lp4601 : ¬ (puzzle463 4601).Wins := by no_win_search

/-- 铠电合：双方的魔法陷阱卡都除外，不是破坏，也不送去墓地（黑项链的 500 分伤害没有诱发）。解放的怪兽里没有「机人」的话不诱发；盖放（里侧
守备表示的上级召唤）也不诱发 -/
theorem puzzle463_rules :
    let s := fun m t => State.setup
      { monsters := [m, clawReacher.toMonster, { vorseRaider.toMonster with id := 7 }], hand := [armoroid],
        spellTraps := [blackPendant.toFaceUp (some 7), forest.toSet] } { spellTraps := t };
    let f := fun s : State =>
      (s.me.banished.map (·.name), s.opp.banished.map (·.name), s.opp.grave.map (·.name), s.opp.lp);
    let fire := [Action.trigger 0 none, .pass, .pass];
    let t := [mirrorForce.toSet, sakuretsuArmor.toSet];
    ((s clawReacher.toMonster t).run ([.summon 0 [0, 1], .pass, .pass])).map f = some ([], [], [], 8000) ∧
    ((s clawReacher.toMonster t).run [.summon 0 [0, 1], .trigger 0 none]).isSome = false ∧
    ((s cycroid.toMonster t).run ([.summon 0 [0, 1]] ++ fire)).map f =
      some (["黑项链", "森"], ["神圣防护罩 -反射镜力-", "炸裂装甲"], [], 8000) ∧
    ((s cycroid.toMonster t).run [.set 0 [0, 1], .trigger 0 none]).isSome = false := by decide +kernel

/-- 虎龙（把龙族怪兽解放：对方场上最多 2 张盖放的魔法陷阱卡，场地区的不行）、次世代军队（把「次世代」怪兽解放：对方场上 1 张卡）、
冰帝 美比乌斯（场上最多 2 张魔法陷阱卡，自己的也行，不管解放什么） -/
theorem puzzle463_more_rules :
    let s := fun c m => State.setup { monsters := [m], hand := [c], spellTraps := [sakuretsuArmor.toSet] }
      { monsters := [vorseRaider.toMonster], spellTraps := [mirrorForce.toSet, sakuretsuArmor.toSet, forest.toSet] };
    let f := fun s : State => (s.me.grave.map (·.name), s.opp.grave.map (·.name));
    let go := fun c m t => ((s c m).run [.summon 0 [0], .trigger 0 (some t), .pass, .pass]).map f;
    let hunter := hunterDragon.toMonster;
    go tigerDragon hunter (.cards [⟨.opp, false, 0⟩, ⟨.opp, false, 1⟩]) =
      some (["猎龙"], ["神圣防护罩 -反射镜力-", "炸裂装甲"]) ∧
    go tigerDragon hunter (.cards [⟨.opp, false, 1⟩]) = some (["猎龙"], ["炸裂装甲"]) ∧
    (go tigerDragon hunter (.cards [⟨.opp, false, 2⟩])).isSome = false ∧
    (go tigerDragon hunter (.cards [⟨.mine, false, 0⟩])).isSome = false ∧
    (go tigerDragon clawReacher.toMonster (.cards [⟨.opp, false, 0⟩])).isSome = false ∧
    go genexArmy genexController.toMonster (.monster .opp 0) = some (["次世代控制员"], ["血腥魔兽人"]) ∧
    (go genexArmy genexController.toMonster (.spellTrap .mine 0)).isSome = false ∧
    (go genexArmy clawReacher.toMonster (.monster .opp 0)).isSome = false ∧
    go mobiusTheFrostMonarch clawReacher.toMonster (.cards [⟨.mine, false, 0⟩, ⟨.opp, false, 2⟩]) =
      some (["利爪杀手", "炸裂装甲"], ["森"]) := by decide +kernel

/-! ## 残局 464：邪帝 盖乌斯

自己场上有利爪杀手（攻 1000）和血腥魔兽人（攻 1900），手卡有邪帝 盖乌斯（6 星，攻 2400；上级召唤的场合场上 1 张卡除外，是暗属性怪兽的话
给与对手 1000 分伤害）；对手场上有恶魔召唤（暗属性，攻 2500）和守备表示的圣精灵（光属性，守 2000），基本分 2900。

除外恶魔召唤给与 1000 分伤害，盖乌斯破坏圣精灵，血腥魔兽人直接攻击 1900，一共 2900。 -/

def puzzle464 (lp : Nat) : State :=
  State.setup { monsters := [clawReacher.toMonster, vorseRaider.toMonster], hand := [caiusTheShadowMonarch] }
    { lp, monsters := [summonedSkull.toMonster, mysticalElf.toMonster .defense] }

theorem puzzle464_line :
    (puzzle464 2900).isLethal [.summon 0 [0], .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass,
      .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle464_wins : (puzzle464 2900).Wins := by win_search

theorem puzzle464_lp2901 : ¬ (puzzle464 2901).Wins := by no_win_search

/-- 邪帝 盖乌斯：里侧表示的暗属性怪兽、自己的暗属性怪兽（连同这张卡自己）除外也给与 1000 分伤害；光属性怪兽和魔法陷阱卡没有伤害。对手连锁
强制脱出装置把对象弹回手卡的话什么都没有 -/
theorem puzzle464_rules :
    let s := fun o t => State.setup { monsters := [clawReacher.toMonster], hand := [caiusTheShadowMonarch] }
      { monsters := o, spellTraps := t };
    let f := fun s : State => (s.opp.lp, s.me.banished.map (·.name), s.opp.banished.map (·.name));
    let go := fun o t => [Action.summon 0 [0], .trigger 0 (some o)] ++ t ++ [.pass, .pass];
    ((s [vorseRaider.toMonster .faceDown] []).run (go (.monster .opp 0) [])).map f = some (7000, [], ["血腥魔兽人"]) ∧
    ((s [] []).run (go (.monster .mine 0) [])).map f = some (7000, ["邪帝 盖乌斯"], []) ∧
    ((s [mysticalElf.toMonster] []).run (go (.monster .opp 0) [])).map f = some (8000, [], ["圣精灵"]) ∧
    ((s [] [mirrorForce.toSet]).run (go (.spellTrap .opp 0) [])).map f = some (8000, [], ["神圣防护罩 -反射镜力-"]) ∧
    ((s [vorseRaider.toMonster] [compulsoryEvacuationDevice.toSet]).run
      (go (.monster .opp 0) [.activateSet 0 (some (.monster .opp 0))])).map f = some (8000, [], []) := by decide +kernel

/-! ## 残局 465：堕天使 迪赛尔

自己场上有神力女武神（天使族，攻 1800）和血腥魔兽人（攻 1900），手卡有堕天使 迪赛尔（10 星，攻 3000，可以把 1 只天使族怪兽解放作上级召唤；
1 回合 1 次，攻击力下降 1000，把对方场上 1 只怪兽送去墓地）；对手场上有青眼白龙（攻 3000）和利爪杀手（攻 1000），基本分 2900。

解放神力女武神召唤迪赛尔，把青眼白龙送去墓地，攻击力只剩 2000：打利爪杀手 1000，血腥魔兽人直接攻击 1900。 -/

def puzzle465 (lp : Nat) : State :=
  State.setup { monsters := [dunamesDarkWitch.toMonster, vorseRaider.toMonster], hand := [darklordDesire] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, clawReacher.toMonster] }

theorem puzzle465_line :
    (puzzle465 2900).isLethal [.summon 0 [0], .pass, .pass, .ignite 1 [] (some (.monster .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle465_wins : (puzzle465 2900).Wins := by win_search

theorem puzzle465_lp2901 : ¬ (puzzle465 2901).Wins := by no_win_search

/-- 迪赛尔：送去墓地不是破坏，「不会被效果破坏」的永火守护者也送去墓地；1 回合 1 次；不能从墓地特殊召唤 -/
theorem puzzle465_rules :
    let s := fun m h g o => State.setup { monsters := m, hand := h, grave := g } { monsters := o };
    let f := fun s : State => (s.atksOf .mine, s.opp.grave.map (·.name));
    let desire := darklordDesire.toMonster;
    let send := Action.ignite 0 [] (some (.monster .opp 0));
    ((s [desire] [] [] [infernityGuardian.toMonster]).run [send, .pass, .pass]).map f = some ([2000], ["永火守护者"]) ∧
    ((s [desire] [] [] [clawReacher.toMonster, clawReacher.toMonster]).run [send, .pass, .pass, send]).isSome = false ∧
    ((s [] [monsterReborn] [darklordDesire] []).run [.activate 0 (some (.grave .mine 0 .main))]).isSome = false := by
  decide +kernel

/-- 把手卡送去墓地（丢弃）的起动效果，发动次数不限：堕天使 杰拉特（1 只暗属性怪兽：对方场上的怪兽全部破坏）、武装龙 LV10（1 张卡：只破坏
表侧表示的）、母脑鱼（丢弃 1 只水属性怪兽：场上 1 张里侧表示的卡） -/
theorem puzzle465_more_rules :
    let s := fun c h => State.setup { monsters := [c.toMonster], hand := h, spellTraps := [sakuretsuArmor.toSet] }
      { monsters := [vorseRaider.toMonster, clawReacher.toMonster .faceDown], spellTraps := [mirrorForce.toSet] };
    let f := fun s : State => (s.me.grave.map (·.name), s.opp.grave.map (·.name));
    let fire := fun t => [Action.ignite 0 [0] t, .pass, .pass];
    ((s darklordZerato [clawReacher]).run (fire none)).map f = some (["利爪杀手"], ["血腥魔兽人", "利爪杀手"]) ∧
    ((s darklordZerato [mysticalElf]).run (fire none)).isSome = false ∧
    ((s armedDragonLV10 [forest]).run (fire none)).map f = some (["森"], ["血腥魔兽人"]) ∧
    ((s armedDragonLV10 [forest, forest]).run (fire none ++ fire none)).isSome = false ∧
    ((s craniumFish [rootWater, rootWater]).run
      (fire (some (.monster .opp 1)) ++ fire (some (.spellTrap .opp 0)))).map f =
      some (["根潭鱼人", "根潭鱼人"], ["利爪杀手", "神圣防护罩 -反射镜力-"]) ∧
    ((s craniumFish [rootWater]).run (fire (some (.monster .opp 0)))).isSome = false ∧
    ((s craniumFish [clawReacher]).run (fire (some (.monster .opp 1)))).isSome = false := by decide +kernel

/-! ## 残局 466：真红眼暗龙

自己场上有真红眼黑龙，手卡有真红眼暗龙（攻 2400，解放真红眼黑龙才能从手卡特殊召唤，自己墓地每有 1 只龙族怪兽攻击力上升 300）、愚蠢的埋葬、
利爪杀手（攻 1000），卡组有蓝宝石龙和血腥魔兽人，墓地有猎龙；对手场上有青眼白龙（攻 3000），基本分 1300。

用愚蠢的埋葬把蓝宝石龙送去墓地，解放真红眼黑龙特殊召唤真红眼暗龙：墓地有 3 只龙族怪兽，攻 3300。打青眼白龙 300，通常召唤的利爪杀手再
直接攻击 1000。 -/

def puzzle466 (lp : Nat) : State :=
  State.setup { monsters := [redEyesBlackDragon.toMonster], hand := [redEyesDarknessDragon, foolishBurial, clawReacher],
                deck := [lusterDragon, vorseRaider], grave := [hunterDragon] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle466_line :
    (puzzle466 1300).isLethal [.activate 1 none, .pass, .pass, .choose (some (.deck 0 false)), .proc 0 false [0], .pass,
      .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle466_wins : (puzzle466 1300).Wins := by win_search

theorem puzzle466_lp1301 : ¬ (puzzle466 1301).Wins := by no_win_search

/-- 真红眼暗龙：里侧表示的真红眼黑龙也能解放，别的龙族怪兽不行；不能通常召唤，也不能从墓地特殊召唤。对手场上的龙族怪兽和墓地不算数 -/
theorem puzzle466_rules :
    let s := fun h m g => State.setup { monsters := m, hand := h, grave := g }
      { monsters := [blueEyesWhiteDragon.toMonster], grave := [hunterDragon] };
    let f := fun s : State => (s.atksOf .mine, s.me.grave.map (·.name));
    let dark := [redEyesDarknessDragon];
    ((s dark [redEyesBlackDragon.toMonster .faceDown] []).run [.proc 0 false [0]]).map f = some ([2700], ["真红眼黑龙"]) ∧
    ((s dark [blueEyesWhiteDragon.toMonster] []).run [.proc 0 false [0]]).isSome = false ∧
    ((s dark [redEyesBlackDragon.toMonster, vorseRaider.toMonster] []).run [.summon 0 [0, 1]]).isSome = false ∧
    ((s [monsterReborn] [] dark).run [.activate 0 (some (.grave .mine 0 .main))]).isSome = false := by decide +kernel

/-! ## 残局 467：守墓的重炮手、守墓的末裔

自己场上有守墓的重炮手（攻 1400；解放「守墓的重炮手」以外的 1 只「守墓」怪兽，给与对手 700 分伤害）、守墓的长枪兵（攻 1500）、守墓的末裔
（攻 1500；解放另 1 只「守墓」怪兽，破坏对方场上 1 张卡）；对手场上有青眼白龙（攻 3000），基本分 3600。

守墓的末裔先解放守墓的长枪兵破坏青眼白龙；重炮手和末裔直接攻击 2900，到主要阶段 2 再把末裔解放给与 700 分伤害。 -/

def puzzle467 (lp : Nat) : State :=
  State.setup { monsters := [gravekeepersCannonholder.toMonster, gravekeepersSpearSoldier.toMonster,
                             gravekeepersDescendant.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle467_line :
    (puzzle467 3600).isLethal [.ignite 2 [1] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .toMain2,
      .ignite 0 [1] none, .pass, .pass] = true := by decide

theorem puzzle467_wins : (puzzle467 3600).Wins := by win_search

theorem puzzle467_lp3601 : ¬ (puzzle467 3601).Wins := by no_win_search

/-- 重炮手：里侧表示的「守墓」怪兽也能解放，重炮手自己和另 1 只重炮手都不行。末裔：要解放另 1 只表侧表示的「守墓」怪兽，只能破坏对手的卡 -/
theorem puzzle467_rules :
    let s := fun m => State.setup { monsters := m, spellTraps := [sakuretsuArmor.toSet] }
      { spellTraps := [mirrorForce.toSet] };
    let f := fun s : State => (s.me.monsters.length, s.opp.lp, s.opp.grave.map (·.name));
    let cannon := gravekeepersCannonholder.toMonster;
    let heir := gravekeepersDescendant.toMonster;
    let down := gravekeepersSpearSoldier.toMonster .faceDown;
    let force := some (Target.spellTrap .opp 0);
    ((s [cannon, down]).run [.ignite 0 [1] none, .pass, .pass]).map f = some (1, 7300, []) ∧
    ((s [cannon, cannon]).run [.ignite 0 [0] none]).isSome = false ∧
    ((s [cannon, cannon]).run [.ignite 0 [1] none]).isSome = false ∧
    ((s [heir, cannon]).run [.ignite 0 [1] force, .pass, .pass]).map f = some (1, 8000, ["神圣防护罩 -反射镜力-"]) ∧
    ((s [heir, down]).run [.ignite 0 [1] force]).isSome = false ∧
    ((s [heir, cannon]).run [.ignite 0 [0] force]).isSome = false ∧
    ((s [heir, cannon]).run [.ignite 0 [1] (some (.spellTrap .mine 0))]).isSome = false := by decide +kernel

/-- 投人的巨魔（解放 1 只通常怪兽，衍生物不行：800 分伤害）、对空放花（解放 1 只昆虫族怪兽：800 分伤害） -/
theorem puzzle467_more_rules :
    let s := fun m => State.setup { monsters := m, hand := [scapegoat] } {};
    let f := fun s : State => (s.me.monsters.length, s.opp.lp);
    let ogre := manThroTro.toMonster;
    let fire := fun i => [Action.ignite 0 [i] none, .pass, .pass];
    let goats := [Action.activate 0 none, .pass, .pass];
    ((s [ogre, clawReacher.toMonster .faceDown]).run (fire 1)).map f = some (1, 7200) ∧
    ((s [ogre, sangan.toMonster]).run (fire 1)).isSome = false ∧
    ((s [ogre]).run goats).map f = some (5, 8000) ∧
    ((s [ogre]).run (goats ++ fire 1)).isSome = false ∧
    ((s [antiAircraftFlower.toMonster, insectKnight.toMonster]).run (fire 1)).map f = some (1, 7200) ∧
    ((s [antiAircraftFlower.toMonster, abyssFlower.toMonster]).run (fire 1)).isSome = false := by decide +kernel

/-! ## 残局 468：光鳞飞鱼

自己场上有光鳞飞鱼（攻 1700；解放另 1 只鱼族怪兽，破坏场上 1 张卡，发动次数不限）和根潭鱼人，手卡有食魂鱼；对手场上有青眼白龙（攻 3000），
盖着神圣防护罩 -反射镜力-，基本分 1700。

根潭鱼人和通常召唤的食魂鱼都解放，青眼白龙和神圣防护罩都破坏，光鳞飞鱼直接攻击 1700。 -/

def puzzle468 (lp : Nat) : State :=
  State.setup { monsters := [goldenFlyingFish.toMonster, rootWater.toMonster], hand := [souleater] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle468_line :
    (puzzle468 1700).isLethal [.ignite 0 [1] (some (.monster .opp 0)), .pass, .pass, .summon 0 [], .pass, .pass,
      .ignite 0 [1] (some (.spellTrap .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle468_wins : (puzzle468 1700).Wins := by win_search

theorem puzzle468_lp1701 : ¬ (puzzle468 1701).Wins := by no_win_search

/-- 光鳞飞鱼不能解放自己。次世代博士（解放表侧表示的次世代控制员：场上 1 张卡）、异虫王（解放爬虫类族「异虫」怪兽，自己也行：对方场上 1 张
卡）、深绿之魔弓使（解放植物族怪兽：场上 1 张魔法陷阱卡） -/
theorem puzzle468_rules :
    let s := fun m => State.setup { monsters := m, spellTraps := [sakuretsuArmor.toSet] }
      { monsters := [vorseRaider.toMonster], spellTraps := [mirrorForce.toSet] };
    let f := fun s : State => (s.me.grave.map (·.name), s.opp.grave.map (·.name));
    let go := fun m i t => ((s m).run [.ignite 0 [i] (some t), .pass, .pass]).map f;
    let fish := goldenFlyingFish.toMonster;
    let vorse := Target.monster .opp 0;
    let force := Target.spellTrap .opp 0;
    go [fish, fish] 1 (.spellTrap .mine 0) = some (["光鳞飞鱼", "炸裂装甲"], []) ∧
    (go [fish, fish] 0 force).isSome = false ∧
    go [genexDoctor.toMonster, genexController.toMonster] 1 vorse = some (["次世代控制员"], ["血腥魔兽人"]) ∧
    (go [genexDoctor.toMonster, genexController.toMonster .faceDown] 1 vorse).isSome = false ∧
    go [wormKing.toMonster] 0 force = some (["异虫王"], ["神圣防护罩 -反射镜力-"]) ∧
    (go [wormKing.toMonster, needleWorm.toMonster] 1 force).isSome = false ∧
    go [arcaneArcherOfTheForest.toMonster, abyssFlower.toMonster] 1 force =
      some (["开在深渊的花"], ["神圣防护罩 -反射镜力-"]) ∧
    (go [arcaneArcherOfTheForest.toMonster, abyssFlower.toMonster] 1 vorse).isSome = false := by decide +kernel

/-! ## 残局 469：武僧大师、双子太阳 赫利俄斯

自己场上有原始太阳 赫利俄斯和武僧战士（攻 1300），手卡有双子太阳 赫利俄斯（攻击力是除外的怪兽数量 × 200，解放原始太阳 赫利俄斯能从手卡
特殊召唤）和武僧大师（攻 1900，解放武僧战士才能特殊召唤，1 回合能攻击 2 次）；双方各有 5 只怪兽除外；对手场上有血腥魔兽人（攻 1900），
基本分 3900。

双子太阳的攻击力是 2000，打血腥魔兽人 100，武僧大师再直接攻击 2 次。武僧大师先攻击的话是同归于尽。 -/

def puzzle469 (lp : Nat) : State :=
  State.setup { monsters := [heliosThePrimordialSun.toMonster, monkFighter.toMonster],
                hand := [heliosDuoMegistus, masterMonk],
                banished := [vorseRaider, mysticalElf, clawReacher, beanSoldier, rootWater] }
    { lp, monsters := [vorseRaider.toMonster],
      banished := [vorseRaider, mysticalElf, clawReacher, beanSoldier, rootWater] }

theorem puzzle469_line :
    (puzzle469 3900).isLethal [.proc 0 false [0], .pass, .pass, .proc 0 false [0], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle469_wins : (puzzle469 3900).Wins := by win_search

theorem puzzle469_lp3901 : ¬ (puzzle469 3901).Wins := by no_win_search

/-- 双子太阳 赫利俄斯也能照常解放 1 只怪兽召唤，用别的怪兽不能特殊召唤；武僧大师不能通常召唤，1 回合不能攻击 3 次。武僧战士战斗时自己不受
战斗伤害 -/
theorem puzzle469_rules :
    let s := fun h m o => State.setup { monsters := m, hand := h, banished := [vorseRaider] } { monsters := o };
    let f := fun s : State => (s.atksOf .mine, s.me.lp, s.opp.lp);
    let atk := fun t => [Action.attack 0 t, .pass, .pass, .pass, .pass];
    let go := [Action.toBattle, .pass, .pass];
    let monk := masterMonk.toMonster;
    ((s [heliosDuoMegistus] [clawReacher.toMonster] []).run [.summon 0 [0]]).map f = some ([200], 8000, 8000) ∧
    ((s [heliosDuoMegistus] [clawReacher.toMonster] []).run [.proc 0 false [0]]).isSome = false ∧
    ((s [masterMonk] [monkFighter.toMonster] []).run [.summon 0 [0]]).isSome = false ∧
    ((s [] [monk] []).run (go ++ atk none ++ atk none)).map f = some ([1900], 8000, 4200) ∧
    ((s [] [monk] []).run (go ++ atk none ++ atk none ++ atk none)).isSome = false ∧
    ((s [] [monkFighter.toMonster] [vorseRaider.toMonster]).run (go ++ atk (some 0))).map f =
      some ([], 8000, 8000) := by decide +kernel

/-! ## 残局 470：机海龙 蛇颈龙

自己场上有暗黑之海龙兵（海龙族·水属性，攻 1800）和彩虹鱼（水属性，攻 1800），手卡有鲛颚人（6 星，攻 2600，只能解放水属性怪兽，自己场上
每有 1 只别的水属性怪兽攻击力上升 300）和机海龙 蛇颈龙（5 星，攻 2300，自己场上有海龙族怪兽的话不用解放也能召唤；1 回合 1 次，解放 1 只
水属性怪兽，破坏对方场上 1 张表侧表示的卡）；对手场上有青眼白龙（攻 3000），基本分 4100。

不解放怪兽召唤蛇颈龙，再解放彩虹鱼破坏青眼白龙：2300 + 1800 = 4100。鲛颚人只有 2900，打不过青眼白龙。 -/

def puzzle470 (lp : Nat) : State :=
  State.setup { monsters := [seaSerpentWarriorOfDarkness.toMonster, c7ColoredFish.toMonster],
                hand := [jawsman, mechaSeaDragonPlesion] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle470_line :
    (puzzle470 4100).isLethal [.summon 1 [], .pass, .pass, .ignite 2 [1] (some (.monster .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle470_wins : (puzzle470 4100).Wins := by win_search

theorem puzzle470_lp4101 : ¬ (puzzle470 4101).Wins := by no_win_search

/-- 鲛颚人：解放水属性以外的怪兽不行，里侧表示的水属性怪兽不加攻击力，不能特殊召唤。蛇颈龙：没有表侧表示的海龙族怪兽的话要解放 1 只，可以
解放自己发动效果，不能选里侧表示的卡，1 回合 1 次 -/
theorem puzzle470_rules :
    let s := fun h m => State.setup { monsters := m, hand := h, grave := [jawsman] }
      { monsters := [vorseRaider.toMonster], spellTraps := [mirrorForce.toSet] };
    let f := fun s : State => (s.atksOf .mine, s.opp.grave.map (·.name));
    let fish := c7ColoredFish.toMonster;
    let sea := seaSerpentWarriorOfDarkness.toMonster;
    let ples := mechaSeaDragonPlesion.toMonster;
    let vorse := some (Target.monster .opp 0);
    ((s [jawsman] [clawReacher.toMonster, fish]).run [.summon 0 [0]]).isSome = false ∧
    ((s [jawsman] [fish, sea, c7ColoredFish.toMonster .faceDown]).run [.summon 0 [0]]).map f =
      some ([1800, 1800, 2900], []) ∧
    ((s [monsterReborn] []).run [.activate 0 (some (.grave .mine 0 .main))]).isSome = false ∧
    ((s [mechaSeaDragonPlesion] [seaSerpentWarriorOfDarkness.toMonster .faceDown]).run [.summon 0 []]).isSome = false ∧
    ((s [] [ples]).run [.ignite 0 [0] vorse, .pass, .pass]).map f = some ([], ["血腥魔兽人"]) ∧
    ((s [] [ples, fish]).run [.ignite 0 [1] (some (.spellTrap .opp 0))]).isSome = false ∧
    ((s [] [ples, fish, fish]).run [.ignite 0 [1] vorse, .pass, .pass, .ignite 0 [1] vorse]).isSome = false := by
  decide +kernel

/-- 启动炮司令官（其他的电子界族怪兽攻击力·守备力上升 300；1 回合 1 次，解放 1 只电子界族怪兽，破坏对方场上 1 只表侧表示的怪兽）、
阳炎兽 骏鹰（不会成为对方的效果的对象；1 回合 1 次，解放另 1 只炎属性怪兽，攻击力上升 300） -/
theorem puzzle470_more_rules :
    let s := fun m t => State.setup { monsters := m } { monsters := [vorseRaider.toMonster], spellTraps := t };
    let f := fun s : State => (s.atksOf .mine, s.opp.grave.map (·.name));
    let gun := launcherCommander.toMonster;
    let horse := hazyFlameHyppogrif.toMonster;
    let fire := blazingInpachi.toMonster;
    let vorse := some (Target.monster .opp 0);
    let trap := [compulsoryEvacuationDevice.toSet];
    ((s [gun, leotron.toMonster, digitron.toMonster] []).run [.ignite 0 [2] vorse, .pass, .pass]).map f =
      some ([1700, 2300], ["血腥魔兽人"]) ∧
    ((s [gun, fire] []).run [.ignite 0 [1] vorse]).isSome = false ∧
    ((s [horse, fire, fire] []).run [.ignite 0 [1] none, .pass, .pass]).map f = some ([2400, 1850], []) ∧
    ((s [horse, fire, fire] []).run [.ignite 0 [1] none, .pass, .pass, .ignite 0 [1] none]).isSome = false ∧
    ((s [horse] []).run [.ignite 0 [0] none]).isSome = false ∧
    ((s [horse, fire] trap).run [.ignite 0 [1] none, .activateSet 0 (some (.monster .mine 0))]).isSome = false ∧
    ((s [horse, fire, fire] trap).run
      [.ignite 0 [1] none, .activateSet 0 (some (.monster .mine 1)), .pass, .pass]).map f =
        some ([2400], ["强制脱出装置"]) := by decide +kernel

/-! ## 残局 471：电气长颈鹿

自己场上有电气长颈鹿（攻 1200；可以直接攻击，直接攻击给与战斗伤害的话，这回合对方不能把卡的效果发动）、血腥魔兽人（攻 1900）和
利爪杀手（攻 1000）；对手场上有巨大老鼠（攻 1400；被战斗破坏送去墓地的话可以从卡组特殊召唤 1 只），卡组里还有 2 只，基本分 2700。

先让电气长颈鹿直接攻击：1200，之后血腥魔兽人打巨大老鼠 500，它的效果发动不了，利爪杀手直接攻击 1000，正好 2700。先打巨大老鼠的话
对手场上又有怪兽，利爪杀手没有办法直接攻击。 -/

def puzzle471 (lp : Nat) : State :=
  State.setup { monsters := [wattgiraffe.toMonster, vorseRaider.toMonster, clawReacher.toMonster] }
    { lp, monsters := [giantRat.toMonster], deck := [giantRat, giantRat] }

theorem puzzle471_line :
    (puzzle471 2700).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle471_wins : (puzzle471 2700).Wins := by win_search

theorem puzzle471_lp2701 : ¬ (puzzle471 2701).Wins := by no_win_search

/-- 电气长颈鹿：直接攻击给与伤害之后，对方的诱发效果（巨大老鼠）、手卡的怪兽的效果（栗子球）、盖放的卡（炸裂装甲）都不能发动；
打怪兽给与的伤害不算 -/
theorem puzzle471_rules :
    let s := fun m o h t => State.setup { monsters := m }
      { monsters := o, hand := h, spellTraps := t, deck := [giantRat] };
    let b : List Action := [.toBattle, .pass, .pass];
    let hit := fun i j => [Action.attack i j, .pass, .pass, .pass, .pass];
    let gir := b ++ hit 0 none ++ [.trigger 0 none, .pass, .pass];
    let claw := clawReacher.toMonster;
    let vorse := vorseRaider.toMonster;
    let rat := giantRat.toMonster;
    let watt := wattgiraffe.toMonster;
    let float := [Action.trigger 0 none];
    let kuri := [Action.attack 1 none, .pass, .pass, .pass, .activate 0 none];
    let armor := [Action.attack 1 none, .pass, .activateSet 0 none];
    ((s [watt, vorse] [rat] [] []).run (b ++ hit 1 (some 0) ++ float)).isSome = true ∧
    ((s [watt, vorse] [rat] [] []).run (gir ++ hit 1 (some 0) ++ float)).isSome = false ∧
    ((s [watt, vorse] [] [kuriboh] []).run (b ++ kuri)).isSome = true ∧
    ((s [watt, vorse] [] [kuriboh] []).run (gir ++ kuri)).isSome = false ∧
    ((s [watt, vorse] [] [] [sakuretsuArmor.toSet]).run (b ++ armor)).isSome = true ∧
    ((s [watt, vorse] [] [] [sakuretsuArmor.toSet]).run (gir ++ armor)).isSome = false ∧
    ((s [watt, vorse] [claw] [] []).run (b ++ hit 0 (some 0) ++ [.trigger 0 none])).isSome = false := by
  decide +kernel

/-! ## 残局 472：宝石骑士·橙黄晶

自己场上有宝石骑士·小琉（攻 1200）和宝石骑士·红榴（攻 1900，炎族），手卡有融合，额外卡组有宝石骑士·橙黄晶（「宝石骑士」怪兽＋
炎族怪兽，攻 2200；进行战斗的场合，对方直到伤害步骤结束时不能把卡的效果发动）；对手场上有利爪杀手（攻 1000），盖放着炸裂装甲，手卡有
栗子球，基本分 1200。

融合召唤橙黄晶去打利爪杀手：炸裂装甲和栗子球都不能发动，正好 1200。不融合的话两次攻击各被挡住一次。 -/

def puzzle472 (lp : Nat) : State :=
  State.setup { monsters := [gemKnightLapis.toMonster, gemKnightGarnet.toMonster], hand := [polymerization],
                extra := [gemKnightCitrine] }
    { lp, monsters := [clawReacher.toMonster], hand := [kuriboh], spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle472_line :
    (puzzle472 1200).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [] [0, 1] false .main)),
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle472_wins : (puzzle472 1200).Wins := by win_search

theorem puzzle472_lp1201 : ¬ (puzzle472 1201).Wins := by no_win_search

/-- 宝石骑士·橙黄晶：只在自己战斗的时候限制（另一只怪兽的攻击、之后的攻击都不管），效果被禁忌的圣杯无效的话没有限制。永火兽
（没有手卡、攻击的场合，对方不能发动魔法·陷阱卡）：有手卡的话不限制，手卡的怪兽的效果（栗子球）照样能发动 -/
theorem puzzle472_rules :
    let s := fun m h oh t => State.setup { monsters := m, hand := h } { hand := oh, spellTraps := t };
    let b : List Action := [.toBattle, .pass, .pass];
    let hit := fun i => [Action.attack i none, .pass, .pass, .pass, .pass];
    let armor := fun i => [Action.attack i none, .pass, .activateSet 0 none];
    let kuri := [Action.attack 0 none, .pass, .pass, .pass, .activate 0 none];
    let claw := clawReacher.toMonster;
    let cit := gemKnightCitrine.toMonster;
    let beast := infernityBeast.toMonster;
    let sak := sakuretsuArmor.toSet;
    ((s [cit, claw] [] [] [sak]).run (b ++ armor 0)).isSome = false ∧
    ((s [cit, claw] [] [] [sak]).run (b ++ armor 1)).isSome = true ∧
    ((s [cit, claw] [] [] [sak]).run (b ++ hit 0 ++ armor 1)).isSome = true ∧
    ((s [cit] [] [kuriboh] []).run (b ++ kuri)).isSome = false ∧
    ((s [cit] [] [] [forbiddenChalice.toSet, sak]).run
      ([.toBattle, .pass, .activateSet 0 (some (.monster .mine 0)), .pass, .pass] ++ armor 0)).isSome = true ∧
    ((s [beast] [] [] [sak]).run (b ++ armor 0)).isSome = false ∧
    ((s [beast] [claw.toCard] [] [sak]).run (b ++ armor 0)).isSome = true ∧
    ((s [beast] [] [kuriboh] []).run (b ++ kuri)).isSome = true := by decide +kernel

/-! ## 残局 473：幻层守护者 阿玛迪斯

自己场上有银河海蛇（2 星调整，攻 1000）、利爪杀手（3 星，攻 1000）和血腥魔兽人（攻 1900），额外卡组有幻层守护者 阿玛迪斯（5 星同调，
攻 2300；进行战斗的场合，对方直到伤害步骤结束时不能把卡的效果发动）；对手场上有巨大老鼠（攻 1400），卡组里还有 2 只，基本分 2800。

同调召唤阿玛迪斯，它打巨大老鼠 900，巨大老鼠的效果发动不了；血腥魔兽人直接攻击 1900，正好 2800。 -/

def puzzle473 (lp : Nat) : State :=
  State.setup { monsters := [galaxySerpent.toMonster, clawReacher.toMonster, vorseRaider.toMonster],
                extra := [armadesKeeperOfBoundaries] }
    { lp, monsters := [giantRat.toMonster], deck := [giantRat, giantRat] }

theorem puzzle473_line :
    (puzzle473 2800).isLethal [.extraSummon 0 [0, 1] false .main, .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle473_wins : (puzzle473 2800).Wins := by win_search

theorem puzzle473_lp2801 : ¬ (puzzle473 2801).Wins := by no_win_search

/-- 幻层守护者 阿玛迪斯：它战斗破坏的巨大老鼠不能发动效果，它直接攻击时速攻稻草人不能发动。暗黑之侵略者（对方不能发动速攻魔法卡）：
陷阱卡不受限制，里侧表示的时候没有限制。机械猎犬（自己没有手卡的话对方不能发动魔法卡） -/
theorem puzzle473_rules :
    let s := fun m h o oh t => State.setup { monsters := m, hand := h }
      { monsters := o, hand := oh, spellTraps := t, deck := [giantRat] };
    let b : List Action := [.toBattle, .pass, .pass];
    let hit := fun i j => [Action.attack i j, .pass, .pass, .pass, .pass];
    let float := [Action.trigger 0 none];
    let crow := [Action.attack 0 none, .pass, .activate 0 none];
    let up := [Action.toBattle, .pass, .activateSet 0 (some (.monster .mine 0))];
    let vorse := vorseRaider.toMonster;
    let arm := armadesKeeperOfBoundaries.toMonster;
    let inv := invaderOfDarkness.toMonster;
    let dog := mechanicalHound.toMonster;
    let rat := [giantRat.toMonster];
    let rush := [rushRecklessly.toSet];
    let dev := [compulsoryEvacuationDevice.toSet];
    ((s [arm, vorse] [] rat [] []).run (b ++ hit 0 (some 0) ++ float)).isSome = false ∧
    ((s [arm, vorse] [] rat [] []).run (b ++ hit 1 (some 0) ++ float)).isSome = true ∧
    ((s [arm] [] [] [swiftScarecrow] []).run (b ++ crow)).isSome = false ∧
    ((s [vorse] [] [] [swiftScarecrow] []).run (b ++ crow)).isSome = true ∧
    ((s [inv] [] [] [] rush).run up).isSome = false ∧
    ((s [inv] [] [] [] dev).run up).isSome = true ∧
    ((s [vorse, invaderOfDarkness.toMonster .faceDown] [] [] [] rush).run up).isSome = true ∧
    ((s [dog] [] [] [] rush).run up).isSome = false ∧
    ((s [dog] [vorseRaider] [] [] rush).run up).isSome = true ∧
    ((s [dog] [] [] [] dev).run up).isSome = true := by decide +kernel

/-! ## 残局 474：雪暴公主

自己场上有古代魔导士（魔法师族，攻 1000）和双生精灵（魔法师族，攻 1900），手卡有雪暴公主（8 星，攻 2800；可以把 1 只魔法师族怪兽
解放作上级召唤，召唤成功的回合对方不能发动魔法·陷阱卡）；对手场上有利爪杀手（攻 1000），盖放着神圣防护罩 -反射镜力- 和强制脱出装置，
基本分 3700。

解放古代魔导士召唤雪暴公主，打利爪杀手 1800，双生精灵再直接攻击 1900，正好 3700，两张陷阱卡都发动不了。 -/

def puzzle474 (lp : Nat) : State :=
  State.setup { monsters := [ancientSorcerer.toMonster, geminiElf.toMonster], hand := [blizzardPrincess] }
    { lp, monsters := [clawReacher.toMonster], spellTraps := [mirrorForce.toSet, compulsoryEvacuationDevice.toSet] }

theorem puzzle474_line :
    (puzzle474 3700).isLethal [.summon 0 [0], .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle474_wins : (puzzle474 3700).Wins := by win_search

theorem puzzle474_lp3701 : ¬ (puzzle474 3701).Wins := by no_win_search

/-- 雪暴公主：召唤成功时激流葬就已经不能发动，手卡的栗子球可以；召唤被神之宣告无效的话没有限制，特殊召唤（死者苏生）也没有。只解放 1 只
的话要是魔法师族怪兽 -/
theorem puzzle474_rules :
    let s := fun h g m oh t => State.setup { monsters := m, hand := h, grave := g } { hand := oh, spellTraps := t };
    let gem := geminiElf.toMonster;
    let vorse := vorseRaider.toMonster;
    let ice := blizzardPrincess;
    let up := [Action.toBattle, .pass, .activateSet 0 (some (.monster .mine 0))];
    let kuri := [Action.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .activate 0 none];
    let dev := compulsoryEvacuationDevice.toSet;
    ((s [ice] [] [gem] [] [torrentialTribute.toSet]).run [.summon 0 [0], .pass, .activateSet 0 none]).isSome = false ∧
    ((s [clawReacher] [] [gem] [] [torrentialTribute.toSet]).run
      [.summon 0 [], .pass, .activateSet 0 none]).isSome = true ∧
    ((s [ice] [] [vorse] [] []).run [.summon 0 [0]]).isSome = false ∧
    ((s [ice] [] [gem] [] [dev]).run ([.summon 0 [0], .pass, .pass] ++ up)).isSome = false ∧
    ((s [ice] [] [gem] [kuriboh] []).run ([.summon 0 [0], .pass, .pass] ++ kuri)).isSome = true ∧
    ((s [ice] [] [vorse, gem] [] [solemnJudgment.toSet, dev]).run
      ([.summon 0 [1], .activateSet 0 none, .pass, .pass] ++ up)).isSome = true ∧
    ((s [monsterReborn] [ice] [] [] [dev]).run
      ([.activate 0 (some (.grave .mine 0 .main)), .pass, .pass] ++ up)).isSome = true := by decide +kernel

/-! ## 残局 475：躲避龙

手卡有躲避龙（攻 1900；召唤不会被无效，召唤成功的回合对方不能发动反击陷阱卡）和死者苏生，墓地有青眼白龙（攻 3000），卡组有 1 张卡；
对手场上没有怪兽，盖放着反冲（怪兽召唤时把召唤无效，回到手卡）和魔宫的贿赂（魔法·陷阱卡发动时把发动无效并破坏），基本分 4900。

先召唤躲避龙：反冲不能无效它的召唤，之后反击陷阱卡都不能发动，死者苏生安全地把青眼白龙特殊召唤，1900 + 3000 = 4900。先发动死者苏生
的话会被魔宫的贿赂无效。 -/

def puzzle475 (lp : Nat) : State :=
  State.setup { hand := [dodgerDragon, monsterReborn], grave := [blueEyesWhiteDragon], deck := [clawReacher] }
    { lp, spellTraps := [forcedBack.toSet, darkBribe.toSet] }

theorem puzzle475_line :
    (puzzle475 4900).isLethal [.summon 0 [], .pass, .pass, .activate 0 (some (.grave .mine 0 .main)), .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide

theorem puzzle475_wins : (puzzle475 4900).Wins := by win_search

theorem puzzle475_lp4901 : ¬ (puzzle475 4901).Wins := by no_win_search

/-- 躲避龙：反冲不能无效它的召唤，攻击无力化（反击陷阱卡）这回合不能发动；落穴、炸裂装甲不是反击陷阱卡，可以发动 -/
theorem puzzle475_rules :
    let s := fun h t => State.setup { hand := h } { spellTraps := t };
    let hit := [Action.pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none];
    ((s [dodgerDragon] [forcedBack.toSet]).run [.summon 0 [], .activateSet 0 none]).isSome = false ∧
    ((s [vorseRaider] [forcedBack.toSet]).run [.summon 0 [], .activateSet 0 none]).isSome = true ∧
    ((s [dodgerDragon] [trapHole.toSet]).run [.summon 0 [], .pass, .activateSet 0 none]).isSome = true ∧
    ((s [dodgerDragon] [negateAttack.toSet]).run ([.summon 0 []] ++ hit)).isSome = false ∧
    ((s [vorseRaider] [negateAttack.toSet]).run ([.summon 0 []] ++ hit)).isSome = true ∧
    ((s [dodgerDragon] [sakuretsuArmor.toSet]).run ([.summon 0 []] ++ hit)).isSome = true := by decide +kernel

end YuGiOh.Puzzles
