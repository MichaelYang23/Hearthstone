import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 226～250

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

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

theorem puzzle226_wins : (puzzle226 2300).Wins := by win_search

theorem puzzle226_lp2301 : ¬ (puzzle226 2301).Wins := by no_win_search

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

theorem puzzle227_wins : (puzzle227 4100).Wins := by win_search

theorem puzzle227_lp4101 : ¬ (puzzle227 4101).Wins := by no_win_search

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

theorem puzzle228_wins : (puzzle228 4400).Wins := by win_search

theorem puzzle228_lp4401 : ¬ (puzzle228 4401).Wins := by no_win_search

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

theorem puzzle229_wins : (puzzle229 3400).Wins := by win_search

theorem puzzle229_lp3401 : ¬ (puzzle229 3401).Wins := by no_win_search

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

theorem puzzle230_wins : (puzzle230 3000).Wins := by win_search

theorem puzzle230_lp3001 : ¬ (puzzle230 3001).Wins := by no_win_search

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

theorem puzzle231_wins : (puzzle231 3000).Wins := by win_search

theorem puzzle231_lp3001 : ¬ (puzzle231 3001).Wins := by no_win_search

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

theorem puzzle232_wins : (puzzle232 5500).Wins := by win_search

theorem puzzle232_lp5501 : ¬ (puzzle232 5501).Wins := by no_win_search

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

theorem puzzle233_wins : (puzzle233 5500).Wins := by win_search

theorem puzzle233_lp5501 : ¬ (puzzle233 5501).Wins := by no_win_search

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

theorem puzzle234_wins : (puzzle234 1300).Wins := by win_search

theorem puzzle234_lp1301 : ¬ (puzzle234 1301).Wins := by no_win_search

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

theorem puzzle235_wins : (puzzle235 3000).Wins := by win_search

theorem puzzle235_lp3001 : ¬ (puzzle235 3001).Wins := by no_win_search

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

theorem puzzle236_wins : (puzzle236 4400).Wins := by win_search

theorem puzzle236_lp4401 : ¬ (puzzle236 4401).Wins := by no_win_search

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

theorem puzzle237_wins : (puzzle237 3750).Wins := by win_search

theorem puzzle237_lp3751 : ¬ (puzzle237 3751).Wins := by no_win_search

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

theorem puzzle238_wins : (puzzle238 3300).Wins := by win_search

theorem puzzle238_lp3301 : ¬ (puzzle238 3301).Wins := by no_win_search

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

theorem puzzle239_wins : (puzzle239 2000).Wins := by win_search

theorem puzzle239_lp2001 : ¬ (puzzle239 2001).Wins := by no_win_search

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

theorem puzzle240_wins : (puzzle240 2500).Wins := by win_search

theorem puzzle240_lp2501 : ¬ (puzzle240 2501).Wins := by no_win_search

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

theorem puzzle241_wins : (puzzle241 1500).Wins := by win_search

theorem puzzle241_lp1501 : ¬ (puzzle241 1501).Wins := by no_win_search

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

theorem puzzle242_wins : (puzzle242 4800).Wins := by win_search

theorem puzzle242_lp4801 : ¬ (puzzle242 4801).Wins := by no_win_search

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

theorem puzzle243_wins : (puzzle243 2000).Wins := by win_search

theorem puzzle243_lp2001 : ¬ (puzzle243 2001).Wins := by no_win_search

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

theorem puzzle244_wins : (puzzle244 2000).Wins := by win_search

theorem puzzle244_lp2001 : ¬ (puzzle244 2001).Wins := by no_win_search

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

theorem puzzle245_wins : (puzzle245 2600).Wins := by win_search

theorem puzzle245_lp2601 : ¬ (puzzle245 2601).Wins := by no_win_search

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

theorem puzzle246_wins : (puzzle246 4600).Wins := by win_search

theorem puzzle246_lp4601 : ¬ (puzzle246 4601).Wins := by no_win_search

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

theorem puzzle247_wins : (puzzle247 2500).Wins := by win_search

theorem puzzle247_lp2501 : ¬ (puzzle247 2501).Wins := by no_win_search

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

theorem puzzle248_wins : (puzzle248 4600).Wins := by win_search

theorem puzzle248_lp4601 : ¬ (puzzle248 4601).Wins := by no_win_search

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

theorem puzzle249_wins : (puzzle249 3400).Wins := by win_search

theorem puzzle249_lp3401 : ¬ (puzzle249 3401).Wins := by no_win_search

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

theorem puzzle250_wins : (puzzle250 900).Wins := by win_search

theorem puzzle250_lp901 : ¬ (puzzle250 901).Wins := by no_win_search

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

end YuGiOh.Puzzles
