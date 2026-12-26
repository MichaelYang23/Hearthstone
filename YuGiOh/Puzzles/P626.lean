import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 626～650

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 626：冥界浊龙 龙叹

自己场上有暗黑共鸣者（暗属性，3 星调整）和圣夜龙（龙族，7 星），手卡有巨斧袭击者（攻 1700），额外卡组有冥界浊龙 龙叹（攻 4000，
战斗破坏对方怪兽送去墓地时只再 1 次可以继续向对方怪兽攻击）；对手场上有冰（攻 800）和杀人小丑僵尸（攻 1350），基本分 7550。

冥界浊龙 龙叹把两只怪兽都破坏（3200、2650），巨斧袭击者直接攻击。它继续攻击只能向怪兽，所以要先让它攻击完。 -/

def puzzle626 (lp : Nat) : State :=
  State.setup { monsters := [darkResonator.toMonster, seiyaryu.toMonster], hand := [axeRaider],
                extra := [dragocytosCorruptedNethersoulDragon] }
    { lp, monsters := [hyo.toMonster, clownZombie.toMonster] }

theorem puzzle626_line :
    (puzzle626 7550).isLethal [.summon 0 [], .pass, .pass, .extraSummon 0 [0, 1] false, .pass, .pass, .toBattle,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle626_wins : (puzzle626 7550).Wins := by win_search

theorem puzzle626_lp7551 : ¬ (puzzle626 7551).Wins := by no_win_search

/-- **冥界浊龙 龙叹**：只能继续向怪兽攻击，所以对方场上没有别的怪兽的话不能发动；处理以后剩下的怪兽被雷破破坏了，它也不能直接攻击（别的怪兽可以） -/
theorem puzzle626_rules :
    let s := fun (ms : List Monster) => State.setup
      { monsters := [dragocytosCorruptedNethersoulDragon.toMonster, axeRaider.toMonster], hand := [hyo],
        spellTraps := [raigekiBreak.toSet] } { monsters := ms };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    let again := [Action.trigger 0 none, .pass, .pass];
    let a := s [hyo.toMonster, geminiElf.toMonster];
    let blast := [Action.activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass];
    [see a (go 0 (some 0) ++ again ++ go 0 (some 0) ++ go 1 none),
      see a (go 0 (some 0) ++ again ++ blast ++ go 0 none),
      see a (go 0 (some 0) ++ again ++ blast ++ go 1 none),
      see (s [hyo.toMonster]) (go 0 (some 0) ++ [.trigger 0 none]),
      see (s [hyo.toMonster]) (go 0 (some 0) ++ go 1 none),
      see (s [hyo.toMonster]) (go 0 none), see (s []) (go 0 none ++ go 1 none)] =
    [some ([8000, 1000], [["冥界浊龙 龙叹", "巨斧袭击者"], []]), none, some ([8000, 3100], [["冥界浊龙 龙叹", "巨斧袭击者"], []]),
      none, some ([8000, 3100], [["冥界浊龙 龙叹", "巨斧袭击者"], []]), none, some ([8000, 2300], [["冥界浊龙 龙叹", "巨斧袭击者"],
      []])] := by decide +kernel

/-- 冥界浊龙 龙叹的同调召唤要暗属性调整和龙族怪兽 1 只 -/
theorem puzzle626_synchro_rules :
    let s := fun (a b : Card) => State.setup
      { monsters := [a.toMonster, b.toMonster], extra := [dragocytosCorruptedNethersoulDragon] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (x : State) l => (x.run l).map fun t => (t.me.monsters.map (·.name), t.me.grave.map (·.name));
    [see (s darkResonator seiyaryu) [.extraSummon 0 [0, 1] false, .pass, .pass],
      see (s tuneWarrior seiyaryu) [.extraSummon 0 [0, 1] false],
      see (s darkResonator darkMagician) [.extraSummon 0 [0, 1] false]] =
    [some (["冥界浊龙 龙叹"], ["暗黑共鸣者", "圣夜龙"]), none, none] := by decide +kernel

/-! ## 残局 627：机甲忍者 刃心

自己场上有巨斧袭击者，手卡有战士 戴·格雷法（都是战士族 4 星），额外卡组有机甲忍者 刃心（攻 2200，取除 1 个超量素材，
自己场上 1 只「忍者」怪兽这个回合可以作 2 次攻击）和宝石骑士·珍珠（攻 2600）；对手场上有冰（攻 800），基本分 3600。

机甲忍者 刃心自己也是「忍者」怪兽，以自己为对象：破坏冰（1400）之后直接攻击（2200）。攻击力高的宝石骑士·珍珠只能攻击 1 次。 -/

def puzzle627 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster], hand := [warriorDaiGrepher],
                extra := [bladeArmorNinja, gemKnightPearl] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle627_line :
    (puzzle627 3600).isLethal [.summon 0 [], .pass, .pass, .extraSummon 0 [0, 1] false, .pass, .pass,
      .ignite 0 [0] (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle627_wins : (puzzle627 3600).Wins := by win_search

theorem puzzle627_lp3601 : ¬ (puzzle627 3601).Wins := by no_win_search

/-- **这个回合可以作 2 次攻击**（取除 1 个超量素材，1 回合 1 次）：机甲忍者 刃心以「忍者」怪兽为对象（自己也可以），大薰风凤凰以风属性怪兽，
管魔人 迷迷旋律以「魔人」超量怪兽，鲨鱼要塞以任何怪兽为对象。没有第 3 次。对方场上有鲨鱼要塞的话不能攻击别的怪兽 -/
theorem puzzle627_rules :
    let s := fun (x : Monster) (b : Card) (o : List Monster) => State.setup
      { monsters := [{ x with xyzMats := [(axeRaider, false), (axeRaider, false)] }, b.toMonster] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (x : State) l => (x.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    let bp := [Action.toBattle, .pass, .pass];
    let up := fun (i : Nat) => [Action.ignite 0 [0] (some (.monster .mine i)), .pass, .pass];
    let n := bladeArmorNinja.toMonster;
    let f := sharkFortress.toMonster;
    [see (s n flameArmorNinja []) (up 1 ++ bp ++ go 1 none ++ go 1 none ++ go 0 none),
      see (s n flameArmorNinja []) (up 1 ++ bp ++ go 0 none ++ go 0 none),
      see (s n axeRaider []) (up 1), see (s n axeRaider []) (up 0 ++ bp ++ go 0 none ++ go 0 none),
      see (s n flameArmorNinja []) (up 0 ++ up 1),
      see (s daigustoPhoenix.toMonster lusterDragon []) (up 1 ++ bp ++ go 1 none ++ go 1 none),
      see (s melomelodyTheBrassDjinn.toMonster axeRaider []) (up 1),
      see (s melomelodyTheBrassDjinn.toMonster axeRaider []) (up 0 ++ bp ++ go 0 none ++ go 0 none),
      see (s f axeRaider []) (up 1 ++ bp ++ go 1 none ++ go 1 none),
      see (s f axeRaider []) (up 1 ++ bp ++ go 1 none ++ go 1 none ++ go 1 none),
      see (s n geminiElf [hyo.toMonster, f]) (bp ++ go 0 (some 0)),
      see (s n geminiElf [hyo.toMonster, sharkFortress.toMonster .defense]) (bp ++ go 1 (some 1))] =
    [some ([8000, 2400], [["机甲忍者 刃心", "机甲忍者 火"], []]), none, none, some ([8000, 3600], [["机甲忍者 刃心", "巨斧袭击者"],
      []]), none, some ([8000, 4200], [["大薰风凤凰", "蓝宝石龙"], []]), none, some ([8000, 5200], [["管魔人 迷迷旋律",
      "巨斧袭击者"], []]), some ([8000, 4600], [["鲨鱼要塞", "巨斧袭击者"], []]), none, none, some ([8000, 8000], [["机甲忍者 刃心",
      "双生精灵"], ["冰"]])] := by decide +kernel

/-- **武神器-八握**：主要阶段 1 从手卡送去墓地，自己场上 1 只「武神」怪兽可以作 2 次攻击，别的怪兽不能攻击。不能以别的怪兽为对象，主要阶段 2 不能发动。
结果的第二个部分是自己的怪兽和墓地 -/
theorem puzzle627_swallow_rules :
    let s := fun (b : Card) => State.setup
      { monsters := [b.toMonster, axeRaider.toMonster], hand := [bujingiSwallow] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (x : State) l => (x.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.monsters.map (·.name), t.me.grave.map (·.name)]);
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    let up := [Action.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass];
    [see (s bujingiWolf) (up ++ go 0 none ++ go 0 none), see (s bujingiWolf) (up ++ go 0 none ++ go 1 none),
      see (s bujingiWolf) [.activate 0 (some (.monster .mine 1))],
      see (s bujingiWolf) [.toBattle, .pass, .pass, .toMain2, .activate 0 (some (.monster .mine 0))],
      see (s bujingiWolf) ([.toBattle, .pass, .pass] ++ go 0 none ++ go 1 none)] =
    [some ([8000, 5800], [["武神器-足", "巨斧袭击者"], ["武神器-八握"]]), none, none, none, some ([8000, 5200], [["武神器-足",
      "巨斧袭击者"], []])] := by decide +kernel

/-- **同 1 次的战斗阶段中可以作 2 次攻击**的怪兽：命运英雄 双身人；宝石骑士·黄玉每次战斗破坏怪兽都给与那只怪兽的原本攻击力数值的伤害（里侧守备表示的也是）。
宝石骑士·蓝玉攻击过的话战斗阶段结束时变成守备表示，从场上送去墓地的场合让对方场上 1 张卡回到手卡。结果的怪兽是（卡名，是不是攻击表示） -/
theorem puzzle627_twice_rules :
    let s := fun (a : Card) (ms : List Monster) => State.setup { monsters := [a.toMonster] }
      { monsters := ms, spellTraps := [mirrorForce.toSet] };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .attack));
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    let burn := [Action.trigger 0 none, .pass, .pass];
    let a := s gemKnightTopaz [hyo.toMonster, axeRaider.toMonster];
    let b := s gemKnightAquamarine [hyo.toMonster, axeRaider.toMonster];
    let dude := s destinyHERODoubleDude [];
    [see dude (go 0 none ++ go 0 none), see dude (go 0 none ++ go 0 none ++ go 0 none),
      see a (go 0 (some 0) ++ burn ++ go 0 (some 0) ++ burn),
      see (s gemKnightTopaz [hyo.toMonster .faceDown]) (go 0 (some 0) ++ burn ++ go 0 none),
      see b (go 0 (some 0) ++ [.toMain2]), see b (go 0 (some 0)),
      see b ([.attack 0 (some 0), .pass, .activateSet 0 none, .pass, .pass, .trigger 0 (some (.monster .opp 1)), .pass,
        .pass])] =
    [some ([8000, 6000], [[("命运英雄 双身人", true)], []]), none, some ([8000, 4400], [[("宝石骑士·黄玉", true)], []]),
      some ([8000, 5400], [[("宝石骑士·黄玉", true)], []]), some ([8000, 7400], [[("宝石骑士·蓝玉", false)], [("巨斧袭击者",
      true)]]), some ([8000, 7400], [[("宝石骑士·蓝玉", true)], [("巨斧袭击者", true)]]), some ([8000, 8000], [[], [("冰",
      true)]])] := by decide +kernel

/-! ## 残局 628：古代的机械混沌巨人

自己场上有古代的机械混沌巨人（攻 4500，不受魔法·陷阱卡的效果影响，对方在战斗阶段中不能把怪兽的效果发动；可以向对方怪兽全部各作 1 次攻击，
有贯穿伤害）和巨斧袭击者（攻 1700），手卡有双生精灵（攻 1900）；对手场上有守备表示的巨大老鼠（守 1450）和圣精灵（守 2000），
盖放着炸裂装甲，手卡有栗子球，卡组有巨大老鼠和巨斧袭击者，基本分 7250。

混沌巨人破坏巨大老鼠（3050）和圣精灵（2500）：巨大老鼠的效果、栗子球都不能发动，炸裂装甲也破坏不了它。
炸裂装甲只能破坏后面直接攻击的一只，所以还要召唤双生精灵，剩下的一只至少有 1700。 -/

def puzzle628 (lp : Nat) : State :=
  State.setup { monsters := [chaosAncientGearGiant.toMonster, axeRaider.toMonster], hand := [geminiElf] }
    { lp, monsters := [giantRat.toMonster .defense, mysticalElf.toMonster .defense],
      spellTraps := [sakuretsuArmor.toSet], hand := [kuriboh], deck := [giantRat, giantRat, axeRaider] }

theorem puzzle628_line :
    (puzzle628 7250).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .pass, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle628_wins : (puzzle628 7250).Wins := by win_search

theorem puzzle628_lp7251 : ¬ (puzzle628 7251).Wins := by no_win_search

/-- **古代的机械混沌巨人**：对方在战斗阶段中不能把怪兽的效果发动，手卡的栗子球（古代的机械巨人只不让魔法·陷阱卡发动）、被破坏的巨大老鼠都不行；
不受陷阱卡的效果影响，炸裂装甲破坏不了它 -/
theorem puzzle628_rules :
    let s := fun (a : Card) => State.setup
      { monsters := [a.toMonster, axeRaider.toMonster], hand := [geminiElf] }
      { monsters := [giantRat.toMonster, giantSoldierOfStone.toMonster .defense], hand := [kuriboh, dDCrow],
        spellTraps := [sakuretsuArmor.toSet], deck := [giantRat] };
    let see := fun (x : State) l => (x.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.monsters.map (·.name), t.opp.monsters.map (·.name), t.opp.hand.map (·.name)]);
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    let bp := [Action.toBattle, .pass, .pass];
    let k := [Action.attack 0 (some 0), .pass, .pass, .pass, .activate 0 none, .pass, .pass];
    let a := s chaosAncientGearGiant;
    let b := s ancientGearGolem;
    [see a (bp ++ go 0 (some 0) ++ [.pass, .pass, .pass] ++ go 0 (some 0) ++ go 1 none),
      see a (bp ++ k), see b (bp ++ k),
      see a (bp ++ go 1 (some 0) ++ [.trigger 0 none]),
      see (s blueEyesWhiteDragon)
        (bp ++ go 1 (some 0) ++ [.trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]),
      see a (bp ++ [.attack 0 (some 0), .pass, .activateSet 0 none, .pass, .pass, .pass, .pass]),
      see (s blueEyesWhiteDragon) (bp ++ [.attack 0 (some 0), .pass, .activateSet 0 none, .pass, .pass])] =
    [some ([8000, 700], [["古代的机械混沌巨人", "巨斧袭击者"], [], ["栗子球", "D.D.乌鸦"]]), none, some ([8000, 8000], [["古代的机械巨人",
      "巨斧袭击者"], ["岩石巨兵"], ["D.D.乌鸦"]]), none, some ([8000, 7700], [["青眼白龙", "巨斧袭击者"], ["岩石巨兵", "巨大老鼠"], ["栗子球",
      "D.D.乌鸦"]]), some ([8000, 4900], [["古代的机械混沌巨人", "巨斧袭击者"], ["岩石巨兵"], ["栗子球", "D.D.乌鸦"]]), some ([8000,
      8000], [["巨斧袭击者"], ["巨大老鼠", "岩石巨兵"], ["栗子球", "D.D.乌鸦"]])] := by decide +kernel

/-- 古代的机械混沌巨人在主要阶段不妨碍对方：D.D.乌鸦可以在主要阶段发动，战斗阶段开始时、攻击宣言时不行。
结果是自己的怪兽、墓地、除外的卡，对方的手卡 -/
theorem puzzle628_main_rules :
    let s := fun (a : Card) => State.setup
      { monsters := [a.toMonster], hand := [monsterReborn], grave := [geminiElf] }
      { hand := [dDCrow], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (x : State) l => (x.run l).map fun t =>
      ([t.me.monsters.map (·.name), t.me.grave.map (·.name), t.me.banished.map (·.name), t.opp.hand.map (·.name)]);
    let a := s chaosAncientGearGiant;
    let crow := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    [see a ([.activate 0 (some (.grave .mine 0))] ++ crow), see a ([.toBattle, .pass] ++ crow),
      see a ([.toBattle, .pass, .pass, .attack 0 none, .pass] ++ crow),
      see (s blueEyesWhiteDragon) ([.toBattle, .pass, .pass, .attack 0 none, .pass] ++ crow)] =
    [some [["古代的机械混沌巨人"], ["死者苏生"], ["双生精灵"], []], none, none, some [["青眼白龙"], [], ["双生精灵"], []]] := by decide +kernel

/-! ## 残局 629：三子太阳 赫利俄斯

自己场上有双子太阳 赫利俄斯（攻击力是除外的怪兽数量 × 200），手卡有三子太阳 赫利俄斯（解放双子太阳 赫利俄斯特殊召唤，攻击力是除外的怪兽数量 × 300；
对方场上有怪兽存在的场合可以作 2 次攻击）、巨斧袭击者（攻 1700）和掘墓的食尸鬼（把对方墓地最多 2 只怪兽除外），自己除外了 3 只怪兽；
对手墓地有 2 只怪兽，场上有杀人小丑僵尸（攻 1350）和埴轮（攻 500），基本分 2850。

除外对手墓地的 2 只，三子太阳 赫利俄斯的攻击力是 1500：破坏杀人小丑僵尸的时候埴轮还在，所以可以攻击第二次，最后巨斧袭击者直接攻击。 -/

def puzzle629 (lp : Nat) : State :=
  State.setup { monsters := [heliosDuoMegistus.toMonster], hand := [heliosTriceMegistus, axeRaider, gravediggerGhoul],
                banished := [wolf, hyo, geminiElf] }
    { lp, grave := [axeRaider, hyo], monsters := [clownZombie.toMonster, haniwa.toMonster] }

theorem puzzle629_line :
    (puzzle629 2850).isLethal [.activate 2 (some (.graves [] [0, 1])), .pass, .pass, .summon 1 [], .pass, .pass,
      .proc 0 false [0], .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle629_wins : (puzzle629 2850).Wins := by win_search

theorem puzzle629_lp2851 : ¬ (puzzle629 2851).Wins := by no_win_search

/-- **三子太阳 赫利俄斯**：只能解放双子太阳 赫利俄斯特殊召唤；攻击力·守备力是双方除外的怪兽数量 × 300（魔法卡不算）。
对方场上有怪兽的时候可以攻击第 2 次：对方的怪兽都破坏了的话不能再直接攻击。结果的第二个部分是自己怪兽的攻击力和守备力 -/
theorem puzzle629_rules :
    let s := fun (b : Card) (ms : List Monster) => State.setup
      { monsters := [b.toMonster], hand := [heliosTriceMegistus], banished := [hyo, haniwa, mysticalSpaceTyphoon] }
      { banished := [geminiElf, axeRaider, wolf], monsters := ms, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (x : State) l => (x.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.atksOf .mine, t.defsOf .mine], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    let a := s heliosTriceMegistus;
    let bp := [Action.toBattle, .pass, .pass];
    [see (s heliosDuoMegistus []) [], see (s heliosDuoMegistus []) [.proc 0 false [0], .pass, .pass],
      see (s heliosThePrimordialSun []) [.proc 0 false [0]],
      see (a [hyo.toMonster, haniwa.toMonster]) (bp ++ go 0 (some 0) ++ go 0 (some 0)),
      see (a [hyo.toMonster, haniwa.toMonster, solitude.toMonster])
        (bp ++ go 0 (some 0) ++ go 0 (some 0) ++ go 0 (some 0)),
      see (a [hyo.toMonster]) (bp ++ go 0 (some 0) ++ go 0 none), see (a []) (bp ++ go 0 none ++ go 0 none)] =
    [some ([8000, 8000], [[1000], [1000]], [["双子太阳 赫利俄斯"], []]), some ([8000, 8000], [[1500], [1500]],
      [["三子太阳 赫利俄斯"], []]), none, some ([8000, 6300], [[1500], [1500]], [["三子太阳 赫利俄斯"], []]), none, none, none] := by
      decide +kernel

/-! ## 残局 630：世界末日

自己场上有巨斧袭击者（攻 1700），手卡有世界末日（等级合计正好是 8，仪式召唤破灭之女神 露茵或终焉之王 迪米斯）、破灭之女神 露茵
（攻 2300，战斗破坏对方怪兽时只再 1 次可以继续攻击）、终焉之王 迪米斯（8 星）、恶魔召唤（6 星）和杀人小丑僵尸（2 星，攻 1350）；
对手场上有冰（攻 800）和双生精灵（攻 1900），基本分 4950。

解放手卡的终焉之王 迪米斯来仪式召唤破灭之女神 露茵，这样杀人小丑僵尸留在手卡可以召唤。
巨斧袭击者破坏冰，破灭之女神 露茵破坏双生精灵之后直接攻击。 -/

def puzzle630 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster],
                hand := [endOfTheWorld, ruinQueenOfOblivion, demiseKingOfArmageddon, summonedSkull, clownZombie] }
    { lp, monsters := [hyo.toMonster, geminiElf.toMonster] }

theorem puzzle630_line :
    (puzzle630 4950).isLethal [.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [1] [] false)),
      .summon 1 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle630_wins : (puzzle630 4950).Wins := by win_search

theorem puzzle630_lp4951 : ¬ (puzzle630 4951).Wins := by no_win_search

/-- **世界末日**：等级合计正好是 8，仪式召唤破灭之女神 露茵或终焉之王 迪米斯，用手卡和场上的怪兽都可以；别的仪式怪兽不行，合计 9 也不行。
破灭之女神 露茵战斗破坏对方怪兽时可以继续攻击，不发动的话不行。结果的第二个部分是自己的怪兽、对方的怪兽、自己的墓地 -/
theorem puzzle630_rules :
    let s := State.setup
      { hand := [endOfTheWorld, ruinQueenOfOblivion, demiseKingOfArmageddon, crabTurtle, summonedSkull, clownZombie,
                 bigKoala],
        monsters := [changeSlime.toMonster] }
      { monsters := [hyo.toMonster, geminiElf.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun l => (s.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me.monsters.map (·.name), t.opp.monsters.map (·.name), t.me.grave.map (·.name)]);
    let go := fun (i : Nat) (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    let rite := fun (i : Nat) (h f : List Nat) =>
      [Action.activate 0 none, .pass, .pass, .choose (some (.ritual i h f false))];
    [see (rite 0 [3, 4] []), see (rite 1 [5] [0]), see (rite 2 [3, 4] []), see (rite 0 [4, 5] []),
      see (rite 1 [3, 4] [] ++ [.ignite 1 [] none, .pass, .pass]),
      see (rite 0 [3, 4] [] ++ [.toBattle, .pass, .pass] ++ go 1 (some 1) ++ [.trigger 0 none, .pass, .pass] ++
        go 1 (some 0)),
      see (rite 0 [3, 4] [] ++ [.toBattle, .pass, .pass] ++ go 1 (some 1) ++ [.pass, .pass, .pass] ++ go 1 (some 0))] =
    [some ([8000, 8000], [["变形史莱姆", "破灭之女神 露茵"], ["冰", "双生精灵"], ["恶魔召唤", "杀人小丑僵尸", "世界末日"]]), some ([8000,
      8000], [["终焉之王 迪米斯"], ["冰", "双生精灵"], ["巨大树熊", "变形史莱姆", "世界末日"]]), none, none, some ([6000, 8000],
      [["终焉之王 迪米斯"], [], ["恶魔召唤", "杀人小丑僵尸", "世界末日", "变形史莱姆"]]), some ([8000, 6100], [["变形史莱姆", "破灭之女神 露茵"], [],
      ["恶魔召唤", "杀人小丑僵尸", "世界末日"]]), none] := by decide +kernel

/-! ## 残局 631：正义盟军 遮光吸收兵

自己场上有正义盟军 遮光吸收兵（攻 1600，和光属性怪兽战斗的场合，那只怪兽的效果在伤害计算后无效化）和巨斧袭击者（攻 1700），
手卡有双生精灵（攻 1900）；对手场上有光辉天使（光属性，攻 1400，被战斗破坏送去墓地时从卡组特殊召唤）和冰（攻 800），基本分 3000。

遮光吸收兵去破坏光辉天使（200），它的效果发动了也不处理；巨斧袭击者破坏冰（900），双生精灵直接攻击。
换成没有这个效果的怪兽的话，最多只能赢 1600。 -/

def puzzle631 (lp : Nat) : State :=
  State.setup { monsters := [allyOfJusticeNullfier.toMonster, axeRaider.toMonster], hand := [geminiElf] }
    { lp, monsters := [shiningAngel.toMonster, hyo.toMonster], deck := [shiningAngel, shiningAngel, mysticalElf] }

theorem puzzle631_line :
    (puzzle631 3000).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass,
      .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle631_wins : (puzzle631 3000).Wins := by win_search

theorem puzzle631_lp3001 : ¬ (puzzle631 3001).Wins := by no_win_search

/-- **伤害计算后效果无效化**（正义盟军 遮光吸收兵）：和光属性的光辉天使战斗，发动之后光辉天使的效果无效，被破坏送去墓地时的效果能发动但是不处理
（没有要选的卡）；暗属性的杀人番茄照样。遮光吸收兵自己被刀锋骑士（光属性）破坏也能发动。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle631_rules :
    let s := fun (d : Card) (p : Position) => State.setup { monsters := [allyOfJusticeNullfier.toMonster] }
      { monsters := [d.toMonster p], deck := [d, d], grave := [mysticalSpaceTyphoon] };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.attack 0 (some 0), .pass, .pass, .pass, .pass];
    let tr := [Action.trigger 0 none, .pass, .pass];
    let ch := [Action.choose (some (.deck 0 false))];
    [see (s shiningAngel .attack) (go ++ tr ++ tr), see (s shiningAngel .attack) (go ++ tr ++ tr ++ ch),
      see (s mysticTomato .attack) (go ++ tr ++ ch), see (s bladeKnight .attack) (go ++ tr)] =
    [some ([8000, 7800], [["正义盟军 遮光吸收兵"], []]), none, some ([8000, 7800], [["正义盟军 遮光吸收兵"], ["杀人番茄"]]),
      some ([7600, 8000], [[], ["刀锋骑士"]])] := by decide +kernel

/-- 和反转效果的先后：遮光吸收兵、电气红松鼠的效果和反转效果在同一个时点，回合玩家的先进连锁，对手的后进、先处理，所以圣魔术师、食人虫的
效果照样处理，和巨斧袭击者去战斗一样 -/
theorem puzzle631_flip_rules :
    let s := fun (a d : Card) => State.setup { monsters := [a.toMonster] }
      { monsters := [d.toMonster .faceDown], grave := [mysticalSpaceTyphoon] };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me, t.opp].map fun p => p.monsters.map (·.name), t.opp.hand.map (·.name));
    let go := [Action.attack 0 (some 0), .pass, .pass, .pass, .pass];
    let tr := fun t => [Action.trigger 0 (some t), .pass, .pass];
    [see (s allyOfJusticeNullfier magicianOfFaith) (go ++ [.trigger 0 none] ++ tr (.grave .opp 0)),
      see (s axeRaider magicianOfFaith) (go ++ tr (.grave .opp 0)),
      see (s wattsquirrel manEaterBug) (go ++ [.trigger 0 none] ++ tr (.monster .mine 0)),
      see (s axeRaider manEaterBug) (go ++ tr (.monster .mine 0))] =
    [some ([["正义盟军 遮光吸收兵"], []], ["旋风"]), some ([["巨斧袭击者"], []], ["旋风"]), some ([[], []], []), some ([[], []],
      [])] := by decide +kernel

/-! ## 残局 632：入魔鬼火

自己场上有入魔鬼火（攻 450，和效果怪兽战斗的场合，那只怪兽的效果在伤害计算后无效化）和巨斧袭击者（攻 1700），手卡有双生精灵（攻 1900），
盖放着突进（这个回合攻击力上升 700）；对手场上有守备表示的棉花糖（守 500，不会被战斗破坏），基本分 2600。

入魔鬼火先攻击棉花糖：自己受到 50 伤害，棉花糖的效果无效，巨斧袭击者就能破坏它；用了突进的双生精灵直接攻击。 -/

def puzzle632 (lp : Nat) : State :=
  State.setup { monsters := [evilswarmObliviwisp.toMonster, axeRaider.toMonster], hand := [geminiElf],
                spellTraps := [rushRecklessly.toSet] }
    { lp, monsters := [marshmallon.toMonster .defense] }

theorem puzzle632_line :
    (puzzle632 2600).isLethal [.summon 0 [], .pass, .pass, .activateSet 0 (some (.monster .mine 2)) [], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass,
      .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle632_wins : (puzzle632 2600).Wins := by win_search

theorem puzzle632_lp2601 : ¬ (puzzle632 2601).Wins := by no_win_search

/-- **不管破坏不破坏**（入魔鬼火）：棉花糖没有被破坏，效果也无效，之后可以被战斗破坏；入魔鬼火自己被暗黑共鸣者破坏了也能发动，之后巨斧袭击者 1 次就能
破坏暗黑共鸣者（没有无效的话 1 回合 1 次不会被战斗破坏）。只对效果怪兽：和变形史莱姆、冰（通常怪兽）战斗不能发动 -/
theorem puzzle632_rules :
    let s := fun (d : Monster) => State.setup
      { monsters := [evilswarmObliviwisp.toMonster, axeRaider.toMonster] } { monsters := [d], deck := [troopDragon] };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun i => [Action.attack i (some 0), .pass, .pass, .pass, .pass];
    let tr := [Action.trigger 0 none, .pass, .pass];
    [see (s (marshmallon.toMonster .defense)) (go 0 ++ tr ++ go 1), see (s (marshmallon.toMonster .defense)) (go 1),
      see (s changeSlime.toMonster) (go 0), see (s changeSlime.toMonster) (go 0 ++ tr),
      see (s hyo.toMonster) (go 0), see (s darkResonator.toMonster) (go 1),
      see (s darkResonator.toMonster) (go 0 ++ tr ++ go 0)] =
    [some ([7950, 8000], [["入魔鬼火", "巨斧袭击者"], []]), some ([8000, 8000], [["入魔鬼火", "巨斧袭击者"], ["棉花糖"]]),
      some ([8000, 7950], [["入魔鬼火", "巨斧袭击者"], []]), none, some ([7650, 8000], [["巨斧袭击者"], ["冰"]]), some ([8000,
      7600], [["入魔鬼火", "巨斧袭击者"], ["暗黑共鸣者"]]), some ([7150, 7600], [["巨斧袭击者"], []])] := by decide +kernel

/-- 电气红松鼠：可以作 2 次攻击，和效果怪兽战斗的话在伤害计算后无效化（地狱治安警察叫不来别的怪兽） -/
theorem puzzle632_squirrel_rules :
    let s := State.setup { monsters := [wattsquirrel.toMonster] }
      { monsters := [stygianSecurity.toMonster], deck := [stygianSecurity] };
    let see := fun l => (s.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun i => [Action.attack 0 (some i), .pass, .pass, .pass, .pass];
    let tr := [Action.trigger 0 none, .pass, .pass];
    [see (go 0 ++ tr ++ tr ++ [.attack 0 none, .pass, .pass, .pass, .pass]),
      see (go 0 ++ tr ++ tr ++ [.choose (some (.deck 0 false))])] =
    [some ([8000, 6700], [["电气红松鼠"], []]), none] := by decide +kernel

/-! ## 残局 633：古代的机械兽

自己场上有杀人小丑僵尸（攻 1350）、巨斧袭击者（攻 1700）和双生精灵（攻 1900），手卡有古代的机械兽（攻 2000，战斗破坏的对方怪兽的效果无效化，
攻击的场合对方不能把魔法·陷阱卡发动）和恶魔召唤（攻 2500）；对手场上有巨大老鼠（攻 1400），盖放着炸裂装甲，基本分 2300。

解放杀人小丑僵尸召唤古代的机械兽，破坏巨大老鼠（600）：炸裂装甲不能发动，巨大老鼠也不能叫来别的怪兽。
剩下的两只直接攻击，炸裂装甲只能破坏一只，另一只至少有 1700。 -/

def puzzle633 (lp : Nat) : State :=
  State.setup { monsters := [clownZombie.toMonster, axeRaider.toMonster, geminiElf.toMonster],
                hand := [ancientGearBeast, summonedSkull] }
    { lp, monsters := [giantRat.toMonster], spellTraps := [sakuretsuArmor.toSet], deck := [giantRat, giantRat, hyo] }

theorem puzzle633_line :
    (puzzle633 2300).isLethal [.summon 0 [0], .pass, .pass, .toBattle, .pass, .pass, .attack 2 (some 0), .pass,
      .pass, .pass, .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle633_wins : (puzzle633 2300).Wins := by win_search

theorem puzzle633_lp2301 : ¬ (puzzle633 2301).Wins := by no_win_search

/-- **战斗破坏的对方怪兽的效果无效化**（古代的机械兽）：巨大老鼠的效果发动了也不处理，食人虫的反转效果也不处理；攻击的场合炸裂装甲不能发动 -/
theorem puzzle633_rules :
    let s := fun (st : List Card) (d : List Monster) => State.setup
      { monsters := [axeRaider.toMonster], hand := [ancientGearBeast] }
      { monsters := d, spellTraps := st.map (·.toSet), deck := [giantRat, giantRat, hyo] };
    let see := fun (x : State) l => (x.run ([.summon 0 [0], .pass, .pass, .toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.attack 0 (some 0), .pass, .pass, .pass, .pass];
    let tr := [Action.trigger 0 none, .pass, .pass];
    [see (s [] [giantRat.toMonster]) (go ++ tr),
      see (s [sakuretsuArmor] [giantRat.toMonster]) (go ++ tr),
      see (s [sakuretsuArmor] [giantRat.toMonster]) [.attack 0 (some 0), .pass, .activateSet 0 none],
      see (s [] [manEaterBug.toMonster .faceDown]) (go ++ [.trigger 0 (some (.monster .mine 0)), .pass, .pass])] =
    [some ([8000, 7400], [["古代的机械兽"], []]), some ([8000, 7400], [["古代的机械兽"], []]), none, some ([8000, 8000],
      [["古代的机械兽"], []])] := by decide +kernel

/-- 死者苏生：古代的机械兽、火焰食人魔、异虫战神不能特殊召唤，冥界的魔王 哈·迪斯不能从墓地特殊召唤，别的可以 -/
theorem puzzle633_reborn_rules :
    let s := fun (c : Card) => State.setup { hand := [monsterReborn], grave := [c] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (x : State) => (x.run [.activate 0 (some (.grave .mine 0)), .pass, .pass]).map fun t =>
      t.me.monsters.map (·.name);
    [ancientGearBeast, darkRulerHaDes, darkLuciusLV4, summonedSkull, flameOgre, ultimateObedientFiend, wormWarlord].map
        (fun c => see (s c)) =
    [none, none, some ["漆黑之魔王 LV4"], some ["恶魔召唤"], none, some ["绝对服从魔人"], none] := by decide +kernel

/-- 漆黑之魔王 LV4：破坏军队龙的话效果无效；和迅捷翻车鱼同归于尽的话，它自己也被战斗破坏了，迅捷翻车鱼的效果照样处理 -/
theorem puzzle633_lucius_rules :
    let s := fun (d : Card) (k : List Card) => State.setup { monsters := [darkLuciusLV4.toMonster] }
      { monsters := [d.toMonster], deck := k };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.attack 0 (some 0), .pass, .pass, .pass, .pass];
    let tr := [Action.trigger 0 none, .pass, .pass];
    let ch := [Action.choose (some (.deck 0 false))];
    let fish := [spaceMambo, nimbleSunfish, spaceMambo];
    [see (s troopDragon [troopDragon]) (go ++ tr), see (s nimbleSunfish fish) (go ++ tr ++ ch ++ ch)] =
    [some ([8000, 7700], [["漆黑之魔王 LV4"], []]), some ([8000, 8000], [[], ["迅捷翻车鱼"]])] := by decide +kernel

/-! ## 残局 634：刀锋骑士

自己手卡有刀锋骑士（攻 1600，手卡 1 张以下的话攻击力上升 400；自己场上没有别的怪兽的话，战斗破坏的反转怪兽的效果无效化）、
双生精灵、闪光之双剑-雷震（丢弃 1 张手卡装备，攻击力下降 500，可以作 2 次攻击）和冰，墓地有恶魔召唤（攻 2500），
盖放着活死人的呼声；对手场上有里侧守备表示的食人虫（守 600，反转：破坏 1 只怪兽），基本分 4000。

双剑给刀锋骑士（攻 1500），破坏食人虫的时候自己场上只有它，食人虫的效果无效。然后再用活死人的呼声把恶魔召唤特殊召唤，
两只直接攻击（1500、2500）。先特殊召唤恶魔召唤的话，食人虫的效果就处理了。 -/

def puzzle634 (lp : Nat) : State :=
  State.setup { hand := [bladeKnight, geminiElf, twinSwordsOfFlashingLightTryce, hyo], grave := [summonedSkull],
                spellTraps := [callOfTheHaunted.toSet] }
    { lp, monsters := [manEaterBug.toMonster .faceDown] }

theorem puzzle634_line :
    (puzzle634 4000).isLethal [.summon 0 [], .pass, .pass, .activate 1 (some (.monster .mine 0)) [0], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 (some (.monster .mine 0)), .pass, .pass, .activateSet 0 (some (.grave .mine 0)), .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle634_wins : (puzzle634 4000).Wins := by win_search

theorem puzzle634_lp4001 : ¬ (puzzle634 4001).Wins := by no_win_search

/-- 刀锋骑士：自己场上没有别的怪兽，战斗破坏的反转怪兽（食人虫）的效果才无效；巨大老鼠不是反转怪兽，照样。手卡 1 张的话攻击力上升 400，2 张就没有。
双头地狱犬：自己场上有别的恶魔族怪兽（灯之魔精）才无效 -/
theorem puzzle634_rules :
    let s := fun (ms h : List Card) (d : Monster) => State.setup { monsters := ms.map (·.toMonster), hand := h }
      { monsters := [d], deck := [giantRat, giantRat] };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.attack 0 (some 0), .pass, .pass, .pass, .pass];
    let bug := [Action.trigger 0 (some (.monster .mine 0)), .pass, .pass];
    let rat := [Action.trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))];
    let b := manEaterBug.toMonster .faceDown;
    [see (s [bladeKnight] [hyo] b) (go ++ bug), see (s [bladeKnight, axeRaider] [hyo] b) (go ++ bug),
      see (s [bladeKnight] [hyo] giantRat.toMonster) (go ++ rat),
      see (s [bladeKnight] [hyo, hyo] giantRat.toMonster) (go ++ rat),
      see (s [twinHeadedWolf, laJinnTheMysticalGenieOfTheLamp] [] b) (go ++ bug),
      see (s [twinHeadedWolf, axeRaider] [] b) (go ++ bug), see (s [twinHeadedWolf] [] b) (go ++ bug)] =
    [some ([8000, 8000], [["刀锋骑士"], []]), some ([8000, 8000], [["巨斧袭击者"], []]), some ([8000, 7400], [["刀锋骑士"],
      ["巨大老鼠"]]), some ([8000, 7800], [["刀锋骑士"], ["巨大老鼠"]]), some ([8000, 8000], [["双头地狱犬", "灯之魔精"], []]),
      some ([8000, 8000], [["巨斧袭击者"], []]), some ([8000, 8000], [[], []])] := by decide +kernel

/-! ## 残局 635：冥界的魔王 哈·迪斯

自己场上有杀人小丑僵尸（不死族，攻 1350）、灯之魔精和红色独眼巨人（都是恶魔族，攻 1800），手卡有冥界的魔王 哈·迪斯（攻 2450，
自己的恶魔族怪兽战斗破坏的怪兽的效果无效化）和恶魔召唤（攻 2500）；对手场上有巨大老鼠和杀人番茄（都是攻 1400，被战斗破坏送去墓地时
从卡组特殊召唤），基本分 3250。

解放杀人小丑僵尸召唤冥界的魔王 哈·迪斯：两只 1800 的恶魔族怪兽破坏巨大老鼠和杀人番茄（400、400），它们的效果都不处理，
冥界的魔王 哈·迪斯直接攻击。攻击力高 50 的恶魔召唤没有用。 -/

def puzzle635 (lp : Nat) : State :=
  State.setup { monsters := [clownZombie.toMonster, laJinnTheMysticalGenieOfTheLamp.toMonster, opticlops.toMonster],
                hand := [darkRulerHaDes, summonedSkull] }
    { lp, monsters := [giantRat.toMonster, mysticTomato.toMonster],
      deck := [giantRat, giantRat, mysticTomato, mysticTomato] }

theorem puzzle635_line :
    (puzzle635 3250).isLethal [.summon 0 [0], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .pass, .pass,
      .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle635_wins : (puzzle635 3250).Wins := by win_search

theorem puzzle635_lp3251 : ¬ (puzzle635 3251).Wins := by no_win_search

/-- 冥界的魔王 哈·迪斯：恶魔族的灯之魔精、它自己战斗破坏的怪兽效果无效，战士族的巨斧袭击者破坏的不无效；里侧表示的话没有这个效果 -/
theorem puzzle635_rules :
    let s := fun (k : Monster) (a d : Card) => State.setup { monsters := [a.toMonster, k] }
      { monsters := [d.toMonster], deck := [giantRat, giantRat, darkResonator] };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun i => [Action.attack i (some 0), .pass, .pass, .pass, .pass];
    let rat := [Action.trigger 0 none, .pass, .pass];
    let ch := [Action.choose (some (.deck 0 false))];
    let h := darkRulerHaDes.toMonster;
    [see (s h laJinnTheMysticalGenieOfTheLamp giantRat) (go 0 ++ rat), see (s h axeRaider giantRat) (go 0 ++ rat ++ ch),
      see (s h axeRaider giantRat) (go 1 ++ rat),
      see (s (darkRulerHaDes.toMonster .faceDown) laJinnTheMysticalGenieOfTheLamp giantRat) (go 0 ++ rat ++ ch),
      see (s h laJinnTheMysticalGenieOfTheLamp mysticTomato) (go 0 ++ rat)] =
    [some ([8000, 7600], [["灯之魔精", "冥界的魔王 哈·迪斯"], []]), some ([8000, 7700], [["巨斧袭击者", "冥界的魔王 哈·迪斯"],
      ["巨大老鼠"]]), some ([8000, 6950], [["巨斧袭击者", "冥界的魔王 哈·迪斯"], []]), some ([8000, 7600], [["灯之魔精",
      "冥界的魔王 哈·迪斯"], ["巨大老鼠"]]), some ([8000, 7600], [["灯之魔精", "冥界的魔王 哈·迪斯"], []])] := by decide +kernel

/-- 对方的冥界的魔王 哈·迪斯也一样：攻击它的自己的怪兽被战斗破坏，巨大老鼠的效果不处理；魔轰神 索尔基乌斯去了墓地效果也还是无效，
从墓地把自己特殊召唤的效果付了代价也不处理 -/
theorem puzzle635_foe_rules :
    let s := fun (a h k : List Card) => State.setup { monsters := a.map (·.toMonster), hand := h, deck := k }
      { monsters := [darkRulerHaDes.toMonster] };
    let go := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let see := fun (x : State) l => (x.run (go ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], t.me.monsters.map (·.name));
    [see (s [giantRat] [] [hyo, giantRat]) [.trigger 0 none, .pass, .pass],
      see (s [fabledSoulkius] [hyo, hyo] []) [.toMain2, .rise true 0 none [0, 1], .pass, .pass]] =
    [some ([6950, 8000], []), some ([7750, 8000], [])] := by decide +kernel

/-! ## 残局 636：元素恶魔

自己场上有元素恶魔（攻 1500；场上有地属性怪兽的话，战斗破坏的效果怪兽的效果无效化；有风属性怪兽的话，战斗破坏对方怪兽的场合只再 1 次
可以继续攻击）和巨斧袭击者（地属性，攻 1700），手卡有双生精灵（攻 1900）；对手场上有巨大老鼠（地属性，攻 1400）和
蜻蜓（风属性，攻 1400，被战斗破坏送去墓地时从卡组特殊召唤），基本分 3800。

元素恶魔先破坏巨大老鼠：蜻蜓还在场上，所以可以继续攻击，再破坏蜻蜓（100、100）。两只的效果都无效，
巨斧袭击者和双生精灵直接攻击。先破坏蜻蜓的话场上没有风属性怪兽了，不能继续攻击。 -/

def puzzle636 (lp : Nat) : State :=
  State.setup { monsters := [elementDoom.toMonster, axeRaider.toMonster], hand := [geminiElf] }
    { lp, monsters := [giantRat.toMonster, flyingKamakiri1.toMonster],
      deck := [giantRat, giantRat, flyingKamakiri1, flyingKamakiri1] }

theorem puzzle636_line :
    (puzzle636 3800).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle636_wins : (puzzle636 3800).Wins := by win_search

theorem puzzle636_lp3801 : ¬ (puzzle636 3801).Wins := by no_win_search

/-- 元素恶魔、元素恐龙：场上有地属性怪兽（巨斧袭击者，或者战斗的巨大老鼠自己）的话，战斗破坏的怪兽效果无效，没有的话不无效。
元素恐龙在场上有炎属性怪兽（火焰操纵者）时攻击力上升 500 -/
theorem puzzle636_rules :
    let s := fun (a x d : Card) => State.setup { monsters := [a.toMonster, x.toMonster] }
      { monsters := [d.toMonster], deck := [d, d] };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.attack 0 (some 0), .pass, .pass, .pass, .pass];
    let tr := [Action.trigger 0 none, .pass, .pass];
    let ch := [Action.choose (some (.deck 0 false))];
    [see (s elementDoom axeRaider mysticTomato) (go ++ tr), see (s elementDoom gilGarth mysticTomato) (go ++ tr ++ ch),
      see (s elementDoom gilGarth giantRat) (go ++ tr), see (s elementSaurus axeRaider mysticTomato) (go ++ tr),
      see (s elementSaurus flameManipulator shiningAngel) (go ++ tr ++ ch)] =
    [some ([8000, 7900], [["元素恶魔", "巨斧袭击者"], []]), some ([8000, 7900], [["元素恶魔", "屠杀巨灵"], ["杀人番茄"]]),
      some ([8000, 7900], [["元素恶魔", "屠杀巨灵"], []]), some ([8000, 7900], [["元素恐龙", "巨斧袭击者"], []]), some ([8000,
      7400], [["元素恐龙", "火焰操纵者"], ["光辉天使"]])] := by decide +kernel

/-- 元素恶魔破坏杀人番茄：对手场上还有风属性的蜻蜓的话可以继续攻击，没有风属性怪兽的话不行；破坏的是唯一的风属性怪兽也不行 -/
theorem puzzle636_encore_rules :
    let s := fun (d : List Card) => State.setup { monsters := [elementDoom.toMonster, axeRaider.toMonster] }
      { monsters := d.map (·.toMonster), deck := [mysticTomato, flyingKamakiri1] };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.attack 0 (some 0), .pass, .pass, .pass, .pass];
    let tr := [Action.trigger 0 none, .pass, .pass];
    [see (s [mysticTomato, flyingKamakiri1]) (go ++ [.trigger 0 none] ++ tr ++ go ++ tr),
      see (s [mysticTomato, hyo]) (go ++ tr ++ go), see (s [flyingKamakiri1]) (go ++ tr ++ [.attack 0 none])] =
    [some ([8000, 7800], [["元素恶魔", "巨斧袭击者"], []]), none, none] := by decide +kernel

/-! ## 残局 637：异虫战神

自己场上有杀人小丑僵尸（攻 1350）和巨斧袭击者（攻 1700），手卡有异虫战神（攻 2350，战斗破坏的效果怪兽的效果无效化，
战斗破坏对方怪兽的场合只再 1 次可以继续攻击）和恶魔召唤（攻 2500）；对手场上有杀人番茄（攻 1400，被战斗破坏送去墓地时从卡组特殊召唤）和
里侧守备表示的食人虫（守 600，反转：破坏 1 只怪兽），基本分 2650。

解放杀人小丑僵尸召唤异虫战神，破坏杀人番茄（950）之后再破坏食人虫，两只的效果都无效，巨斧袭击者直接攻击。 -/

def puzzle637 (lp : Nat) : State :=
  State.setup { monsters := [clownZombie.toMonster, axeRaider.toMonster], hand := [wormWarlord, summonedSkull] }
    { lp, monsters := [mysticTomato.toMonster, manEaterBug.toMonster .faceDown],
      deck := [mysticTomato, mysticTomato] }

theorem puzzle637_line :
    (puzzle637 2650).isLethal [.summon 0 [0], .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 (some (.monster .mine 0)), .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle637_wins : (puzzle637 2650).Wins := by win_search

theorem puzzle637_lp2651 : ¬ (puzzle637 2651).Wins := by no_win_search

/-- 异虫战神：破坏杀人番茄之后效果无效，还可以继续攻击，先破坏冰也一样；恶魔召唤破坏的话杀人番茄的效果照样处理 -/
theorem puzzle637_rules :
    let s := fun (a : Card) => State.setup { monsters := [axeRaider.toMonster], hand := [a] }
      { monsters := [mysticTomato.toMonster, hyo.toMonster], deck := [mysticTomato] };
    let see := fun (x : State) l => (x.run ([.summon 0 [0], .pass, .pass, .toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun k => [Action.attack 0 k, .pass, .pass, .pass, .pass];
    let tr := [Action.trigger 0 none, .pass, .pass];
    let ch := [Action.choose (some (.deck 0 false))];
    [see (s wormWarlord) (go (some 0) ++ [.trigger 0 none] ++ tr ++ go (some 0)),
      see (s wormWarlord) (go (some 1) ++ tr ++ go (some 0) ++ tr), see (s summonedSkull) (go (some 0) ++ tr ++ ch)] =
    [some ([8000, 5500], [["异虫战神"], []]), some ([8000, 5500], [["异虫战神"], []]), some ([8000, 6900], [["恶魔召唤"],
      ["冰", "杀人番茄"]])] := by decide +kernel

/-- **绝对服从魔人**：自己有手卡、场上有别的怪兽、有盖放的卡的话都不能攻击，别的怪兽不受影响；它战斗破坏的怪兽的效果无效 -/
theorem puzzle637_fiend_rules :
    let s := fun (ms h : List Card) (st : List SetCard) => State.setup
      { monsters := ms.map (·.toMonster), hand := h, spellTraps := st }
      { monsters := [mysticTomato.toMonster], deck := [mysticTomato] };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass];
    let u := ultimateObedientFiend;
    [see (s [u] [] []) go, see (s [u] [hyo] []) [.attack 0 (some 0)], see (s [u, hyo] [] []) [.attack 0 (some 0)],
      see (s [u] [] [sakuretsuArmor.toSet]) [.attack 0 (some 0)], see (s [u, hyo] [] []) [.attack 1 (some 0)]] =
    [some ([8000, 5900], [["绝对服从魔人"], []]), none, none, none, some ([8000, 8000], [["绝对服从魔人", "冰"], ["杀人番茄"]])] := by
      decide +kernel

/-- 火焰食人魔：召唤成功时抽 1 张卡（7 星，要解放 2 只） -/
theorem puzzle637_ogre_rules :
    let s := State.setup
      { monsters := [axeRaider.toMonster, hyo.toMonster], hand := [flameOgre], deck := [hinotama, haniwa] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun l => (s.run l).map fun t =>
      (t.me.monsters.map (·.name), t.me.hand.map (·.name));
    [see [.summon 0 [0, 1], .trigger 0 none, .pass, .pass], see [.summon 0 [0], .trigger 0 none]] =
    [some (["火焰食人魔"], ["火球"]), none] := by decide +kernel

/-! ## 残局 638：苏生的魔王 哈·迪斯

自己场上有僵尸带菌者（2 星调整）、达人僵尸（不死族，4 星，攻 1750）和龙僵尸（不死族，攻 1600），额外卡组有苏生的魔王 哈·迪斯（攻 2450，
自己场上的不死族怪兽战斗破坏的效果怪兽的效果无效化）；对手场上有巨大老鼠（攻 1400，被战斗破坏送去墓地时从卡组特殊召唤），基本分 2650。

同调召唤苏生的魔王 哈·迪斯，它自己也是不死族：破坏巨大老鼠（1050），效果无效，龙僵尸直接攻击。
换成没有这个效果的 6 星同调怪兽的话，最多只能赢 1400。 -/

def puzzle638 (lp : Nat) : State :=
  State.setup { monsters := [plaguespreaderZombie.toMonster, masterKyonshee.toMonster, dragonZombie.toMonster],
                extra := [revivedKingHaDes] }
    { lp, monsters := [giantRat.toMonster], deck := [giantRat, mysticTomato] }

theorem puzzle638_line :
    (puzzle638 2650).isLethal [.extraSummon 0 [0, 1] false, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle638_wins : (puzzle638 2650).Wins := by win_search

theorem puzzle638_lp2651 : ¬ (puzzle638 2651).Wins := by no_win_search

/-- 苏生的魔王 哈·迪斯：不死族的龙僵尸、它自己战斗破坏的怪兽效果无效，巨斧袭击者破坏的不无效。无效了的加农炮兵从墓地特殊召唤到场上，效果又有了 -/
theorem puzzle638_rules :
    let s := fun (a d : Card) => State.setup
      { monsters := [revivedKingHaDes.toMonster, a.toMonster], hand := [monsterReborn] }
      { monsters := [d.toMonster], deck := [giantRat] };
    let see := fun (x : State) l => (x.run ([.toBattle, .pass, .pass] ++ l)).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun i => [Action.attack i (some 0), .pass, .pass, .pass, .pass];
    let tr := [Action.trigger 0 none, .pass, .pass];
    let ch := [Action.choose (some (.deck 0 false))];
    let back := [Action.toMain2, .activate 0 (some (.grave .opp 0)), .pass, .pass, .ignite 2 [2] none, .pass, .pass];
    [see (s dragonZombie giantRat) (go 1 ++ tr), see (s axeRaider giantRat) (go 1 ++ tr ++ ch),
      see (s axeRaider giantRat) (go 0 ++ tr), see (s dragonZombie cannonSoldier) (go 0 ++ back)] =
    [some ([8000, 7800], [["苏生的魔王 哈·迪斯", "龙僵尸"], []]), some ([8000, 7700], [["苏生的魔王 哈·迪斯", "巨斧袭击者"], ["巨大老鼠"]]),
      some ([8000, 6950], [["苏生的魔王 哈·迪斯", "巨斧袭击者"], []]), some ([8000, 6450], [["苏生的魔王 哈·迪斯", "龙僵尸"], []])] := by
      decide +kernel

/-! ## 残局 639：扩散的波动

自己场上有黑魔术师（魔法师族，7 星，攻 2500）和巨斧袭击者（攻 1700），手卡有扩散的波动（支付 1000 基本分，这个回合只有 1 只 7 星以上的
魔法师族怪兽能攻击，它必须向对方怪兽全部各作 1 次攻击，破坏的怪兽的效果不能发动并无效化），盖放着突进（这个回合攻击力上升 700）；
对手场上有巨大老鼠和杀人番茄（都是攻 1400，被战斗破坏送去墓地时从卡组特殊召唤），基本分 3600。

两张都给黑魔术师（攻 3200），破坏两只怪兽（1800、1800），它们的效果都不能发动。 -/

def puzzle639 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, axeRaider.toMonster], hand := [diffusionWaveMotion],
                spellTraps := [rushRecklessly.toSet] }
    { lp, monsters := [giantRat.toMonster, mysticTomato.toMonster],
      deck := [giantRat, giantRat, mysticTomato, mysticTomato] }

theorem puzzle639_line :
    (puzzle639 3600).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass,
      .activateSet 0 (some (.monster .mine 0)) [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0),
      .pass, .pass, .pass, .pass, .pass, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle639_wins : (puzzle639 3600).Wins := by win_search

theorem puzzle639_lp3601 : ¬ (puzzle639 3601).Wins := by no_win_search

/-- **扩散的波动**：黑魔术师向两只怪兽各作 1 次攻击，巨大老鼠的效果不能发动（没有用的话可以发动）；别的怪兽不能攻击，还有能攻击的怪兽的时候
不能进入主要阶段 2。圣精灵（4 星）、恶魔召唤（恶魔族）不能当对象 -/
theorem puzzle639_rules :
    let s := fun (ms : List Card) => State.setup { monsters := ms.map (·.toMonster), hand := [diffusionWaveMotion] }
      { monsters := [giantRat.toMonster, hyo.toMonster], deck := [giantRat],
        spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (x : State) l => (x.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let use := [Action.activate 0 (some (.monster .mine 0)), .pass, .pass];
    let bp := [Action.toBattle, .pass, .pass];
    let go := fun i (k : Option Nat) => [Action.attack i k, .pass, .pass, .pass, .pass];
    let a := s [darkMagician, axeRaider];
    [see a (use ++ bp ++ go 0 (some 0) ++ [.pass, .pass, .pass] ++ go 0 (some 0)),
      see a (use ++ bp ++ go 0 (some 0) ++ [.trigger 0 none]), see a (bp ++ go 0 (some 0) ++ [.trigger 0 none]),
      see a (use ++ bp ++ go 1 (some 1)), see a (use ++ bp ++ go 0 (some 1) ++ go 0 (some 0)),
      see a (use ++ bp ++ [.toMain2]), see a (bp ++ [.toMain2]),
      see (s [mysticalElf]) use, see (s [summonedSkull]) use] =
    [some ([7000, 5200], [["黑魔术师", "巨斧袭击者"], []]), none, some ([8000, 6900], [["黑魔术师", "巨斧袭击者"], ["冰"]]), none,
      some ([7000, 5200], [["黑魔术师", "巨斧袭击者"], []]), none, some ([8000, 8000], [["黑魔术师", "巨斧袭击者"], ["巨大老鼠",
      "冰"]]), none, none] := by decide +kernel

/-- 被它破坏的反转怪兽的效果也不能发动（食人虫、圣魔术师都不能发动，也不会卡住） -/
theorem puzzle639_flip_rules :
    let s := State.setup { monsters := [darkMagician.toMonster], hand := [diffusionWaveMotion] }
      { monsters := [manEaterBug.toMonster .faceDown, magicianOfFaith.toMonster .faceDown],
        grave := [mysticalSpaceTyphoon] };
    let see := fun l => (s.run l).map fun t =>
      ([t.me, t.opp].map fun p => p.monsters.map (·.name), t.opp.hand.map (·.name));
    let use := [Action.activate 0 (some (.monster .mine 0)), .pass, .pass];
    let bp := [Action.toBattle, .pass, .pass];
    let go := fun (k : Option Nat) => [Action.attack 0 k, .pass, .pass, .pass, .pass];
    [see (use ++ bp ++ go (some 0) ++ [.trigger 0 (some (.monster .mine 0))]),
      see (use ++ bp ++ go (some 0) ++ [.pass, .pass, .pass] ++ go (some 0) ++ [.pass, .pass, .pass]),
      see (bp ++ go (some 0) ++ [.trigger 0 (some (.monster .mine 0)), .pass, .pass])] =
    [none, some ([["黑魔术师"], []], []), some ([[], ["圣魔术师"]], [])] := by decide +kernel

/-! ## 残局 640：破邪之大剑-黄昏

自己场上有巨斧袭击者（攻 1700）和 X-剑士 阿努·水虎鱼（攻 1800），手卡有破邪之大剑-黄昏（把 1 张手卡送去墓地装备，攻击力上升 500，
装备怪兽战斗破坏的对方怪兽的效果无效化）和双生精灵（攻 1900）；对手场上有巨大老鼠（攻 1400，被战斗破坏送去墓地时从卡组特殊召唤），基本分 2600。

双生精灵当代价，巨斧袭击者装备之后破坏巨大老鼠（800），效果无效，X-剑士 阿努·水虎鱼直接攻击。
召唤双生精灵的话，巨大老鼠会一只一只叫来别的怪兽。 -/

def puzzle640 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster, xSaberAnuPiranha.toMonster],
                hand := [wickedBreakingFlambergeBaou, geminiElf] }
    { lp, monsters := [giantRat.toMonster], deck := [giantRat, giantRat, hyo] }

theorem puzzle640_line :
    (puzzle640 2600).isLethal [.activate 0 (some (.monster .mine 0)) [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle640_wins : (puzzle640 2600).Wins := by win_search

theorem puzzle640_lp2601 : ¬ (puzzle640 2601).Wins := by no_win_search

/-- **破邪之大剑-黄昏**：装备怪兽破坏的巨大老鼠、食人虫的效果无效；没有手卡可以送去墓地的话不能发动；攻击宣言时用旋风破坏它的话，
攻击力回到原来，巨大老鼠的效果也照样处理 -/
theorem puzzle640_rules :
    let s := fun (d : Monster) (h : List Card) => State.setup { monsters := [axeRaider.toMonster], hand := h }
      { monsters := [d], deck := [giantRat, hyo], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (x : State) l => (x.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name), t.me.grave.length);
    let use := [Action.activate 0 (some (.monster .mine 0)) [0], .pass, .pass];
    let bp := [Action.toBattle, .pass, .pass];
    let go := [Action.attack 0 (some 0), .pass, .pass, .pass, .pass];
    let mst := [Action.attack 0 (some 0), .pass, .activateSet 0 (some (.spellTrap .mine 0)), .pass, .pass,
      .pass, .pass];
    let tr := fun t => [Action.trigger 0 t, .pass, .pass];
    let ch := [Action.choose (some (.deck 0 false))];
    let w := wickedBreakingFlambergeBaou;
    let r := giantRat.toMonster;
    [see (s r [w, hyo]) (use ++ bp ++ go ++ tr none), see (s r [w, hyo]) (bp ++ go ++ tr none ++ ch),
      see (s r [w]) [.activate 0 (some (.monster .mine 0)) []],
      see (s (manEaterBug.toMonster .faceDown) [w, hyo]) (use ++ bp ++ go ++ tr (some (.monster .mine 0))),
      see (s r [w, hyo]) (use ++ bp ++ mst ++ tr none ++ ch)] =
    [some ([8000, 7200], [["巨斧袭击者"], []], 1), some ([8000, 7700], [["巨斧袭击者"], ["巨大老鼠"]], 0), none, some ([8000,
      8000], [["巨斧袭击者"], []], 1), some ([8000, 7700], [["巨斧袭击者"], ["巨大老鼠"]], 2)] := by decide +kernel

end YuGiOh.Puzzles
