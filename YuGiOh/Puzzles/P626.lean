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

end YuGiOh.Puzzles
