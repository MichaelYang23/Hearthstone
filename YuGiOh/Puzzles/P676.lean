import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 676～700

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 676：投石攻击、岩石番兵

自己场上有岩石巨兵（攻 1300），盖放着投石攻击（从卡组把 1 只岩石族怪兽送去墓地，给与对方 500 伤害），手卡有巨斧袭击者（攻 1700），卡组有岩石巨兵和
岩石番兵（攻 1300；自己场上的怪兽只有岩石族怪兽的场合，从墓地特殊召唤）；对手场上有冰（攻 800），基本分 4000。

投石攻击送去墓地的是岩石番兵；要在召唤战士族的巨斧袭击者之前把它特殊召唤。 -/

def puzzle676 (lp : Nat) : State :=
  State.setup { monsters := [giantSoldierOfStone.toMonster], hand := [axeRaider],
                deck := [giantSoldierOfStone, sentrySoldierOfStone], spellTraps := [rockBombardment.toSet] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle676_line :
    (puzzle676 4000).isLethal [.activateSet 0 none [7], .pass, .pass, .rise true 0 none [], .pass, .pass,
      .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle676_wins : (puzzle676 4000).Wins := by win_search

theorem puzzle676_lp4001 : ¬ (puzzle676 4001).Wins := by no_win_search

/-- **自己场上的怪兽只有岩石族怪兽才能发动**（岩石番兵）：有别的种族、有里侧表示的怪兽、一只怪兽也没有都不行，放不下也不行；同名卡 1 回合 1 次 -/
theorem puzzle676_rules :
    let s := fun (m : List Monster) (h g : List Card) => State.setup { monsters := m, hand := h, grave := g }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let k := fun i => [Action.rise true i none [], .pass, .pass];
    let w := sentrySoldierOfStone;
    let r := giantSoldierOfStone;
    [see (s [r.toMonster .defense] [] [hyo, w]) (k 1), see (s [r.toMonster, axeRaider.toMonster] [] [w]) (k 0),
      see (s [r.toMonster, r.toMonster .faceDown] [] [w]) (k 0), see (s [] [] [w]) (k 0),
      see (s ([r, r, r, w, r].map (·.toMonster)) [] [w]) (k 0), see (s [w.toMonster] [] [w, w]) (k 0 ++ k 0)] =
    [some [[], ["岩石巨兵", "岩石番兵"], ["冰"]], none, none, none, none, none] := by decide +kernel

/-- 涂鸦本-挡路（Doodlebook - Uh uh uh!）· 通常陷阱 · 密码 94113093

自己的恐龙族怪兽被选择为攻击对象时把攻击无效，再从墓地把 1 只「涂鸦兽」怪兽特殊召唤；从墓地除外的话把 1 只 5 星以上的恐龙族怪兽加入手卡。

导入不了（攻击无效之后特殊召唤），这里只写卡名和种类：用到它的规则只把它从卡组加入手卡。 -/
def doodlebookUhUhUh : Card :=
  { name := "涂鸦本-挡路", kind := .trap .normal .free .nothing, series := ["Doodlebook"] }

/-- 急袭猛禽-反派雕也是自己场上只有「急袭猛禽」怪兽才能从手卡特殊召唤，没有怪兽不行；墓地的它除外，把「急袭猛禽」魔法·陷阱卡加入手卡（冰不行）；
两个效果 1 回合各 1 次。涂鸦兽-剑龙没有怪兽也可以，有的话只能是恐龙族（里侧表示的不行）；召唤、特殊召唤成功时把「涂鸦本」卡加入手卡，再丢弃 1 张手卡 -/
theorem puzzle676_alike_rules :
    let s := fun (m : List Monster) (h g : List Card) => State.setup
      { monsters := m, hand := h, grave := g, deck := [hyo, doodlebookUhUhUh, doodlebookUhUhUh] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let k := [Action.rise false 0 none [], .pass, .pass];
    let r := fun i => [Action.activateGrave 0 (some (.grave .mine i)), .pass, .pass];
    let q := fun i =>
      [Action.trigger 0 none, .pass, .pass, .choose (some (.deck 1 false)), .choose (some (.discard [i]))];
    let e := raidraptorHeelEagle;
    let d := doodleBeastStego;
    let l := raidraptorSingingLanius;
    [see (s [l.toMonster] [e, e] []) k, see (s [] [e] []) k, see (s [l.toMonster, hyo.toMonster] [e] []) k,
      see (s [l.toMonster] [e, e] []) (k ++ k),
      see (s [] [] [e, hyo, raidraptorReadiness]) (r 1), see (s [] [] [e, hyo, raidraptorReadiness]) (r 0),
      see (s [l.toMonster] [e] [e, raidraptorReadiness]) (k ++ r 0),
      see (s [] [] [e, e, raidraptorReadiness, raidraptorReadiness]) (r 1 ++ r 0),
      see (s [] [d, keyMace] []) (k ++ q 0), see (s [sabersaurus.toMonster] [d, keyMace] []) (k ++ q 1),
      see (s [sabersaurus.toMonster .faceDown] [d] []) k, see (s [l.toMonster] [d] []) k,
      see (s [axeRaider.toMonster] [d, keyMace] []) ([.summon 0 [0]] ++ q 0),
      see (s [] [d, d, keyMace] []) (k ++ q 1 ++ k)] =
    [some [["急袭猛禽-反派雕"], ["急袭猛禽-鸣啭伯劳", "急袭猛禽-反派雕"], [], []], none, none, none, some [["急袭猛禽-战备"], [], ["冰"],
      ["急袭猛禽-反派雕"]], none, some [["急袭猛禽-战备"], ["急袭猛禽-鸣啭伯劳", "急袭猛禽-反派雕"], [], ["急袭猛禽-反派雕"]], none,
      some [["涂鸦本-挡路"], ["涂鸦兽-剑龙"], ["心钥妖精"], []], some [["心钥妖精"], ["剑角龙", "涂鸦兽-剑龙"], ["涂鸦本-挡路"], []], none,
      none, some [["涂鸦本-挡路"], ["涂鸦兽-剑龙"], ["巨斧袭击者", "心钥妖精"], []], none] := by decide +kernel

/-- **代价是把卡组的怪兽送去墓地**：投石攻击要岩石族怪兽（冰、手卡的岩石巨兵不行）；侵略的手段要「侵入魔鬼」怪兽，对象是自己场上表侧表示的
「侵入魔鬼」怪兽（巨斧袭击者、里侧表示的侵入魔鬼的呼唤者不行）。结果是（自己的手卡、卡组、墓地，自己的攻击力和对手的基本分） -/
theorem puzzle676_deck_rules :
    let s := fun (t : Card) (m : List Monster) (d : List Card) => State.setup
      { monsters := m, spellTraps := [t.toSet], hand := [giantSoldierOfStone, steelswarmCaller], deck := d }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.deck, t.me.grave].map fun l => l.map (·.name), [t.atksOf .mine, [t.opp.lp]]);
    let k := fun t c => [Action.activateSet 0 t c, .pass, .pass];
    let r := [hyo, giantSoldierOfStone, sentrySoldierOfStone];
    let f := [steelswarmGenome.toMonster, axeRaider.toMonster, steelswarmCaller.toMonster .faceDown];
    let d := [hyo, steelswarmCaller];
    [see (s rockBombardment [] r) (k none [7]), see (s rockBombardment [] r) (k none [3]),
      see (s rockBombardment [] [hyo]) (k none [2]), see (s infestationTool f d) (k (some (.monster .mine 0)) [7]),
      see (s infestationTool f d) (k (some (.monster .mine 0)) [3]),
      see (s infestationTool f d) (k (some (.monster .mine 1)) [7]),
      see (s infestationTool f d) (k (some (.monster .mine 2)) [7]),
      see (s infestationTool f [hyo]) (k (some (.monster .mine 0)) [6])] =
    [some ([["岩石巨兵", "侵入魔鬼的呼唤者"], ["冰", "岩石番兵"], ["岩石巨兵", "投石攻击"]], [[], [7500]]), none, none, some ([["岩石巨兵",
      "侵入魔鬼的呼唤者"], ["冰"], ["侵入魔鬼的呼唤者", "侵略的手段"]], [[1800, 1700, 1700], [8000]]), none, none, none,
      none] := by decide +kernel

/-! ## 残局 677：喷气战士

自己场上有杀人小丑僵尸（2 星），盖放着重力解除（场上全部表侧表示怪兽的表示形式变更），手卡有巨斧袭击者（攻 1700），墓地有同调召唤过的喷气战士
（攻 2100；把自己场上 1 只 2 星以下的怪兽解放，从墓地守备表示特殊召唤，离场的场合除外）；对手场上有冰霜腕龙（攻 2600，守 1700），基本分 1700。

解放杀人小丑僵尸把喷气战士特殊召唤，在召唤巨斧袭击者之前发动重力解除：喷气战士变成攻击表示，冰霜腕龙变成守备表示，被它破坏。 -/

def puzzle677 (lp : Nat) : State :=
  State.setup { monsters := [clownZombie.toMonster], hand := [axeRaider], grave := [{ jetWarrior with proper := true }],
                spellTraps := [zeroGravity.toSet] }
    { lp, monsters := [frostosaurus.toMonster] }

theorem puzzle677_line :
    (puzzle677 1700).isLethal [.rise true 0 none [0], .pass, .pass, .activateSet 0 none [], .pass, .pass,
      .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle677_wins : (puzzle677 1700).Wins := by win_search

theorem puzzle677_lp1701 : ¬ (puzzle677 1701).Wins := by no_win_search

/-- 喷气战士的代价是解放 1 只 2 星以下的怪兽，里侧表示的也可以，3 星的冰、没有等级的超量怪兽（侵入魔鬼·蟑蠊）不行，有 5 只怪兽也可以；没有同调召唤过的
不能从墓地特殊召唤（`Card.stuck`）；被破坏的话除外；同名卡 1 回合 1 次。结果是（自己的手卡、怪兽、墓地、除外的卡，怪兽的表示形式） -/
theorem puzzle677_rules :
    let s := fun (m : List Monster) (h g : List Card) => State.setup { monsters := m, hand := h, grave := g }
      { monsters := [keyMace.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l => l.map (·.name),
        t.me.monsters.map (·.pos));
    let k := fun i c => [Action.rise true i none c, .pass, .pass];
    let w := { jetWarrior with proper := true };
    let f := [axeRaider, hyo, giantSoldierOfStone, geminiElf, clownZombie].map (·.toMonster);
    [see (s [axeRaider.toMonster, clownZombie.toMonster] [] [w]) (k 0 [1]),
      see (s [axeRaider.toMonster, clownZombie.toMonster] [] [w]) (k 0 [0]),
      see (s [clownZombie.toMonster .faceDown] [] [haniwa, w]) (k 1 [0]), see (s [hyo.toMonster] [] [w]) (k 0 [0]),
      see (s [steelswarmRoach.toMonster] [] [w]) (k 0 [0]), see (s f [] [w]) (k 0 [4]),
      see (s [clownZombie.toMonster] [] [jetWarrior]) (k 0 [0]),
      see (s [clownZombie.toMonster] [darkHole] [w]) (k 0 [0] ++ [.activate 0 none, .pass, .pass]),
      see (s [clownZombie.toMonster, haniwa.toMonster] [] [w, w]) (k 0 [0] ++ k 0 [0])] =
    [some ([[], ["巨斧袭击者", "喷气战士"], ["杀人小丑僵尸"], []], [.attack, .defense]), none, some ([[], ["喷气战士"], ["埴轮",
      "杀人小丑僵尸"], []], [.defense]), none, none, some ([[], ["巨斧袭击者", "冰", "岩石巨兵", "双生精灵", "喷气战士"], ["杀人小丑僵尸"],
      []], [.attack, .attack, .attack, .attack, .defense]), none, some ([[], [], ["杀人小丑僵尸", "黑洞"], ["喷气战士"]],
      []), none] := by decide +kernel

/-- 喷气同调士（Jet Synchron）· 调整·效果怪兽 · 密码 9742784

作为同调素材送去墓地的场合把 1 只「废品」怪兽从卡组加入手卡；在墓地丢弃 1 张手卡把自己特殊召唤，离场的场合除外。这两个效果 1 回合只能使用其中 1 个、1 次。

导入不了（两个效果合起来 1 回合 1 次），这里照着它的数值写：喷气战士的素材要它。用到它的残局卡组里没有「废品」怪兽。 -/
def jetSynchron : Card :=
  { name := "喷气同调士",
    kind := .monster { level := 1, atk := 500, dfn := 0, race := .machine, attr := .fire, tuner := true } }

/-- 喷气战士同调召唤成功的场合让对方场上 1 张卡回到手卡，怪兽、魔法陷阱卡都可以；调整只能是喷气同调士（暗黑共鸣者不行）。
结果是（自己的怪兽，对手的怪兽、魔法陷阱卡、手卡） -/
theorem puzzle677_synchro_rules :
    let s := fun (m : List Card) => State.setup { monsters := m.map (·.toMonster), extra := [jetWarrior] }
      { monsters := [frostosaurus.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet, mirrorForce.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.spellTraps.map (·.card),
        t.opp.hand].map fun l => l.map (·.name);
    let k := fun t => [Action.extraSummon 0 [0, 1] false .main, .trigger 0 (some t), .pass, .pass];
    [see (s [axeRaider, jetSynchron]) (k (.monster .opp 0)), see (s [axeRaider, jetSynchron]) (k (.spellTrap .opp 1)),
      see (s [clownZombie, darkResonator]) [.extraSummon 0 [0, 1] false .main]] =
    [some [["喷气战士"], [], ["旋风", "神圣防护罩 -反射镜力-"], ["冰霜腕龙"]], some [["喷气战士"], ["冰霜腕龙"], ["旋风"], ["神圣防护罩 -反射镜力-"]],
      none] := by decide +kernel

/-! ## 残局 678：书灵师·炽火、书灵师·极客少年、暗之增产工厂

自己场上有暗之增产工厂（从手卡·场上把 1 只怪兽送去墓地，抽 1 张），手卡有书灵师·炽火（攻 1800；把手卡 1 只仪式怪兽给对方观看，从手卡特殊召唤，
特殊召唤成功的场合把 1 只「书灵师」怪兽加入手卡）和黑混沌之魔术师，卡组有火球（给与对方 500 伤害）和书灵师·极客少年（攻 800）；对手场上有冰（攻 800），
基本分 2300。

给对方观看的黑混沌之魔术师留在手卡，接着作暗之增产工厂的代价，抽到火球；书灵师·炽火加入手卡的
书灵师·极客少年召唤，一起攻击。 -/

def puzzle678 (lp : Nat) : State :=
  State.setup { hand := [libromancerFire, magicianOfBlackChaos], deck := [hinotama, libromancerGeekBoy],
                spellTraps := [faceUp darkFactoryOfMoreProduction] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle678_line :
    (puzzle678 2300).isLethal [.rise false 0 none [2], .pass, .pass, .trigger 0 none, .pass, .pass,
      .choose (some (.deck 1 false)), .activateField 0 0 none [2], .pass, .pass, .activate 1 none, .pass, .pass,
      .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle678_wins : (puzzle678 2300).Wins := by win_search

theorem puzzle678_lp2301 : ¬ (puzzle678 2301).Wins := by no_win_search

/-- 书灵师再崛起（Libromancer Bonded）· 仪式魔法 · 密码 41085464

仪式召唤「书灵师」仪式怪兽；用场上的「书灵师·炽火燃点侠」仪式召唤的「书灵师·炽火爆裂侠」不会被效果破坏、除外。

导入不了（后面那句），这里只写仪式召唤：用到它的规则里手卡没有「书灵师」仪式怪兽，只把它从卡组加入手卡。 -/
def libromancerBonded : Card :=
  { name := "书灵师再崛起", kind := .spell .ritual (.ritual { series := some "Libromancer" } false),
    series := ["Libromancer"] }

/-- **代价是把手卡给对方观看**（书灵师·炽火、书灵师·极客少年）：手卡的仪式怪兽，看完还在手卡，同一张可以再给别的卡看；冰、仪式魔法、场上的仪式怪兽不行。
书灵师·炽火把同名卡以外的「书灵师」怪兽加入手卡，书灵师·极客少年把「书灵师」魔法卡加入手卡；同名卡 1 回合各 1 次 -/
theorem puzzle678_rules :
    let s := fun (m : List Monster) (h : List Card) => State.setup
      { monsters := m, hand := h, deck := [hyo, libromancerFire, libromancerGeekBoy, libromancerBonded] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let k := fun c => [Action.rise false 0 none c, .pass, .pass];
    let q := fun i => [Action.trigger 0 none, .pass, .pass, .choose (some (.deck i false))];
    let a := libromancerFire;
    let b := libromancerGeekBoy;
    let r := magicianOfBlackChaos;
    [see (s [] [a, hyo, r]) (k [6] ++ q 2), see (s [] [a, hyo, r]) (k [6] ++ q 1), see (s [] [a, hyo, r]) (k [2]),
      see (s [] [a, libromancerBonded]) (k [2]), see (s [r.toMonster] [a]) (k [0]), see (s [] [b, r]) (k [2] ++ q 3),
      see (s [] [b, r]) (k [2] ++ q 2), see (s [] [a, b, r]) (k [6] ++ q 2 ++ k [2] ++ q 2),
      see (s [] [a, a, r]) (k [6] ++ [.pass, .pass, .pass] ++ k [2])] =
    [some [["冰", "黑混沌之魔术师", "书灵师·极客少年"], ["书灵师·炽火"], []], none, none, none, none, some [["黑混沌之魔术师", "书灵师再崛起"],
      ["书灵师·极客少年"], []], none, some [["黑混沌之魔术师", "书灵师·极客少年", "书灵师再崛起"], ["书灵师·炽火", "书灵师·极客少年"],
      []], none] := by decide +kernel

/-- 暗之增产工厂：手卡、场上的怪兽都可以，里侧表示的也可以，魔法卡不行；盖放着的要先发动；卡组没有卡的话不能发动；两张也只能用 1 次 -/
theorem puzzle678_factory_rules :
    let s := fun (m : List Monster) (t : List SetCard) (h d : List Card) => State.setup
      { monsters := m, spellTraps := t, hand := h, deck := d } { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let k := fun i c => [Action.activateField i 0 none c, .pass, .pass];
    let w := darkFactoryOfMoreProduction;
    let d := [hyo, haniwa, keyMace];
    [see (s [] [faceUp w] [darkHole, axeRaider] d) (k 0 [6]), see (s [] [faceUp w] [darkHole, axeRaider] d) (k 0 [2]),
      see (s [axeRaider.toMonster] [faceUp w] [] d) (k 0 [0]),
      see (s [axeRaider.toMonster .faceDown] [faceUp w] [] d) (k 0 [0]),
      see (s [axeRaider.toMonster] [faceUp w] [] []) (k 0 [0]), see (s [] [w.toSet] [axeRaider] d) (k 0 [2]),
      see (s [] [w.toSet] [axeRaider] d) ([.activateSet 0 none, .pass, .pass] ++ k 0 [2]),
      see (s [] [faceUp w, faceUp w] [axeRaider, geminiElf] d) (k 0 [2] ++ k 1 [2])] =
    [some [["黑洞", "冰"], [], ["巨斧袭击者"]], none, some [["冰"], [], ["巨斧袭击者"]], some [["冰"], [], ["巨斧袭击者"]], none,
      some [["冰"], [], ["巨斧袭击者"]], some [["冰"], [], ["巨斧袭击者"]], none] := by decide +kernel

/-! ## 残局 679：咒炎王 爆咒

自己场上有暗黑共鸣者（恶魔族调整，攻 1300），手卡有咒炎王 爆咒（攻 1600；自己场上有恶魔族调整的场合从手卡特殊召唤，特殊召唤的场合对方场上 1 只怪兽
的攻击力下降 600）和巨斧袭击者（攻 1700）；对手场上有双生精灵（攻 1900），基本分 3300。

双生精灵的攻击力变成 1300，暗黑共鸣者（1 回合 1 次不会被战斗破坏）能破坏它，剩下的两只直接攻击。 -/

def puzzle679 (lp : Nat) : State :=
  State.setup { monsters := [darkResonator.toMonster], hand := [cursedFireKingDoomBurst, axeRaider] }
    { lp, monsters := [geminiElf.toMonster] }

theorem puzzle679_line :
    (puzzle679 3300).isLethal [.summon 1 [], .pass, .pass, .rise false 0 none [], .pass, .pass,
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle679_wins : (puzzle679 3300).Wins := by win_search

theorem puzzle679_lp3301 : ¬ (puzzle679 3301).Wins := by no_win_search

/-- 咒炎王 爆咒：自己场上要有表侧表示的恶魔族调整（不是调整的恶魔士兵、不是恶魔族的次世代控制员不行）；特殊召唤的场合对方 1 只表侧表示怪兽的攻击力下降 600，
被战斗、效果破坏送去墓地的场合下降 400（没有次数限制），两个可以叠加；前两个效果同名卡 1 回合各 1 次。结果是（自己的手卡、怪兽、墓地，对手的攻击力） -/
theorem puzzle679_rules :
    let s := fun (m : List Monster) (h : List Card) (t : List SetCard) => State.setup
      { monsters := m, hand := h, spellTraps := t }
      { monsters := [geminiElf.toMonster, axeRaider.toMonster .faceDown], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name), t.atksOf .opp);
    let k := [Action.rise false 0 none [], .pass, .pass];
    let q := fun i => [Action.trigger 0 (some (.monster .opp i)), .pass, .pass];
    let w := cursedFireKingDoomBurst;
    let n := darkResonator;
    [see (s [n.toMonster] [w] []) (k ++ q 0), see (s [n.toMonster] [w] []) (k ++ q 1),
      see (s [archfiendSoldier.toMonster] [w] []) k, see (s [n.toMonster .faceDown] [w] []) k,
      see (s [genexController.toMonster] [w] []) k, see (s [n.toMonster] [w, w] []) (k ++ q 0 ++ k),
      see (s [w.toMonster] [] [])
        ([.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] ++ q 0),
      see (s [w.toMonster] [hyo] [raigekiBreak.toSet])
        ([.activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass] ++ q 0),
      see (s [n.toMonster] [w, hyo] [raigekiBreak.toSet])
        (k ++ q 0 ++ [.activateSet 0 (some (.monster .mine 1)) [0], .pass, .pass] ++ q 0)] =
    [some ([[], ["暗黑共鸣者", "咒炎王 爆咒"], []], [1300, 1700]), none, none, none, none, none, some ([[], [],
      ["咒炎王 爆咒"]], [1500, 1700]), some ([[], [], ["冰", "咒炎王 爆咒", "雷破"]], [1500, 1700]), some ([[], ["暗黑共鸣者"],
      ["冰", "咒炎王 爆咒", "雷破"]], [900, 1700])] := by decide +kernel

/-! ## 残局 680：魔导鬼士 迪亚勒、星遗物的机忆

自己手卡有奥义之魔导书（从卡组把 1 张「魔导书」卡加入手卡）、星遗物的机忆（从手卡·卡组把 1 只「机界骑士」怪兽守备表示特殊召唤，这个回合不能特殊召唤
「机界骑士」以外的怪兽）和曼陀林草龙（5 星，攻 2500），墓地有魔导鬼士 迪亚勒（攻 2500；把自己墓地 3 张「魔导书」魔法卡除外，从墓地特殊召唤）和两张律法之魔导书，
卡组有律法之魔导书和机界骑士 亚伯拉姆；对手场上有冰（攻 800），基本分 4200。

奥义之魔导书自己去了墓地，凑够 3 张；魔导鬼士 迪亚勒特殊召唤之后才能发动星遗物的机忆，机界骑士 亚伯拉姆解放，召唤曼陀林草龙。 -/

def puzzle680 (lp : Nat) : State :=
  State.setup { hand := [spellbookOfSecrets, worldLegacysMemory, mandragon], grave := [prophecyDestroyer,
                  spellbookOfWisdom, spellbookOfWisdom], deck := [spellbookOfWisdom, mekkKnightAvram] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle680_line :
    (puzzle680 4200).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .rise true 0 none [0, 1, 2], .pass, .pass, .activate 0 none, .pass, .pass, .choose (some (.deck 0 true)),
      .activate 1 (some (.monster .mine 0)), .pass, .pass, .summon 0 [1], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle680_wins : (puzzle680 4200).Wins := by win_search

theorem puzzle680_lp4201 : ¬ (puzzle680 4201).Wins := by no_win_search

/-- 魔导鬼士 迪亚勒要除外正好 3 张「魔导书」魔法卡（冰、2 张、4 张不行，编号不算它自己），场上有 5 只怪兽的话不能发动；没有 1 回合 1 次的限制。
结果是（自己的怪兽、墓地、除外的卡） -/
theorem puzzle680_rules :
    let s := fun (m : List Monster) (g : List Card) => State.setup { monsters := m, grave := g }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let k := fun i c => [Action.rise true i none c, .pass, .pass];
    let w := prophecyDestroyer;
    let g := [spellbookOfWisdom, spellbookOfSecrets, hyo, spellbookOfWisdom];
    let f := [axeRaider, hyo, giantSoldierOfStone, geminiElf, clownZombie].map (·.toMonster);
    [see (s [] (w :: g)) (k 0 [0, 1, 3]), see (s [] (g ++ [w])) (k 4 [0, 1, 3]), see (s [] (w :: g)) (k 0 [0, 1, 2]),
      see (s [] (w :: g)) (k 0 [0, 1]), see (s [] (w :: spellbookOfWisdom :: g)) (k 0 [0, 1, 2, 4]),
      see (s f (w :: g)) (k 0 [0, 1, 3]), see (s [] (w :: w :: g ++ g)) (k 0 [1, 2, 4] ++ k 0 [1, 2, 4])] =
    [some [["魔导鬼士 迪亚勒"], ["冰"], ["律法之魔导书", "奥义之魔导书", "律法之魔导书"]], some [["魔导鬼士 迪亚勒"], ["冰"], ["律法之魔导书", "奥义之魔导书",
      "律法之魔导书"]], none, none, none, none, some [["魔导鬼士 迪亚勒", "魔导鬼士 迪亚勒"], ["冰", "冰"], ["律法之魔导书", "奥义之魔导书",
      "律法之魔导书", "律法之魔导书", "奥义之魔导书", "律法之魔导书"]]] := by decide +kernel

/-- 星遗物的机忆从手卡、卡组都可以特殊召唤「机界骑士」怪兽（冰不行），只能是守备表示；之后这个回合不能特殊召唤别的怪兽
（死者苏生可以选机界骑士 亚伯拉姆，不能选巨斧袭击者）；1 回合只能发动 1 张 -/
theorem puzzle680_memory_rules :
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g, deck := [hyo, mekkKnightAvram, mekkKnightAvram] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard)].map fun l => l.map (·.name), t.me.monsters.map (·.pos));
    let k := fun x => [Action.activate 0 none, .pass, .pass, .choose (some x)];
    let r := fun i => [Action.activate 0 (some (.grave .mine i)), .pass, .pass];
    let w := worldLegacysMemory;
    let m := mekkKnightAvram;
    [see (s [w, hyo, m] []) (k (.hand 1 true)), see (s [w, hyo, m] []) (k (.hand 0 true)),
      see (s [w, hyo, m] []) (k (.deck 1 true)), see (s [w, hyo, m] []) (k (.deck 1 false)),
      see (s [w, w] []) (k (.deck 1 true) ++ k (.deck 1 true)),
      see (s [w, monsterReborn] [m, axeRaider]) (k (.deck 1 true) ++ r 0),
      see (s [w, monsterReborn] [m, axeRaider]) (k (.deck 1 true) ++ r 1)] =
    [some ([["冰"], ["机界骑士 亚伯拉姆"]], [.defense]), none, some ([["冰", "机界骑士 亚伯拉姆"], ["机界骑士 亚伯拉姆"]], [.defense]),
      none, none, some ([[], ["机界骑士 亚伯拉姆", "机界骑士 亚伯拉姆"]], [.defense, .attack]), none] := by decide +kernel

/-! ## 残局 681：机甲大炮

自己手卡有机甲大炮（攻 0；把手卡的机械族怪兽任意数量送去墓地，从手卡特殊召唤，每送去 1 只攻击力上升 800）、机械猎手（攻 1850）、
大木人18（攻 1600）、鬼坦克T-34（攻 1400）和死者苏生；对手场上有冰（攻 800），基本分 4250。

召唤机械猎手，另外两只机械族怪兽都送去墓地，机甲大炮的攻击力是 1600，死者苏生再把大木人18 特殊召唤。 -/

def puzzle681 (lp : Nat) : State :=
  State.setup { hand := [machinaCannon, mechanicalchaser, inpachi, oniTankT34, monsterReborn] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle681_line :
    (puzzle681 4250).isLethal [.summon 1 [], .pass, .pass, .proc 0 false [2, 6], .pass, .pass,
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle681_wins : (puzzle681 4250).Wins := by win_search

theorem puzzle681_lp4251 : ¬ (puzzle681 4251).Wins := by no_win_search

/-- **代价的张数自己决定**（机甲大炮）：1 只、2 只机械族怪兽都可以，每只上升 800，一只也不送、送冰不行；场上有 5 只怪兽的话不行，不能通常召唤；
被禁忌的圣杯无效的话上升的数值也没有了（只剩圣杯的 400）。深空巡洋舰九型只送正好 1 只手卡的机械族怪兽，场上的不行，另一只深空巡洋舰九型可以。
结果是（自己的手卡、怪兽、墓地，自己的攻击力） -/
theorem puzzle681_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup { hand := h, monsters := m }
      { monsters := [frostosaurus.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name), t.atksOf .mine);
    let p := fun c => [Action.proc 0 false c];
    let h := [machinaCannon, mechanicalchaser, inpachi, hyo];
    let full := [hyo, haniwa, keyMace, axeRaider, geminiElf].map (·.toMonster);
    [see (s h []) (p [2]), see (s h []) (p [2, 6]), see (s h []) (p []), see (s h []) (p [10]),
      see (s h full) (p [2]), see (s h []) [.summon 0 []],
      see (s [machinaCannon, inpachi, forbiddenChalice] [])
        (p [2] ++ [.pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass]),
      see (s [deepSpaceCruiserIX, hyo, inpachi] []) (p [6]), see (s [deepSpaceCruiserIX, hyo, inpachi] []) (p [2]),
      see (s [deepSpaceCruiserIX, hyo] [inpachi.toMonster]) (p [0]),
      see (s [deepSpaceCruiserIX, deepSpaceCruiserIX] []) (p [2]),
      see (s [deepSpaceCruiserIX, inpachi, inpachi] []) (p [2, 6])] =
    [some ([["大木人18", "冰"], ["机甲大炮"], ["机械猎手"]], [800]), some ([["冰"], ["机甲大炮"], ["机械猎手", "大木人18"]], [1600]),
      none, none, none, none, some ([[], ["机甲大炮"], ["大木人18", "禁忌的圣杯"]], [400]), some ([["冰"], ["深空巡洋舰九型"],
      ["大木人18"]], [900]), none, none, some ([[], ["深空巡洋舰九型"], ["深空巡洋舰九型"]], [900]), none] := by decide +kernel

/-! ## 残局 682：合成龙

自己手卡有合成龙（把手卡 3 只怪兽送去墓地特殊召唤，攻击力是它们的等级合计的 300 倍）、青眼白龙（8 星）、黑魔术师（7 星）、冰霜腕龙（6 星）、
巨斧袭击者（攻 1700）和死者苏生；对手场上有冰（攻 800），基本分 10200。

三只上级怪兽送去墓地，合成龙的攻击力是 6300，死者苏生把青眼白龙特殊召唤。 -/

def puzzle682 (lp : Nat) : State :=
  State.setup { hand := [montageDragon, blueEyesWhiteDragon, darkMagician, frostosaurus, axeRaider, monsterReborn] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle682_line :
    (puzzle682 10200).isLethal [.summon 4 [], .pass, .pass, .proc 0 false [2, 6, 10], .pass, .pass,
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle682_wins : (puzzle682 10200).Wins := by win_search

theorem puzzle682_lp10201 : ¬ (puzzle682 10201).Wins := by no_win_search

/-- 合成龙：正好 3 只手卡的怪兽（2 只、4 只、魔法卡、场上的怪兽都不行），攻击力是等级合计的 300 倍：(8 + 4 + 3) × 300 = 4500，(4 + 3 + 2) × 300 = 2700；
被禁忌的圣杯无效的话是 400；不能通常召唤 -/
theorem puzzle682_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup { hand := h, monsters := m }
      { monsters := [frostosaurus.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name), t.atksOf .mine);
    let p := fun c => [Action.proc 0 false c];
    let h := [montageDragon, blueEyesWhiteDragon, axeRaider, hyo, forbiddenChalice, haniwa];
    [see (s h []) (p [2, 6, 10]), see (s h []) (p [6, 10, 18]), see (s h []) (p [2, 6]),
      see (s h []) (p [2, 6, 14]), see (s h []) (p [2, 6, 10, 18]), see (s (h.take 3) [hyo.toMonster]) (p [0, 2, 6]),
      see (s h []) (p [2, 6, 10] ++ [.pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass]),
      see (s h []) [.summon 0 []]] =
    [some ([["禁忌的圣杯", "埴轮"], ["合成龙"], ["青眼白龙", "巨斧袭击者", "冰"]], [4500]), some ([["青眼白龙", "禁忌的圣杯"], ["合成龙"],
      ["巨斧袭击者", "冰", "埴轮"]], [2700]), none, none, none, none, some ([["埴轮"], ["合成龙"], ["青眼白龙", "巨斧袭击者", "冰",
      "禁忌的圣杯"]], [400]), none] := by decide +kernel

/-! ## 残局 683：门之守护神

自己场上有雷魔神-桑迦（攻 2600）、风魔神-修迦和水魔神-斯迦，手卡有门之守护神（攻 3750；把这三只各 1 只解放，从手卡特殊召唤）和死者苏生；
对手场上有青眼白龙（攻 3000），基本分 3350。

三只魔神自己都打不过青眼白龙；解放之后门之守护神破坏它（750），死者苏生特殊召唤的雷魔神-桑迦直接攻击。 -/

def puzzle683 (lp : Nat) : State :=
  State.setup { monsters := [sangaOfTheThunder.toMonster, kazejin.toMonster, suijin.toMonster],
                hand := [gateGuardian, monsterReborn] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle683_line :
    (puzzle683 3350).isLethal [.proc 0 false [0, 4, 8], .pass, .pass, .activate 0 (some (.grave .mine 0)),
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle683_wins : (puzzle683 3350).Wins := by win_search

theorem puzzle683_lp3351 : ¬ (puzzle683 3351).Wins := by no_win_search

/-- 门之守护神要三只不同的怪兽各 1 只：两只雷魔神-桑迦加风魔神-修迦、只有 2 只、手卡的雷魔神-桑迦都不行，里侧表示、守备表示的可以；
场上有 5 只怪兽也可以，空出来的格子放它 -/
theorem puzzle683_rules :
    let s := fun (m : List Monster) => State.setup { hand := [gateGuardian, sangaOfTheThunder], monsters := m }
      { monsters := [suijin.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name), t.atksOf .mine);
    let p := fun c => [Action.proc 0 false c];
    let a := sangaOfTheThunder.toMonster;
    let b := kazejin.toMonster;
    let c := suijin.toMonster;
    [see (s [a, b, c]) (p [0, 4, 8]), see (s [a, a, b, c]) (p [0, 4, 8]), see (s [a, a, b, c]) (p [4, 8, 12]),
      see (s [c, sangaOfTheThunder.toMonster .faceDown, kazejin.toMonster .defense]) (p [0, 4, 8]),
      see (s [a, b]) (p [0, 4]), see (s [b, c]) (p [0, 2, 4]), see (s [a, b, c, a, hyo.toMonster]) (p [0, 4, 8]),
      see (s [a, b, c]) (p [])] =
    [some ([["雷魔神-桑迦"], ["门之守护神"], ["雷魔神-桑迦", "风魔神-修迦", "水魔神-斯迦"]], [3750]), none, some ([["雷魔神-桑迦"], ["雷魔神-桑迦",
      "门之守护神"], ["雷魔神-桑迦", "风魔神-修迦", "水魔神-斯迦"]], [2600, 3750]), some ([["雷魔神-桑迦"], ["门之守护神"], ["水魔神-斯迦",
      "雷魔神-桑迦", "风魔神-修迦"]], [3750]), none, none, some ([["雷魔神-桑迦"], ["雷魔神-桑迦", "冰", "门之守护神"], ["雷魔神-桑迦",
      "风魔神-修迦", "水魔神-斯迦"]], [2600, 800, 3750]), none] := by decide +kernel

/-! ## 残局 684：真魔兽 加泽特

自己场上有双生精灵（攻 1900）和守备表示的岩石巨兵（攻 1300），手卡有真魔兽 加泽特（把自己场上的怪兽全部解放，从手卡特殊召唤，攻击力是它们的原本攻击力合计，
有贯穿）和巨斧袭击者（攻 1700）；对手场上有守备表示的圣精灵（守 2000），基本分 2900。

先召唤巨斧袭击者再一起解放：1900 + 1300 + 1700 = 4900，贯穿 2900。 -/

def puzzle684 (lp : Nat) : State :=
  State.setup { monsters := [geminiElf.toMonster, giantSoldierOfStone.toMonster .defense],
                hand := [legendaryMajuGarzett, axeRaider] }
    { lp, monsters := [mysticalElf.toMonster .defense] }

theorem puzzle684_line :
    (puzzle684 2900).isLethal [.summon 1 [], .pass, .pass, .proc 0 false [0, 4, 8], .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle684_wins : (puzzle684 2900).Wins := by win_search

theorem puzzle684_lp2901 : ¬ (puzzle684 2901).Wins := by no_win_search

/-- **代价是场上的全部怪兽**（真魔兽 加泽特）：少一只、一只也没有都不行，里侧表示、守备表示的也一起解放；攻击力是**原本**攻击力的合计（突进加的 700
不算），特殊召唤之后再发动突进的话照样上升；场上有 5 只怪兽也可以；不能通常召唤（放了 2 只祭品也不行） -/
theorem puzzle684_rules :
    let s := fun (m : List Monster) => State.setup { hand := [legendaryMajuGarzett, rushRecklessly], monsters := m }
      { monsters := [frostosaurus.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name), t.atksOf .mine);
    let p := fun c => [Action.proc 0 false c];
    let m := [geminiElf.toMonster, axeRaider.toMonster .defense, hyo.toMonster .faceDown];
    [see (s m) (p [0, 4, 8]), see (s m) (p [0, 4]), see (s m) (p [0]), see (s []) (p []), see (s m) (p []),
      see (s [geminiElf.toMonster]) [.activate 1 (some (.monster .mine 0)), .pass, .pass, .proc 0 false [0]],
      see (s [geminiElf.toMonster]) (p [0] ++ [.pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass]),
      see (s (m ++ [haniwa.toMonster, keyMace.toMonster])) (p [0, 4, 8, 12, 16]), see (s m) [.summon 0 [0, 1]]] =
    [some ([["突进"], ["真魔兽 加泽特"], ["双生精灵", "巨斧袭击者", "冰"]], [4400]), none, none, none, none, some ([[],
      ["真魔兽 加泽特"], ["突进", "双生精灵"]], [1900]), some ([[], ["真魔兽 加泽特"], ["双生精灵", "突进"]], [2600]), some ([["突进"],
      ["真魔兽 加泽特"], ["双生精灵", "巨斧袭击者", "冰", "埴轮", "心钥妖精"]], [5300]), none] := by decide +kernel

/-! ## 残局 685：炮塔战士

自己场上有战士 戴·格雷法（攻 1700）和冰（攻 800），手卡有炮塔战士（攻 1200；解放 1 只战士族怪兽，从手卡特殊召唤，攻击力上升解放的怪兽的原本攻击力）和
死者苏生；对手场上有恶魔召唤（攻 2500），基本分 2900。

解放战士 戴·格雷法，炮塔战士的攻击力是 2900，破坏恶魔召唤（400）；死者苏生把战士 戴·格雷法特殊召唤，和冰一起直接攻击。 -/

def puzzle685 (lp : Nat) : State :=
  State.setup { monsters := [warriorDaiGrepher.toMonster, hyo.toMonster], hand := [turretWarrior, monsterReborn] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle685_line :
    (puzzle685 2900).isLethal [.proc 0 false [0], .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass,
      .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle685_wins : (puzzle685 2900).Wins := by win_search

theorem puzzle685_lp2901 : ¬ (puzzle685 2901).Wins := by no_win_search

/-- 娱乐伙伴 妙想魔女（密码 64450427）：灵摆怪兽，灵摆效果没有写进来，所以不在卡池里。这里只用它的名字、「娱乐伙伴」和灵摆怪兽的身份，
检查它不能作娱乐伙伴 手艺魔术家的代价 -/
def performapalWhimWitch : Card :=
  { name := "娱乐伙伴 妙想魔女",
    kind := .monster { level := 3, atk := 800, dfn := 800, race := .spellcaster, attr := .dark, scale := some 4 },
    series := ["Performapal"] }

/-- 炮塔战士解放战士族怪兽，里侧表示的也可以，双生精灵、手卡的战士族怪兽不行，上升的是原本攻击力（突进加的不算）。娱乐伙伴 手艺魔术家解放灵摆怪兽以外的
「娱乐伙伴」怪兽（双生精灵、灵摆怪兽娱乐伙伴 妙想魔女不行），丢弃 1 张手卡破坏场上 1 张表侧表示的卡（里侧表示的怪兽不行，没有丢弃也不行）。
结果是（自己的手卡、怪兽、墓地，对手的怪兽、魔法陷阱卡，自己的攻击力） -/
theorem puzzle685_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup { hand := h, monsters := m }
      { monsters := [axeRaider.toMonster, frostosaurus.toMonster .faceDown],
        spellTraps := [mysticalSpaceTyphoon.toSet, faceUp insectBarrier] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.opp.monsters.map (·.toCard),
        t.opp.spellTraps.map (·.card)].map fun l => l.map (·.name), t.atksOf .mine);
    let p := fun c => [Action.proc 0 false c];
    let w := performapalSleightHandMagician;
    let x := [performapalWhipSnake.toMonster, geminiElf.toMonster, performapalWhimWitch.toMonster];
    let q := p [0] ++ [.pass, .pass];
    [see (s [turretWarrior] [axeRaider.toMonster, geminiElf.toMonster]) (p [0]),
      see (s [turretWarrior] [axeRaider.toMonster, geminiElf.toMonster]) (p [4]),
      see (s [turretWarrior] [axeRaider.toMonster .faceDown]) (p [0]),
      see (s [turretWarrior, rushRecklessly] [axeRaider.toMonster])
        [.activate 1 (some (.monster .mine 0)), .pass, .pass, .proc 0 false [0]],
      see (s [turretWarrior, axeRaider] []) (p [2]),
      see (s [w, hinotama] x) (p [0]), see (s [w, hinotama] x) (p [4]), see (s [w, hinotama] x) (p [8]),
      see (s [w, hinotama] x) (q ++ [.ignite 2 [0] (some (.monster .opp 0)), .pass, .pass]),
      see (s [w, hinotama] x) (q ++ [.ignite 2 [0] (some (.spellTrap .opp 1)), .pass, .pass]),
      see (s [w, hinotama] x) (q ++ [.ignite 2 [0] (some (.monster .opp 1))]),
      see (s [w, hinotama] x) (q ++ [.ignite 2 [] (some (.monster .opp 0))])] =
    [some ([[], ["双生精灵", "炮塔战士"], ["巨斧袭击者"], ["巨斧袭击者", "冰霜腕龙"], ["旋风", "除虫网"]], [1900, 2900]), none, some ([[],
      ["炮塔战士"], ["巨斧袭击者"], ["巨斧袭击者", "冰霜腕龙"], ["旋风", "除虫网"]], [2900]), some ([[], ["炮塔战士"], ["突进", "巨斧袭击者"],
      ["巨斧袭击者", "冰霜腕龙"], ["旋风", "除虫网"]], [2900]), none, some ([["火球"], ["双生精灵", "娱乐伙伴 妙想魔女", "娱乐伙伴 手艺魔术家"],
      ["娱乐伙伴 鞭子蛇"], ["巨斧袭击者", "冰霜腕龙"], ["旋风", "除虫网"]], [1900, 800, 2500]), none, none, some ([[], ["双生精灵",
      "娱乐伙伴 妙想魔女", "娱乐伙伴 手艺魔术家"], ["娱乐伙伴 鞭子蛇", "火球"], ["冰霜腕龙"], ["旋风", "除虫网"]], [1900, 800, 2500]), some ([[],
      ["双生精灵", "娱乐伙伴 妙想魔女", "娱乐伙伴 手艺魔术家"], ["娱乐伙伴 鞭子蛇", "火球"], ["巨斧袭击者", "冰霜腕龙"], ["旋风"]], [1900, 800, 2500]),
      none, none] := by decide +kernel

/-! ## 残局 686：异次元的精灵

自己场上有里侧守备表示的青眼白龙（攻 3000），手卡有异次元的精灵（1 星调整；把自己场上 1 只表侧表示怪兽除外，从手卡特殊召唤）、巨斧袭击者（4 星）、
异次元复活（丢弃 1 张手卡，把除外的自己 1 只怪兽特殊召唤）和宇宙女王，额外卡组有魔力人造人（5 星同调怪兽，攻 2400）；对手场上有冰（攻 800），
基本分 4600。

通常召唤留给巨斧袭击者；青眼白龙反转召唤之后除外，异次元复活再让它回来，另外两只同调召唤魔力人造人。 -/

def puzzle686 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster .faceDown],
                hand := [dDSprite, axeRaider, dDRDifferentDimensionReincarnation, cosmoQueen],
                extra := [magicalAndroid] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle686_line :
    (puzzle686 4600).isLethal [.summon 1 [], .pass, .pass, .changePosition 0, .pass, .pass, .proc 0 false [0],
      .pass, .pass, .activate 0 (some (.banished .mine 0)) [0], .pass, .pass, .extraSummon 0 [0, 1] false,
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle686_wins : (puzzle686 4600).Wins := by win_search

theorem puzzle686_lp4601 : ¬ (puzzle686 4601).Wins := by no_win_search

/-- 异次元的精灵的代价是除外场上 1 只表侧表示的怪兽：攻击表示、守备表示都可以，里侧表示的、手卡的、2 只、一只也不选都不行；场上有 5 只怪兽也可以。
结果是（自己的手卡、怪兽、墓地、除外的卡、额外卡组） -/
theorem puzzle686_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, extra := [magicalAndroid] }
      { monsters := [frostosaurus.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished, t.me.extra].map fun l => l.map (·.name);
    let p := fun c => [Action.proc 0 false c, .pass, .pass];
    let m := [axeRaider.toMonster, geminiElf.toMonster .defense, hyo.toMonster .faceDown];
    [see (s [dDSprite] m) (p [0]), see (s [dDSprite] m) (p [4]), see (s [dDSprite] m) (p [8]),
      see (s [dDSprite, haniwa] []) (p [2]), see (s [dDSprite] m) (p [0, 4]), see (s [dDSprite] m) (p []),
      see (s [dDSprite] (m ++ [haniwa.toMonster, keyMace.toMonster])) (p [0]),
      see (s [dDSprite] m) (p [0] ++ [.extraSummon 0 [0, 2] false .main])] =
    [some [[], ["双生精灵", "冰", "异次元的精灵"], [], ["巨斧袭击者"], ["魔力人造人"]], some [[], ["巨斧袭击者", "冰", "异次元的精灵"], [],
      ["双生精灵"], ["魔力人造人"]], none, none, none, none, some [[], ["双生精灵", "冰", "埴轮", "心钥妖精", "异次元的精灵"], [],
      ["巨斧袭击者"], ["魔力人造人"]], some [[], ["冰", "魔力人造人"], ["双生精灵", "异次元的精灵"], ["巨斧袭击者"], []]] := by decide +kernel

/-! ## 残局 687：怒怒怒破坏者

自己手卡有怒怒怒破坏者（6 星，攻 1900；只有对方场上有怪兽的场合从手卡特殊召唤，等级变成 4 星）、巨斧袭击者（4 星）和死者苏生，额外卡组有
宝石骑士·珍珠（攻 2600）和暗叛逆超量龙（攻 2500；取除 2 个超量素材，对方 1 只怪兽的攻击力变成一半，自己上升那个数值）；对手场上有冰霜腕龙（攻 2600），
基本分 4400。

怒怒怒破坏者要在召唤巨斧袭击者之前特殊召唤；两只叠放暗叛逆超量龙，取除的怒怒怒破坏者再用死者苏生特殊召唤。 -/

def puzzle687 (lp : Nat) : State :=
  State.setup { hand := [dododoBuster, axeRaider, monsterReborn], extra := [gemKnightPearl, darkRebellionXyzDragon] }
    { lp, monsters := [frostosaurus.toMonster] }

theorem puzzle687_line :
    (puzzle687 4400).isLethal [.proc 0 false [], .pass, .pass, .summon 0 [], .pass, .pass,
      .extraSummon 1 [0, 1] false, .pass, .pass, .ignite 0 [0, 1] (some (.monster .opp 0)), .pass, .pass,
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle687_wins : (puzzle687 4400).Wins := by win_search

theorem puzzle687_lp4401 : ¬ (puzzle687 4401).Wins := by no_win_search

/-- **场上要有表侧表示的超量怪兽**：光子杀戮者看双方的场上，只能是守备表示；大地运转兽只看对方的场上，只能是攻击表示；半月龙 半径龙只看对方的场上，
这样特殊召唤的等级变成 8 星，能和青眼白龙叠放（通常召唤的不行），被禁忌的圣杯无效的话变回 4 星。结果是（自己的手卡、怪兽，怪兽的等级） -/
theorem puzzle687_rules :
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, extra := [darkRebellionXyzDragon, divineDragonKnightFelgrand] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard)].map fun l => l.map (·.name), t.me.monsters.map (·.level));
    let p := fun d => [Action.proc 0 d []];
    let x := [gemKnightPearl.toMonster];
    let b := blueEyesWhiteDragon.toMonster;
    let r := p false ++ [.pass, .pass];
    [see (s [photonSlasher] [] x) (p true), see (s [photonSlasher] [] x) (p false),
      see (s [photonSlasher] x []) (p true), see (s [photonSlasher] [] [hyo.toMonster]) (p true),
      see (s [photonSlasher] [] [gemKnightPearl.toMonster .faceDown]) (p true),
      see (s [grandram] [] x) (p false), see (s [grandram] [] x) (p true), see (s [grandram] x []) (p false),
      see (s [radiusTheHalfMoonDragon] [b] x) (p false), see (s [radiusTheHalfMoonDragon] [b] []) (p false),
      see (s [radiusTheHalfMoonDragon] [b] x) (r ++ [.extraSummon 1 [0, 1] false .main]),
      see (s [radiusTheHalfMoonDragon] [b] x) [.summon 0 [], .pass, .pass, .extraSummon 1 [0, 1] false .main],
      see (s [radiusTheHalfMoonDragon, forbiddenChalice] [b] x)
        (r ++ [.activate 0 (some (.monster .mine 1)), .pass, .pass])] =
    [some ([[], ["光子杀戮者"]], [5]), none, some ([[], ["宝石骑士·珍珠", "光子杀戮者"]], [0, 5]), none, none, some ([[],
      ["大地运转兽"]], [4]), none, none, some ([[], ["青眼白龙", "半月龙 半径龙"]], [8, 8]), none, some ([[], ["神龙骑士 闪耀"]],
      [0]), none, some ([[], ["青眼白龙", "半月龙 半径龙"]], [8, 4])] := by decide +kernel

/-- **自己场上的怪兽有要求**：怒怒怒破坏者要自己没有怪兽、对方有，等级变成 4 星；机关傀儡-磁力人偶要自己只有表侧表示的「机关傀儡」怪兽，而且至少 1 只，
对方也要有怪兽；领头蝴蝶要对方有同调怪兽、自己没有。大吃虫这样特殊召唤的话对方 1 只怪兽的攻击力下降 300，通常召唤的没有这个效果。
结果是（自己的手卡、怪兽、墓地，自己怪兽的等级接着对手的攻击力） -/
theorem puzzle687_only_rules :
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, extra := [gemKnightPearl] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name),
        t.me.monsters.map (·.level) ++ t.atksOf .opp);
    let p := [Action.proc 0 false []];
    let e := axeRaider.toMonster;
    let g := gimmickPuppetScissorArms;
    [see (s [dododoBuster] [] [hyo.toMonster]) p, see (s [dododoBuster] [e] [hyo.toMonster]) p,
      see (s [dododoBuster] [] []) p,
      see (s [dododoBuster, axeRaider] [] [hyo.toMonster])
        (p ++ [.pass, .pass, .summon 0 [], .pass, .pass, .extraSummon 0 [0, 1] false .main]),
      see (s [gimmickPuppetMagnetDoll] [g.toMonster] [hyo.toMonster]) p,
      see (s [gimmickPuppetMagnetDoll] [g.toMonster, e] [hyo.toMonster]) p,
      see (s [gimmickPuppetMagnetDoll] [g.toMonster .faceDown] [hyo.toMonster]) p,
      see (s [gimmickPuppetMagnetDoll] [] [hyo.toMonster]) p, see (s [gimmickPuppetMagnetDoll] [g.toMonster] []) p,
      see (s [reedButterfly] [e] [magicalAndroid.toMonster]) p,
      see (s [reedButterfly] [scarredWarrior.toMonster] [magicalAndroid.toMonster]) p,
      see (s [reedButterfly] [] [hyo.toMonster]) p,
      see (s [biteBug] [] [gemKnightPearl.toMonster]) (p ++ [.trigger 0 (some (.monster .opp 0)), .pass, .pass]),
      see (s [biteBug] [] [gemKnightPearl.toMonster]) [.summon 0 [], .pass, .pass]] =
    [some ([[], ["怒怒怒破坏者"], []], [4, 800]), none, none, some ([[], ["宝石骑士·珍珠"], []], [0, 800]), some ([[],
      ["机关傀儡-剪刀臂", "机关傀儡-磁力人偶"], []], [4, 8, 800]), none, none, none, none, some ([[], ["巨斧袭击者", "领头蝴蝶"], []],
      [4, 1, 2400]), none, none, some ([[], ["大吃虫"], []], [3, 2300]), some ([[], ["大吃虫"], []], [3,
      2600])] := by decide +kernel

/-- 怒怒怒破坏者上级召唤成功的话，把自己墓地 1 只「怒怒怒」怪兽守备表示特殊召唤（怒怒怒机器人、另一只怒怒怒破坏者可以，冰不行），也可以不发动。
结果是（自己的怪兽、墓地，怪兽的等级、表示形式） -/
theorem puzzle687_buster_rules :
    let s := State.setup { hand := [dododoBuster], monsters := [axeRaider.toMonster],
                           grave := [dododoBot, hyo, dododoBuster] }
      { monsters := [frostosaurus.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name), t.me.monsters.map (·.level),
        t.me.monsters.map (·.pos));
    let k := fun i => [Action.summon 0 [0], .trigger 0 (some (.grave .mine i)), .pass, .pass];
    [see s (k 0), see s (k 1), see s (k 2), see s [.summon 0 [0], .pass, .pass, .pass]] =
    [some ([["怒怒怒破坏者", "怒怒怒机器人"], ["冰", "怒怒怒破坏者", "巨斧袭击者"]], [6, 4], [.attack, .defense]), none,
      some ([["怒怒怒破坏者", "怒怒怒破坏者"], ["怒怒怒机器人", "冰", "巨斧袭击者"]], [6, 6], [.attack, .defense]), some ([["怒怒怒破坏者"],
      ["怒怒怒机器人", "冰", "怒怒怒破坏者", "巨斧袭击者"]], [6], [.attack])] := by decide +kernel

/-- 流水刺拳大熊猫：双方的场上合计有 2 只表侧表示的兽战士族怪兽就可以，1 回合 1 次；从场上送去墓地的场合让 1 只怪兽的攻击力上升 500，
从卡组送去墓地的话没有 -/
theorem puzzle687_panda_rules :
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, deck := [jabbingPanda, hyo] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name), t.atksOf .mine);
    let p := [Action.proc 0 false [], .pass, .pass];
    let b := battleOx.toMonster;
    let x := cannonSoldier.toMonster;
    let k := [Action.ignite 0 [1] none];
    [see (s [jabbingPanda, jabbingPanda] [b] [b]) p, see (s [jabbingPanda] [b] [hyo.toMonster]) p,
      see (s [jabbingPanda] [] [b, b]) p, see (s [jabbingPanda] [b] [battleOx.toMonster .faceDown]) p,
      see (s [jabbingPanda, jabbingPanda] [b] [b]) (p ++ p),
      see (s [] [x, jabbingPanda.toMonster] [b])
        (k ++ [.pass, .pass, .trigger 0 (some (.monster .mine 0)), .pass, .pass]),
      see (s [foolishBurial] [x] [b])
        [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)), .trigger 0 (some (.monster .mine 0))]] =
    [some ([["流水刺拳大熊猫"], ["牛头人", "流水刺拳大熊猫"], []], [1700, 1500]), none, some ([[], ["流水刺拳大熊猫"], []], [1500]),
      none, none, some ([[], ["加农炮兵"], ["流水刺拳大熊猫"]], [1900]), none] := by decide +kernel

/-! ## 残局 688：内燃雷火沸动机

自己场上有冰（攻 800），手卡有内燃雷火沸动机（4 星；把手卡·场上 1 张卡送去墓地，从手卡特殊召唤）、巨斧袭击者（4 星）和融合，额外卡组有暗叛逆超量龙
（攻 2500）；对手场上有冰霜腕龙（攻 2600），基本分 3300。

代价用没有用处的融合，冰留下来直接攻击。 -/

def puzzle688 (lp : Nat) : State :=
  State.setup { monsters := [hyo.toMonster], hand := [iceRyzeal, axeRaider, polymerization],
                extra := [darkRebellionXyzDragon] }
    { lp, monsters := [frostosaurus.toMonster] }

theorem puzzle688_line :
    (puzzle688 3300).isLethal [.summon 1 [], .pass, .pass, .proc 0 false [2], .pass, .pass,
      .extraSummon 0 [1, 2] false, .pass, .pass, .ignite 1 [0, 1] (some (.monster .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle688_wins : (puzzle688 3300).Wins := by win_search

theorem puzzle688_lp3301 : ¬ (puzzle688 3301).Wins := by no_win_search

/-- **代价从手卡·场上选 1 张**（内燃雷火沸动机）：手卡的怪兽、魔法、另一张同名卡，场上表侧、里侧表示的怪兽，盖放的、表侧表示的魔法陷阱卡都可以，不选、选 2 张不行；
场上有 5 只怪兽的话要用场上的怪兽。这样的特殊召唤 1 回合 1 次，之后从额外卡组只能特殊召唤 4 阶超量怪兽（魔力人造人不行）。
结果是（自己的手卡、怪兽、魔法陷阱卡、墓地） -/
theorem puzzle688_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, spellTraps := [sakuretsuArmor.toSet, faceUp insectBarrier],
        extra := [gemKnightPearl, magicalAndroid], deck := [iceRyzeal, hyo, swordRyzeal] }
      { monsters := [frostosaurus.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.spellTraps.map (·.card), t.me.grave].map fun l => l.map (·.name);
    let p := fun c => [Action.proc 0 false c, .pass, .pass];
    let m := [axeRaider.toMonster, hyo.toMonster .faceDown];
    let h := [iceRyzeal, haniwa, hinotama, iceRyzeal];
    let full := [axeRaider, hyo, haniwa, geminiElf, keyMace].map (·.toMonster);
    [see (s h m) (p [2]), see (s h m) (p [6]), see (s h m) (p [10]), see (s h m) (p [0]), see (s h m) (p [4]),
      see (s h m) (p [1]), see (s h m) (p [5]), see (s h m) (p []), see (s h m) (p [2, 6]), see (s h full) (p [2]),
      see (s h full) (p [4]), see (s h m) (p [2] ++ [.proc 1 false [2]]),
      see (s h m) (p [2] ++ [.extraSummon 0 [0, 2] false .main]),
      see (s h [galaxySerpent.toMonster, hyo.toMonster]) (p [2] ++ [.extraSummon 1 [0, 1] false .main]),
      see (s h [galaxySerpent.toMonster, hyo.toMonster]) [.extraSummon 1 [0, 1] false .main]] =
    [some [["火球", "内燃雷火沸动机"], ["巨斧袭击者", "冰", "内燃雷火沸动机"], ["炸裂装甲", "除虫网"], ["埴轮"]], some [["埴轮", "内燃雷火沸动机"],
      ["巨斧袭击者", "冰", "内燃雷火沸动机"], ["炸裂装甲", "除虫网"], ["火球"]], some [["埴轮", "火球"], ["巨斧袭击者", "冰", "内燃雷火沸动机"],
      ["炸裂装甲", "除虫网"], ["内燃雷火沸动机"]], some [["埴轮", "火球", "内燃雷火沸动机"], ["冰", "内燃雷火沸动机"], ["炸裂装甲", "除虫网"],
      ["巨斧袭击者"]], some [["埴轮", "火球", "内燃雷火沸动机"], ["巨斧袭击者", "内燃雷火沸动机"], ["炸裂装甲", "除虫网"], ["冰"]], some [["埴轮",
      "火球", "内燃雷火沸动机"], ["巨斧袭击者", "冰", "内燃雷火沸动机"], ["除虫网"], ["炸裂装甲"]], some [["埴轮", "火球", "内燃雷火沸动机"], ["巨斧袭击者",
      "冰", "内燃雷火沸动机"], ["炸裂装甲"], ["除虫网"]], none, none, none, some [["埴轮", "火球", "内燃雷火沸动机"], ["巨斧袭击者", "埴轮",
      "双生精灵", "心钥妖精", "内燃雷火沸动机"], ["炸裂装甲", "除虫网"], ["冰"]], none, some [["火球", "内燃雷火沸动机"], ["冰", "宝石骑士·珍珠"],
      ["炸裂装甲", "除虫网"], ["埴轮"]], none, some [["内燃雷火沸动机", "埴轮", "火球", "内燃雷火沸动机"], ["魔力人造人"], ["炸裂装甲", "除虫网"],
      ["银河海蛇", "冰"]]] := by decide +kernel

/-- 内燃雷火沸动机召唤成功的话从卡组把同名卡以外的「雷火沸动」怪兽特殊召唤（同名卡、冰不行）；特殊召唤的没有这个效果 -/
theorem puzzle688_summon_rules :
    let s := fun (h d : List Card) => State.setup { hand := h, deck := d }
      { monsters := [frostosaurus.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.deck].map fun l => l.map (·.name);
    let k := [Action.summon 0 [], .trigger 0 none, .pass, .pass];
    let d := [iceRyzeal, hyo, swordRyzeal];
    [see (s [iceRyzeal] d) (k ++ [.choose (some (.deck 2 false))]),
      see (s [iceRyzeal] d) (k ++ [.choose (some (.deck 0 false))]),
      see (s [iceRyzeal] d) (k ++ [.choose (some (.deck 1 false))]),
      see (s [iceRyzeal, hyo] d) [.proc 0 false [2], .trigger 0 none]] =
    [some [[], ["内燃雷火沸动机", "剑式阴极雷火沸动机"], ["内燃雷火沸动机", "冰"]], none, none, none] := by decide +kernel

/-! ## 残局 689：暗黑战士 格雷法

自己手卡有暗黑战士 格雷法（攻 1700；丢弃 1 只 5 星以上的暗属性怪兽，从手卡特殊召唤；1 回合 1 次，丢弃 1 只暗属性怪兽，从卡组把 1 只暗属性怪兽
送去墓地）、恶魔召唤、真红眼黑龙、机械猎手（攻 1850）和死者苏生，卡组有宇宙女王（攻 2900）；对手场上有冰（攻 800），基本分 5650。

两只上级怪兽正好作两次代价，宇宙女王送去墓地，用死者苏生特殊召唤。 -/

def puzzle689 (lp : Nat) : State :=
  State.setup { hand := [darkGrepher, summonedSkull, redEyesBlackDragon, mechanicalchaser, monsterReborn],
                deck := [cosmoQueen] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle689_line :
    (puzzle689 5650).isLethal [.summon 3 [], .pass, .pass, .proc 0 false [0], .pass, .pass, .ignite 1 [0] none,
      .pass, .pass, .choose (some (.deck 0 false)), .activate 0 (some (.grave .mine 2)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle689_wins : (puzzle689 5650).Wins := by win_search

theorem puzzle689_lp5651 : ¬ (puzzle689 5651).Wins := by no_win_search

/-- 暗黑战士 格雷法特殊召唤的代价是 5 星以上的暗属性怪兽（4 星的机械猎手、水属性的冰霜腕龙不行）；效果的代价是手卡的暗属性怪兽，几星都可以，
从卡组也只能把暗属性怪兽送去墓地（双生精灵不行），1 回合 1 次。结果是（自己的手卡、怪兽、墓地、卡组） -/
theorem puzzle689_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := [cosmoQueen, geminiElf, grenTacticianOfDarkWorld, hinotama] }
      { monsters := [frostosaurus.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.deck].map fun l => l.map (·.name);
    let p := fun c => [Action.proc 0 false c, .pass, .pass];
    let k := fun i j => [Action.ignite 0 [i] none, .pass, .pass, .choose (some (.deck j false))];
    let h := [darkGrepher, summonedSkull, mechanicalchaser, frostosaurus, grenTacticianOfDarkWorld];
    let g := [darkGrepher.toMonster];
    [see (s h []) (p [0]), see (s h []) (p [1]), see (s h []) (p [2]), see (s h []) (p []), see (s h []) (p [0, 1]),
      see (s h []) (p [0] ++ k 0 0), see (s h g) (k 1 2), see (s h g) (k 4 0), see (s h g) (k 3 0),
      see (s h g) (k 1 1), see (s h g) (k 1 0 ++ k 1 1)] =
    [some [["机械猎手", "冰霜腕龙", "暗黑界的策士 格林"], ["暗黑战士 格雷法"], ["恶魔召唤"], ["宇宙女王", "双生精灵", "暗黑界的策士 格林", "火球"]], none,
      none, none, none, some [["冰霜腕龙", "暗黑界的策士 格林"], ["暗黑战士 格雷法"], ["恶魔召唤", "机械猎手", "宇宙女王"], ["双生精灵",
      "暗黑界的策士 格林", "火球"]], some [["暗黑战士 格雷法", "机械猎手", "冰霜腕龙", "暗黑界的策士 格林"], ["暗黑战士 格雷法"], ["恶魔召唤", "暗黑界的策士 格林"],
      ["宇宙女王", "双生精灵", "火球"]], some [["暗黑战士 格雷法", "恶魔召唤", "机械猎手", "冰霜腕龙"], ["暗黑战士 格雷法"], ["暗黑界的策士 格林", "宇宙女王"],
      ["双生精灵", "暗黑界的策士 格林", "火球"]], none, none, none] := by decide +kernel

/-- 阈电压电子人要自己没有怪兽，丢弃 1 只电子界族怪兽，对方怪兽的攻击力下降 500；机关傀儡-素瓷人偶丢弃 1 只「机关傀儡」怪兽，自己有别的怪兽也可以。
结果是（自己的手卡、怪兽、墓地，对手的攻击力） -/
theorem puzzle689_borg_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup { hand := h, monsters := m }
      { monsters := [frostosaurus.toMonster, hyo.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name), t.atksOf .opp);
    let p := fun c => [Action.proc 0 false c, .pass, .pass];
    let h := [thresholdBorg, leotron, hyo];
    let d := [gimmickPuppetBisqueDoll, gimmickPuppetMagnetDoll, hyo];
    [see (s h []) (p [0]), see (s h []) (p [1]), see (s h [hyo.toMonster]) (p [0]), see (s h []) (p []),
      see (s d []) (p [0]), see (s d []) (p [1]), see (s d [hyo.toMonster]) (p [0])] =
    [some ([["冰"], ["阈电压电子人"], ["骑狮机兽"]], [2100, 300]), none, none, none, some ([["冰"], ["机关傀儡-素瓷人偶"],
      ["机关傀儡-磁力人偶"]], [2600, 800]), none, some ([["冰"], ["冰", "机关傀儡-素瓷人偶"], ["机关傀儡-磁力人偶"]], [2600,
      800])] := by decide +kernel

/-- 墓地的机关傀儡-素瓷人偶除外之后，这个回合对方的强制脱出装置不能以自己的「机关傀儡」怪兽为对象，双生精灵还可以；机关傀儡-磁力人偶在墓地没有效果。
结果是（自己的手卡、怪兽、墓地、除外的卡） -/
theorem puzzle689_doll_rules :
    let s := fun (g : List Card) => State.setup
      { monsters := [gimmickPuppetScissorArms.toMonster, geminiElf.toMonster], hand := [gimmickPuppetMagnetDoll],
        grave := g }
      { monsters := [frostosaurus.toMonster], spellTraps := [compulsoryEvacuationDevice.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let k := [Action.activateGrave 0 none [], .pass, .pass];
    let x := fun i => [Action.toBattle, .pass, .activateSet 0 (some (.monster .mine i)), .pass, .pass];
    [see (s [gimmickPuppetBisqueDoll]) k, see (s [gimmickPuppetBisqueDoll]) (k ++ x 0),
      see (s [gimmickPuppetBisqueDoll]) (k ++ x 1), see (s []) (x 0), see (s [gimmickPuppetMagnetDoll]) k] =
    [some [["机关傀儡-磁力人偶"], ["机关傀儡-剪刀臂", "双生精灵"], [], ["机关傀儡-素瓷人偶"]], none, some [["机关傀儡-磁力人偶", "双生精灵"],
      ["机关傀儡-剪刀臂"], [], ["机关傀儡-素瓷人偶"]], some [["机关傀儡-磁力人偶", "机关傀儡-剪刀臂"], ["双生精灵"], [], []], none] := by decide +kernel

/-! ## 残局 690：XX-剑士 福特罗尔

自己场上有 X-剑士 安娜佩瑞拉（攻 1800），手卡有 XX-剑士 雷吉格拉（攻 200）和 XX-剑士 福特罗尔（攻 2400；自己场上有 2 只以上「X-剑士」怪兽的场合才能从手卡
特殊召唤；1 回合 1 次，把自己墓地 1 只 4 星以下的「X-剑士」怪兽特殊召唤），墓地有 XX-剑士 加尔塞姆（攻 1400，自己场上每有 1 只「X-剑士」怪兽上升 200）；
对手场上有冰（攻 800），基本分 5800。

召唤 XX-剑士 雷吉格拉凑够 2 只；XX-剑士 加尔塞姆留在墓地，不加入手卡。 -/

def puzzle690 (lp : Nat) : State :=
  State.setup { monsters := [xSaberAnuPiranha.toMonster], hand := [xXSaberRagigura, xXSaberFaultroll],
                grave := [xXSaberGarsem] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle690_line :
    (puzzle690 5800).isLethal [.summon 0 [], .pass, .pass, .pass, .proc 0 false [], .pass, .pass,
      .ignite 2 [] (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass, .attack 3 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle690_wins : (puzzle690 5800).Wins := by win_search

theorem puzzle690_lp5801 : ¬ (puzzle690 5801).Wins := by no_win_search

/-- XX-剑士 福特罗尔要自己场上有 2 只表侧表示的「X-剑士」怪兽（1 只、有 1 只是里侧表示、另一只是冰都不行），不能通常召唤；特殊召唤的是墓地 4 星以下的
「X-剑士」怪兽（5 星的 XX-剑士 加德斯特莱克、冰不行），1 回合 1 次。结果是（自己的手卡、怪兽、墓地） -/
theorem puzzle690_rules :
    let s := fun (h g : List Card) (m : List Monster) => State.setup { hand := h, monsters := m, grave := g }
      { monsters := [frostosaurus.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let p := [Action.proc 0 false [], .pass, .pass];
    let a := xSaberAnuPiranha.toMonster;
    let g := [xXSaberGarsem, xXSaberGardestrike, hyo, xXSaberEmmersblade];
    let k := fun i j => [Action.ignite i [] (some (.grave .mine j)), .pass, .pass];
    [see (s [xXSaberFaultroll] g [a, a]) p, see (s [xXSaberFaultroll] g [a]) p,
      see (s [xXSaberFaultroll] g [a, xSaberAnuPiranha.toMonster .faceDown]) p,
      see (s [xXSaberFaultroll] g [a, hyo.toMonster]) p, see (s [xXSaberFaultroll] g [a, a]) (p ++ k 2 0),
      see (s [xXSaberFaultroll] g [a, a]) (p ++ k 2 1), see (s [xXSaberFaultroll] g [a, a]) (p ++ k 2 2),
      see (s [xXSaberFaultroll] g [a, a]) (p ++ k 2 0 ++ k 2 2),
      see (s [xXSaberFaultroll] g [a, a]) [.summon 0 [0]]] =
    [some [[], ["X-剑士 安娜佩瑞拉", "X-剑士 安娜佩瑞拉", "XX-剑士 福特罗尔"], ["XX-剑士 加尔塞姆", "XX-剑士 加德斯特莱克", "冰", "XX-剑士 埃默斯布莱德"]],
      none, none, none, some [[], ["X-剑士 安娜佩瑞拉", "X-剑士 安娜佩瑞拉", "XX-剑士 福特罗尔", "XX-剑士 加尔塞姆"], ["XX-剑士 加德斯特莱克",
      "冰", "XX-剑士 埃默斯布莱德"]], none, none, none, none] := by decide +kernel

/-- 先史遗产 水晶骨架要只有对方场上有怪兽；这样特殊召唤的话从手卡·墓地把同名卡以外的「先史遗产」怪兽特殊召唤（同名卡、冰不行），也可以不发动；
通常召唤的没有这个效果 -/
theorem puzzle690_bones_rules :
    let s := fun (h g : List Card) (m : List Monster) => State.setup { hand := h, monsters := m, grave := g }
      { monsters := [frostosaurus.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name), t.atksOf .mine);
    let p := [Action.proc 0 false [], .trigger 0 none, .pass, .pass];
    let h := [chronomalyCrystalBones, hyo, chronomalyMayanMachine];
    let g := [chronomalyCrystalBones, chronomalyGoldenJet, hyo];
    let c := fun x => [Action.choose (some x)];
    [see (s h g []) (p ++ c (.hand 1 false)), see (s h g []) (p ++ c (.gy 1 false)),
      see (s h g []) (p ++ c (.gy 0 false)),
      see (s h g []) (p ++ c (.hand 0 false)), see (s h g [hyo.toMonster]) p,
      see (s h g []) [.summon 0 [], .trigger 0 none], see (s h g []) [.proc 0 false [], .pass, .pass, .pass]] =
    [some ([["冰"], ["先史遗产 水晶骨架", "先史遗产 玛雅机器"], ["先史遗产 水晶骨架", "先史遗产 黄金航天飞机", "冰"]], [1300, 1500]), some ([["冰",
      "先史遗产 玛雅机器"], ["先史遗产 水晶骨架", "先史遗产 黄金航天飞机"], ["先史遗产 水晶骨架", "冰"]], [1300, 1300]), none, none, none, none,
      some ([["冰", "先史遗产 玛雅机器"], ["先史遗产 水晶骨架"], ["先史遗产 水晶骨架", "先史遗产 黄金航天飞机", "冰"]], [1300])] := by decide +kernel

/-- 怨念之魂 业火要自己场上有炎属性怪兽；特殊召唤之后必须破坏自己 1 只炎属性怪兽，可以是它自己，冰不行；解放别的炎属性怪兽攻击力上升 500（冰、它自己不行）。
圣刻龙-塞特龙从墓地除外正好 3 只龙族通常怪兽（2 只、冰不行），再除外墓地 1 只龙族怪兽破坏 1 张卡（墓地没有龙族怪兽的话不能发动）。
结果是（自己的手卡、怪兽、墓地、除外的卡，对手的怪兽，自己的攻击力） -/
theorem puzzle690_goka_rules :
    let s := fun (h g : List Card) (m : List Monster) => State.setup { hand := h, monsters := m, grave := g }
      { monsters := [frostosaurus.toMonster .faceDown], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished, t.opp.monsters.map (·.toCard)].map
        fun l => l.map (·.name), t.atksOf .mine);
    let p := [Action.proc 0 false []];
    let f := charcoalInpachi.toMonster;
    let k := fun i => p ++ [.trigger 0 (some (.monster .mine i)), .pass, .pass];
    let d := [hunterDragon, alexandriteDragon, petitDragon, lusterDragon];
    let b := fun l => [Action.proc 0 false l];
    let r := b [0, 1, 2] ++ [.pass, .pass];
    [see (s [gokaThePyreOfMalice] [] [f, hyo.toMonster]) (k 0), see (s [gokaThePyreOfMalice] [] [f]) (k 1),
      see (s [gokaThePyreOfMalice] [] [f, hyo.toMonster]) (k 1),
      see (s [gokaThePyreOfMalice] [] [hyo.toMonster]) p,
      see (s [gokaThePyreOfMalice] [] [f, f]) (k 0 ++ [.ignite 1 [0] none, .pass, .pass]),
      see (s [gokaThePyreOfMalice] [] [f, hyo.toMonster]) (k 0 ++ [.ignite 1 [0] none]),
      see (s [gokaThePyreOfMalice] [] [f, hyo.toMonster]) (k 0 ++ [.ignite 1 [1] none]),
      see (s [hieraticDragonOfSutekh] d []) (b [0, 1, 3]), see (s [hieraticDragonOfSutekh] d []) (b [0, 1]),
      see (s [hieraticDragonOfSutekh] (hyo :: d) []) (b [0, 1, 2]),
      see (s [hieraticDragonOfSutekh] d []) (r ++ [.ignite 0 [0] (some (.monster .opp 0)), .pass, .pass]),
      see (s [hieraticDragonOfSutekh] (d.take 3) []) (r ++ [.ignite 0 [] (some (.monster .opp 0))])] =
    [some ([[], ["冰", "怨念之魂 业火"], ["大木炭18"], [], ["冰霜腕龙"]], [800, 2200]), some ([[], ["大木炭18"], ["怨念之魂 业火"], [],
      ["冰霜腕龙"]], [100]), none, none, some ([[], ["怨念之魂 业火"], ["大木炭18", "大木炭18"], [], ["冰霜腕龙"]], [2700]), none,
      none, some ([[], ["圣刻龙-塞特龙"], ["小龙"], ["猎龙", "紫翠玉龙", "蓝宝石龙"], ["冰霜腕龙"]], [2800]), none, none, some ([[],
      ["圣刻龙-塞特龙"], [], ["猎龙", "紫翠玉龙", "小龙", "蓝宝石龙"], []], [2800]), none] := by decide +kernel

/-- 团结与牵绊之魔导师要自己墓地有 25 张卡（24 张不行），对方墓地也有 25 张的话攻击力、守备力都上升 2500；不能通常召唤。结果是（攻击力，守备力） -/
theorem puzzle690_unity_rules :
    let s := fun (n k : Nat) => State.setup { hand := [magiciansOfBondsAndUnity], grave := List.replicate n hinotama }
      { monsters := [frostosaurus.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet],
        grave := List.replicate k ookazi };
    let see := fun (a : State) l => (a.run l).map fun t => (t.atksOf .mine, t.defsOf .mine);
    let p := [Action.proc 0 false [], .pass, .pass];
    [see (s 25 0) p, see (s 24 0) p, see (s 26 24) p, see (s 25 25) p, see (s 25 0) [.summon 0 []]] =
    [some ([2500], [2500]), none, some ([2500], [2500]), some ([5000], [5000]), none] := by decide +kernel

/-! ## 残局 691：特殊飓风

自己场上有特殊召唤的双生精灵（攻 1900），手卡有特殊飓风（丢弃 1 张手卡，把场上特殊召唤的怪兽全部破坏）、死者苏生、宇宙女王和巨斧袭击者（攻 1700）；
对手场上有特殊召唤的青眼白龙（攻 3000）、里侧守备表示的冰霜腕龙（也是特殊召唤的）和通常召唤的冰（攻 800），基本分 3900。

双生精灵也一起破坏；死者苏生把青眼白龙叫过来打冰，巨斧袭击者直接攻击。 -/

def puzzle691 (lp : Nat) : State :=
  State.setup { hand := [specialHurricane, monsterReborn, cosmoQueen, axeRaider],
                monsters := [special geminiElf.toMonster] }
    { lp, monsters := [special blueEyesWhiteDragon.toMonster, special (frostosaurus.toMonster .faceDown),
                       hyo.toMonster] }

theorem puzzle691_line :
    (puzzle691 3900).isLethal [.activate 0 none [1], .pass, .pass, .activate 0 (some (.grave .opp 0)), .pass,
      .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle691_wins : (puzzle691 3900).Wins := by win_search

theorem puzzle691_lp3901 : ¬ (puzzle691 3901).Wins := by no_win_search

/-- **特殊召唤的怪兽**（特殊飓风）：双方的、里侧表示的都破坏，灵摆怪兽也一样；一只也没有的话不能发动；这回合死者苏生叫出来的也算，通常召唤的不算；
控制权转移、变成里侧守备表示之后还是特殊召唤的怪兽。结果是（自己的怪兽，对手的怪兽，自己的墓地） -/
theorem puzzle691_rules :
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := specialHurricane :: h, monsters := m, grave := [geminiElf] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let p := fun (i : Nat) (r : Option Target) => [Action.activate i r, .pass, .pass];
    let x := fun i => [Action.activate 0 none [i], .pass, .pass];
    let a := [special axeRaider.toMonster .deck, haniwa.toMonster];
    let b := [special blueEyesWhiteDragon.toMonster .grave, special (frostosaurus.toMonster .faceDown),
      clownZombie.toMonster, special fireOpalHead.toMonster];
    [see (s [hyo] a b) (x 0), see (s [hyo] [haniwa.toMonster] [clownZombie.toMonster]) (x 0),
      see (s [monsterReborn, hyo] [haniwa.toMonster] []) (p 1 (some (.grave .mine 0)) ++ x 0),
      see (s [axeRaider, hyo] [] [clownZombie.toMonster]) ([.summon 1 [], .pass, .pass] ++ x 0),
      see (s [changeOfHeart, hyo] [] b) (p 1 (some (.take .opp 0 .main)) ++ x 0),
      see (s [bookOfMoon, hyo] [haniwa.toMonster] [special axeRaider.toMonster])
        (p 1 (some (.monster .opp 0)) ++ x 0)] =
    [some [["埴轮"], ["杀人小丑僵尸"], ["双生精灵", "冰", "巨斧袭击者", "特殊飓风"]], none, some [["埴轮"], [], ["死者苏生", "冰", "双生精灵",
      "特殊飓风"]], none, some [[], ["杀人小丑僵尸"], ["双生精灵", "心变", "冰", "特殊飓风"]], some [["埴轮"], [], ["双生精灵", "月之书", "冰",
      "特殊飓风"]]] := by decide +kernel

/-- 核成兽的钢核（Iron Core of Koa'ki Meiru）· 通常魔法 · 密码 36623431

没有发动时的效果，只有自己的抽卡阶段的两个（在墓地代替通常抽卡加入手卡；把手卡 1 只「核成」怪兽送去墓地，从墓地加入手卡）。

导入不了（抽卡阶段的效果），这里只写卡名和种类，写成总是不能发动（`ifControl`：要 99 只怪兽）：核成风神的代价要它。 -/
def ironCoreOfKoakiMeiru : Card :=
  { name := "核成兽的钢核", kind := .spell .normal .nothing, series := ["Koa'ki Meiru"],
    ifControl := [{ count := 99 }] }

/-- 核成冰人（把 1 张手卡送去墓地，破坏 1 只特殊召唤的怪兽）：里侧表示的、自己的都可以，不是特殊召唤的不行，1 回合可以用多次。
核成风神：把手卡的核成兽的钢核放回卡组最上面，只破坏对方的特殊召唤的怪兽；代价不能用别的卡，对方没有特殊召唤的怪兽的话不能发动 -/
theorem puzzle691_koaki_rules :
    let s := fun (h : List Card) (m o : List Monster) => State.setup { hand := h, monsters := m, deck := [hyo] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.deck, t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave].map fun l =>
        l.map (·.name);
    let p := fun r => [Action.ignite 0 [0] r, .pass, .pass];
    let a := [koakiMeiruIce.toMonster, special axeRaider.toMonster, haniwa.toMonster];
    let c := [koakiMeiruTornado.toMonster, special axeRaider.toMonster];
    let b := [special blueEyesWhiteDragon.toMonster .grave, special (frostosaurus.toMonster .faceDown),
      clownZombie.toMonster];
    let k := ironCoreOfKoakiMeiru;
    [see (s [hyo] a b) (p (some (.monster .opp 1))), see (s [hyo] a b) (p (some (.monster .opp 2))),
      see (s [hyo] a b) (p (some (.monster .mine 1))),
      see (s [hyo, k] a b) (p (some (.monster .opp 0)) ++ p (some (.monster .opp 0))),
      see (s [k, hyo] c b) (p none), see (s [hyo, hyo] c b) (p none), see (s [k] c [clownZombie.toMonster]) (p none)] =
    [some [[], ["冰"], ["核成冰人", "巨斧袭击者", "埴轮"], ["青眼白龙", "杀人小丑僵尸"], ["冰"]], none, some [[], ["冰"], ["核成冰人",
      "埴轮"], ["青眼白龙", "冰霜腕龙", "杀人小丑僵尸"], ["冰", "巨斧袭击者"]], some [[], ["冰"], ["核成冰人", "巨斧袭击者", "埴轮"],
      ["杀人小丑僵尸"], ["冰", "核成兽的钢核"]], some [["冰"], ["核成兽的钢核", "冰"], ["核成风神", "巨斧袭击者"], ["杀人小丑僵尸"], []], none,
      none] := by decide +kernel

/-! ## 残局 692：化石恐龙 肿头龙

自己场上有里侧守备表示的化石恐龙 肿头龙（攻 1200；反转时把特殊召唤的怪兽全部破坏；双方都不能特殊召唤），手卡有恶魔召唤（6 星，攻 2500）和死者苏生；
对手场上有特殊召唤的青眼白龙（攻 3000）和冰（攻 800），基本分 4700。

反转召唤破坏青眼白龙之后，要先把化石恐龙 肿头龙解放、召唤恶魔召唤，才能用死者苏生。 -/

def puzzle692 (lp : Nat) : State :=
  State.setup { monsters := [fossilDynaPachycephalo.toMonster .faceDown], hand := [summonedSkull, monsterReborn] }
    { lp, monsters := [special blueEyesWhiteDragon.toMonster, hyo.toMonster] }

theorem puzzle692_line :
    (puzzle692 4700).isLethal [.changePosition 0, .trigger 0 none, .pass, .pass, .summon 0 [0], .pass, .pass,
      .activate 0 (some (.grave .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle692_wins : (puzzle692 4700).Wins := by win_search

theorem puzzle692_lp4701 : ¬ (puzzle692 4701).Wins := by no_win_search

/-- 化石恐龙 肿头龙：反转召唤成功把双方特殊召唤的怪兽全部破坏，它自己是特殊召唤的话也一起破坏；表侧表示的时候双方都不能特殊召唤，里侧表示的时候可以，
被禁忌的圣杯无效、被月之书变成里侧守备表示之后也可以 -/
theorem puzzle692_rules :
    let s := fun (m : Monster) (o : List Monster) => State.setup
      { hand := [monsterReborn, forbiddenChalice, bookOfMoon], grave := [geminiElf],
        monsters := [m, special axeRaider.toMonster, haniwa.toMonster] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet, callOfTheHaunted.toSet], grave := [darkMagician] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.hand].map fun l => l.map (·.name);
    let f := [Action.changePosition 0, .trigger 0 none, .pass, .pass];
    let r := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    let p := fun i => [Action.activate i (some (.monster .mine 0)), .pass, .pass];
    let c := [Action.toBattle, .pass, .activateSet 1 (some (.grave .opp 0)), .pass, .pass];
    let b := [special blueEyesWhiteDragon.toMonster .extra, clownZombie.toMonster,
      special (frostosaurus.toMonster .faceDown)];
    let d := fossilDynaPachycephalo.toMonster .faceDown;
    [see (s d b) f, see (s (special d) b) f, see (s d b) (f ++ r), see (s d b) r, see (s d b) (f ++ p 1 ++ r),
      see (s d b) (f ++ p 2 ++ r), see (s fossilDynaPachycephalo.toMonster b) c, see (s d b) c] =
    [some [["化石恐龙 肿头龙", "埴轮"], ["杀人小丑僵尸"], ["死者苏生", "禁忌的圣杯", "月之书"]], some [["埴轮"], ["杀人小丑僵尸"], ["死者苏生",
      "禁忌的圣杯", "月之书"]], none, some [["化石恐龙 肿头龙", "巨斧袭击者", "埴轮", "双生精灵"], ["青眼白龙", "杀人小丑僵尸", "冰霜腕龙"], ["禁忌的圣杯",
      "月之书"]], some [["化石恐龙 肿头龙", "埴轮", "双生精灵"], ["杀人小丑僵尸"], ["月之书"]], some [["化石恐龙 肿头龙", "埴轮", "双生精灵"],
      ["杀人小丑僵尸"], ["禁忌的圣杯"]], none, some [["化石恐龙 肿头龙", "巨斧袭击者", "埴轮"], ["青眼白龙", "杀人小丑僵尸", "冰霜腕龙", "黑魔术师"],
      ["死者苏生", "禁忌的圣杯", "月之书"]]] := by decide +kernel

/-! ## 残局 693：星尘充能战士

自己场上有巨斧袭击者（4 星），手卡有银河海蛇（2 星调整），额外卡组有星尘充能战士（攻 2000；同调召唤时抽 1 张；可以向对方的特殊召唤的怪兽全部各作 1 次攻击），
卡组最上面是突进（攻击力上升 700）；对手场上有特殊召唤的巨斧袭击者（攻 1700）和冰（攻 800），还有不是特殊召唤的杀人小丑僵尸，基本分 2900。

抽到的突进让两次攻击各多 700：1000 + 1900。 -/

def puzzle693 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster], hand := [galaxySerpent], extra := [stardustChargeWarrior],
                deck := [rushRecklessly, hyo] }
    { lp, monsters := [special axeRaider.toMonster, special hyo.toMonster, clownZombie.toMonster] }

theorem puzzle693_line :
    (puzzle693 2900).isLethal [.summon 0 [], .pass, .pass, .extraSummon 0 [0, 1] false, .trigger 0 none, .pass,
      .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0),
      .pass, .pass, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle693_wins : (puzzle693 2900).Wins := by win_search

theorem puzzle693_lp2901 : ¬ (puzzle693 2901).Wins := by no_win_search

/-- **向特殊召唤的怪兽全部各作 1 次攻击**（星尘充能战士）：里侧表示的也可以攻击；不是特殊召唤的怪兽只能作为唯一的一次攻击的对象，先攻击它的话不能再攻击，
打完特殊召唤的怪兽也不能再直接攻击。同调召唤时抽 1 张卡，从墓地特殊召唤的话不抽。结果是（自己的手卡、怪兽，对手的怪兽，对手的基本分） -/
theorem puzzle693_rules :
    let s := fun (m o : List Monster) => State.setup
      { hand := [monsterReborn], monsters := m, extra := [stardustChargeWarrior], deck := [rushRecklessly, hyo],
        grave := [{ stardustChargeWarrior with proper := true }] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard)].map fun l => l.map (·.name), t.opp.lp);
    let e := [Action.extraSummon 0 [0, 1] false .main];
    let t := e ++ [.trigger 0 none, .pass, .pass];
    let b := t ++ [Action.toBattle, .pass, .pass];
    let k := fun i => [Action.attack 0 i, .pass, .pass, .pass, .pass];
    let a := [axeRaider.toMonster, galaxySerpent.toMonster];
    let o := [special hyo.toMonster .deck, clownZombie.toMonster, special (haniwa.toMonster .faceDown)];
    let r := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    [see (s a o) t, see (s a o) (b ++ k (some 0) ++ k (some 1)), see (s a o) (b ++ k (some 0) ++ k (some 0)),
      see (s a o) (b ++ k (some 1) ++ k (some 0)), see (s a [special hyo.toMonster]) (b ++ k (some 0) ++ k none),
      see (s [] o) r, see (s [] o) (r ++ [.trigger 0 none])] =
    [some ([["死者苏生", "突进"], ["星尘充能战士"], ["冰", "杀人小丑僵尸", "埴轮"]], 8000), some ([["死者苏生", "突进"],
      ["星尘充能战士"], ["杀人小丑僵尸"]], 6800), none, none, none, some ([[], ["星尘充能战士"], ["冰", "杀人小丑僵尸", "埴轮"]],
      8000), none] := by decide +kernel

/-- 星尘强袭战士：同调召唤时自己场上没有别的怪兽的话，把墓地 1 只「废品」怪兽特殊召唤，冰不行，场上有别的怪兽的话不行；攻击守备表示怪兽有贯穿伤害 -/
theorem puzzle693_assault_rules :
    let s := fun (m : List Monster) (o : Monster) => State.setup
      { monsters := m, extra := [stardustAssaultWarrior], grave := [junkServant, hyo] }
      { monsters := [o], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard)].map fun l => l.map (·.name), t.opp.lp);
    let e := [Action.extraSummon 0 [0, 1] false .main];
    let t := fun i => e ++ [.trigger 0 (some (.grave .mine i)), .pass, .pass];
    let a := [axeRaider.toMonster, galaxySerpent.toMonster];
    let o := giantSoldierOfStone.toMonster .defense;
    [see (s a o) (t 0), see (s a o) (t 1), see (s (a ++ [hyo.toMonster]) o) (t 0),
      see (s a o) (t 0 ++ [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass])] =
    [some ([["星尘强袭战士", "废品从者"], ["岩石巨兵"]], 8000), none, none, some ([["星尘强袭战士", "废品从者"], []],
      7900)] := by decide +kernel

/-! ## 残局 694：急袭猛禽-起翼猎鹰

自己场上有幻之狮鹫、鹰身女郎和橐蜚（都是 4 星鸟兽族），额外卡组有急袭猛禽-起翼猎鹰（攻 100；可以向对方的特殊召唤的怪兽全部各作 1 次攻击；
取除 1 个超量素材，攻击力上升对方 1 只特殊召唤的怪兽的攻击力）；对手场上有特殊召唤的冰霜腕龙（攻 2600）和冰（攻 800），基本分 2000。

攻击力变成 2700，两次攻击是 100 + 1900。 -/

def puzzle694 (lp : Nat) : State :=
  State.setup { monsters := [phantomGryphon.toMonster, harpieLady.toMonster, takuhee.toMonster],
                extra := [raidraptorRiseFalcon] }
    { lp, monsters := [special frostosaurus.toMonster, special hyo.toMonster] }

theorem puzzle694_line :
    (puzzle694 2000).isLethal [.extraSummon 0 [0, 1, 2] false, .pass, .pass,
      .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle694_wins : (puzzle694 2000).Wins := by win_search

theorem puzzle694_lp2001 : ¬ (puzzle694 2001).Wins := by no_win_search

/-- 急袭猛禽-起翼猎鹰：攻击力上升对方 1 只表侧表示的特殊召唤的怪兽**现在**的攻击力（突进加的 700 也算），不是特殊召唤的、里侧表示的、攻击力是 0 的不行，
1 回合 1 次；素材要 3 只 4 星鸟兽族怪兽；能攻击每一只特殊召唤的怪兽，不能接着攻击别的。结果是（双方的怪兽，自己的攻击力，对手的基本分） -/
theorem puzzle694_rules :
    let s := fun (m : List Card) (o : List Monster) => State.setup
      { hand := [rushRecklessly], monsters := m.map (·.toMonster), extra := [raidraptorRiseFalcon] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard)].map fun l => l.map (·.name), t.atksOf .mine,
        t.opp.lp);
    let e := [Action.extraSummon 0 [0, 1, 2] false .main, .pass, .pass];
    let g := fun i => [Action.ignite 0 [0] (some (.monster .opp i)), .pass, .pass];
    let k := fun i => [Action.attack 0 i, .pass, .pass, .pass, .pass];
    let r := [Action.activate 0 (some (.monster .opp 0)), .pass, .pass];
    let a := [phantomGryphon, harpieLady, takuhee];
    let o := [special blueEyesWhiteDragon.toMonster, clownZombie.toMonster, special (hyo.toMonster .faceDown),
      special (allvainTheEssenceOfVanity.toMonster .defense)];
    [see (s a o) (e ++ g 0), see (s a o) (e ++ g 1), see (s a o) (e ++ g 2), see (s a o) (e ++ g 3),
      see (s a o) (e ++ r ++ g 0), see (s a o) (e ++ g 0 ++ g 0), see (s [phantomGryphon, harpieLady, axeRaider] o) e,
      see (s a o) (e ++ g 0 ++ [.toBattle, .pass, .pass] ++ k (some 0) ++ k (some 1) ++ k (some 1)),
      see (s a o) (e ++ g 0 ++ [.toBattle, .pass, .pass] ++ k (some 0) ++ k (some 0))] =
    [some ([["急袭猛禽-起翼猎鹰"], ["青眼白龙", "杀人小丑僵尸", "冰", "无之毕竟"]], [3100], 8000), none, none, none,
      some ([["急袭猛禽-起翼猎鹰"], ["青眼白龙", "杀人小丑僵尸", "冰", "无之毕竟"]], [3800], 8000), none, none, some ([["急袭猛禽-起翼猎鹰"],
      ["杀人小丑僵尸"]], [3100], 7900), none] := by decide +kernel

/-! ## 残局 695：急袭猛禽-恶魔雕

自己场上有带着 2 个超量素材的急袭猛禽-恶魔雕（攻 1000；取除 1 个素材，给与对方 1 只特殊召唤的怪兽的原本攻击力数值的伤害；1 回合 1 次），手卡有死者苏生、
地碎和巨斧袭击者（攻 1700）；对手场上有特殊召唤的青眼白龙（攻 3000），基本分 8700。

先给与 3000 伤害，再用地碎破坏它，死者苏生把它叫过来，三只一起直接攻击。 -/

def puzzle695 (lp : Nat) : State :=
  State.setup { monsters := [special { raidraptorFiendEagle.toMonster with
                               zone := .emz false,
                               xyzMats := [(raidraptorHeelEagle, false), (raidraptorHeelEagle, false)] } .extra],
                hand := [monsterReborn, smashingGround, axeRaider] }
    { lp, monsters := [special blueEyesWhiteDragon.toMonster] }

theorem puzzle695_line :
    (puzzle695 8700).isLethal [.summon 2 [], .pass, .pass, .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass,
      .activate 1 none, .pass, .pass, .activate 0 (some (.grave .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle695_wins : (puzzle695 8700).Wins := by win_search

theorem puzzle695_lp8701 : ¬ (puzzle695 8701).Wins := by no_win_search

/-- 急袭猛禽-恶魔雕：伤害是**原本**攻击力（突进加的 700 不算），不是特殊召唤的、里侧表示的、原本攻击力是 0 的不行；这个卡名的效果 1 回合 1 次，
另一只也不能再发动；素材要 2 只 3 星「急袭猛禽」怪兽 -/
theorem puzzle695_rules :
    let s := fun (m : List Card) => State.setup
      { hand := [rushRecklessly], monsters := m.map (·.toMonster),
        extra := [raidraptorFiendEagle, raidraptorFiendEagle] }
      { monsters := [special blueEyesWhiteDragon.toMonster, clownZombie.toMonster, special (hyo.toMonster .faceDown),
          special (allvainTheEssenceOfVanity.toMonster .defense)],
        spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name), t.opp.lp);
    let e := [Action.extraSummon 0 [0, 1] false .main, .pass, .pass];
    let g := fun k i => [Action.ignite k [0] (some (.monster .opp i)), .pass, .pass];
    let r := [Action.activate 0 (some (.monster .opp 0)), .pass, .pass];
    let h := raidraptorHeelEagle;
    [see (s [h, h]) (e ++ g 0 0), see (s [h, h]) (e ++ g 0 1), see (s [h, h]) (e ++ g 0 2),
      see (s [h, h]) (e ++ g 0 3), see (s [h, h]) (e ++ r ++ g 0 0), see (s [h, h]) (e ++ g 0 0 ++ g 0 0),
      see (s [h, h, h, h]) (e ++ e ++ g 0 0 ++ g 1 0), see (s [h, hyo]) e] =
    [some ([["急袭猛禽-恶魔雕"], ["急袭猛禽-反派雕"]], 5000), none, none, none, some ([["急袭猛禽-恶魔雕"], ["突进", "急袭猛禽-反派雕"]],
      5000), none, none, none] := by decide +kernel

/-! ## 残局 696：月光舞狮子姬

自己场上有月光舞狮子姬（攻 3500；可以攻击 2 次；攻击怪兽的伤害步骤结束时，可以把对方的特殊召唤的怪兽全部破坏）和巨斧袭击者（攻 1700），
手卡有突进；对手场上有特殊召唤的青眼白龙（攻 3000）和不是特殊召唤的双生精灵（攻 1900），基本分 8200。

第一次攻击双生精灵，效果再破坏青眼白龙，场上空了，第二次和巨斧袭击者都直接攻击：2300 + 4200 + 1700。 -/

def puzzle696 (lp : Nat) : State :=
  State.setup { monsters := [special lunalightLeoDancer.toMonster .extra, axeRaider.toMonster],
                hand := [rushRecklessly] }
    { lp, monsters := [special blueEyesWhiteDragon.toMonster, geminiElf.toMonster] }

theorem puzzle696_line :
    (puzzle696 8200).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 1), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle696_wins : (puzzle696 8200).Wins := by win_search

theorem puzzle696_lp8201 : ¬ (puzzle696 8201).Wins := by no_win_search

/-- 月光舞狮子姬：每次攻击怪兽的伤害步骤结束时都可以选择发不发动（第一次不发动，第二次还可以），只破坏对方的特殊召唤的怪兽，里侧表示的也破坏，对方没有的话不能发动；
只能攻击 2 次；不会成为对方的效果的对象（雷破），不会被对方的效果破坏（神圣防护罩 -反射镜力-），自己的黑洞会破坏它；不能从墓地特殊召唤 -/
theorem puzzle696_rules :
    let s := fun (o : List Monster) => State.setup
      { hand := [darkHole, monsterReborn], monsters := [special lunalightLeoDancer.toMonster .extra],
        grave := [{ lunalightLeoDancer with proper := true }] }
      { hand := [hyo], monsters := o,
        spellTraps := [mysticalSpaceTyphoon.toSet, raigekiBreak.toSet, mirrorForce.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.grave].map fun l => l.map (·.name),
        t.opp.lp);
    let b := [Action.toBattle, .pass, .pass];
    let k := fun i => [Action.attack 0 i, .pass, .pass, .pass, .pass];
    let t := [Action.trigger 0 none, .pass, .pass];
    let o := [special blueEyesWhiteDragon.toMonster, special (giantSoldierOfStone.toMonster .faceDown),
      geminiElf.toMonster];
    [see (s o) (b ++ k (some 2) ++ t), see (s o) (b ++ k (some 0) ++ t ++ k (some 0)),
      see (s o) (b ++ k (some 2) ++ [.pass, .pass, .pass] ++ k (some 0) ++ t),
      see (s o) (b ++ k (some 2) ++ t ++ k none ++ k none),
      see (s [geminiElf.toMonster, hyo.toMonster]) (b ++ k (some 0) ++ t),
      see (s o) (b ++ [.attack 0 (some 2), .pass, .activateSet 1 (some (.monster .mine 0)) [0]]),
      see (s o) (b ++ [.attack 0 (some 2), .pass, .activateSet 2 none, .pass, .pass]),
      see (s o) [.activate 0 none, .pass, .pass], see (s o) [.activate 1 (some (.grave .mine 0))]] =
    [some ([["月光舞狮子姬"], [], ["双生精灵", "青眼白龙", "岩石巨兵"]], 6400), some ([["月光舞狮子姬"], [], ["青眼白龙", "岩石巨兵", "双生精灵"]],
      5900), some ([["月光舞狮子姬"], [], ["双生精灵", "青眼白龙", "岩石巨兵"]], 5900), none, none, none, some ([["月光舞狮子姬"],
      ["青眼白龙", "岩石巨兵", "双生精灵"], ["神圣防护罩 -反射镜力-"]], 8000), some ([[], [], ["青眼白龙", "岩石巨兵", "双生精灵"]], 8000),
      none] := by decide +kernel

/-- 月光苍猫：特殊召唤成功的场合让自己别的 1 只「月光」怪兽的攻击力变成原本的 2 倍（突进加的不算），月光苍猫自己和另一只月光苍猫、别的怪兽不行，
这个卡名的效果 1 回合 1 次；在场上被战斗、被效果破坏的场合从卡组把 1 只「月光」怪兽特殊召唤，里侧表示的也可以 -/
theorem puzzle696_cat_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, grave := [lunalightBlueCat, lunalightBlueCat], deck := [hyo, lunalightYellowMarten] }
      { monsters := [geminiElf.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.deck].map fun l => l.map (·.name), t.atksOf .mine);
    let r := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    let t := fun i => [Action.trigger 0 (some (.monster .mine i)), .pass, .pass];
    let d := [Action.activate 0 none, .pass, .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false))];
    let a := [lunalightYellowMarten.toMonster, axeRaider.toMonster, lunalightBlueCat.toMonster];
    let c := lunalightBlueCat.toMonster;
    [see (s [monsterReborn] a) (r ++ t 0), see (s [monsterReborn] a) (r ++ t 1), see (s [monsterReborn] a) (r ++ t 2),
      see (s [monsterReborn] a) (r ++ t 3), see (s [monsterReborn, monsterReborn] a) (r ++ t 0 ++ r ++ t 0),
      see (s [rushRecklessly, monsterReborn] a)
        ([.activate 0 (some (.monster .mine 0)), .pass, .pass] ++ r ++ t 0),
      see (s [darkHole] [c]) d, see (s [darkHole] [lunalightBlueCat.toMonster .faceDown]) d,
      see (s [] [c]) ([.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none,
        .pass, .pass, .choose (some (.deck 1 false))])] =
    [some ([["月光黄鼬", "巨斧袭击者", "月光苍猫", "月光苍猫"], ["冰", "月光黄鼬"]], [1600, 1700, 1600, 1600]), none, none,
      none, none, some ([["月光黄鼬", "巨斧袭击者", "月光苍猫", "月光苍猫"], ["冰", "月光黄鼬"]], [1600, 1700, 1600, 1600]),
      some ([["月光黄鼬"], ["冰"]], [800]), some ([["月光黄鼬"], ["冰"]], [800]), some ([["月光黄鼬"], ["冰"]],
      [800])] := by decide +kernel

/-- 业火之重骑士（二重怪兽）：再度召唤之后，向特殊召唤的怪兽攻击的伤害步骤开始时可以把那只怪兽除外，里侧表示的也可以，不发动的话就这样战斗；
攻击不是特殊召唤的怪兽、没有再度召唤的话没有这个效果。结果是（自己的怪兽，对手的怪兽、墓地、除外的卡，自己的基本分） -/
theorem puzzle696_knight_rules :
    let s := fun (o : List Monster) => State.setup { monsters := [heavyKnightOfTheFlame.toMonster] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.grave, t.opp.banished].map fun l =>
        l.map (·.name), t.me.lp);
    let g := [Action.again 0, .pass, .pass];
    let b := fun i => [Action.toBattle, .pass, .pass, .attack 0 (some i), .pass, .pass];
    let t := [Action.trigger 0 none, .pass, .pass];
    let o := [special blueEyesWhiteDragon.toMonster, geminiElf.toMonster, special (hyo.toMonster .faceDown)];
    [see (s o) (g ++ b 0 ++ t), see (s o) (g ++ b 1 ++ t), see (s o) (g ++ b 2 ++ t), see (s o) (b 0 ++ t),
      see (s o) (g ++ b 0 ++ [.pass, .pass, .pass])] =
    [some ([["业火之重骑士"], ["双生精灵", "冰"], [], ["青眼白龙"]], 8000), none, some ([["业火之重骑士"], ["青眼白龙", "双生精灵"], [],
      ["冰"]], 8000), none, some ([["业火之重骑士"], ["青眼白龙", "双生精灵", "冰"], [], []], 8000)] := by decide +kernel

/-! ## 残局 697：给恶魔的贡物

自己手卡有给恶魔的贡物（把场上 1 只特殊召唤的怪兽送去墓地，再从手卡把 1 只 4 星以下的通常怪兽特殊召唤）、紫翠玉龙（攻 2000）、死者苏生和巨斧袭击者（攻 1700）；
对手场上有特殊召唤的青眼白龙（攻 3000）和冰（攻 800），基本分 5900。

青眼白龙送去墓地，紫翠玉龙特殊召唤；死者苏生把青眼白龙叫过来，通常召唤留给巨斧袭击者。 -/

def puzzle697 (lp : Nat) : State :=
  State.setup { hand := [faustianBargain, alexandriteDragon, monsterReborn, axeRaider] }
    { lp, monsters := [special blueEyesWhiteDragon.toMonster, hyo.toMonster] }

theorem puzzle697_line :
    (puzzle697 5900).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass,
      .choose (some (.hand 0 false)), .activate 0 (some (.grave .opp 0)), .pass, .pass, .summon 0 [], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass,
      .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle697_wins : (puzzle697 5900).Wins := by win_search

theorem puzzle697_lp5901 : ¬ (puzzle697 5901).Wins := by no_win_search

/-- 给恶魔的贡物：**那只怪兽送去墓地的话**再从手卡把 1 只 4 星以下的通常怪兽特殊召唤（恶魔召唤不行）；自己的、里侧表示的怪兽也可以作对象，
不是特殊召唤的不行；灵摆怪兽去额外卡组，没有后面的特殊召唤；手卡没有这样的怪兽、自己的怪兽区域没有空格的话不能发动 -/
theorem puzzle697_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup { hand := faustianBargain :: h, monsters := m }
      { monsters := [special blueEyesWhiteDragon.toMonster, clownZombie.toMonster,
          special (frostosaurus.toMonster .faceDown), special fireOpalHead.toMonster],
        spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.opp.grave].map fun l =>
        l.map (·.name);
    let p := fun r => [Action.activate 0 (some r), .pass, .pass];
    let c := fun i => [Action.choose (some (.hand i false))];
    let h := [hyo, axeRaider, summonedSkull, sangaOfTheThunder];
    let f := [special geminiElf.toMonster, hyo.toMonster, haniwa.toMonster, keyMace.toMonster];
    [see (s h []) (p (.monster .opp 0) ++ c 1), see (s h []) (p (.monster .opp 0) ++ c 2),
      see (s h []) (p (.monster .opp 1)), see (s h []) (p (.monster .opp 2) ++ c 0), see (s h []) (p (.monster .opp 3)),
      see (s h f) (p (.monster .mine 0) ++ c 0), see (s h (f ++ [axeRaider.toMonster])) (p (.monster .mine 0)),
      see (s [summonedSkull] []) (p (.monster .opp 0))] =
    [some [["冰", "恶魔召唤", "雷魔神-桑迦"], ["巨斧袭击者"], ["杀人小丑僵尸", "冰霜腕龙", "火蛋白石头龙头领"], ["青眼白龙"]], none, none,
      some [["巨斧袭击者", "恶魔召唤", "雷魔神-桑迦"], ["冰"], ["青眼白龙", "杀人小丑僵尸", "火蛋白石头龙头领"], ["冰霜腕龙"]], some [["冰", "巨斧袭击者",
      "恶魔召唤", "雷魔神-桑迦"], [], ["青眼白龙", "杀人小丑僵尸", "冰霜腕龙"], []], some [["巨斧袭击者", "恶魔召唤", "雷魔神-桑迦"], ["冰", "埴轮",
      "心钥妖精", "冰"], ["青眼白龙", "杀人小丑僵尸", "冰霜腕龙", "火蛋白石头龙头领"], []], none, none] := by decide +kernel

/-- 黑龙之圣骑士：用黑龙降临仪式召唤，解放的怪兽要 4 星以上；攻击守备表示怪兽的伤害步骤开始时（必发）不进行伤害计算就把它破坏，不会被战斗破坏的棉花糖也一样，
攻击表示的怪兽不行；把自己解放，从手卡·卡组把 1 只「真红眼」怪兽特殊召唤。黑龙降临在墓地除外，从卡组把「真红眼」魔法·陷阱卡加入手卡，送去墓地的回合不行 -/
theorem puzzle697_paladin_rules :
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, grave := g, deck := [hyo, redEyesBlackDragon, redEyesInsight, redEyesSpirit] }
      { monsters := [marshmallon.toMonster .faceDown, giantSoldierOfStone.toMonster .defense, geminiElf.toMonster],
        spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave].map fun l =>
        l.map (·.name);
    let r := [Action.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [1] [] false))];
    let b := fun i => [Action.toBattle, .pass, .pass, .attack 0 (some i), .pass, .pass];
    let t := [Action.trigger 0 none, .pass, .pass];
    let g := [Action.activateGrave 0 none [], .pass, .pass, .choose (some (.deck 3 false))];
    let q := special paladinOfDarkDragon.toMonster;
    let h := [darkDragonRitual, paladinOfDarkDragon, axeRaider];
    [see (s h [] []) r, see (s [darkDragonRitual, paladinOfDarkDragon, hyo] [] []) r,
      see (s h [] []) (r ++ [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 1 false))]),
      see (s [redEyesBlackDragon] [] [q]) [.ignite 0 [0] none, .pass, .pass, .choose (some (.hand 0 false))],
      see (s [] [] [q]) (b 0 ++ t), see (s [] [] [q]) (b 1 ++ t), see (s [] [] [q]) (b 2 ++ t),
      see (s [] [darkDragonRitual] []) g, see (s h [] []) (r ++ [.activateGrave 1 none []])] =
    [some [[], ["黑龙之圣骑士"], ["棉花糖", "岩石巨兵", "双生精灵"], ["巨斧袭击者", "黑龙降临"]], none, some [[], ["真红眼黑龙"], ["棉花糖",
      "岩石巨兵", "双生精灵"], ["巨斧袭击者", "黑龙降临", "黑龙之圣骑士"]], some [[], ["真红眼黑龙"], ["棉花糖", "岩石巨兵", "双生精灵"], ["黑龙之圣骑士"]],
      some [[], ["黑龙之圣骑士"], ["岩石巨兵", "双生精灵"], []], some [[], ["黑龙之圣骑士"], ["棉花糖", "双生精灵"], []], none,
      some [["真红眼之魂"], [], ["棉花糖", "岩石巨兵", "双生精灵"], []], none] := by decide +kernel

/-! ## 残局 698：幻奏的音女

自己手卡有幻奏的音女 阿莉娅（攻 1600）、幻奏的音女 索娜塔（攻 1200；自己场上有「幻奏」怪兽的话可以从手卡特殊召唤；特殊召唤的它让自己的天使族怪兽攻击力上升 500）
和死者苏生，墓地有幻奏的音女 埃勒姬（5 星，攻 2000；特殊召唤的它让自己的天使族怪兽攻击力上升 300）；对手场上有冰（攻 800），基本分 6400。

阿莉娅通常召唤，另外两只特殊召唤，三只各上升 800。 -/

def puzzle698 (lp : Nat) : State :=
  State.setup { hand := [ariaTheMelodiousDiva, sonataTheMelodiousDiva, monsterReborn],
                grave := [elegyTheMelodiousDiva] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle698_line :
    (puzzle698 6400).isLethal [.activate 2 (some (.grave .mine 0)), .pass, .pass, .summon 0 [], .pass, .pass,
      .proc 0 false [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle698_wins : (puzzle698 6400).Wins := by win_search

theorem puzzle698_lp6401 : ¬ (puzzle698 6401).Wins := by no_win_search

/-- **特殊召唤的这张卡在场上的时候**（幻奏的音女 阿莉娅）：自己的「幻奏」怪兽不会成为双方的效果的对象，不会被战斗破坏（伤害照样受到），别的怪兽不受影响；
通常召唤的阿莉娅没有这个效果。结果是（双方的怪兽，自己的攻击力，自己的基本分） -/
theorem puzzle698_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, grave := [elegyTheMelodiousDiva] }
      { hand := [hyo], monsters := [frostosaurus.toMonster],
        spellTraps := [mysticalSpaceTyphoon.toSet, raigekiBreak.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard)].map fun l => l.map (·.name), t.atksOf .mine,
        t.me.lp);
    let p := fun i => [Action.activate 0 (some (.monster .mine i)), .pass, .pass];
    let b := fun i => [Action.toBattle, .pass, .pass, .attack i (some 0), .pass, .pass, .pass, .pass];
    let q := fun i => [Action.toBattle, .pass, .activateSet 1 (some (.monster .mine i)) [0], .pass, .pass];
    let a := ariaTheMelodiousDiva.toMonster;
    let m := [special a, soloTheMelodiousSongstress.toMonster, axeRaider.toMonster];
    let n := [a, soloTheMelodiousSongstress.toMonster, axeRaider.toMonster];
    let r := rushRecklessly;
    [see (s [r] m) (p 0), see (s [r] m) (p 1), see (s [r] m) (p 2), see (s [r] n) (p 0), see (s [r] m) (q 1),
      see (s [r] m) (q 2), see (s [r] m) (b 1), see (s [r] m) (b 2), see (s [r] n) (b 1)] =
    [none, none, some ([["幻奏的音女 阿莉娅", "幻奏的歌姬 索萝", "巨斧袭击者"], ["冰霜腕龙"]], [1600, 1600, 2400], 8000),
      some ([["幻奏的音女 阿莉娅", "幻奏的歌姬 索萝", "巨斧袭击者"], ["冰霜腕龙"]], [2300, 1600, 1700], 8000), none,
      some ([["幻奏的音女 阿莉娅", "幻奏的歌姬 索萝"], ["冰霜腕龙"]], [1600, 1600], 8000), some ([["幻奏的音女 阿莉娅", "幻奏的歌姬 索萝",
      "巨斧袭击者"], ["冰霜腕龙"]], [1600, 1600, 1700], 7000), some ([["幻奏的音女 阿莉娅", "幻奏的歌姬 索萝"], ["冰霜腕龙"]], [1600, 1600],
      7100), some ([["幻奏的音女 阿莉娅", "巨斧袭击者"], ["冰霜腕龙"]], [1600, 1700], 7000)] := by decide +kernel

/-- 幻奏的音女 索娜塔：自己场上有「幻奏」怪兽的话可以特殊召唤；特殊召唤的它让自己的天使族怪兽攻守上升 500，通常召唤的不会，对手的天使族怪兽也不会。
幻奏的音女 埃勒姬：特殊召唤的「幻奏」怪兽不会被效果破坏（黑洞只留下它们），特殊召唤的它让自己的天使族怪兽攻击力上升 300，被禁忌的圣杯无效的话没有 -/
theorem puzzle698_diva_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, grave := [elegyTheMelodiousDiva] }
      { monsters := [frostosaurus.toMonster, dunamesDarkWitch.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.atksOf .mine ++ t.atksOf .opp, t.defsOf .mine);
    let r := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    let p := [Action.proc 0 false [], .pass, .pass];
    let d := [Action.activate 0 none, .pass, .pass];
    let x := sonataTheMelodiousDiva;
    let a := [soloTheMelodiousSongstress.toMonster, axeRaider.toMonster, dunamesDarkWitch.toMonster];
    [see (s [x] a) p, see (s [x] [dunamesDarkWitch.toMonster]) p, see (s [x] a) [.summon 0 [], .pass, .pass],
      see (s [monsterReborn, x] a) (r ++ p), see (s [monsterReborn, darkHole] (special x.toMonster :: a)) (r ++ d),
      see (s [darkHole] (special x.toMonster :: a)) d,
      see (s [monsterReborn, forbiddenChalice] a) (r ++ [.activate 0 (some (.monster .mine 3)), .pass, .pass])] =
    [some (["幻奏的歌姬 索萝", "巨斧袭击者", "神力女武神", "幻奏的音女 索娜塔"], [2100, 1700, 2300, 1700, 2600, 1800], [1500, 1150, 1550,
      1500]), none, some (["幻奏的歌姬 索萝", "巨斧袭击者", "神力女武神", "幻奏的音女 索娜塔"], [1600, 1700, 1800, 1200, 2600, 1800],
      [1000, 1150, 1050, 1000]), some (["幻奏的歌姬 索萝", "巨斧袭击者", "神力女武神", "幻奏的音女 埃勒姬", "幻奏的音女 索娜塔"], [2400, 1700,
      2600, 2800, 2000, 2600, 1800], [1500, 1150, 1550, 1700, 1500]), some (["幻奏的音女 索娜塔", "幻奏的音女 埃勒姬"], [2000,
      2800], [1500, 1700]), some ([], [], []), some (["幻奏的歌姬 索萝", "巨斧袭击者", "神力女武神", "幻奏的音女 埃勒姬"], [1600, 1700,
      1800, 2400, 2600, 1800], [1000, 1150, 1050, 1200])] := by decide +kernel

/-- 冰结界的大僧正：通常召唤、反转召唤成功的场合变成守备表示；自己的「冰结界」怪兽不会被魔法·陷阱卡的效果破坏，怪兽的效果（流氓佣兵部队）可以破坏。
白虎召唤士：通常召唤时从手卡把 1 只 4 星以下的通常怪兽特殊召唤；自己的怪兽攻守上升 100。结果是（怪兽，攻击力和守备力，表示形式） -/
theorem puzzle698_others_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, spellTraps := [mysticalSpaceTyphoon.toSet] }
      { hand := [hyo], monsters := [marshmallon.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet,
          raigekiBreak.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.atksOf .mine ++ t.defsOf .mine, t.me.monsters.map (·.pos));
    let d := [Action.activate 1 none, .pass, .pass];
    let x := daiSojoOfTheIceBarrier;
    let c := pilgrimOfTheIceBarrier;
    let u := [Action.summon 0 [0], .trigger 0 none, .pass, .pass];
    let w := [Action.summon 0 [], .trigger 0 none, .pass, .pass];
    let b := [Action.toBattle, .pass, .activateSet 1 (some (.monster .mine 1)) [0], .pass, .pass];
    [see (s [x] [hyo.toMonster]) u,
      see (s [] [x.toMonster .faceDown]) [.changePosition 0, .trigger 0 none, .pass, .pass],
      see (s [hyo, darkHole] [x.toMonster, c.toMonster, axeRaider.toMonster]) d,
      see (s [] [x.toMonster, c.toMonster]) b,
      see (s [] [x.toMonster, exiledForce.toMonster, c.toMonster])
        [.ignite 1 [1] (some (.monster .mine 1)), .pass, .pass],
      see (s [whiteTigerSummoner, hyo, summonedSkull, koakiMeiruIce] [axeRaider.toMonster])
        (w ++ [.choose (some (.hand 0 false))]),
      see (s [whiteTigerSummoner, summonedSkull, koakiMeiruIce] [axeRaider.toMonster]) w] =
    [some (["冰结界的大僧正"], [1600, 2200], [.defense]), some (["冰结界的大僧正"], [1600, 2200], [.defense]),
      some (["冰结界的大僧正", "冰结界的修验者"], [1600, 1500, 2200, 1000], [.attack, .attack]), some (["冰结界的大僧正",
      "冰结界的修验者"], [1600, 1500, 2200, 1000], [.attack, .attack]), some (["冰结界的大僧正"], [1600, 2200],
      [.attack]), some (["巨斧袭击者", "白虎召唤士", "冰"], [1800, 1100, 900, 1250, 1800, 1300], [.attack, .attack,
      .attack]), none] := by decide +kernel

/-! ## 残局 699：灵魂剪刀

自己手卡有地割、巨斧袭击者（攻 1700）和死者苏生，墓地有灵魂剪刀（攻 550；场上的怪兽被破坏送去墓地的场合，可以从墓地特殊召唤；从墓地特殊召唤的场合，
可以破坏对方 1 只怪兽）；对手场上有青眼白龙（攻 3000）和冰霜腕龙（攻 2600），基本分 5250。

地割破坏冰霜腕龙，灵魂剪刀特殊召唤，再破坏青眼白龙；死者苏生特殊召唤青眼白龙，三只一起直接攻击。 -/

def puzzle699 (lp : Nat) : State :=
  State.setup { hand := [fissure, axeRaider, monsterReborn], grave := [soulScissors] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, frostosaurus.toMonster] }

theorem puzzle699_line :
    (puzzle699 5250).isLethal [.activate 0 none, .pass, .pass, .trigger 0 none, .pass, .pass,
      .trigger 0 (some (.monster .opp 0)), .pass, .pass, .activate 1 (some (.grave .opp 1)), .pass, .pass,
      .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle699_wins : (puzzle699 5250).Wins := by win_search

theorem puzzle699_lp5251 : ¬ (puzzle699 5251).Wins := by no_win_search

/-- **从墓地特殊召唤的场合**（灵魂剪刀）：场上的怪兽被战斗、被效果破坏送去墓地的场合从墓地特殊召唤自己，再破坏对方 1 只怪兽；和别的怪兽一起被破坏的不行，两只在墓地的话
1 回合也只能用 1 次；死者苏生叫出来的也可以破坏，通常召唤的不行；用这个效果特殊召唤的它离场的场合除外。结果是（双方的怪兽，自己的墓地，除外的卡） -/
theorem puzzle699_rules :
    let s := fun (h g : List Card) (m : List Monster) => State.setup { hand := h, monsters := m, grave := g }
      { monsters := [blueEyesWhiteDragon.toMonster, marshmallon.toMonster .faceDown],
        spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l =>
        l.map (·.name);
    let f := [Action.activate 0 none, .pass, .pass];
    let r := [Action.trigger 0 none, .pass, .pass];
    let t := fun i => [Action.trigger 0 (some (.monster .opp i)), .pass, .pass];
    let b := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    let k := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let x := soulScissors;
    [see (s [fissure] [x] []) (f ++ r ++ t 0), see (s [fissure] [x, x] []) (f ++ [.trigger 0 none, .trigger 0 none]),
      see (s [monsterReborn] [x] []) (b ++ t 1), see (s [x] [] []) [.summon 0 [], .pass, .pass, .trigger 0 none],
      see (s [darkHole] [] [x.toMonster]) (f ++ [.trigger 0 none]), see (s [] [x] [hyo.toMonster]) (k ++ r ++ t 0),
      see (s [fissure, darkHole] [x] []) (f ++ r ++ [.pass, .pass, .pass] ++ f)] =
    [some [["灵魂剪刀"], [], ["地割"], []], none, some [["灵魂剪刀"], ["青眼白龙"], ["死者苏生"], []], none, none, some [["灵魂剪刀"],
      ["棉花糖"], ["冰"], []], some [[], [], ["地割", "黑洞"], ["灵魂剪刀"]]] := by decide +kernel

/-- 从墓地特殊召唤的场合：背护卫让自己场上 1 只怪兽（里侧表示的也可以，对方的不行）这回合不会被战斗·效果破坏；灼热僵尸抽 1 张卡（必发），从除外区特殊召唤的不抽；
深海狗母鱼让 1 只鱼族·海龙族·水族怪兽等级上升 1，它自己也可以；通常召唤的都没有。结果是（手卡、怪兽，怪兽的等级） -/
theorem puzzle699_grave_rules :
    let s := fun (h g : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, grave := g, deck := [hyo, haniwa, keyMace], banished := [moltenZombie] }
      { monsters := [marshmallon.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard)].map fun l => l.map (·.name), t.me.monsters.map (·.level));
    let b := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    let t := fun r => [Action.trigger 0 r, .pass, .pass];
    let m := fun i => t (some (Target.monster .mine i));
    let h := [Action.activate 0 none, .pass, .pass];
    let a := [greatWhite.toMonster, mysticalElf.toMonster, guardGhost.toMonster .faceDown];
    [see (s [monsterReborn, darkHole] [guardGhost] (a.take 2)) (b ++ m 1 ++ h),
      see (s [monsterReborn] [guardGhost] a) (b ++ m 2),
      see (s [monsterReborn] [guardGhost] a) (b ++ t (some (.monster .opp 0))),
      see (s [guardGhost] [] a) [.summon 0 [], .pass, .pass, .trigger 0 (some (.monster .mine 0))],
      see (s [monsterReborn] [moltenZombie] []) (b ++ t none),
      see (s [moltenZombie] [] []) [.summon 0 [], .trigger 0 none],
      see (s [dDRDifferentDimensionReincarnation, hyo] [] [])
        [.activate 0 (some (.banished .mine 0)) [0], .pass, .pass, .trigger 0 none],
      see (s [monsterReborn] [tripodFish] a) (b ++ m 0), see (s [monsterReborn] [tripodFish] a) (b ++ m 3),
      see (s [monsterReborn] [tripodFish] a) (b ++ m 1)] =
    [some ([[], ["圣精灵"]], [4]), some ([[], ["大白鲨", "圣精灵", "背护卫", "背护卫"]], [4, 4, 4, 4]), none, none,
      some ([["冰"], ["灼热僵尸"]], [4]), none, none, some ([[], ["大白鲨", "圣精灵", "背护卫", "深海狗母鱼"]], [5, 4, 4, 3]),
      some ([[], ["大白鲨", "圣精灵", "背护卫", "深海狗母鱼"]], [4, 4, 4, 4]), none] := by decide +kernel

/-- **从手卡特殊召唤的场合**：星舰侦察机（对方场上有超量怪兽的话可以特殊召唤）把对方 1 张魔法·陷阱卡弹回手卡；抒情歌鸲-绿松石莺（自己场上没有怪兽的话可以特殊召唤）从手卡·墓地
把 1 只「抒情歌鸲」怪兽特殊召唤，1 回合 1 次；从墓地特殊召唤、通常召唤的都不行。堕天使 苏泊比亚从墓地特殊召唤的话，再把墓地 1 只别的天使族怪兽特殊召唤 -/
theorem puzzle699_hand_rules :
    let s := fun (h g : List Card) (o : List Monster) => State.setup { hand := h, grave := g }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet, faceUp insectBarrier] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.opp.spellTraps.map (·.card), t.me.grave].map fun l =>
        l.map (·.name);
    let b := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    let p := [Action.proc 0 false []];
    let t := fun r => [Action.trigger 0 r, .pass, .pass];
    let x := [{ gemKnightPearl.toMonster with xyzMats := [(hyo, false), (haniwa, false)], zone := .emz false }];
    let y := starshipSpyPlane;
    let l := lyriluscTurquoiseWarbler;
    let z := State.setup { hand := [l, l], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let c := fun r => [Action.choose (some r)];
    [see (s [y] [] x) (p ++ t (some (.spellTrap .opp 1))), see (s [y] [] x) (p ++ t (some (.spellTrap .opp 0))),
      see (s [y] [] [frostosaurus.toMonster]) p,
      see (s [monsterReborn] [y] x) (b ++ [.trigger 0 (some (.spellTrap .opp 0))]),
      see (s [l, l] [l] []) (p ++ t none ++ c (.hand 0 false)), see (s [l] [l] []) (p ++ t none ++ c (.gy 0 false)),
      see z (p ++ t none ++ c (.hand 0 false) ++ [.trigger 0 none]),
      see (s [l, l] [] []) [.summon 0 [], .pass, .pass, .trigger 0 none],
      see (s [monsterReborn, l] [l] []) (b ++ [.trigger 0 none]),
      see (s [monsterReborn] [darklordSuperbia, dunamesDarkWitch, hyo, darklordSuperbia] [])
        (b ++ t (some (.grave .mine 0))),
      see (s [monsterReborn] [darklordSuperbia, dunamesDarkWitch, hyo, darklordSuperbia] [])
        (b ++ t (some (.grave .mine 1))),
      see (s [monsterReborn] [darklordSuperbia, dunamesDarkWitch, hyo, darklordSuperbia] [])
        (b ++ t (some (.grave .mine 2)))] =
    [some [[], ["星舰侦察机"], ["旋风"], []], some [[], ["星舰侦察机"], ["除虫网"], []], none, none, some [[], ["抒情歌鸲-绿松石莺",
      "抒情歌鸲-绿松石莺"], ["旋风", "除虫网"], ["抒情歌鸲-绿松石莺"]], some [[], ["抒情歌鸲-绿松石莺", "抒情歌鸲-绿松石莺"], ["旋风", "除虫网"], []],
      none, none, none, some [[], ["堕天使 苏泊比亚", "神力女武神"], ["旋风", "除虫网"], ["冰", "堕天使 苏泊比亚", "死者苏生"]], none,
      none] := by decide +kernel

/-- 护神鸟 斯摩夫：对方没有魔法·陷阱卡的话从墓地守备表示特殊召唤，离场的场合除外，这回合只能特殊召唤鸟兽族怪兽，1 回合 1 次；通常召唤时把对方 1 张魔法·陷阱卡弹回手卡。
废铁搜索鸟：自己的「废铁」怪兽被破坏送去墓地时从墓地特殊召唤；特殊召唤的场合（必发）把自己场上表侧表示的「废铁」以外的怪兽全部破坏 -/
theorem puzzle699_birds_rules :
    let s := fun (h g : List Card) (m : List Monster) (o : List SetCard) => State.setup
      { hand := h, grave := g, monsters := m } { monsters := [geminiElf.toMonster], spellTraps := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.opp.spellTraps.map (·.card), t.me.banished].map fun l =>
        l.map (·.name), t.me.monsters.map (·.pos));
    let q := [Action.rise true 0 none [], .pass, .pass];
    let b := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    let h := [Action.activate 0 none, .pass, .pass];
    let r := [Action.trigger 0 none, .pass, .pass];
    let u := fun i => [Action.summon 0 [], .trigger 0 (some (.cards [⟨.opp, false, i⟩])), .pass, .pass];
    let y := simorghBirdOfProtection;
    let z := mysticalSpaceTyphoon.toSet;
    let c := scrapSearcher;
    let k := [scrapArchfiend.toMonster, axeRaider.toMonster, hyo.toMonster .faceDown];
    [see (s [darkHole] [y] [] []) q, see (s [darkHole] [y] [] []) (q ++ h), see (s [] [y] [] [z]) q,
      see (s [monsterReborn] [y, hyo] [] []) (q ++ b),
      see (s [monsterReborn] [y, skyScout] [] []) (q ++ b), see (s [] [y, y] [] []) (q ++ q),
      see (s [y] [] [] [z, faceUp insectBarrier]) (u 1), see (s [y] [] [] [z, z]) (u 0),
      see (s [monsterReborn] [c] k [z]) (b ++ r), see (s [darkHole] [c] [scrapArchfiend.toMonster] [z]) (h ++ r),
      see (s [darkHole] [c] [axeRaider.toMonster] [z]) (h ++ r)] =
    [some ([["黑洞"], ["护神鸟 斯摩夫"], [], []], [.defense]), some ([[], [], [], ["护神鸟 斯摩夫"]], []), none, none,
      some ([[], ["护神鸟 斯摩夫", "鸟人"], [], []], [.defense, .attack]), none, some ([[], ["护神鸟 斯摩夫"], ["旋风"], []],
      [.attack]), some ([[], ["护神鸟 斯摩夫"], ["旋风"], []], [.attack]), some ([[], ["废铁死亡恶魔", "冰", "废铁搜索鸟"], ["旋风"],
      []], [.attack, .faceDown, .attack]), some ([[], ["废铁搜索鸟"], ["旋风"], []], [.attack]), none] := by decide +kernel

/-! ## 残局 700：炎灵神 派罗雷克斯

自己基本分 1400，手卡有炎灵神 派罗雷克斯（攻 2800；自己墓地的炎属性怪兽正好 5 只的场合才能特殊召唤；那时可以破坏对方 1 只怪兽，双方受到它的
原本攻击力一半的伤害）、死者苏生和突进，墓地有 6 只炎属性怪兽，攻击力最高的是舍利军贯（2000）；对手场上有青眼白龙（攻 3000）和冰霜腕龙（攻 2600），基本分 3800。

死者苏生先把舍利军贯叫出来，墓地正好剩 5 只；破坏青眼白龙的话自己受到 1500 伤害就输了，所以破坏冰霜腕龙（双方 1300），突进让炎灵神 派罗雷克斯打倒青眼白龙。 -/

def puzzle700 (lp : Nat) : State :=
  State.setup { lp := 1400, hand := [pyrorexTheElementalLord, monsterReborn, rushRecklessly],
                grave := [charcoalInpachi, darkfireSoldier1, darkfireSoldier2, fireyarou, roboticKnight,
                          gunkanSushipShari] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, frostosaurus.toMonster] }

theorem puzzle700_line :
    (puzzle700 3800).isLethal [.activate 1 (some (.grave .mine 5)), .pass, .pass, .proc 0 false [],
      .trigger 0 (some (.monster .opp 1)), .pass, .pass, .activate 0 (some (.monster .mine 1)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle700_wins : (puzzle700 3800).Wins := by win_search

theorem puzzle700_lp3801 : ¬ (puzzle700 3801).Wins := by no_win_search

/-- 炎灵神 派罗雷克斯：墓地的炎属性怪兽 4 只、6 只都不行，正好 5 只才可以（别的属性不算），不能通常召唤；双方受到的伤害是破坏的怪兽的原本攻击力的一半，
里侧表示的也一样，突进加的 700 不算。结果是（双方的怪兽，双方的基本分） -/
theorem puzzle700_rules :
    let g5 := [charcoalInpachi, darkfireSoldier1, darkfireSoldier2, fireyarou, roboticKnight];
    let s := fun (h g : List Card) => State.setup { hand := pyrorexTheElementalLord :: h, grave := g }
      { monsters := [blueEyesWhiteDragon.toMonster, frostosaurus.toMonster .faceDown],
        spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard)].map fun l => l.map (·.name), t.me.lp, t.opp.lp);
    let p := [Action.proc 0 false []];
    let t := fun i => [Action.trigger 0 (some (.monster .opp i)), .pass, .pass];
    [see (s [] g5) (p ++ t 0), see (s [] g5) (p ++ t 1), see (s [] (g5.drop 1)) p, see (s [] (hinotamaSoul :: g5)) p,
      see (s [] (hyo :: g5)) (p ++ t 0),
      see (s [rushRecklessly] g5) ([.activate 1 (some (.monster .opp 0)), .pass, .pass] ++ p ++ t 0),
      see (s [] g5) [.summon 0 [0, 1]]] =
    [some ([["炎灵神 派罗雷克斯"], ["冰霜腕龙"]], 6500, 6500), some ([["炎灵神 派罗雷克斯"], ["青眼白龙"]], 6700, 6700), none,
      none, some ([["炎灵神 派罗雷克斯"], ["冰霜腕龙"]], 6500, 6500), some ([["炎灵神 派罗雷克斯"], ["冰霜腕龙"]], 6500, 6500),
      none] := by decide +kernel

/-- 吓灼之魔神：自己场上有炎属性怪兽的话可以特殊召唤，那时（必发）破坏自己场上 2 只炎属性怪兽，自己也可以是其中一只。月之守卫者：对方场上有 2 只以上的怪兽的话
可以特殊召唤，1 回合 1 次；召唤·特殊召唤成功的场合把墓地 1 只别的 4 星光属性怪兽加入手卡（水属性的彩虹鱼不行）。结果是（手卡，怪兽，墓地） -/
theorem puzzle700_fire_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, grave := [dunamesDarkWitch, moonGardna, c7ColoredFish, geminiElf] }
      { monsters := [clownZombie.toMonster, haniwa.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let p := [Action.proc 0 false []];
    let t := fun i j => [Action.trigger 0 (some (.cards [⟨.mine, true, i⟩, ⟨.mine, true, j⟩])), .pass, .pass];
    let u := fun i => [Action.trigger 0 (some (.grave .mine i)), .pass, .pass];
    let x := bonfireColossus;
    let a := [darkfireSoldier1.toMonster, hyo.toMonster, darkfireSoldier2.toMonster];
    let y := moonGardna;
    [see (s [x] a) (p ++ t 0 2), see (s [x] a) (p ++ t 0 3), see (s [x] a) (p ++ t 0 1), see (s [x] [hyo.toMonster]) p,
      see (s [y] []) (p ++ u 0), see (s [y] []) (p ++ u 1), see (s [y] []) (p ++ u 2),
      see (s [y, y] []) (p ++ [.pass, .pass, .pass] ++ p),
      see (s [smashingGround, y] []) [.activate 0 none, .pass, .pass, .proc 0 false []],
      see (s [y] []) ([.summon 0 []] ++ u 0)] =
    [some [[], ["冰", "吓灼之魔神"], ["神力女武神", "月之守卫者", "彩虹鱼", "双生精灵", "燃烧士兵", "炎之剑豪"]], some [[], ["冰", "炎之剑豪"],
      ["神力女武神", "月之守卫者", "彩虹鱼", "双生精灵", "燃烧士兵", "吓灼之魔神"]], none, none, some [["神力女武神"], ["月之守卫者"],
      ["月之守卫者", "彩虹鱼", "双生精灵"]], none, none, none, none, some [["神力女武神"], ["月之守卫者"], ["月之守卫者", "彩虹鱼",
      "双生精灵"]]] := by decide +kernel

/-- 世界恐龙摔跤（World Dino Wrestling）· 场地魔法 · 密码 90173539

自己场上有「恐龙摔跤手」怪兽的话双方只能用 1 只怪兽攻击；它们攻击怪兽的伤害计算时攻击力上升 200；从墓地除外，从卡组把 1 只特殊召唤。

导入不了（只能用 1 只怪兽攻击），这里只写卡名和种类：用到它的规则只把它从卡组加入手卡。 -/
def worldDinoWrestling : Card :=
  { name := "世界恐龙摔跤", kind := .spell .field .nothing }

/-- 急流山的金宫（Golden Castle of Stromberg）· 场地魔法 · 密码 72283691

每次自己的准备阶段从卡组上面把 10 张卡里侧表示除外；从卡组把记述这张卡的 1 只怪兽特殊召唤；对方怪兽攻击宣言时破坏它。

导入不了（记述卡名的怪兽、破坏加伤害的必发效果），这里只写卡名和种类：用到它的规则只把它从卡组加入手卡。 -/
def goldenCastleOfStromberg : Card :=
  { name := "急流山的金宫", kind := .spell .field .nothing, series := ["Fairy Tale"] }

/-- 幽合-幽鬼融合（Ghost Fusion）· 通常魔法 · 密码 35705817

用不死族怪兽作素材融合召唤；基本分比对方少的场合手卡·卡组·墓地的 1 只也可以除外当素材。

导入不了（素材的来源），这里只写卡名和种类，写成总是不能发动（用例里没有融合怪兽）：用到它的规则只把它从卡组加入手卡。 -/
def ghostFusion : Card :=
  { name := "幽合-幽鬼融合", kind := .spell .normal .nothing, series := ["Fusion"],
    ifControl := [{ count := 99 }] }

/-- 祝福的教会-仪式教堂（Ritual Sanctuary）· 场地魔法 · 密码 95658967

丢弃 1 张魔法卡，把 1 只光属性仪式怪兽或者 1 张仪式魔法卡加入手卡；让墓地的魔法卡回到卡组，把相同等级的 1 只天使族·光属性怪兽特殊召唤。

导入不了（回到卡组的张数决定等级），这里只写卡名和种类：用到它的规则只把它从卡组加入手卡。 -/
def ritualSanctuary : Card :=
  { name := "祝福的教会-仪式教堂", kind := .spell .field .nothing }

/-- 机械天使的仪式（Machine Angel Ritual）· 仪式魔法 · 密码 39996157

仪式召唤「电子化天使」怪兽；自己场上的光属性怪兽被破坏的场合，可以把墓地的这张卡除外代替。

导入不了（代替破坏），这里只写卡名和种类，写成总是不能发动（用例里没有「电子化天使」仪式怪兽）：用到它的规则只把它从卡组加入手卡。 -/
def machineAngelRitual : Card :=
  { name := "机械天使的仪式", kind := .spell .ritual .nothing, series := ["Machine Angel"],
    ifControl := [{ count := 99 }] }

/-- 召唤成功的时候从卡组拿卡。恐龙摔跤手·西斯特玛剑龙只看特殊召唤；**「○○」卡或者 1 张某某卡**：「恐龙摔跤手」怪兽或者世界恐龙摔跤，「机械天使」魔法卡或者祝福的教会-仪式教堂，
「绚岚」卡或者旋风。绝海之马雷把别的水族怪兽送去墓地；怪鸟格莱弗从手卡丢弃拿急流山的金宫，召唤成功时破坏对方 1 张魔法·陷阱卡 -/
theorem puzzle700_search_rules :
    let s := fun (h g : List Card) => State.setup
      { hand := h, grave := g,
        deck := [hyo, dinowrestlerPankratops, worldDinoWrestling, mysticalSpaceTyphoon, radiantTyphoonSwen,
          radiantTyphoonEldam, machineAngelRitual, ritualSanctuary, ghostFusion, goldenCastleOfStromberg, abyssSoldier,
          supremeSeaMare] }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet, faceUp insectBarrier] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name), t.opp.spellTraps.length);
    let u := [Action.summon 0 [], .trigger 0 none, .pass, .pass];
    let c := fun i => [Action.choose (some (.deck i false))];
    let r := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass, .trigger 0 none, .pass, .pass];
    let x := fun c => s [c] [];
    let y := dinowrestlerSystegosaur;
    let z := State.setup { hand := [y], deck := [dinowrestlerPankratops], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    [see z [.summon 0 [], .trigger 0 none], see (s [monsterReborn] [y]) (r ++ c 1),
      see (s [monsterReborn] [y]) (r ++ c 2), see (s [monsterReborn] [y]) (r ++ c 0), see (x cyberEggAngel) (u ++ c 6),
      see (x cyberEggAngel) (u ++ c 7), see (x cyberEggAngel) (u ++ c 8), see (x radiantTyphoonEldam) (u ++ c 3),
      see (x radiantTyphoonEldam) (u ++ c 4), see (x radiantTyphoonEldam) (u ++ c 5),
      see (x radiantTyphoonSwen) (u ++ c 3), see (x radiantTyphoonSwen) (u ++ c 5),
      see (x ghostWyvernTheUnderworldDragon) (u ++ c 8), see (x supremeSeaMare) (u ++ c 10),
      see (x supremeSeaMare) (u ++ c 11), see (x glifeThePhantomBird) ([.activate 0 none, .pass, .pass] ++ c 9),
      see (x glifeThePhantomBird)
        [.summon 0 [], .trigger 0 (some (.cards [⟨.opp, false, 1⟩])), .pass, .pass]] =
    [none, some ([["恐龙摔跤手·潘克拉辛角龙"], ["恐龙摔跤手·西斯特玛剑龙"], ["死者苏生"]], 2), some ([["世界恐龙摔跤"], ["恐龙摔跤手·西斯特玛剑龙"],
      ["死者苏生"]], 2), none, some ([["机械天使的仪式"], ["电子化蛋天使"], []], 2), some ([["祝福的教会-仪式教堂"], ["电子化蛋天使"], []], 2),
      none, some ([["旋风"], ["绚岚之达维"], []], 2), some ([["绚岚之风神"], ["绚岚之达维"], []], 2), none, some ([["旋风"],
      ["绚岚之风神"], []], 2), none, some ([["幽合-幽鬼融合"], ["劫火之翼龙 幽鬼翼龙"], []], 2), some ([[], ["绝海之马雷"], ["深渊士兵"]],
      2), none, some ([["急流山的金宫"], [], ["怪鸟格莱弗"]], 2), some ([[], ["怪鸟格莱弗"], []], 1)] := by decide +kernel

/-- 绚岚之达维、绚岚之风神：自己墓地有旋风，**或者**对方场上没有魔法·陷阱卡的话可以从手卡特殊召唤，各自 1 回合 1 次。先用旋风破坏对方的最后一张的话两个条件都满足 -/
theorem puzzle700_typhoon_rules :
    let s := fun (h g : List Card) (o : List SetCard) => State.setup { hand := h, grave := g, deck := [hyo] }
      { spellTraps := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard)].map fun l => l.map (·.name);
    let p := [Action.proc 0 false []];
    let e := radiantTyphoonEldam;
    let w := radiantTyphoonSwen;
    let z := mysticalSpaceTyphoon;
    [see (s [e, z] [] []) p, see (s [e, z] [] [z.toSet]) p, see (s [e] [z] [z.toSet]) p,
      see (s [w] [z] [faceUp insectBarrier, z.toSet]) p, see (s [w, w] [] []) (p ++ [.pass, .pass, .pass] ++ p),
      see (s [w, e] [] []) (p ++ [.pass, .pass, .pass] ++ p),
      see (s [e, z] [] [insectBarrier.toSet])
        ([.activate 1 (some (.spellTrap .opp 0)), .pass, .pass] ++ p)] =
    [some [["旋风"], ["绚岚之达维"]], none, some [[], ["绚岚之达维"]], some [[], ["绚岚之风神"]], none, some [[], ["绚岚之风神",
      "绚岚之达维"]], some [[], ["绚岚之达维"]]] := by decide +kernel

/-- 魔轰神 欧特罗：把 1 张手卡送去墓地，从手卡把 1 只 3 星「魔轰神」怪兽特殊召唤（1 星的不行，作代价的那张不算），1 回合 1 次。次世代工作员：解放自己，从手卡把 1 只「次世代」怪兽特殊召唤。
光天使 天书：代价要魔法卡，从手卡把 1 只「光天使」怪兽特殊召唤 -/
theorem puzzle700_hand_rules :
    let s := fun (h : List Card) (m : Card) => State.setup { hand := h, monsters := [m.toMonster], deck := [hyo] }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let i := fun k => [Action.ignite 0 [k] none, .pass, .pass];
    let c := fun i => [Action.choose (some (.hand i false))];
    let a := s [darkHole, fabledKushano, fabledLurrie, fabledKushano] fabledOltro;
    let b := s [genexController, hyo] genexWorker;
    let d := s [darkHole, starSeraphScout, hyo] starSeraphSage;
    [see a (i 0 ++ c 0), see a (i 0 ++ c 1), see a (i 0 ++ c 0 ++ i 0), see (s [fabledKushano, hyo] fabledOltro) (i 0),
      see b (i 0 ++ c 0), see b (i 0 ++ c 1), see (s [hyo] genexWorker) (i 0), see d (i 0 ++ c 0), see d (i 2)] =
    [some [["魔轰神 路里", "魔轰神 库沙诺"], ["魔轰神 欧特罗", "魔轰神 库沙诺"], ["黑洞"]], none, none, none, some [["冰"], ["次世代控制员"],
      ["次世代工作员"]], none, none, some [["冰"], ["光天使 天书", "光天使 天翼"], ["黑洞"]], none] := by decide +kernel

/-- 光波双颚机：对方场上有**从额外卡组特殊召唤**的表侧表示的怪兽、自己场上没有怪兽（里侧表示的也算）的话可以特殊召唤；从墓地特殊召唤的同调怪兽不算。丢弃 1 张手卡，从手卡·卡组把 1 只「光波」
怪兽特殊召唤，这回合只能特殊召唤「光波」怪兽。关口龙：对方场上有连接怪兽的话可以特殊召唤，1 回合 1 次；1 回合 1 次，从手卡把 1 只 4 星以下的暗属性龙族怪兽特殊召唤 -/
theorem puzzle700_foe_rules :
    let s := fun (h : List Card) (m : List Monster) (o : Monster) => State.setup
      { hand := h, monsters := m, deck := [hyo, cipherWing], grave := [geminiElf] }
      { monsters := [o], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let p := [Action.proc 0 false [], .pass, .pass];
    let i := fun k => [Action.ignite 0 k none, .pass, .pass];
    let c := fun r => [Action.choose (some r)];
    let y := armadesKeeperOfBoundaries.toMonster;
    let l := special { gaiaSaberTheLightningShadow.toMonster with zone := .emz true } .extra;
    let x := cipherTwinRaptor;
    let g := gatewayDragon;
    [see (s [x] [] (special y .extra)) p, see (s [x] [hyo.toMonster .faceDown] (special y .extra)) p,
      see (s [x] [] (special y .grave)) p,
      see (s [x] [] (special (armadesKeeperOfBoundaries.toMonster .faceDown) .extra)) p,
      see (s [monsterReborn, hyo] [x.toMonster] y) (i [1] ++ c (.deck 1 false)),
      see (s [monsterReborn, hyo] [x.toMonster] y) (i [1] ++ c (.deck 0 false)),
      see (s [monsterReborn, hyo] [x.toMonster] y)
        (i [1] ++ c (.deck 1 false) ++ [.activate 0 (some (.grave .mine 0))]),
      see (s [cipherWing, hyo] [x.toMonster] y) (i [1] ++ c (.deck 1 false) ++ [.proc 0 false []]),
      see (s [g, g] [] l) (p ++ p), see (s [g] [] y) p, see (s [g, hunterDragon] [] l) (p ++ i [] ++ c (.hand 0 false)),
      see (s [hunterDragon, hunterDragon] [g.toMonster] y) (i [] ++ c (.hand 0 false) ++ i []),
      see (s [hyo] [g.toMonster] y) (i [])] =
    [some [[], ["光波双颚机"], ["双生精灵"]], none, none, none, some [["死者苏生"], ["光波双颚机", "光波翼机"], ["双生精灵", "冰"]], none,
      none, some [[], ["光波双颚机", "光波翼机", "光波翼机"], ["双生精灵", "冰"]], none, none, some [[], ["关口龙", "猎龙"], ["双生精灵"]],
      none, none] := by decide +kernel

/-- 备份员@火灵天星：自己场上有从额外卡组特殊召唤的电子界族怪兽的话从手卡特殊召唤（从墓地特殊召唤的连接怪兽、从手卡特殊召唤的骑狮机兽都不算），1 回合 1 次；召唤·特殊召唤成功的场合从卡组把 1 只
别的暗属性电子界族怪兽加入手卡，再丢弃 1 张手卡 -/
theorem puzzle700_ignister_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := [hyo, draconnet, backupIgnister] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let q := [Action.rise false 0 none [], .pass, .pass];
    let u := [Action.trigger 0 none, .pass, .pass];
    let c := fun i => [Action.choose (some (.deck i false))];
    let d := fun i => [Action.choose (some (.discard [i]))];
    let x := backupIgnister;
    let l := { lANphorhynchus.toMonster with zone := .emz false };
    [see (s [x, haniwa] [special l .extra]) (q ++ u ++ c 1 ++ d 0),
      see (s [x, haniwa] [special l .extra]) (q ++ u ++ c 2),
      see (s [x, haniwa] [special l .grave]) q, see (s [x, haniwa] [special leotron.toMonster]) q,
      see (s [x, x] [special l .extra]) (q ++ [.pass, .pass, .pass] ++ q),
      see (s [x] []) ([.summon 0 []] ++ u ++ c 1 ++ d 0)] =
    [some [["网络小龙"], ["LAN喙嘴龙", "备份员@火灵天星"], ["埴轮"]], none, none, none, none, some [[], ["备份员@火灵天星"],
      ["网络小龙"]]] := by decide +kernel

/-- 黑羽-逆卷之托纳多：召唤成功时对方场上有特殊召唤的怪兽的话，把墓地 1 只「黑羽」调整特殊召唤，它的效果无效（可以发动，没有效果），这回合只能从额外卡组特殊召唤「黑羽」怪兽，不发动的话没有限制。
黑羽-漆黑之艾尔芬：自己场上有「黑羽」怪兽的话可以不用解放作召唤，召唤成功时改变对方 1 只怪兽的表示形式。结果是（自己的怪兽、墓地，对手的表示形式、攻击力） -/
theorem puzzle700_wing_rules :
    let s := fun (h : List Card) (m o : List Monster) => State.setup
      { hand := h, monsters := m, grave := [blackwingGaleTheWhirlwind, blackwingShuraTheBlueFlame],
        extra := [scrapArchfiend] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name), t.opp.monsters.map (·.pos),
        t.atksOf .opp);
    let u := fun r => [Action.summon 0 [], .trigger 0 (some r), .pass, .pass];
    let t := blackwingTornadoTheReverseWind;
    let e := blackwingElphinTheRaven;
    let g := blackwingGaleTheWhirlwind.toMonster;
    let o := [special axeRaider.toMonster, hyo.toMonster .faceDown];
    let y := [Action.extraSummon 0 [0, 1] false .main];
    [see (s [t] [] o) (u (.grave .mine 0)), see (s [t] [] o) (u (.grave .mine 1)),
      see (s [t] [] [hyo.toMonster]) (u (.grave .mine 0)), see (s [t] [] o) (u (.grave .mine 0) ++ y),
      see (s [t] [g] o) ([.summon 0 [], .pass, .pass, .pass] ++ y),
      see (s [t] [] o) (u (.grave .mine 0) ++ [.ignite 1 [] (some (.monster .opp 0)), .pass, .pass]),
      see (s [e] [g] o) (u (.monster .opp 0)), see (s [e] [g] o) (u (.monster .opp 1)),
      see (s [e] [hyo.toMonster] o) [.summon 0 []]] =
    [some ([["黑羽-逆卷之托纳多", "黑羽-疾风之盖尔"], ["黑羽-苍炎之修罗"]], [.attack, .faceDown], [1700, 800]), none, none, none,
      some ([["废铁死亡恶魔"], ["黑羽-疾风之盖尔", "黑羽-苍炎之修罗", "黑羽-疾风之盖尔", "黑羽-逆卷之托纳多"]], [.attack, .faceDown], [1700, 800]),
      some ([["黑羽-逆卷之托纳多", "黑羽-疾风之盖尔"], ["黑羽-苍炎之修罗"]], [.attack, .faceDown], [1700, 800]), some ([["黑羽-疾风之盖尔",
      "黑羽-漆黑之艾尔芬"], ["黑羽-疾风之盖尔", "黑羽-苍炎之修罗"]], [.defense, .faceDown], [1700, 800]), some ([["黑羽-疾风之盖尔",
      "黑羽-漆黑之艾尔芬"], ["黑羽-疾风之盖尔", "黑羽-苍炎之修罗"]], [.attack, .attack], [1700, 800]), none] := by decide +kernel

/-- 充电池人：通常召唤时从手卡·卡组把 1 只别的「电池人」怪兽特殊召唤；自己场上每有 1 只雷族怪兽攻守上升 300。超重武者 鬼若-O2：召唤成功时可以改变表示形式，不会被战斗破坏 -/
theorem puzzle700_battery_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := [hyo, batterymanCharger, batteryman9Volt] }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map (·.name), t.atksOf .mine ++ t.defsOf .mine, t.me.monsters.map (·.pos), t.me.lp);
    let u := [Action.summon 0 [0], .trigger 0 none, .pass, .pass];
    let c := fun r => [Action.choose (some r)];
    let x := batterymanCharger;
    let b := superheavySamuraiBlueBrawler;
    [see (s [x, batterymanAA] [hyo.toMonster]) (u ++ c (.deck 2 false) ++ [.pass, .pass, .pass]),
      see (s [x, batterymanAA] [hyo.toMonster]) (u ++ c (.deck 1 false)),
      see (s [x, batterymanAA] [hyo.toMonster]) (u ++ c (.hand 0 false)),
      see (s [b] []) [.summon 0 [], .trigger 0 none, .pass, .pass],
      see (s [] [b.toMonster]) [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]] =
    [some (["充电池人", "电池人-角型"], [2400, 1000, 1800, 1000], [.attack, .attack], 8000), none, some (["充电池人",
      "电池人-单三型"], [2400, 1000, 1800, 0], [.attack, .attack], 8000), some (["超重武者 鬼若-O2"], [0, 2000], [.defense],
      8000), some (["超重武者 鬼若-O2"], [0, 2000], [.attack], 6300)] := by decide +kernel

/-- 战友的誓言：得到对方 1 只从额外卡组特殊召唤的表侧表示的怪兽的控制权，从卡组特殊召唤的、里侧表示的、怎么来的没有写明的都不行；自己场上有从额外卡组特殊召唤的怪兽的话不能发动
（从墓地特殊召唤的同调怪兽不算）；发动的回合不能特殊召唤，之前特殊召唤过的话也不能发动 -/
theorem puzzle700_oath_rules :
    let s := fun (m : List Monster) => State.setup
      { hand := [monsterReborn], monsters := m, spellTraps := [oathOfCompanionship.toSet], grave := [geminiElf] }
      { monsters := [special armadesKeeperOfBoundaries.toMonster .extra, special axeRaider.toMonster .deck,
          special (magicalAndroid.toMonster .faceDown) .extra, armadesKeeperOfBoundaries.toMonster],
        spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters.map (·.toCard), t.opp.monsters.map (·.toCard)].map fun l => l.map (·.name);
    let p := fun i => [Action.activateSet 0 (some (.take .opp i .main)), .pass, .pass];
    let r := [Action.activate 0 (some (.grave .mine 0)), .pass, .pass];
    let y := magicalAndroid.toMonster;
    [see (s []) (p 0), see (s []) (p 1), see (s []) (p 2), see (s []) (p 3), see (s [special y .extra]) (p 0),
      see (s [special y .grave]) (p 0), see (s []) (r ++ p 0), see (s []) (p 0 ++ r)] =
    [some [["幻层守护者 阿玛迪斯"], ["巨斧袭击者", "魔力人造人", "幻层守护者 阿玛迪斯"]], none, none, none, none, some [["魔力人造人",
      "幻层守护者 阿玛迪斯"], ["巨斧袭击者", "魔力人造人", "幻层守护者 阿玛迪斯"]], none, none] := by decide +kernel

end YuGiOh.Puzzles
