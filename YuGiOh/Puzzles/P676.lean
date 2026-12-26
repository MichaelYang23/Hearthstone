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

end YuGiOh.Puzzles
