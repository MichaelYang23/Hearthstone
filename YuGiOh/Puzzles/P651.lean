import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 651～675

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 651：星际仙踪-稻草人

自己场上有星际仙踪-稻草人（攻 500；把场上的这张卡除外，可以从手卡把 1 只 3 星以上的「星际仙踪」怪兽特殊召唤，对方回合也能发动），
手卡有星际仙踪-飞猴队（3 星，攻 1000）和巨斧袭击者（攻 1700）；对手盖放着炸裂装甲（攻击宣言时破坏那只攻击怪兽），基本分 1500。

召唤巨斧袭击者，先用星际仙踪-稻草人攻击。对手不发动炸裂装甲的话，攻击之后把它除外，星际仙踪-飞猴队特殊召唤，也可以攻击；
对手发动炸裂装甲的话，连锁把它除外：炸裂装甲什么也破坏不了，剩下的两只直接攻击。 -/

def puzzle651 (lp : Nat) : State :=
  State.setup { monsters := [kozmoStrawman.toMonster], hand := [kozmoSoartroopers, axeRaider] }
    { lp, spellTraps := [sakuretsuArmor.toSet] }

theorem puzzle651_line :
    (puzzle651 1500).isLethal [.summon 1 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .quick 0 none [0], .pass, .pass, .choose (some (.hand 0 false)), .attack 1 none,
      .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle651_wins : (puzzle651 1500).Wins := by win_search

theorem puzzle651_lp1501 : ¬ (puzzle651 1501).Wins := by no_win_search

/-- **代价是把自己除外的诱发即时效果**（「星际仙踪」）：铁皮从手卡特殊召唤 2 星以上的、稻草人 3 星以上的、飞猴队 4 星以上的「星际仙踪」
怪兽（星不够的不能选，手卡里没有的话不能发动）；特殊召唤的稻草人接着也可以这样发动。稻草人起动效果支付 500 基本分，把除外的铁皮特殊召唤，
**同一只稻草人那之后还可以发动诱发即时效果**（两个效果的「1 回合 1 次」分开算）。最后一个：手卡里没有「星际仙踪」怪兽 -/
theorem puzzle651_rules :
    let s := fun (m : Card) (h : List Card) => State.setup { monsters := [m.toMonster], hand := h }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.me.banished.length], t.me.monsters.map (·.name));
    let go := fun i => [Action.quick 0 none [0], .pass, .pass, .choose (some (.hand i false))];
    [see (s kozmoTincan [kozmoTincan, kozmoStrawman, hyo]) (go 1),
      see (s kozmoTincan [kozmoTincan, kozmoStrawman]) (go 0),
      see (s kozmoStrawman [kozmoStrawman, kozmoSoartroopers]) (go 1),
      see (s kozmoStrawman [kozmoStrawman, kozmoSoartroopers]) (go 0),
      see (s kozmoSoartroopers [kozmoStrawman, kozmoSoartroopers]) [.quick 0 none [0]],
      see (s kozmoTincan [kozmoStrawman, kozmoSoartroopers]) (go 0 ++ go 0),
      see (s kozmoTincan [kozmoStrawman, kozmoSoartroopers]) (go 1 ++ [.summon 0 [], .pass, .pass] ++
        [.ignite 1 [] (some (.banished .mine 0)), .pass, .pass]),
      see (s kozmoTincan [kozmoStrawman, kozmoSoartroopers]) (go 0 ++
        [.ignite 0 [] (some (.banished .mine 0)), .pass, .pass] ++ go 0),
      see (s kozmoTincan []) [.quick 0 none [0]]] =
    [some ([8000, 1], ["星际仙踪-稻草人"]), none, some ([8000, 1], ["星际仙踪-飞猴队"]), none, none, some ([8000, 2],
      ["星际仙踪-飞猴队"]), some ([7500, 0], ["星际仙踪-飞猴队", "星际仙踪-稻草人", "星际仙踪-铁皮"]), some ([7500, 1], ["星际仙踪-铁皮",
      "星际仙踪-飞猴队"]), none] := by decide +kernel

/-! ## 残局 652：恐龙摔跤手·潘克拉辛角龙

自己手卡有恐龙摔跤手·潘克拉辛角龙（攻 2600；对方场上的怪兽比自己场上的多的场合可以从手卡特殊召唤；把自己场上 1 只「恐龙摔跤手」怪兽解放，
可以破坏对方场上 1 张卡，对方回合也能发动）和巨斧袭击者（攻 1700）；对手场上有红色独眼巨人（攻 1800）和双生精灵（攻 1900），基本分 2500。

恐龙摔跤手·潘克拉辛角龙特殊召唤，召唤巨斧袭击者。恐龙摔跤手·潘克拉辛角龙先攻击破坏红色独眼巨人（800），然后在战斗阶段里解放它自己，
破坏双生精灵，巨斧袭击者直接攻击。 -/

def puzzle652 (lp : Nat) : State :=
  State.setup { hand := [dinowrestlerPankratops, axeRaider] }
    { lp, monsters := [opticlops.toMonster, geminiElf.toMonster] }

theorem puzzle652_line :
    (puzzle652 2500).isLethal [.summon 1 [], .pass, .pass, .proc 0 false [], .pass, .pass, .toBattle, .pass,
      .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .quick 1 (some (.monster .opp 0)) [1], .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle652_wins : (puzzle652 2500).Wins := by win_search

theorem puzzle652_lp2501 : ¬ (puzzle652 2501).Wins := by no_win_search

/-- 恐龙摔跤手·潘克拉辛角龙：对方场上的怪兽比自己多才能特殊召唤（1 只对 1 只不行）；解放「恐龙摔跤手」怪兽破坏对方的怪兽或者盖放的卡，
解放水蛇不行；两只都在场上的话，同名卡 1 回合也只能用 1 次。结果是（对手的魔法陷阱卡张数，双方的怪兽） -/
theorem puzzle652_rules :
    let s := fun (ms : List Card) (n : Nat) => State.setup
      { monsters := ms.map (·.toMonster), hand := [dinowrestlerPankratops, hyo] }
      { monsters := [axeRaider, geminiElf, hyo].map (·.toMonster) |>.take n, spellTraps := [sakuretsuArmor.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.opp.spellTraps.length], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let up := [Action.proc 0 false [], .pass, .pass];
    [see (s [] 1) up, see (s [aquaSnake] 1) up, see (s [aquaSnake] 2) up,
      see (s [] 2) (up ++ [.quick 0 (some (.monster .opp 1)) [0], .pass, .pass]),
      see (s [] 2) (up ++ [.quick 0 (some (.spellTrap .opp 0)) [0], .pass, .pass]),
      see (s [aquaSnake] 2) (up ++ [.quick 1 (some (.monster .opp 0)) [0]]),
      see (s [dinowrestlerPankratops, dinowrestlerPankratops] 1)
        [.quick 0 (some (.monster .opp 0)) [1], .pass, .pass, .quick 0 (some (.spellTrap .opp 0)) [0]],
      see (s [dinowrestlerPankratops, dinowrestlerPankratops] 1)
        [.quick 0 (some (.monster .opp 0)) [1], .pass, .pass]] =
    [some ([1], [["恐龙摔跤手·潘克拉辛角龙"], ["巨斧袭击者"]]), none, some ([1], [["水蛇", "恐龙摔跤手·潘克拉辛角龙"], ["巨斧袭击者", "双生精灵"]]),
      some ([1], [[], ["巨斧袭击者"]]), some ([0], [[], ["巨斧袭击者", "双生精灵"]]), none, none, some ([1],
      [["恐龙摔跤手·潘克拉辛角龙"], []])] := by decide +kernel

/-- **代价是墓地的卡、别的怪兽、超量素材**：炎热刀 日珥除外自己墓地 1 只「熔岩」怪兽（冰不行），1 回合 1 次；蜂军-毒针之针刺蜂解放
**别的**昆虫族怪兽（不能是它自己），对象要是效果怪兽（双生精灵不行）；No.25 重装光学摄影机 焦点之力的对象要是 5 星以上的效果怪兽（加农炮兵不行），
1 回合 1 次。结果是（自己的攻击力，除外和墓地的张数；对手的怪兽效果有没有无效） -/
theorem puzzle652_cost_rules :
    let s := fun (m : Card) (x : List Card) (h : List Card) (g : List Card) => State.setup
      { monsters := [{ m.toMonster with xyzMats := x.map (·, false) }, metalArmoredBug.toMonster],
        hand := h, grave := g }
      { monsters := [cannonSoldier.toMonster, elementalHEROBladedge.toMonster, geminiElf.toMonster],
        spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.atksOf .mine, [t.me.banished.length, t.me.grave.length]], t.opp.monsters.map (·.muted));
    let q := fun (k : Option Nat) ts => [Action.quick 0 (k.map (.monster .opp)) ts, .pass, .pass];
    let sk := [summonedSkull, summonedSkull];
    [see (s prominenceMoltenSwordsman [] [] [hyo, lavalCannon, lavalBurner]) (q none [1]),
      see (s prominenceMoltenSwordsman [] [] [hyo, lavalCannon, lavalBurner]) [.quick 0 none [0]],
      see (s prominenceMoltenSwordsman [] [] [hyo, lavalCannon, lavalBurner]) (q none [1] ++ [.quick 0 none [1]]),
      see (s battlewaspStingThePoison [] [] []) (q (some 0) [1]),
      see (s battlewaspStingThePoison [] [] []) [.quick 0 (some (.monster .opp 0)) [0]],
      see (s battlewaspStingThePoison [] [] []) [.quick 0 (some (.monster .opp 2)) [1]],
      see (s number25ForceFocus sk [] []) (q (some 1) [0]),
      see (s number25ForceFocus sk [] []) [.quick 0 (some (.monster .opp 0)) [0]],
      see (s number25ForceFocus sk [] []) (q (some 1) [0] ++ [.quick 0 (some (.monster .opp 1)) [0]])] =
    [some ([[2100, 2800], [1, 2]], [false, false, false]), none, none, some ([[400], [0, 1]], [true, false,
      false]), none, none, some ([[2800, 2800], [0, 1]], [false, true, false]), none, none] := by decide +kernel

/-! ## 残局 653：魔女术工匠·宝石女巫

自己场上有魔女术工匠·宝石女巫（攻 2000；从手卡丢弃 1 张魔法卡，可以从手卡把别的 1 只「魔女术」怪兽特殊召唤），手卡有
魔女术工匠·服装女巫（攻 2400；从手卡丢弃 1 张魔法卡，可以破坏对方场上 1 张表侧表示的卡）、突进和昼夜的大火灾；对手场上有
冰霜腕龙（攻 2600），基本分 4400。

两张魔法卡都不发动，用来支付代价：丢弃 1 张，魔女术工匠·服装女巫特殊召唤；再丢弃 1 张，破坏冰霜腕龙，两只直接攻击。 -/

def puzzle653 (lp : Nat) : State :=
  State.setup { monsters := [witchcrafterEdel.toMonster], hand := [witchcrafterHaine, rushRecklessly, ookazi] }
    { lp, monsters := [frostosaurus.toMonster] }

theorem puzzle653_line :
    (puzzle653 4400).isLethal [.quick 0 none [1], .pass, .pass, .choose (some (.hand 0 false)),
      .quick 1 (some (.monster .opp 0)) [0], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle653_wins : (puzzle653 4400).Wins := by win_search

theorem puzzle653_lp4401 : ¬ (puzzle653 4401).Wins := by no_win_search

/-- **代价是丢弃手卡的魔法卡**（「魔女术工匠」）：宝石女巫丢弃火球，从手卡特殊召唤服装女巫，不能是另一只宝石女巫；丢弃冰不行；1 回合 1 次。
服装女巫丢弃魔法卡破坏对方场上表侧表示的卡（里侧表示的冰不行，丢弃怪兽不行）。宝石女巫也可以解放自己，把墓地别的魔法师族怪兽特殊召唤
（圣精灵可以；宝石女巫、天使族的神力女武神不行），两个效果 1 回合可以各用 1 次（最后一个） -/
theorem puzzle653_rules :
    let s := State.setup
      { monsters := [witchcrafterEdel.toMonster], hand := [witchcrafterHaine, witchcrafterEdel, hinotama, sparks, hyo],
        grave := [dunamesDarkWitch, witchcrafterEdel, mysticalElf] }
      { monsters := [axeRaider.toMonster, hyo.toMonster .faceDown], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun l => (s.run l).map fun t =>
      ([t.me.hand.length], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let up := fun i => [Action.quick 0 none [2], .pass, .pass, .choose (some (.hand i false))];
    [see (up 0), see (up 1), see [.quick 0 none [4]], see (up 0 ++ [.quick 0 none [1]]),
      see (up 0 ++ [.quick 1 (some (.monster .opp 0)) [1], .pass, .pass]),
      see (up 0 ++ [.quick 1 (some (.monster .opp 1)) [1]]),
      see (up 0 ++ [.quick 1 (some (.monster .opp 0)) [0]]),
      see [.ignite 0 [0] (some (.grave .mine 2)), .pass, .pass], see [.ignite 0 [0] (some (.grave .mine 1))],
      see [.ignite 0 [0] (some (.grave .mine 0))],
      see (up 0 ++ [.ignite 0 [0] (some (.grave .mine 2)), .pass, .pass])] =
    [some ([3], [["魔女术工匠·宝石女巫", "魔女术工匠·服装女巫"], ["巨斧袭击者", "冰"]]), none, none, none, some ([2], [["魔女术工匠·宝石女巫",
      "魔女术工匠·服装女巫"], ["冰"]]), none, none, some ([5], [["圣精灵"], ["巨斧袭击者", "冰"]]), none, none, some ([3],
      [["魔女术工匠·服装女巫", "圣精灵"], ["巨斧袭击者", "冰"]])] := by decide +kernel

/-- 召唤成功的场合从卡组加入手卡：蜂军-毒针之针刺蜂（别的「蜂军」怪兽，不能是它自己）、失乐之魔女（「禁忌」速攻魔法卡，给死者的供物不行；
它的另一个效果自己回合不能发动）。白之圣女 艾克莉西娅：对方场上的怪兽比自己场上的多才能特殊召唤；卡池里没有「相剑」怪兽和「阿不思的落胤」，
解放自己的效果总是不能发动 -/
theorem puzzle653_search_rules :
    let s := fun (c : Card) (d : List Card) (n : Nat) => State.setup
      { monsters := List.replicate n aquaSnake.toMonster, hand := [c, hyo], deck := d }
      { monsters := [axeRaider.toMonster, hyo.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.deck.length], [t.me.hand.map (·.name), t.me.monsters.map (·.name)]);
    let go := fun i => [Action.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck i false))];
    let w := [battlewaspStingThePoison, battlewaspTwinbowTheAttacker, axeRaider];
    let f := [forbiddenChalice, dunamesDarkWitch, offeringsToTheDoomed];
    [see (s battlewaspStingThePoison w 0) (go 1), see (s battlewaspStingThePoison w 0) (go 0),
      see (s condemnedWitch f 0) (go 0),
      see (s condemnedWitch f 0) (go 2),
      see (s condemnedWitch f 0) [.summon 0 [], .pass, .pass, .pass, .quick 0 none [0]],
      see (s incredibleEcclesiaTheVirtuous [] 0) [.proc 0 false [], .pass, .pass],
      see (s incredibleEcclesiaTheVirtuous [] 0) [.proc 0 false [], .pass, .pass, .quick 0 none [0]],
      see (s incredibleEcclesiaTheVirtuous [] 1) [.proc 0 false [], .pass, .pass],
      see (s incredibleEcclesiaTheVirtuous [] 2) [.proc 0 false []]] =
    [some ([2], [["冰", "蜂军-连击之双弩蜂"], ["蜂军-毒针之针刺蜂"]]), none, some ([2], [["冰", "禁忌的圣杯"], ["失乐之魔女"]]), none, none,
      some ([0], [["冰"], ["白之圣女 艾克莉西娅"]]), none, some ([0], [["冰"], ["水蛇", "白之圣女 艾克莉西娅"]]), none] := by decide +kernel

/-! ## 残局 654：炼狱龙 食人魔龙鬼

自己场上有炼狱龙 食人魔龙鬼（攻 3000；自己手卡 0 张的场合，1 回合 1 次，对方把魔法·陷阱卡发动时可以把那个发动无效并破坏），
手卡有双生精灵（攻 1900）和冰（攻 800），盖放着雷破（丢弃 1 张手卡，破坏场上 1 张卡）；对手盖放着神圣防护罩 -反射镜力- 和炸裂装甲，
基本分 4900。

雷破丢弃冰，破坏 1 张盖放的卡，召唤双生精灵，手卡就是 0 张：剩下的那张发动的话由炼狱龙 食人魔龙鬼无效，两只都攻击成功。 -/

def puzzle654 (lp : Nat) : State :=
  State.setup { monsters := [voidOgreDragon.toMonster], hand := [geminiElf, hyo], spellTraps := [raigekiBreak.toSet] }
    { lp, spellTraps := [mirrorForce.toSet, sakuretsuArmor.toSet] }

theorem puzzle654_line :
    (puzzle654 4900).isLethal [.activateSet 0 (some (.spellTrap .opp 0)) [1], .pass, .pass, .summon 0 [], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle654_wins : (puzzle654 4900).Wins := by win_search

theorem puzzle654_lp4901 : ¬ (puzzle654 4901).Wins := by no_win_search

/-- **自己手卡 0 张的时候**（炼狱龙 食人魔龙鬼）：对手的炼狱龙可以无效火球，手卡有 1 张就不行；鲜花骑士只在自己回合能发动，对手回合不行；
鲜花女男爵没有限制，以它自己为对象的给死者的供物也可以。结果是（双方基本分，自己的墓地，对手的怪兽数） -/
theorem puzzle654_rules :
    let s := fun (m : Monster) (h : List Card) (c : Card) => State.setup
      { hand := [c, haniwa], monsters := [axeRaider.toMonster] } { monsters := [m], hand := h };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.lp, t.opp.lp, t.me.grave.length, t.opp.monsters.length];
    let go := [Action.activate 0 none, .quick 0 none [], .pass, .pass];
    [see (s voidOgreDragon.toMonster [] hinotama) go, see (s voidOgreDragon.toMonster [hyo] hinotama) go,
      see (s chevalierDeFleur.toMonster [] hinotama) go, see (s baronneDeFleur.toMonster [hyo] hinotama) go,
      see (s baronneDeFleur.toMonster [] offeringsToTheDoomed)
        [.activate 0 (some (.monster .opp 0)), .quick 0 none [], .pass, .pass]] =
    [some [8000, 8000, 1, 1], none, none, some [8000, 8000, 1, 1], some [8000, 8000, 1, 1]] := by decide +kernel

/-- 自己回合对付对手的陷阱卡：鲜花骑士 1 回合只能无效 1 次（炸裂装甲无效了，神圣防护罩 -反射镜力- 就不行）；炼狱龙 食人魔龙鬼手卡有 1 张不行，
0 张可以；鲜花女男爵起动效果破坏冰，**同一回合**再无效炸裂装甲，那之后巨斧袭击者的直接攻击继续，也可以无效它自己的效果的发动，自己破坏 -/
theorem puzzle654_mine_rules :
    let s := fun (m : Monster) (h : List Card) (u : List Card) => State.setup
      { monsters := [m, axeRaider.toMonster], hand := h }
      { monsters := [hyo.toMonster], spellTraps := u.map (·.toSet) };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.opp.lp, t.opp.spellTraps.length], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let atk := fun i => [Action.toBattle, .pass, .pass, .attack i (some 0), .pass, .activateSet 0 none];
    [see (s chevalierDeFleur.toMonster [hyo] [sakuretsuArmor, mirrorForce])
        (atk 1 ++ [.quick 0 none [], .pass, .pass, .pass, .pass]),
      see (s chevalierDeFleur.toMonster [hyo] [sakuretsuArmor, mirrorForce])
        (atk 1 ++ [.quick 0 none [], .pass, .pass, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none,
          .quick 0 none []]),
      see (s voidOgreDragon.toMonster [hyo] [sakuretsuArmor]) (atk 1 ++ [.quick 0 none []]),
      see (s voidOgreDragon.toMonster [] [sakuretsuArmor]) (atk 1 ++ [.quick 0 none [], .pass, .pass, .pass, .pass]),
      see (s baronneDeFleur.toMonster [] [sakuretsuArmor])
        ([.ignite 0 [] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 1 none, .pass,
          .activateSet 0 none, .quick 0 none [], .pass, .pass, .pass, .pass]),
      see (s baronneDeFleur.toMonster [] [sakuretsuArmor])
        [.ignite 0 [] (some (.monster .opp 0)), .pass, .quick 0 none [], .pass, .pass]] =
    [some ([7100, 1], [["鲜花骑士", "巨斧袭击者"], []]), none, none, some ([7100, 0], [["炼狱龙 食人魔龙鬼", "巨斧袭击者"], []]),
      some ([6300, 0], [["鲜花女男爵", "巨斧袭击者"], []]), some ([8000, 1], [["巨斧袭击者"], ["冰"]])] := by decide +kernel

/-! ## 残局 655：自然叶脉

自己场上有自然叶脉（攻 200；对方把魔法·陷阱卡发动时，把这张卡和自己场上 1 只「自然」怪兽解放，可以把那个发动无效并破坏）、
自然壁（攻 1500；从场上送去墓地时，可以从卡组把 1 只 4 星以下的「自然」怪兽特殊召唤）和冰霜腕龙（攻 2600），卡组有自然茄子和自然甜菜菊；
对手盖放着神圣防护罩 -反射镜力-，基本分 2600。

用冰霜腕龙攻击：对手发动神圣防护罩 -反射镜力- 的话，把自然叶脉和自然壁解放，无效并破坏，攻击继续。 -/

def puzzle655 (lp : Nat) : State :=
  State.setup { monsters := [naturiaVein.toMonster, naturiaCliff.toMonster, frostosaurus.toMonster],
                deck := [naturiaEggplant, naturiaCosmobeet] }
    { lp, spellTraps := [mirrorForce.toSet] }

theorem puzzle655_line :
    (puzzle655 2600).isLethal [.toBattle, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle655_wins : (puzzle655 2600).Wins := by win_search

theorem puzzle655_lp2601 : ¬ (puzzle655 2601).Wins := by no_win_search

/-- **代价是把这张卡和另一只怪兽一起解放**（「自然」）：自然叶脉无效魔法·陷阱卡（自然壁里侧表示也可以），另一只不是「自然」怪兽的话
不行；自然向日葵只对怪兽的效果。**解放自己**：核成墙人只对魔法卡，核成沙人只对陷阱卡。结果是（双方基本分和自己的墓地，双方的怪兽） -/
theorem puzzle655_rules :
    let s := fun (m : Card) (ms : List Monster) (h : List Card) (g : List Card) => State.setup
      { monsters := [cannonSoldier.toMonster, hyo.toMonster], hand := h, grave := [axeRaider],
        spellTraps := [callOfTheHaunted.toSet] }
      { monsters := m.toMonster :: ms, hand := g, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp, t.me.grave.length], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let sp := [Action.activate 0 none];
    let mo := [Action.ignite 0 [1] none];
    let tr := [Action.activateSet 0 (some (.grave .mine 0))];
    let q := fun ts => [Action.quick 0 none ts, .pass, .pass];
    let c := naturiaCliff.toMonster;
    [see (s naturiaVein [c] [hinotama] []) (sp ++ q [0, 1]),
      see (s naturiaVein [hyo.toMonster] [hinotama] []) (sp ++ [.quick 0 none [0, 1]]),
      see (s naturiaVein [c] [] []) (tr ++ q [0, 1]), see (s naturiaVein [c] [] []) (mo ++ [.quick 0 none [0, 1]]),
      see (s naturiaVein [naturiaCliff.toMonster .faceDown] [hinotama] []) (sp ++ q [0, 1]),
      see (s naturiaSunflower [c] [] []) (mo ++ q [0, 1]),
      see (s naturiaSunflower [c] [hinotama] []) (sp ++ [.quick 0 none [0, 1]]),
      see (s naturiaSunflower [hyo.toMonster, c] [] []) (mo ++ q [0, 2]),
      see (s koakiMeiruWall [] [hinotama] []) (sp ++ q [0]),
      see (s koakiMeiruWall [] [] []) (tr ++ [.quick 0 none [0]]),
      see (s koakiMeiruSandman [] [] []) (tr ++ q [0]),
      see (s koakiMeiruSandman [] [hinotama] []) (sp ++ [.quick 0 none [0]])] =
    [some ([8000, 8000, 2], [["加农炮兵", "冰"], []]), none, some ([8000, 8000, 2], [["加农炮兵", "冰"], []]), none,
      some ([8000, 8000, 2], [["加农炮兵", "冰"], []]), some ([8000, 8000, 3], [[], []]), none, some ([8000, 8000,
      3], [[], ["冰"]]), some ([8000, 8000, 2], [["加农炮兵", "冰"], []]), none, some ([8000, 8000, 2], [["加农炮兵",
      "冰"], []]), none] := by decide +kernel

/-- 自然椿象：自己场上表侧表示的「自然」怪兽（它自己也可以）成为攻击对象时，把它送去墓地，攻击无效，战斗阶段结束（可以召唤怪兽，
不能再攻击）；攻击对象是冰、里侧表示的自然壁的话不能发动 -/
theorem puzzle655_attack_rules :
    let s := fun (ms : List Monster) => State.setup
      { monsters := [axeRaider.toMonster, geminiElf.toMonster], hand := [hyo] }
      { monsters := ms, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun k => [Action.toBattle, .pass, .pass, .attack 0 (some k), .pass];
    let b := naturiaStinkbug.toMonster;
    [see (s [b, naturiaEggplant.toMonster]) (go 1 ++ [.quick 0 none [0], .pass, .pass, .summon 0 [], .pass, .pass]),
      see (s [b, naturiaCliff.toMonster]) (go 1 ++ [.quick 0 none [0], .pass, .pass, .attack 1 none]),
      see (s [b, naturiaCliff.toMonster]) (go 0 ++ [.quick 0 none [0], .pass, .pass, .summon 0 [], .pass, .pass]),
      see (s [b, hyo.toMonster]) (go 1 ++ [.quick 0 none [0]]),
      see (s [b, naturiaCliff.toMonster .faceDown]) (go 1 ++ [.quick 0 none [0]])] =
    [some ([8000, 8000], [["巨斧袭击者", "双生精灵", "冰"], ["自然茄子"]]), none, some ([8000, 8000], [["巨斧袭击者", "双生精灵", "冰"],
      ["自然壁"]]), none, none] := by decide +kernel

/-! ## 残局 656：进化帝·半鸟龙

自己场上有进化帝·半鸟龙（攻 2400，2 个超量素材；取除 2 个超量素材，可以把魔法·陷阱卡的发动无效并破坏）、冰（攻 800）和
巨斧袭击者（攻 1700）；对手盖放着神圣防护罩 -反射镜力- 和炸裂装甲，基本分 2500。

进化帝·半鸟龙只能挡住一次。先用冰攻击：对手用炸裂装甲破坏冰的话不去管它，留着对付神圣防护罩 -反射镜力-，剩下的两只还有 4100。
先让进化帝·半鸟龙攻击的话，对手只要用一张卡就能逼它取除素材。 -/

def puzzle656 (lp : Nat) : State :=
  State.setup { monsters := [{ evolzarLaggia.toMonster with xyzMats := [(uraby, false), (uraby, false)] },
                             hyo.toMonster, axeRaider.toMonster] }
    { lp, spellTraps := [mirrorForce.toSet, sakuretsuArmor.toSet] }

theorem puzzle656_line :
    (puzzle656 2500).isLethal [.toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle656_wins : (puzzle656 2500).Wins := by win_search

theorem puzzle656_lp2501 : ¬ (puzzle656 2501).Wins := by no_win_search

/-- **无效发动的超量怪兽**：进化帝·半鸟龙取除 2 个素材，对魔法卡、陷阱卡，不对怪兽的效果，只有 1 个素材不行；进化帝·蛙颌翼龙取除 1 个，只对怪兽的效果；
No.65 裁断魔人对怪兽的效果，不破坏那只怪兽，给与对方 500 伤害；英豪冠军 草薙剑王只对陷阱卡，那之后攻击力上升 500（3000） -/
theorem puzzle656_rules :
    let s := fun (m : Card) (x : List Card) (h : List Card) => State.setup
      { monsters := [cannonSoldier.toMonster, hyo.toMonster], hand := h, grave := [axeRaider],
        spellTraps := [callOfTheHaunted.toSet] }
      { monsters := [{ m.toMonster with xyzMats := x.map (·, false) }], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp, t.me.grave.length, t.opp.grave.length] ++ t.atksOf .opp, t.me.monsters.map (·.name));
    let sp := [Action.activate 0 none];
    let mo := [Action.ignite 0 [1] none];
    let tr := [Action.activateSet 0 (some (.grave .mine 0))];
    let q := fun ts => [Action.quick 0 none ts, .pass, .pass];
    let u := [uraby, uraby];
    [see (s evolzarLaggia u [hinotama]) (sp ++ q [0, 1]), see (s evolzarLaggia u []) (tr ++ q [0, 1]),
      see (s evolzarLaggia u []) (mo ++ [.quick 0 none [0, 1]]),
      see (s evolzarLaggia [uraby] [hinotama]) (sp ++ [.quick 0 none [0]]),
      see (s evolzarDolkka u []) (mo ++ q [0]), see (s evolzarDolkka u [hinotama]) (sp ++ [.quick 0 none [0]]),
      see (s number65DjinnBuster [clownZombie, clownZombie] []) (mo ++ q [0, 1]),
      see (s number65DjinnBuster [clownZombie, clownZombie] [hinotama]) (sp ++ [.quick 0 none [0, 1]]),
      see (s heroicChampionKusanagi [axeRaider, axeRaider] []) (tr ++ q [0]),
      see (s heroicChampionKusanagi [axeRaider, axeRaider] [hinotama]) (sp ++ [.quick 0 none [0]])] =
    [some ([8000, 8000, 2, 2, 2400], ["加农炮兵", "冰"]), some ([8000, 8000, 2, 2, 2400], ["加农炮兵", "冰"]), none, none,
      some ([8000, 8000, 3, 1, 2300], []), none, some ([7500, 8000, 2, 2, 1300], ["加农炮兵"]), none, some ([8000,
      8000, 2, 1, 3000], ["加农炮兵", "冰"]), none] := by decide +kernel

/-! ## 残局 657：核成过量体

自己场上有巨斧袭击者（攻 1700）和冰（攻 800），手卡有冰霜腕龙（6 星，攻 2600）和火球（给与对方 500 伤害）；对手场上有
核成过量体（攻 1900；对方把怪兽召唤·反转召唤·特殊召唤之际，把这张卡解放，可以把那个无效，那些怪兽破坏），基本分 2200。

解放冰召唤冰霜腕龙：对手让召唤无效的话，自己场上没有了核成过量体，巨斧袭击者直接攻击（1700）；不管它的话，冰霜腕龙破坏核成过量体
（700），也是巨斧袭击者直接攻击。加上火球正好是 2200。核成过量体没有效果的话能赢 2900。 -/

def puzzle657 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster, hyo.toMonster], hand := [frostosaurus, hinotama] }
    { lp, monsters := [koakiMeiruOverload.toMonster] }

theorem puzzle657_line :
    (puzzle657 2200).isLethal [.activate 1 none, .pass, .pass, .summon 0 [1], .pass, .pass, .pass, .toBattle,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle657_wins : (puzzle657 2200).Wins := by win_search

theorem puzzle657_lp2201 : ¬ (puzzle657 2201).Wins := by no_win_search

/-- **怪兽让召唤无效**：核成过量体对通常召唤、同调召唤都可以；放弃的话召唤成功。进化帝·半鸟龙也一样，取除 2 个素材。侵入魔鬼·蟑蠊只对 5 星以上的
怪兽的特殊召唤：同调召唤幻层守护者 阿玛迪斯可以，召唤巨斧袭击者不行，大一战士的特殊召唤是自己的效果，没有「召唤之际」 -/
theorem puzzle657_rules :
    let s := fun (m : Card) (x : List Card) => State.setup
      { monsters := [darkResonator.toMonster, clownZombie.toMonster], hand := [axeRaider, bigOneWarrior, keyMace],
        extra := [armadesKeeperOfBoundaries, mistBirdClausolas] }
      { monsters := [{ m.toMonster with xyzMats := x.map (·, false) }], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.grave.length, t.opp.grave.length], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let q := fun ts => [Action.quick 0 none ts, .pass, .pass];
    let ns := [Action.summon 0 []];
    let sy := [Action.extraSummon 0 [0, 1] false .main];
    let pr := [Action.rise false 1 none [1]];
    let u := [uraby, uraby];
    [see (s koakiMeiruOverload []) (ns ++ q [0]), see (s koakiMeiruOverload []) (sy ++ q [0]),
      see (s koakiMeiruOverload []) (ns ++ [.pass, .pass, .pass]),
      see (s evolzarLaggia u) (ns ++ q [0, 1]), see (s evolzarLaggia u) (sy ++ q [0, 1]),
      see (s steelswarmRoach u) (sy ++ q [0]), see (s steelswarmRoach u) (ns ++ [.quick 0 none [0]]),
      see (s steelswarmRoach [uraby]) (sy ++ [.quick 0 none [0, 1]]),
      see (s steelswarmRoach u) (pr ++ [.pass, .pass])] =
    [some ([1, 1], [["暗黑共鸣者", "杀人小丑僵尸"], []]), some ([3, 1], [[], []]), some ([0, 0], [["暗黑共鸣者", "杀人小丑僵尸",
      "巨斧袭击者"], ["核成过量体"]]), some ([1, 2], [["暗黑共鸣者", "杀人小丑僵尸"], ["进化帝·半鸟龙"]]), some ([3, 2], [[],
      ["进化帝·半鸟龙"]]), some ([3, 1], [[], ["侵入魔鬼·蟑蠊"]]), none, none, some ([1, 0], [["暗黑共鸣者", "杀人小丑僵尸", "大一战士"],
      ["侵入魔鬼·蟑蠊"]])] := by decide +kernel

/-! ## 残局 658：内向尼特魔术师

自己场上有巨斧袭击者（攻 1700）和双生精灵（攻 1900），手卡有灵魂捕获者（以对方场上 1 只表侧表示怪兽为对象，那只怪兽破坏，
那之后对方回复 1000 基本分）和给死者的供物（以场上 1 只表侧表示怪兽为对象，那只怪兽破坏）；对手场上有守备表示的内向尼特魔术师
（守 2100；以场上的这张卡为对象的效果发动时，取除 1 个超量素材，可以把那个发动无效并破坏），1 个超量素材，基本分 2600。

两张卡里只有一张能处理：对手会让给死者的供物无效，不会让灵魂捕获者无效，所以要多打 1000。没有超量素材的话只用给死者的供物，能赢 3600。 -/

def puzzle658 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster, geminiElf.toMonster], hand := [soulTaker, offeringsToTheDoomed] }
    { lp, monsters := [{ slackerMagician.toMonster .defense with xyzMats := [(skullServant, false)] }] }

theorem puzzle658_line :
    (puzzle658 2600).isLethal [.activate 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle658_wins : (puzzle658 2600).Wins := by win_search

theorem puzzle658_lp2601 : ¬ (puzzle658 2601).Wins := by no_win_search

/-- **以场上的怪兽为对象的卡的发动无效**（反击陷阱）：力场只对魔法卡（黑洞那样没有对象的、陷阱卡雷破不行）；图坦假面只对以不死族怪兽
为对象的；暗之幻影对以暗属性怪兽为对象的（盖放的杀人小丑僵尸看不出来，不行）；超量反射对以超量怪兽为对象的，那之后给与对方 800 伤害。
结果是（双方基本分，对手的魔法陷阱卡，自己的墓地，自己的攻击力） -/
theorem puzzle658_aims_rules :
    let s := fun (t : Card) (h : Card) => State.setup
      { monsters := [axeRaider.toMonster, summonedSkull.toMonster, armoredZombie.toMonster,
          gemKnightPearl.toMonster, clownZombie.toMonster .faceDown], hand := [h, haniwa],
        spellTraps := [raigekiBreak.toSet] }
      { spellTraps := [t.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.lp, t.opp.lp, t.opp.spellTraps.length, t.me.grave.length] ++ t.atksOf .mine;
    let go := fun k => [Action.activate 0 (some (.monster .mine k)), .activateSet 0 none, .pass, .pass];
    [see (s riryokuField offeringsToTheDoomed) (go 0),
      see (s riryokuField raigeki) [.activate 0 none, .activateSet 0 none],
      see (s riryokuField haniwa) [.activateSet 0 (some (.monster .mine 0)) [0], .activateSet 0 none],
      see (s tutanMask offeringsToTheDoomed) (go 2), see (s tutanMask offeringsToTheDoomed) (go 1),
      see (s tutanMask haniwa) [.activateSet 0 (some (.monster .mine 2)) [0], .activateSet 0 none, .pass, .pass],
      see (s darkIllusion offeringsToTheDoomed) (go 1), see (s darkIllusion offeringsToTheDoomed) (go 0),
      see (s xyzReflect offeringsToTheDoomed) (go 3), see (s xyzReflect offeringsToTheDoomed) (go 0),
      see (s darkIllusion haniwa) [.activateSet 0 (some (.monster .mine 4)) [0], .activateSet 0 none]] =
    [some [8000, 8000, 1, 1, 1700, 2500, 1500, 2600, 1350], none, none, some [8000, 8000, 1, 1, 1700, 2500,
      1500, 2600, 1350], none, some [8000, 8000, 1, 2, 1700, 2500, 1500, 2600, 1350], some [8000, 8000, 1, 1,
      1700, 2500, 1500, 2600, 1350], none, some [7200, 8000, 1, 1, 1700, 2500, 1500, 2600, 1350], none,
      none] := by decide +kernel

/-- **看连锁的对象**：精神界恶魔支付 1000 基本分，只对以 1 只念动力族怪兽（也可以是它自己）为对象的魔法·陷阱卡，豌豆战士不行；椿姬 提泰妮娅对以场上的卡
为对象的发动，解放 1 只植物族怪兽（也可以是它自己，念动力族的不行），以墓地的怪兽为对象的活死人的呼声不行；内向尼特魔术师只对以它自己为对象的；
圣刻天龙-九神龙对以自己场上·墓地的卡为对象的，活死人的呼声的对象在对方墓地，不行 -/
theorem puzzle658_rules :
    let s := fun (m : Card) (x : List Card) (h : List Card) (u : List Card) => State.setup
      { monsters := [axeRaider.toMonster], hand := h, grave := [hyo], spellTraps := u.map (·.toSet) }
      { monsters := [{ m.toMonster with xyzMats := x.map (·, false) }, beanSoldier.toMonster,
          chosenByTheWorldChalice.toMonster], grave := [haniwa], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let on := fun k => [Action.activate 0 (some (.monster .opp k))];
    let q := fun ts => [Action.quick 0 none ts, .pass, .pass];
    let o := [offeringsToTheDoomed];
    let g := [Action.activateSet 0 (some (.grave .mine 0))];
    [see (s thoughtRulerArchfiend [] o []) (on 2 ++ q []), see (s thoughtRulerArchfiend [] o []) (on 0 ++ q []),
      see (s thoughtRulerArchfiend [] o []) (on 1 ++ [.quick 0 none []]),
      see (s tytannialPrincessOfCamellias [] o []) (on 1 ++ q [1]),
      see (s tytannialPrincessOfCamellias [] o []) (on 1 ++ q [0]),
      see (s tytannialPrincessOfCamellias [] o []) (on 2 ++ [.quick 0 none [2]]),
      see (s tytannialPrincessOfCamellias [] [] [callOfTheHaunted]) (g ++ [.quick 0 none [0]]),
      see (s slackerMagician [keyMace, keyMace] o []) (on 0 ++ q [0]),
      see (s slackerMagician [keyMace, keyMace] o []) (on 1 ++ [.quick 0 none [0]]),
      see (s hieraticSkyDragonOverlordOfHeliopolis [summonedSkull, summonedSkull] o []) (on 1 ++ q [0]),
      see (s hieraticSkyDragonOverlordOfHeliopolis [summonedSkull, summonedSkull] [] [callOfTheHaunted])
        (g ++ [.quick 0 none [0]])] =
    [some ([8000, 7000], [["巨斧袭击者"], ["精神界恶魔", "豌豆战士", "被星杯所选中者"]]), some ([8000, 7000], [["巨斧袭击者"], ["精神界恶魔",
      "豌豆战士", "被星杯所选中者"]]), none, some ([8000, 8000], [["巨斧袭击者"], ["椿姬 提泰妮娅", "被星杯所选中者"]]), some ([8000, 8000],
      [["巨斧袭击者"], ["豌豆战士", "被星杯所选中者"]]), none, none, some ([8000, 8000], [["巨斧袭击者"], ["内向尼特魔术师", "豌豆战士",
      "被星杯所选中者"]]), none, some ([8000, 8000], [["巨斧袭击者"], ["圣刻天龙-九神龙", "豌豆战士", "被星杯所选中者"]]), none] := by decide +kernel

/-! ## 残局 659：效果遮蒙者

自己场上有电子双生龙（攻 2800，可以攻击两次）和英豪冠军 断钢剑王（攻 2000；取除 2 个超量素材，攻击力变成原本的 2 倍），
有 2 个超量素材；对手的手卡是效果遮蒙者（对方的主要阶段，从手卡送去墓地，对方场上 1 只效果怪兽的效果直到回合结束时无效），基本分 6800。

对手会让电子双生龙的效果无效，剩下英豪冠军 断钢剑王的效果：2800＋4000。直接进入战斗阶段也躲不开：主要阶段结束的时候对手还可以
发动效果遮蒙者，自己回到主要阶段 1，再发动断钢剑王的效果。对手没有效果遮蒙者的话能赢 9600。 -/

def puzzle659 (lp : Nat) : State :=
  State.setup { monsters := [cyberTwinDragon.toMonster,
                  { heroicChampionExcalibur.toMonster with xyzMats := [(axeRaider, false), (axeRaider, false)] }] }
    { lp, hand := [effectVeiler] }

theorem puzzle659_line :
    (puzzle659 6800).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle659_wins : (puzzle659 6800).Wins := by win_search

theorem puzzle659_lp6801 : ¬ (puzzle659 6801).Wins := by no_win_search

/-- **主要阶段结束的时候**：进入战斗阶段的时候，对手可以发动效果遮蒙者，自己回到主要阶段 1，还可以召唤（加农炮兵的效果无效，解放冰也没有伤害），
再进入战斗阶段攻击。对象要是效果怪兽：宝石骑士·珍珠、巨斧袭击者不行；攻击宣言时已经不是主要阶段，不行；主要阶段连锁加农炮兵的效果可以，
之后加农炮兵离场了（自己连锁雷破破坏它），那 500 伤害也没有。旋风哪个阶段都能发动，用它的话不回到主要阶段。失乐之魔女也只在对方的主要阶段解放自己，从卡组特殊召唤 4 星天使族怪兽，被攻击的时候不行 -/
theorem puzzle659_rules :
    let s := fun (m : List Card) (h : List Card) (d : List Card) => State.setup
      { monsters := [cannonSoldier.toMonster, gemKnightPearl.toMonster, axeRaider.toMonster], hand := [hyo, hinotama],
        spellTraps := [raigekiBreak.toSet] }
      { monsters := m.map (·.toMonster .defense), hand := h, deck := d, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let ve := fun k => [Action.activate 0 (some (.monster .mine k))];
    let v := s [] [effectVeiler] [];
    let w := s [condemnedWitch] [] [forbiddenChalice, dunamesDarkWitch, spiritOfTheHarp];
    let up := [Action.quick 0 none [0], .pass, .pass, .choose (some (.deck 1 false))];
    [see v ([.toBattle] ++ ve 0 ++ [.pass, .pass, .summon 0 [], .pass, .pass, .ignite 0 [1] none, .pass, .pass]),
      see v ([.toBattle] ++ ve 0 ++ [.pass, .pass, .toBattle, .pass, .pass, .attack 0 none] ++ List.replicate 4 .pass),
      see v ([.toBattle] ++ ve 1), see v ([.toBattle] ++ ve 2),
      see v ([.toBattle, .pass, .pass, .attack 0 none, .pass] ++ ve 0),
      see v ([.ignite 0 [2] none] ++ ve 0 ++ [.pass, .pass]),
      see v [.toBattle, .activateSet 0 (some (.spellTrap .mine 0)), .pass, .pass, .summon 0 []],
      see v [.toBattle, .activateSet 0 (some (.spellTrap .mine 0)), .pass, .pass, .attack 0 none],
      see w ([.toBattle] ++ up ++ [.summon 0 [], .pass, .pass]), see w ([.activate 1 none] ++ up),
      see w [.toBattle, .pass, .pass, .attack 2 (some 0), .pass, .quick 0 none [0]],
      see v [.ignite 0 [1] none, .pass, .activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass],
      see v ([.ignite 0 [1] none, .pass, .activateSet 0 (some (.monster .mine 0)) [0]] ++ ve 0 ++ [.pass, .pass])] =
    [some ([8000, 8000], [["加农炮兵", "巨斧袭击者", "冰"], []]), some ([8000, 6600], [["加农炮兵", "宝石骑士·珍珠", "巨斧袭击者"], []]),
      none, none, none, some ([8000, 8000], [["加农炮兵", "宝石骑士·珍珠"], []]), none, some ([8000, 8000], [["加农炮兵",
      "宝石骑士·珍珠", "巨斧袭击者"], []]), some ([8000, 8000], [["加农炮兵", "宝石骑士·珍珠", "巨斧袭击者", "冰"], ["神力女武神"]]),
      some ([8000, 7500], [["加农炮兵", "宝石骑士·珍珠", "巨斧袭击者"], ["神力女武神"]]), none, some ([8000, 7500], [["巨斧袭击者"],
      []]), some ([8000, 8000], [["巨斧袭击者"], []])] := by decide +kernel

/-- 电磁石战士α·β·γ：对方回合解放自己，从卡组特殊召唤 4 星「磁石战士」怪兽（3 星的电磁石战士β 不行），连锁魔法卡、被攻击的时候都可以；
攻击对象离场了，可以重新选择攻击对象，也可以不攻击 -/
theorem puzzle659_magnet_rules :
    let s := fun (m : Card) (h : List Card) => State.setup
      { monsters := [axeRaider.toMonster], hand := [hinotama] }
      { monsters := [m.toMonster], hand := h, deck := [betaTheElectromagnetWarrior, gammaTheMagnetWarrior, hyo],
        spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let up := fun i => [Action.quick 0 none [0], .pass, .pass, .choose (some (.deck i false))];
    let at0 := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass];
    [see (s alphaTheElectromagnetWarrior []) ([.activate 0 none] ++ up 1),
      see (s alphaTheElectromagnetWarrior []) ([.activate 0 none] ++ up 0),
      see (s betaTheElectromagnetWarrior []) (at0 ++ up 1 ++ [.attack 0 (some 0), .pass, .pass, .pass, .pass]),
      see (s gammaTheElectromagnetWarrior []) (at0 ++ up 1 ++ [.pass])] =
    [some ([8000, 7500], [["巨斧袭击者"], ["磁石战士γ"]]), none, some ([8000, 7800], [["巨斧袭击者"], []]), some ([8000,
      8000], [["巨斧袭击者"], ["磁石战士γ"]])] := by decide +kernel

/-- 电磁石战士的召唤·特殊召唤成功的场合：β 从卡组把别的 4 星以下的「磁石战士」怪兽加入手卡，γ 从手卡特殊召唤（都不能是同名卡，冰也不行）；
自己回合不能解放自己 -/
theorem puzzle659_magnet_summon_rules :
    let s := fun (c : Card) (h : List Card) => State.setup
      { monsters := [axeRaider.toMonster], hand := c :: h,
        deck := [alphaTheMagnetWarrior, betaTheElectromagnetWarrior, gammaTheElectromagnetWarrior] }
      { monsters := [hyo.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t => [t.me.hand.map (·.name), t.me.monsters.map (·.name)];
    let up := [Action.summon 0 [], .trigger 0 none, .pass, .pass];
    let h := [betaTheMagnetWarrior, gammaTheElectromagnetWarrior, hyo];
    [see (s betaTheElectromagnetWarrior []) (up ++ [.choose (some (.deck 0 false))]),
      see (s betaTheElectromagnetWarrior []) (up ++ [.choose (some (.deck 1 false))]),
      see (s gammaTheElectromagnetWarrior h) (up ++ [.choose (some (.hand 0 false))]),
      see (s gammaTheElectromagnetWarrior h) (up ++ [.choose (some (.hand 1 false))]),
      see (s gammaTheElectromagnetWarrior h) (up ++ [.choose (some (.hand 2 false))]),
      see (s alphaTheElectromagnetWarrior h) [.summon 0 [], .pass, .pass, .quick 1 none [1]]] =
    [some [["磁石战士α"], ["巨斧袭击者", "电磁石战士β"]], none, some [["电磁石战士γ", "冰"], ["巨斧袭击者", "电磁石战士γ", "磁石战士β"]], none,
      none, none] := by decide +kernel

/-! ## 残局 660：紫光之宣告者

自己场上有冰霜腕龙（攻 2600），手卡有紫光之宣告者（对方把陷阱卡发动时，从手卡把这张卡和 1 只天使族怪兽送去墓地，可以把那个发动无效
并破坏）、神力女武神（天使族，攻 1800）和幸福恋人（天使族，攻 800）；对手盖放着神圣防护罩 -反射镜力-，基本分 4400。

召唤神力女武神，手卡留着幸福恋人：对手发动神圣防护罩 -反射镜力- 的话，把紫光之宣告者和幸福恋人送去墓地，无效并破坏，两只都攻击成功。 -/

def puzzle660 (lp : Nat) : State :=
  State.setup { monsters := [frostosaurus.toMonster], hand := [heraldOfPurpleLight, dunamesDarkWitch, happyLover] }
    { lp, spellTraps := [mirrorForce.toSet] }

theorem puzzle660_line :
    (puzzle660 4400).isLethal [.summon 1 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle660_wins : (puzzle660 4400).Wins := by win_search

theorem puzzle660_lp4401 : ¬ (puzzle660 4401).Wins := by no_win_search

/-- **从手卡发动的无效**（「宣告者」）：把它和手卡另一只天使族怪兽送去墓地，紫光之宣告者只对陷阱卡、绿光之宣告者只对魔法卡、朱光之宣告者只对
怪兽的效果；送去的不是天使族、没有别的卡的话不能发动，另一只朱光之宣告者也是天使族。蔷薇之圣弓手只送它自己，要自己场上有植物族怪兽，
只对陷阱卡。结果是（双方基本分、自己的墓地、对手的手卡张数，自己的怪兽） -/
theorem puzzle660_rules :
    let s := fun (ms : List Card) (h : List Card) (g : List Card) => State.setup
      { monsters := [cannonSoldier.toMonster, hyo.toMonster], hand := h, grave := [axeRaider],
        spellTraps := [callOfTheHaunted.toSet] }
      { monsters := ms.map (·.toMonster), hand := g, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp, t.me.grave.length, t.opp.hand.length], t.me.monsters.map (·.name));
    let sp := [Action.activate 0 none];
    let mo := [Action.ignite 0 [1] none];
    let tr := [Action.activateSet 0 (some (.grave .mine 0))];
    let q := fun ts => [Action.activate 0 none ts, .pass, .pass];
    [see (s [] [] [heraldOfPurpleLight, happyLover]) (tr ++ q [0]),
      see (s [] [hinotama] [heraldOfPurpleLight, happyLover]) (sp ++ [.activate 0 none [0]]),
      see (s [] [hinotama] [heraldOfGreenLight, hyo, happyLover]) (sp ++ q [1]),
      see (s [] [hinotama] [heraldOfGreenLight, hyo, happyLover]) (sp ++ [.activate 0 none [0]]),
      see (s [] [hinotama] [heraldOfGreenLight, hyo]) (sp ++ [.activate 0 none []]),
      see (s [] [] [heraldOfGreenLight, happyLover]) (tr ++ [.activate 0 none [0]]),
      see (s [] [] [heraldOfOrangeLight, heraldOfOrangeLight]) (mo ++ q [0]),
      see (s [] [hinotama] [heraldOfOrangeLight, heraldOfOrangeLight]) (sp ++ [.activate 0 none [0]]),
      see (s [beanSoldier] [] [roseArcher]) (tr ++ q []), see (s [hyo] [] [roseArcher]) (tr ++ [.activate 0 none []]),
      see (s [beanSoldier] [hinotama] [roseArcher]) (sp ++ [.activate 0 none []])] =
    [some ([8000, 8000, 2, 0], ["加农炮兵", "冰"]), none, some ([8000, 8000, 2, 1], ["加农炮兵", "冰"]), none, none, none,
      some ([8000, 8000, 3, 0], []), none, some ([8000, 8000, 2, 0], ["加农炮兵", "冰"]), none, none] := by decide +kernel

/-- **从手卡发动的攻击力上升**，在攻击宣言时：命运英雄 匕首人在对方的战斗阶段让自己场上全部「命运英雄」怪兽上升 800（场上没有的话、
对方的主要阶段不能发动）；黑羽-极夜之大马士革刀鸟让 1 只「黑羽」怪兽上升 500，召唤师 阿莱斯特让 1 只融合怪兽的攻击力·守备力上升 1000。
结果是（双方基本分和对手的攻击力，自己的怪兽） -/
theorem puzzle660_boost_rules :
    let s := fun (ms : List Card) (h : List Card) => State.setup
      { monsters := [axeRaider.toMonster, geminiElf.toMonster], hand := [hinotama] }
      { monsters := ms.map (·.toMonster), hand := h, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp] ++ t.atksOf .opp, t.me.monsters.map (·.name));
    let hit := fun a k => [Action.toBattle, .pass, .pass, .attack a (some k), .pass];
    let two := [Action.pass, .pass];
    let hero := [destinyHEROFearMonger, destinyHERODunker, hyo];
    [see (s hero [destinyHEROBladeMaster]) (hit 0 0 ++ [.activate 0 none, .pass, .pass] ++ two),
      see (s [hyo] [destinyHEROBladeMaster]) (hit 0 0 ++ [.activate 0 none]),
      see (s hero [destinyHEROBladeMaster]) [.activate 0 none, .activate 0 none],
      see (s [blackwingShuraTheBlueFlame, hyo] [blackwingDamascusThePolarNight])
        (hit 1 0 ++ [.activate 0 (some (.monster .opp 0)), .pass, .pass] ++ two),
      see (s [blackwingShuraTheBlueFlame, hyo] [blackwingDamascusThePolarNight])
        (hit 1 0 ++ [.activate 0 (some (.monster .opp 1))]),
      see (s [elementalHEROFlameWingman, hyo] [aleisterTheInvoker])
        (hit 1 0 ++ [.activate 0 (some (.monster .opp 0)), .pass, .pass] ++ two),
      see (s [elementalHEROFlameWingman, hyo] [aleisterTheInvoker])
        (hit 1 0 ++ [.activate 0 (some (.monster .opp 1))])] =
    [some ([7900, 8000, 1800, 2000, 800], ["双生精灵"]), none, none, some ([7600, 8000, 2300, 800], ["巨斧袭击者"]),
      none, some ([6800, 8000, 3100, 800], ["巨斧袭击者"]), none] := by decide +kernel

/-- 自己回合的主要阶段、战斗阶段都可以发动黑羽-极夜之大马士革刀鸟和召唤师 阿莱斯特，命运英雄 匕首人和效果遮蒙者不行 -/
theorem puzzle660_boost_mine_rules :
    let s := State.setup
      { monsters := [blackwingShuraTheBlueFlame.toMonster, elementalHEROFlameWingman.toMonster,
          destinyHEROFearMonger.toMonster],
        hand := [blackwingDamascusThePolarNight, aleisterTheInvoker, destinyHEROBladeMaster, effectVeiler] }
      { monsters := [cannonSoldier.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun l => (s.run l).map fun t => [t.atksOf .mine, t.defsOf .mine, [t.me.hand.length, t.me.grave.length]];
    let t := fun k => some (Target.monster .mine k);
    [see [.activate 0 (t 0), .pass, .pass, .activate 0 (t 1), .pass, .pass],
      see [.toBattle, .activate 0 (t 0), .pass, .pass, .activate 0 (t 1), .pass, .pass],
      see [.activate 2 none], see [.toBattle, .activate 2 none], see [.activate 3 (some (.monster .opp 0))]] =
    [some [[2300, 3100, 1000], [1200, 2200, 1000], [2, 2]], some [[2300, 3100, 1000], [1200, 2200, 1000], [2,
      2]], none, none, none] := by decide +kernel

end YuGiOh.Puzzles
