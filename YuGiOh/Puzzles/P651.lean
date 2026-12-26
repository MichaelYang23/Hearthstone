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

/-! ## 残局 661：魔轰神 库沙诺

自己场上有魔轰神 乌尔史特斯（攻 1500；自己手卡 2 张以下的话，自己场上的「魔轰神」怪兽攻击力上升 400），手卡有魔轰神 路里
（攻 200；从手卡丢弃去墓地的场合特殊召唤），墓地有魔轰神 库沙诺（攻 1100；从手卡把别的 1 只「魔轰神」怪兽丢弃去墓地，墓地的这张卡加入手卡），
额外卡组有魔轰神 瓦尔基鲁斯（攻 2900）；对手场上有双生精灵（攻 1900），基本分 1300。

丢弃魔轰神 路里，魔轰神 库沙诺回到手卡，魔轰神 路里特殊召唤，再召唤魔轰神 库沙诺。魔轰神 乌尔史特斯和双生精灵同归于尽，剩下的两只
直接攻击（1100＋200）。同调召唤魔轰神 瓦尔基鲁斯的话只有 1000。 -/

def puzzle661 (lp : Nat) : State :=
  State.setup { monsters := [fabledUrustos.toMonster], hand := [fabledLurrie], grave := [fabledKushano],
                deck := [ookazi], extra := [fabledValkyrus] }
    { lp, monsters := [geminiElf.toMonster] }

theorem puzzle661_line :
    (puzzle661 1300).isLethal [.activateGrave 0 none [0], .pass, .pass, .trigger 0 none, .pass, .pass,
      .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle661_wins : (puzzle661 1300).Wins := by win_search

theorem puzzle661_lp1301 : ¬ (puzzle661 1301).Wins := by no_win_search

/-- **把自己加入手卡，代价是丢弃手卡**（魔轰神 库沙诺）：丢弃魔轰神 路里，它接着特殊召唤；巨斧袭击者不是「魔轰神」怪兽、另一只魔轰神 库沙诺
是同名卡，都不能丢弃；没有 1 回合 1 次的限制，两只都可以。连锁被 D.D.乌鸦除外了的话，丢弃的手卡不回来 -/
theorem puzzle661_rules :
    let s := fun (g h o : List Card) => State.setup { hand := h, grave := g }
      { hand := o, grave := [haniwa], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.grave, t.me.monsters.map (·.toCard), t.me.banished].map fun l => l.map (·.name);
    let k := fun c => [Action.activateGrave 0 none [c], .pass, .pass];
    [see (s [fabledKushano] [fabledLurrie, axeRaider] []) (k 0 ++ [.trigger 0 none, .pass, .pass]),
      see (s [fabledKushano] [fabledLurrie, axeRaider] []) (k 1),
      see (s [fabledKushano] [fabledKushano, axeRaider] []) (k 0),
      see (s [fabledKushano, fabledKushano] [fabledUrustos, fabledUrustos] []) (k 0 ++ k 0),
      see (s [fabledKushano] [fabledUrustos] [dDCrow])
        [.activateGrave 0 none [0], .activate 0 (some (.grave .mine 1)), .pass, .pass]] =
    [some [["巨斧袭击者", "魔轰神 库沙诺"], [], ["魔轰神 路里"], []], none, none, some [["魔轰神 库沙诺", "魔轰神 库沙诺"], ["魔轰神 乌尔史特斯",
      "魔轰神 乌尔史特斯"], [], []], some [[], ["魔轰神 乌尔史特斯"], [], ["魔轰神 库沙诺"]]] := by decide +kernel

/-! ## 残局 662：宝石骑士融合

自己手卡有宝石骑士融合（手卡·场上的怪兽作为素材，融合召唤「宝石骑士」融合怪兽；在墓地把自己墓地 1 只「宝石骑士」怪兽除外，可以加入手卡）、
宝石骑士·黄碧和宝石骑士·红榴，额外卡组有宝石骑士·光棱晶（攻 2450；从手卡把 1 张「宝石骑士」卡送去墓地，可以破坏场上 1 张表侧表示的卡）；
对手场上有冰霜腕龙（攻 2600），基本分 2450。

融合召唤宝石骑士·光棱晶，把墓地的素材除外 1 只，宝石骑士融合回到手卡，送去墓地作宝石骑士·光棱晶的代价，破坏冰霜腕龙，直接攻击。 -/

def puzzle662 (lp : Nat) : State :=
  State.setup { hand := [gemKnightFusion, gemKnightTourmaline, gemKnightGarnet], extra := [gemKnightPrismaura] }
    { lp, monsters := [frostosaurus.toMonster] }

theorem puzzle662_line :
    (puzzle662 2450).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false .main)),
      .activateGrave 2 none [0], .pass, .pass, .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .toBattle,
      .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle662_wins : (puzzle662 2450).Wins := by win_search

theorem puzzle662_lp2451 : ¬ (puzzle662 2451).Wins := by no_win_search

/-- **把自己加入手卡，代价是除外墓地的怪兽**：宝石骑士融合除外 1 只「宝石骑士」怪兽（冰不行），1 回合可以用几次。骑甲虫队上陆态势要除外 2 只
昆虫族怪兽（1 只不够，冰不行），同名卡 1 回合 1 次；这个回合融合召唤用过、刚送去墓地的不能发动，反过来先加入手卡再从手卡发动可以 -/
theorem puzzle662_rules :
    let s := fun (g h : List Card) => State.setup { hand := h, grave := g, extra := [gemKnightTopaz, kwagarHercules] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let k := fun i ts => [Action.activateGrave i none ts, .pass, .pass];
    let f := [gemKnightFusion, gemKnightGarnet];
    let b := [beetrooperLanding, kuwagata, herculesBeetle];
    [see (s [gemKnightFusion, hyo, gemKnightGarnet] []) (k 0 [1]),
      see (s [gemKnightFusion, hyo, gemKnightGarnet] []) (k 0 [0]),
      see (s (f ++ f) []) (k 0 [0] ++ k 0 [0]), see (s (f ++ [gemKnightFusion]) []) (k 0 [1]),
      see (s (b ++ [hyo]) []) (k 0 [0, 1]), see (s (b ++ [hyo]) []) (k 0 [0, 2]), see (s b []) (k 0 [0]),
      see (s (b ++ b) []) (k 0 [0, 1] ++ k 0 [0, 1]),
      see (s [] b) ([.activate 0 none, .pass, .pass, .choose (some (.fusion 1 [0, 1] [] false .main))] ++ k 2 [0, 1]),
      see (s b [kuwagata, herculesBeetle])
        (k 0 [0, 1] ++ [.activate 2 none, .pass, .pass, .choose (some (.fusion 1 [0, 1] [] false .main))])] =
    [some [["宝石骑士融合"], ["冰"], ["宝石骑士·红榴"]], none, some [["宝石骑士融合", "宝石骑士融合"], [], ["宝石骑士·红榴", "宝石骑士·红榴"]], none,
      some [["骑甲虫队上陆态势"], ["冰"], ["锹甲阿尔法", "大力独角仙"]], none, none, none, none, some [[], ["锹甲阿尔法", "大力独角仙",
      "骑甲虫队上陆态势"], ["锹甲阿尔法", "大力独角仙"]]] := by decide +kernel

/-! ## 残局 663：命运英雄 魔性人

自己手卡有命运抽卡（从手卡丢弃 1 张「命运英雄」卡，抽 2 张）和命运英雄 魔性人（攻 800；把墓地的这张卡除外，可以从卡组把 1 只同名怪兽
特殊召唤），卡组有冰霜腕龙（6 星，攻 2600）、昼夜的大火灾（给与对方 800 伤害）和另一只命运英雄 魔性人；对手基本分 3400。

命运抽卡丢弃命运英雄 魔性人，抽到冰霜腕龙和昼夜的大火灾；把墓地的命运英雄 魔性人除外，卡组的那只特殊召唤，解放它召唤冰霜腕龙。 -/

def puzzle663 (lp : Nat) : State :=
  State.setup { hand := [destinyDraw, destinyHEROMalicious], deck := [frostosaurus, ookazi, destinyHEROMalicious] }
    { lp }

theorem puzzle663_line :
    (puzzle663 3400).isLethal [.activate 0 none [0], .pass, .pass, .activate 1 none, .pass, .pass,
      .activateGrave 0 none [], .pass, .pass, .choose (some (.deck 0 false)), .summon 0 [0], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle663_wins : (puzzle663 3400).Wins := by win_search

theorem puzzle663_lp3401 : ¬ (puzzle663 3401).Wins := by no_win_search

/-- 命运英雄 魔性人只能从卡组特殊召唤同名怪兽（埴轮不行，卡组里没有的话不能发动，手卡、墓地里有也不算），没有次数限制。地狱公路巡警：
从手卡特殊召唤攻击力 2000 以下的恶魔族怪兽（攻 2500 的恶魔召唤、战士族的冰不行，手卡里没有的话不能发动）；战斗破坏怪兽送去墓地时给与
原本等级×100 的伤害（1600－800＋300）。结果是（自己的手卡、怪兽、除外的卡，对手的基本分） -/
theorem puzzle663_rules :
    let s := fun (g h d : List Card) => State.setup { hand := h, grave := g, deck := d }
      { monsters := [hyo.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.banished].map fun l => l.map (·.name), t.opp.lp);
    let k := fun x => [Action.activateGrave 0 none, .pass, .pass, .choose (some x)];
    let m := [destinyHEROMalicious, destinyHEROMalicious];
    let p := State.setup { monsters := [stygianStreetPatrol.toMonster] } { monsters := [hyo.toMonster] };
    [see (s m [] (haniwa :: m)) (k (.deck 1 false) ++ k (.deck 1 false)),
      see (s m [] (haniwa :: m)) (k (.deck 0 false)),
      see (s m m [haniwa]) [.activateGrave 0 none],
      see (s [stygianStreetPatrol] [archfiendSoldier, summonedSkull, hyo] []) (k (.hand 0 false)),
      see (s [stygianStreetPatrol] [archfiendSoldier, summonedSkull, hyo] []) (k (.hand 1 false)),
      see (s [stygianStreetPatrol] [archfiendSoldier, summonedSkull, hyo] []) (k (.hand 2 false)),
      see (s [stygianStreetPatrol] [summonedSkull, hyo] []) [.activateGrave 0 none],
      see p [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass]] =
    [some ([[], ["命运英雄 魔性人", "命运英雄 魔性人"], ["命运英雄 魔性人", "命运英雄 魔性人"]], 8000), none, none, some ([["恶魔召唤", "冰"],
      ["恶魔士兵"], ["地狱公路巡警"]], 8000), none, none, none, some ([[], ["地狱公路巡警"], []], 6900)] := by decide +kernel

/-! ## 残局 664：武神器-蜂、武神器-生

自己场上有武神-倭（光属性·兽战士族，攻 1800），手卡有愚蠢的埋葬和武神器-足（攻 1100），墓地有武神器-生（把墓地的这张卡除外，对方场上 1 只攻击表示
怪兽变成守备表示，守备力变成 0），卡组有武神器-丛云（把墓地的这张卡除外，破坏对方场上 1 张表侧表示的卡）和武神器-蜂（把墓地的这张卡除外，
破坏对方场上 1 张魔法·陷阱卡）；对手场上有冰霜腕龙（攻 2600），盖放着神圣防护罩 -反射镜力-，基本分 1800。

愚蠢的埋葬把武神器-蜂送去墓地，破坏盖放的卡；冰霜腕龙不用破坏，武神器-生让它的守备力变成 0，由武神器-足攻击破坏，武神-倭直接攻击。 -/

/-- 武神-倭（Bujin Yamato）· 效果怪兽 · 密码 32339440

自己的结束阶段把 1 只「武神」怪兽从卡组加入手卡再丢弃 1 张手卡；自己场上只能有 1 只表侧表示存在。

导入不了（场上只能有 1 只），这里照着它的数值写：用到它的残局、规则只放 1 只，也不进入结束阶段。
差分测试把它当作真卡（`DiffTest.standIns`），下面的几张也一样。 -/
def bujinYamato : Card :=
  { name := "武神-倭",
    kind := .monster { level := 4, atk := 1800, dfn := 200, race := .beastWarrior, attr := .light },
    series := ["Bujin"] }

def puzzle664 (lp : Nat) : State :=
  State.setup { monsters := [bujinYamato.toMonster], hand := [foolishBurial, bujingiWolf],
                grave := [bujingiBoar], deck := [bujingiQuilin, bujingiCentipede] }
    { lp, monsters := [frostosaurus.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle664_line :
    (puzzle664 1800).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false)),
      .activateGrave 0 (some (.monster .opp 0)) [], .pass, .pass,
      .activateGrave 0 (some (.spellTrap .opp 0)) [], .pass, .pass, .summon 0 [], .pass, .pass, .toBattle,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle664_wins : (puzzle664 1800).Wins := by win_search

theorem puzzle664_lp1801 : ¬ (puzzle664 1801).Wins := by no_win_search

/-- **自己场上有某种怪兽才能发动**（「武神器」）：丛云破坏对方场上表侧表示的卡（怪兽、魔法陷阱卡都可以，里侧表示的不行），蜂破坏魔法·陷阱卡，
要自己场上有「武神」兽战士族怪兽（武神器-足是兽族，不行），同名卡 1 回合各 1 次；生只要有「武神」怪兽，对象要是攻击表示的怪兽，变成守备表示，
守备力变成 0。对手连锁沙漠之光，对象先变成了守备表示的话，守备力也不变。结果是（对手的墓地；对手的怪兽是不是攻击表示，守备力） -/
theorem puzzle664_rules :
    let s := fun (m : Card) (g : List Card) (x : Card) => State.setup { monsters := [m.toMonster], grave := g }
      { monsters := [axeRaider.toMonster, geminiElf.toMonster .defense],
        spellTraps := [faceUp insectBarrier, mysticalSpaceTyphoon.toSet, x.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.opp.grave.map (·.name), [t.opp.monsters.map fun m => (m.pos == .attack).toNat, t.defsOf .opp]);
    let k := fun t => [Action.activateGrave 0 (some t), .pass, .pass];
    let g := [bujingiQuilin, bujingiCentipede, bujingiQuilin];
    [see (s bujinYamato g mirrorForce) (k (.monster .opp 0)), see (s bujinYamato g mirrorForce) (k (.spellTrap .opp 0)),
      see (s bujinYamato g mirrorForce) (k (.spellTrap .opp 1)),
      see (s bujingiWolf g mirrorForce) (k (.monster .opp 0)),
      see (s bujinYamato g mirrorForce) (k (.monster .opp 0) ++ k (.spellTrap .opp 2)),
      see (s bujinYamato g mirrorForce) (k (.monster .opp 0) ++ [.activateGrave 1 (some (.monster .opp 0))]),
      see (s bujingiWolf [bujingiCentipede] mirrorForce) (k (.spellTrap .opp 0)),
      see (s bujingiWolf [bujingiBoar] mirrorForce) (k (.monster .opp 0)),
      see (s bujingiWolf [bujingiBoar] mirrorForce) (k (.monster .opp 1)),
      see (s axeRaider [bujingiBoar] mirrorForce) (k (.monster .opp 0)),
      see (s bujingiWolf [bujingiBoar] desertSunlight)
        [.activateGrave 0 (some (.monster .opp 0)), .activateSet 2 none, .pass, .pass]] =
    [some (["巨斧袭击者"], [[0], [900]]), some (["除虫网"], [[1, 0], [1150, 900]]), none, none, some (["巨斧袭击者",
      "神圣防护罩 -反射镜力-"], [[0], [900]]), none, none, some ([], [[0, 0], [0, 900]]), none, none, some (["沙漠之光"],
      [[0, 0], [1150, 900]])] := by decide +kernel

/-! ## 残局 665：自奏圣乐

自己手卡有自奏圣乐·嬉游曲恶魔（攻 1700）和巨斧袭击者（地属性，攻 1700），墓地有自奏圣乐·嬉游曲恶魔（把墓地的这张卡除外，从卡组特殊召唤别的「自奏圣乐」
怪兽）、自奏圣乐·谐谑曲骷髅（同样，从墓地特殊召唤）和自奏圣乐·卡农曲大炮（同样，从手卡特殊召唤），卡组有后两只各 1 只；对手场上有冰（攻 800），
基本分 4300。

墓地的自奏圣乐·嬉游曲恶魔不除外，由自奏圣乐·谐谑曲骷髅特殊召唤；自奏圣乐·卡农曲大炮再从手卡特殊召唤另一只。那之后只能特殊召唤暗属性怪兽，
但是巨斧袭击者可以通常召唤：1700×3－800。 -/

def puzzle665 (lp : Nat) : State :=
  State.setup { hand := [orcustHarpHorror, axeRaider], grave := [orcustHarpHorror, orcustCymbalSkeleton,
                  orcustBrassBombard], deck := [orcustCymbalSkeleton, orcustBrassBombard] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle665_line :
    (puzzle665 4300).isLethal [.activateGrave 1 (some (.grave .mine 0)) [], .pass, .pass,
      .activateGrave 0 none [], .pass, .pass, .choose (some (.hand 0 false)), .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle665_wins : (puzzle665 4300).Wins := by win_search

theorem puzzle665_lp4301 : ¬ (puzzle665 4301).Wins := by no_win_search

/-- **从墓地特殊召唤「自奏圣乐」怪兽**：嬉游曲恶魔从卡组、卡农曲大炮从手卡、谐谑曲骷髅从墓地，都不能是同名怪兽，同名卡 1 回合 1 次；
那之后这个回合不能特殊召唤暗属性以外的怪兽（死者苏生可以选白骨，不能选冰），之前特殊召唤的没有关系；被天罚无效了发动的话没有这个限制 -/
theorem puzzle665_rules :
    let s := fun (g h d : List Card) (x : List Card) => State.setup { hand := h, grave := g, deck := d }
      { hand := [haniwa], spellTraps := mysticalSpaceTyphoon.toSet :: x.map (·.toSet) };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.banished].map fun l => l.map (·.name);
    let k := fun i t => [Action.activateGrave i t, .pass, .pass];
    let h := [orcustHarpHorror, hyo, skullServant];
    let r := fun i => [Action.activate 0 (some (.grave .mine i)), .pass, .pass];
    let d := [orcustHarpHorror, orcustCymbalSkeleton];
    [see (s h [monsterReborn] d []) (k 0 none ++ [.choose (some (.deck 1 false))] ++ r 1),
      see (s h [monsterReborn] d []) (k 0 none ++ [.choose (some (.deck 1 false))] ++ r 0),
      see (s h [monsterReborn] d []) (r 1 ++ k 0 none ++ [.choose (some (.deck 1 false))]),
      see (s h [monsterReborn] d []) (k 0 none ++ [.choose (some (.deck 0 false))]),
      see (s h [monsterReborn] d [divineWrath]) ([.activateGrave 0 none, .activateSet 1 none [0], .pass, .pass] ++ r 0),
      see (s (h ++ h) [] (d ++ d) []) (k 0 none ++ [.choose (some (.deck 1 false)), .activateGrave 2 none]),
      see (s [orcustBrassBombard] [orcustBrassBombard, orcustHarpHorror] [] [])
        (k 0 none ++ [.choose (some (.hand 1 false))]),
      see (s [orcustBrassBombard] [orcustBrassBombard, orcustHarpHorror] [] [])
        (k 0 none ++ [.choose (some (.hand 0 false))]),
      see (s [orcustCymbalSkeleton, orcustCymbalSkeleton, orcustHarpHorror] [] [] []) (k 0 (some (.grave .mine 1))),
      see (s [orcustCymbalSkeleton, orcustCymbalSkeleton, orcustHarpHorror] [] [] []) (k 0 (some (.grave .mine 0)))] =
    [some [[], ["自奏圣乐·谐谑曲骷髅", "白骨"], ["自奏圣乐·嬉游曲恶魔"]], none, some [[], ["冰", "自奏圣乐·谐谑曲骷髅"], ["自奏圣乐·嬉游曲恶魔"]],
      none, some [[], ["冰"], ["自奏圣乐·嬉游曲恶魔"]], none, some [["自奏圣乐·卡农曲大炮"], ["自奏圣乐·嬉游曲恶魔"], ["自奏圣乐·卡农曲大炮"]], none,
      some [[], ["自奏圣乐·嬉游曲恶魔"], ["自奏圣乐·谐谑曲骷髅"]], none] := by decide +kernel

/-- 疾行机人 三目骰子（Speedroid Tri-Eyed Dice）· 调整·效果怪兽 · 密码 27660735

对方回合把墓地的这张卡除外，对方的下一次攻击无效。

导入不了，这里照着它的数值写：残局只有一个回合，用不到它的效果。 -/
def speedroidTriEyedDice : Card :=
  { name := "疾行机人 三目骰子",
    kind := .monster { level := 3, atk := 300, dfn := 1500, race := .machine, attr := .wind, tuner := true },
    series := ["Speedroid"] }

/-- 疾行机人 电电大公从手卡·墓地特殊召唤「疾行机人」调整：墓地的、手卡的疾行机人 三目骰子都可以，疾行机人 贝陀螺集合体不是调整，
另一只疾行机人 电电大公是同名卡，都不行，没有可以选的不能发动，同名卡 1 回合 1 次 -/
theorem puzzle665_speedroid_rules :
    let s := fun (g h : List Card) => State.setup { hand := h, grave := g }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.banished].map fun l => l.map (·.name);
    let k := fun x => [Action.activateGrave 0 none, .pass, .pass, .choose (some x)];
    let g := [speedroidDenDenDaikoDuke, speedroidTerrortop, speedroidTriEyedDice, speedroidDenDenDaikoDuke];
    [see (s g [speedroidTriEyedDice]) (k (.gy 1 false)), see (s g [speedroidTriEyedDice]) (k (.hand 0 false)),
      see (s g []) (k (.gy 0 false)), see (s g []) (k (.gy 2 false)), see (s [speedroidDenDenDaikoDuke] [])
        [.activateGrave 0 none],
      see (s g [speedroidTriEyedDice]) (k (.gy 1 false) ++ [.activateGrave 1 none])] =
    [some [["疾行机人 三目骰子"], ["疾行机人 三目骰子"], ["疾行机人 电电大公"]], some [[], ["疾行机人 三目骰子"], ["疾行机人 电电大公"]], none, none,
      none, none] := by decide +kernel

/-! ## 残局 666：神剑-凤凰剑

自己场上有巨斧袭击者（战士族，攻 1700），手卡有神剑-凤凰剑（战士族才能装备，攻击力上升 300；在墓地把自己墓地 2 只战士族怪兽除外，可以加入手卡），
墓地有 2 只冰和战士 戴·格雷法（都是战士族），盖放着雷破（丢弃 1 张手卡，破坏场上 1 张卡）；对手场上有冰霜腕龙（攻 2600），基本分 2000。

雷破丢弃神剑-凤凰剑，破坏冰霜腕龙；把 2 只战士族怪兽除外，神剑-凤凰剑回到手卡，给巨斧袭击者装备。 -/

def puzzle666 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster], hand := [divineSwordPhoenixBlade],
                grave := [hyo, warriorDaiGrepher, hyo], spellTraps := [raigekiBreak.toSet] }
    { lp, monsters := [frostosaurus.toMonster] }

theorem puzzle666_line :
    (puzzle666 2000).isLethal [.activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass,
      .activateGrave 3 none [0, 1], .pass, .pass, .activate 0 (some (.monster .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle666_wins : (puzzle666 2000).Wins := by win_search

theorem puzzle666_lp2001 : ¬ (puzzle666 2001).Wins := by no_win_search

/-- 神剑-凤凰剑从墓地加入手卡，除外的要是 2 只战士族怪兽：豌豆战士是植物族，不行，1 只也不够；1 回合可以用几次；战斗阶段不能发动，
被 D.D.乌鸦除外了的话代价不回来。装备只能给战士族怪兽（对手的也可以，机械族的大木人18 不行） -/
theorem puzzle666_rules :
    let s := fun (g h o : List Card) => State.setup
      { monsters := [axeRaider.toMonster, inpachi.toMonster], hand := h, grave := g,
        spellTraps := [raigekiBreak.toSet] }
      { monsters := [hyo.toMonster], hand := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.grave, t.me.banished].map fun l => l.map (·.name), [t.atksOf .mine, t.atksOf .opp]);
    let k := fun i ts => [Action.activateGrave i none ts, .pass, .pass];
    let g := [hyo, beanSoldier, divineSwordPhoenixBlade, hyo];
    let e := fun x => [Action.activate 0 (some x), .pass, .pass];
    [see (s g [] []) (k 2 [0, 2]), see (s g [] []) (k 2 [0, 1]), see (s g [] []) (k 2 [0]),
      see (s g [] []) (k 2 [0, 2] ++ e (.monster .mine 0)), see (s g [] []) (k 2 [0, 2] ++ e (.monster .mine 1)),
      see (s g [] []) (k 2 [0, 2] ++ e (.monster .opp 0)),
      see (s (hyo :: hyo :: g) [] [])
        (k 4 [0, 1] ++ [.activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass] ++ k 3 [0, 2]),
      see (s g [] [dDCrow]) [.activateGrave 2 none [0, 2], .activate 0 (some (.grave .mine 1)), .pass, .pass],
      see (s g [] []) ([.toBattle, .pass, .pass] ++ k 2 [0, 2])] =
    [some ([["神剑-凤凰剑"], ["豌豆战士"], ["冰", "冰"]], [[1700, 1600], [800]]), none, none, some ([[], ["豌豆战士"], ["冰",
      "冰"]], [[2000, 1600], [800]]), none, some ([[], ["豌豆战士"], ["冰", "冰"]], [[1700, 1600], [1100]]),
      some ([["神剑-凤凰剑"], ["豌豆战士", "雷破"], ["冰", "冰", "冰", "冰"]], [[1700, 1600], []]), some ([[], ["豌豆战士"], ["冰",
      "冰", "神剑-凤凰剑"]], [[1700, 1600], [800]]), none] := by decide +kernel

/-! ## 残局 667：蔷薇恋人

自己手卡有樱姬 塔利亚（8 星，植物族，攻 2800；自己场上每有 1 只植物族怪兽攻击力上升 100，别的植物族怪兽不会被效果破坏）、软糖豆人
（植物族，攻 1750）和槌击（攻击表示怪兽里攻击力最高的 1 只破坏），墓地有蔷薇恋人（把墓地的这张卡除外，从手卡把 1 只植物族怪兽特殊召唤，
那只怪兽这个回合不受对方的陷阱卡的效果影响）；对手场上有冰霜腕龙（攻 2600）和冰（攻 800），盖放着神圣防护罩 -反射镜力-，基本分 3950。

先用槌击破坏冰霜腕龙（樱姬 塔利亚在场的话，破坏的就是它），再用蔷薇恋人特殊召唤樱姬 塔利亚，召唤软糖豆人：神圣防护罩 -反射镜力- 影响不了
樱姬 塔利亚，也破坏不了软糖豆人。3000－800＋1750。 -/

def puzzle667 (lp : Nat) : State :=
  State.setup { hand := [talayaPrincessOfCherryBlossoms, jerryBeansMan, hammerShot], grave := [roseLover] }
    { lp, monsters := [frostosaurus.toMonster, hyo.toMonster], spellTraps := [mirrorForce.toSet] }

theorem puzzle667_line :
    (puzzle667 3950).isLethal [.activate 2 none, .pass, .pass, .activateGrave 0 none [], .pass, .pass,
      .choose (some (.hand 0 false)), .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0),
      .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle667_wins : (puzzle667 3950).Wins := by win_search

theorem puzzle667_lp3951 : ¬ (puzzle667 3951).Wins := by no_win_search

/-- **这个回合不受对方的陷阱卡的效果影响**（蔷薇恋人特殊召唤的怪兽）：对手的炸裂装甲、神圣防护罩 -反射镜力- 破坏不了它，魔法筒无效不了它的攻击，
自己的雷破照样破坏它；通常召唤的软糖豆人没有这个效果，被炸裂装甲破坏。只能特殊召唤植物族怪兽，手卡里没有的话不能发动。
结果是（自己的手卡和怪兽，双方的基本分） -/
theorem puzzle667_rules :
    let s := fun (h : List Card) (x : Card) => State.setup
      { hand := h, grave := [roseLover], spellTraps := [raigekiBreak.toSet] }
      { monsters := [hyo.toMonster], spellTraps := [x.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard)].map fun l => l.map (·.name), [t.me.lp, t.opp.lp]);
    let k := fun i => [Action.activateGrave 0 none, .pass, .pass, .choose (some (.hand i false))];
    let a := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateSet 0 none, .pass, .pass];
    let b := a ++ [.pass, .pass];
    let h := [mandragon, axeRaider, jerryBeansMan];
    [see (s h sakuretsuArmor) (k 0 ++ b), see (s h sakuretsuArmor) ([.summon 2 [], .pass, .pass] ++ a),
      see (s h mirrorForce) (k 0 ++ b), see (s h magicCylinder) (k 0 ++ b),
      see (s h sakuretsuArmor) (k 0 ++ [.activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass]),
      see (s h sakuretsuArmor) (k 1), see (s [axeRaider] sakuretsuArmor) [.activateGrave 0 none],
      see (s h sakuretsuArmor) (k 0 ++ [.summon 1 [], .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0),
        .pass, .activateSet 0 none, .pass, .pass])] =
    [some ([["巨斧袭击者", "软糖豆人"], ["曼陀林草龙"]], [8000, 6300]), some ([["曼陀林草龙", "巨斧袭击者"], []], [8000, 8000]),
      some ([["巨斧袭击者", "软糖豆人"], ["曼陀林草龙"]], [8000, 6300]), some ([["巨斧袭击者", "软糖豆人"], ["曼陀林草龙"]], [8000, 6300]),
      some ([["软糖豆人"], []], [8000, 8000]), none, none, some ([["巨斧袭击者"], ["曼陀林草龙"]], [8000, 8000])] := by decide +kernel

/-! ## 残局 668：熔岩炎湖畔的淑女

自己场上有熔岩双杀手（攻 2400）和熔岩炎树海的妖女（攻 300），墓地有熔岩炎湖畔的淑女（自己墓地有 3 种类以上的「熔岩」怪兽的场合，把这张卡和
1 只「熔岩」怪兽除外，可以破坏对方场上盖放的 1 张卡）、熔岩燃素人、熔岩炮手和灼热工的巨匠 火炎（把墓地的这张卡除外，自己场上的「熔岩」
怪兽的攻击力上升 400）；对手盖放着神圣防护罩 -反射镜力-，基本分 3500。

先把熔岩炎湖畔的淑女和另一只「熔岩」怪兽除外，破坏盖放的卡，再把灼热工的巨匠 火炎除外：2800＋700。 -/

def puzzle668 (lp : Nat) : State :=
  State.setup { monsters := [lavalDualSlasher.toMonster, lavalForestSprite.toMonster],
                grave := [lavalLakesideLady, lavalPhlogis, lavalCannon, kayennTheMasterMagmaBlacksmith] }
    { lp, spellTraps := [mirrorForce.toSet] }

theorem puzzle668_line :
    (puzzle668 3500).isLethal [.activateGrave 0 (some (.spellTrap .opp 0)) [0], .pass, .pass,
      .activateGrave 1 none [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle668_wins : (puzzle668 3500).Wins := by win_search

theorem puzzle668_lp3501 : ¬ (puzzle668 3501).Wins := by no_win_search

/-- 熔岩炎湖畔的淑女：墓地的「熔岩」怪兽（它自己也算）要有 3 种类，2 只熔岩燃素人只算 1 种；代价要是「熔岩」怪兽（灼热工的巨匠 火炎不行），
对象是对方场上盖放的卡，魔法陷阱卡、怪兽都可以，表侧表示的不行。灼热工的巨匠 火炎只上升「熔岩」怪兽，1 只也没有的话不能发动。
结果是（自己的墓地、除外的卡和对手的墓地，自己的攻击力） -/
theorem puzzle668_rules :
    let s := fun (m g : List Card) => State.setup
      { monsters := m.map (·.toMonster), grave := g, spellTraps := [raigekiBreak.toSet] }
      { monsters := [hyo.toMonster, { hyo.toMonster with pos := .faceDown }],
        spellTraps := [faceUp insectBarrier, mirrorForce.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.grave, t.me.banished, t.opp.grave].map fun l => l.map (·.name), t.atksOf .mine);
    let k := fun i t c => [Action.activateGrave i (some t) c, .pass, .pass];
    let g := [lavalLakesideLady, lavalPhlogis, lavalCannon, kayennTheMasterMagmaBlacksmith];
    let two := [lavalLakesideLady, lavalPhlogis, lavalPhlogis, kayennTheMasterMagmaBlacksmith];
    let f := [lavalBurner, axeRaider, lavalForestSprite];
    [see (s [] g) (k 0 (.spellTrap .opp 1) [0]), see (s [] g) (k 0 (.monster .opp 1) [1]),
      see (s [] g) (k 0 (.monster .opp 0) [0]), see (s [] g) (k 0 (.spellTrap .opp 0) [0]),
      see (s [] g) (k 0 (.spellTrap .mine 0) [0]), see (s [] g) (k 0 (.spellTrap .opp 1) [2]),
      see (s f two) (k 0 (.spellTrap .opp 1) [0]), see (s f g) [.activateGrave 3 none, .pass, .pass],
      see (s [axeRaider] g) [.activateGrave 3 none]] =
    [some ([["熔岩炮手", "灼热工的巨匠 火炎"], ["熔岩炎湖畔的淑女", "熔岩燃素人"], ["神圣防护罩 -反射镜力-"]], []), some ([["熔岩燃素人", "灼热工的巨匠 火炎"],
      ["熔岩炎湖畔的淑女", "熔岩炮手"], ["冰"]], []), none, none, none, none, none, some ([["熔岩炎湖畔的淑女", "熔岩燃素人", "熔岩炮手"],
      ["灼热工的巨匠 火炎"], []], [2500, 1700, 700]), none] := by decide +kernel

/-! ## 残局 669：纹章兽 阿伯康韦龙

自己场上有纹章兽 伯纳斯猎鹰（攻 1000），手卡有苏生纹章（自己墓地 1 只「纹章兽」怪兽特殊召唤），墓地有 2 只纹章兽 阿伯康韦龙
（攻 1800；把墓地的另一只同名怪兽除外，可以把自己墓地 1 只「纹章兽」怪兽加入手卡，同名卡 1 回合 1 次）和纹章兽 狮子（攻 2000）；
对手场上有冰（攻 800），基本分 4000。

苏生纹章特殊召唤纹章兽 狮子；纹章兽 阿伯康韦龙的效果以**它自己**为对象，加入手卡以后召唤：200＋2000＋1800。 -/

def puzzle669 (lp : Nat) : State :=
  State.setup { monsters := [heraldicBeastBernersFalcon.toMonster], hand := [heraldryReborn],
                grave := [heraldicBeastAberconway, heraldicBeastLeo, heraldicBeastAberconway] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle669_line :
    (puzzle669 4000).isLethal [.activate 0 (some (.grave .mine 1)), .pass, .pass,
      .activateGrave 0 (some (.grave .mine 1)) [0], .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle669_wins : (puzzle669 4000).Wins := by win_search

theorem puzzle669_lp4001 : ¬ (puzzle669 4001).Wins := by no_win_search

/-- 纹章兽 阿伯康韦龙：要除外**另一只**同名怪兽（狮子不行，没有的话不能发动），对象是「纹章兽」怪兽，也可以是它自己（冰不行），
同名卡 1 回合 1 次（有 4 只也只能用 1 次） -/
theorem puzzle669_rules :
    let s := fun (g : List Card) => State.setup { grave := g } { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let k := fun i t c => [Action.activateGrave i (some (.grave .mine t)) c, .pass, .pass];
    let a := heraldicBeastAberconway;
    let l := heraldicBeastLeo;
    [see (s [a, hyo, l, a]) (k 0 1 [2]), see (s [a, hyo, l, a]) (k 0 2 [2]), see (s [a, hyo, l, a]) (k 0 0 [2]),
      see (s [a, hyo, l, a]) (k 0 1 [1]), see (s [a, hyo, l]) (k 0 1 []), see (s [a, hyo, l]) (k 0 1 [1]),
      see (s [a, a, a, a, l]) (k 0 2 [0] ++ [.activateGrave 0 (some (.grave .mine 0)) [0]])] =
    [some [["纹章兽 狮子"], ["冰", "纹章兽 阿伯康韦龙"], ["纹章兽 阿伯康韦龙"]], some [["纹章兽 阿伯康韦龙"], ["冰", "纹章兽 狮子"], ["纹章兽 阿伯康韦龙"]],
      none, none, none, none, none] := by decide +kernel

/-- 妖怪筑巢的祠堂：自己场上没有怪兽才能发动，陷阱卡的效果和墓地的效果 1 回合只能用其中的 1 个（发动过一个的话，那只怪兽被黑洞破坏以后也不能
再用另一个，没有发动过的话可以）；墓地的效果在战斗阶段也能发动，特殊召唤的怪兽效果无效。劫火之长眠姬 幽鬼睡美人：丢弃 1 张手卡，除外的
4 星以上的不死族怪兽加入手卡（3 星的铠武者僵尸、战士族的巨斧袭击者不行，没有手卡也不行）。结果是（自己的手卡、怪兽、除外的卡，怪兽的效果有没有无效） -/
theorem puzzle669_zombie_rules :
    let s := fun (x : List Card) (g h b : List Card) => State.setup
      { hand := h, spellTraps := x.map (·.toSet), grave := g, banished := b, deck := [hyo, gernia] }
      { monsters := [hyo.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard), t.me.banished].map fun l => l.map (·.name),
        t.me.monsters.map (·.muted));
    let g := [hauntedShrine, zombino, axeRaider, gogogoGhost];
    let k := fun i t => [Action.activateGrave i (some (.grave .mine t)), .pass, .pass];
    let u := [Action.activateSet 0 (some (.grave .mine 1)), .pass, .pass];
    let d := [Action.activate 0 none, .pass, .pass];
    let w := ghostSleeperTheUnderworldPrincess;
    let t := fun i c => [Action.activateGrave 0 (some (.banished .mine i)) c, .pass, .pass];
    [see (s [] g [] []) (k 0 0), see (s [] g [] []) (k 0 1), see (s [] g [] []) ([.toBattle, .pass, .pass] ++ k 0 0),
      see (s [hauntedShrine] g [darkHole] []) u, see (s [] g [hyo] []) (.summon 0 [] :: .pass :: .pass :: k 0 0),
      see (s [hauntedShrine] g [darkHole] []) (u ++ d ++ k 0 1),
      see (s [hauntedShrine] g [darkHole] []) (k 0 0 ++ d ++ [.activateSet 0 (some (.grave .mine 1))]),
      see (s [hauntedShrine] g [darkHole] []) (d ++ k 0 0),
      see (s [] [w] [haniwa, hyo] [armoredZombie, zombino, axeRaider]) (t 1 [1]),
      see (s [] [w] [haniwa, hyo] [armoredZombie, zombino, axeRaider]) (t 0 [1]),
      see (s [] [w] [haniwa, hyo] [armoredZombie, zombino, axeRaider]) (t 2 [1]),
      see (s [] [w] [] [armoredZombie, zombino, axeRaider]) (t 1 [])] =
    [some ([[], ["僵尸男孩"], ["妖怪筑巢的祠堂"]], [true]), none, some ([[], ["僵尸男孩"], ["妖怪筑巢的祠堂"]], [true]),
      some ([["黑洞"], ["僵尸男孩"], []], [false]), none, none, none, some ([[], ["僵尸男孩"], ["妖怪筑巢的祠堂"]], [true]),
      some ([["埴轮", "僵尸男孩"], [], ["铠武者僵尸", "巨斧袭击者", "劫火之长眠姬 幽鬼睡美人"]], []), none, none, none] := by decide +kernel

/-! ## 残局 670：邪心英雄 凶灵尸魔

自己手卡有愚蠢的埋葬和邪心英雄 地狱小魔（攻 300），卡组有邪心英雄 凶灵尸魔（把墓地的这张卡除外，从手卡·卡组把别的 1 只「邪心英雄」怪兽
特殊召唤）和邪心英雄 恶刃魔（攻 2600，贯穿）；对手场上有守备表示的岩石巨兵（守 2000），基本分 900。

愚蠢的埋葬把邪心英雄 凶灵尸魔送去墓地，把它除外，从卡组特殊召唤邪心英雄 恶刃魔，召唤邪心英雄 地狱小魔：贯穿 600，再直接攻击 300。 -/

def puzzle670 (lp : Nat) : State :=
  State.setup { hand := [foolishBurial, evilHEROInfernalProdigy], deck := [evilHEROSinisterNecrom,
                  evilHEROMaliciousEdge] }
    { lp, monsters := [giantSoldierOfStone.toMonster .defense] }

theorem puzzle670_line :
    (puzzle670 900).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .activateGrave 0 none [], .pass, .pass, .choose (some (.deck 0 false)), .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle670_wins : (puzzle670 900).Wins := by win_search

theorem puzzle670_lp901 : ¬ (puzzle670 901).Wins := by no_win_search

/-- 邪心英雄 凶灵尸魔从手卡·卡组特殊召唤「邪心英雄」怪兽，不能是同名怪兽，命运英雄 魔性人不行，没有可以选的不能发动，同名卡 1 回合 1 次 -/
theorem puzzle670_rules :
    let s := fun (g h d : List Card) => State.setup { hand := h, grave := g, deck := d }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.banished].map fun l => l.map (·.name);
    let k := fun x => [Action.activateGrave 0 none, .pass, .pass, .choose (some x)];
    let n := evilHEROSinisterNecrom;
    let e := evilHEROMaliciousEdge;
    [see (s [n] [n, e, destinyHEROMalicious] [n, e]) (k (.hand 1 false)), see (s [n] [n, e] [n, e]) (k (.deck 1 false)),
      see (s [n] [n, e] [n, e]) (k (.hand 0 false)), see (s [n] [n, e] [n, e]) (k (.deck 0 false)),
      see (s [n] [n, e, destinyHEROMalicious] [n, e]) (k (.hand 2 false)), see (s [n] [n] [n]) [.activateGrave 0 none],
      see (s [n, n] [e] [e]) (k (.hand 0 false) ++ [.activateGrave 0 none])] =
    [some [["邪心英雄 凶灵尸魔", "命运英雄 魔性人"], ["邪心英雄 恶刃魔"], ["邪心英雄 凶灵尸魔"]], some [["邪心英雄 凶灵尸魔", "邪心英雄 恶刃魔"],
      ["邪心英雄 恶刃魔"], ["邪心英雄 凶灵尸魔"]], none, none, none, none, none] := by decide +kernel

/-- AD变更者以场上 1 只怪兽为对象，变更表示形式：攻击表示变成守备表示，守备表示、里侧表示变成攻击表示（反转的食人虫发动效果），双方的怪兽都可以，
没有次数限制；连锁重力解除先变了的话再变回来。结果是双方怪兽的表示形式 -/
theorem puzzle670_position_rules :
    let s := fun (x : Card) => State.setup
      { monsters := [axeRaider.toMonster .defense], grave := [aDChanger, aDChanger] }
      { monsters := [geminiElf.toMonster, giantSoldierOfStone.toMonster .defense, manEaterBug.toMonster .faceDown],
        spellTraps := [x.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.monsters, t.opp.monsters].map fun l => l.map (·.pos);
    let k := fun x => [Action.activateGrave 0 (some x), .pass, .pass];
    [see (s mirrorForce) (k (.monster .mine 0)), see (s mirrorForce) (k (.monster .opp 0)),
      see (s mirrorForce) (k (.monster .opp 1) ++ k (.monster .opp 1)),
      see (s mirrorForce) (k (.monster .opp 2) ++ [.trigger 0 (some (.monster .mine 0)), .pass, .pass]),
      see (s zeroGravity) [.activateGrave 0 (some (.monster .opp 0)), .activateSet 0 none, .pass, .pass]] =
    [some [[.attack], [.attack, .defense, .faceDown]], some [[.defense], [.defense, .defense, .faceDown]],
      some [[.defense], [.attack, .defense, .faceDown]], some [[], [.attack, .defense, .attack]],
      some [[.attack], [.attack, .attack, .faceDown]]] := by decide +kernel

/-- 龙辉巧-天棓三β（Drytron Beta Rastaban）· 效果怪兽 · 密码 33543890

不能通常召唤，用「龙辉巧」卡的效果才能特殊召唤；从手卡、场上把别的「龙辉巧」怪兽或者仪式怪兽解放，可以从手卡、墓地把自己特殊召唤。

导入不了，这里照着它的数值写：用到它的规则里没有别的可以解放的怪兽，用不到它的效果。 -/
def drytronBetaRastaban : Card :=
  { name := "龙辉巧-天棓三β",
    kind := .monster { level := 1, atk := 2000, dfn := 0, race := .machine, attr := .light, nomi := true },
    series := ["Drytron"] }

/-- 彼岸的恶鬼 格拉菲亚卡内（Graff, Malebranche of the Burning Abyss）· 效果怪兽 · 密码 20758643

自己场上有「彼岸」以外的怪兽的场合破坏；自己场上没有魔法·陷阱卡的场合可以从手卡特殊召唤，被送去墓地的场合可以从卡组把
别的 1 只「彼岸」怪兽特殊召唤，两个效果 1 回合只能用其中的 1 个。

导入不了，这里照着它的数值写：用到它的规则只在场上放它，不离场。 -/
def graffMalebrancheOfTheBurningAbyss : Card :=
  { name := "彼岸的恶鬼 格拉菲亚卡内",
    kind := .monster { level := 3, atk := 1000, dfn := 1500, race := .fiend, attr := .dark },
    series := ["Burning Abyss"] }

/-- 主要阶段从墓地发动的魔法·陷阱卡：核成兽的金刚核让自己场上的「核成」怪兽（那之后召唤的也算）这个回合不会被战斗·效果破坏，冰不行；
从卡组加入手卡的不能是同名卡。旅人之结彼岸让 1 只「彼岸」怪兽的攻击力·守备力上升 800，食光之龙辉巧让 1 只「龙辉巧」怪兽的攻击力上升 2000
（从手卡发动、这个回合送去墓地的不行）；苏生之蜂玉特殊召唤「蜂军」怪兽，或者让 1 只昆虫族怪兽不会被战斗·效果破坏（对象才有，刚送去墓地也可以），
墓地的效果同名卡 1 回合 1 次。结果是（自己的手卡和怪兽，攻击力、守备力和基本分） -/
theorem puzzle670_boost_rules :
    let s := fun (m g h : List Card) => State.setup
      { monsters := m.map (·.toMonster), hand := h, grave := g, spellTraps := [raigekiBreak.toSet],
        deck := [koakiMeiruOverload, diamondCoreOfKoakiMeiru, koakiMeiruShield, hyo] }
      { monsters := [frostosaurus.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.monsters.map (·.toCard)].map fun l => l.map (·.name),
        [t.atksOf .mine, t.defsOf .mine, [t.me.lp]]);
    let p2 := [Action.pass, .pass];
    let k := fun x => Action.activateGrave 0 x :: p2;
    let r := fun i => Action.activateSet 0 (some (.monster .mine i)) [0] :: p2;
    let f := fun i => [Action.toBattle] ++ p2 ++ [.attack i (some 0)] ++ p2 ++ p2;
    let d := diamondCoreOfKoakiMeiru;
    let w := [koakiMeiruWall];
    let b := battlewaspTwinbowTheAttacker;
    let g := graffMalebrancheOfTheBurningAbyss;
    [see (s w [] [d]) (.activate 0 none :: p2 ++ [.choose (some (.deck 2 false))]),
      see (s w [] [d]) (.activate 0 none :: p2 ++ [.choose (some (.deck 1 false))]),
      see (s w [d] [axeRaider]) (k none ++ r 0), see (s w [d] w) (k none ++ .summon 0 [] :: p2 ++ f 1),
      see (s [hyo] [d] w) (k none ++ r 0), see (s w [] [axeRaider]) (r 0),
      see (s [g, g] [theTerminusOfTheBurningAbyss] []) (k (some (.monster .mine 1))),
      see (s [axeRaider] [theTerminusOfTheBurningAbyss] []) (k (some (.monster .mine 0))),
      see (s [drytronBetaRastaban] [drytronEclipse] []) (k (some (.monster .mine 0))),
      see (s [drytronBetaRastaban] [drytronBetaRastaban] [drytronEclipse]) (.activate 0 (some (.grave .mine 0)) :: p2),
      see (s [drytronBetaRastaban] [drytronBetaRastaban] [drytronEclipse])
        (.activate 0 (some (.grave .mine 0)) :: p2 ++ k (some (.monster .mine 0))),
      see (s [b] [revivalSwarm, b] [axeRaider]) (k (some (.monster .mine 0)) ++ r 0),
      see (s [b] [b] [revivalSwarm, revivalSwarm])
        (.activate 0 (some (.grave .mine 0)) :: p2 ++ k (some (.monster .mine 1)) ++ f 1),
      see (s [b] [revivalSwarm, revivalSwarm] []) (k (some (.monster .mine 0)) ++ k (some (.monster .mine 0)))] =
    [some ([["核成兽的障壁"], ["核成墙人"]], [[1900], [1200], [8000]]), none, some ([[], ["核成墙人"]], [[1900], [1200],
      [8000]]), some ([[], ["核成墙人", "核成墙人"]], [[1900, 1900], [1200, 1200], [7300]]), some ([[], []], [[], [],
      [8000]]), some ([[], []], [[], [], [8000]]), some ([[], ["彼岸的恶鬼 格拉菲亚卡内", "彼岸的恶鬼 格拉菲亚卡内"]], [[1000, 1800],
      [1500, 2300], [8000]]), none, some ([[], ["龙辉巧-天棓三β"]], [[4000], [0], [8000]]), some ([["龙辉巧-天棓三β"],
      ["龙辉巧-天棓三β"]], [[2000], [0], [8000]]), none, some ([[], ["蜂军-连击之双弩蜂"]], [[1000], [500], [8000]]),
      some ([["苏生之蜂玉"], ["蜂军-连击之双弩蜂", "蜂军-连击之双弩蜂"]], [[1000, 1000], [500, 500], [6400]]), none] := by decide +kernel

/-- 魔救之奇石-狮子晶石（Adamancipator Crystal - Leonite）· 效果怪兽 · 密码 47897376

用「魔救」卡的效果特殊召唤的场合，可以把手卡、墓地的 1 张「魔救」卡放到卡组最上面；在墓地可以让 1 只炎属性的同调怪兽回到
额外卡组，把自己放到卡组最上面。

导入不了，这里照着它的数值写：用到它的规则只把它从卡组加入手卡。 -/
def adamancipatorCrystalLeonite : Card :=
  { name := "魔救之奇石-狮子晶石",
    kind := .monster { level := 4, atk := 0, dfn := 2200, race := .rock, attr := .fire },
    series := ["Adamancipator"] }

/-- **魔法陷阱卡的两个效果 1 回合各能使用 1 次**：魔救之合缘从手卡发动以后，还可以在墓地让 1 张手卡回到卡组最上面，把自己加入手卡，再从手卡发动不行；
从手卡的发动被魔法干扰阵无效了，这个回合也不能再发动，墓地的效果可以。英豪使者：基本分 500 以下，对象是「英豪」卡。魔女术的歪曲：从卡组把
5 星以上的魔法师族怪兽加入手卡，再丢弃 1 张手卡（4 星的不行）；它无效魔法干扰阵以后，刚送去墓地的那张不能发动，墓地里原来的那张可以。
结果是自己的手卡、墓地、卡组最上面、除外的卡 -/
theorem puzzle670_twice_rules :
    let s := fun (lp : Nat) (g h : List Card) (x : Card) => State.setup
      { lp, hand := h, grave := g, monsters := [witchcrafterEdel.toMonster],
        spellTraps := [witchcrafterDistortion.toSet, witchcrafterDistortion.toSet],
        deck := [adamancipatorCrystalLeonite, heroicChallengerSwordshield, darkMagician, axeRaider, witchcrafterHaine] }
      { hand := [maryokutai, haniwa], spellTraps := [x.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.grave, t.me.deck.take 1, t.me.banished].map fun l => l.map (·.name);
    let p2 := [Action.pass, .pass];
    let u := fun i d => Action.activate i none :: p2 ++ [.choose (some (.deck d false))];
    let k := fun i c => Action.activateGrave i none c :: p2;
    let e := heroicEnvoy;
    let a := adamancipatorMates;
    let w := witchcrafterDistortion;
    let n := [Action.activate 0 none, .activateSet 0 none [0], .pass, .pass];
    let c := [Action.activate 0 none, .activateSet 0 none [0], .activateSet 0 none, .pass, .pass,
      .choose (some (.deck 0 false))];
    let h := fun i t => Action.activateGrave i (some (.grave .mine t)) :: p2;
    [see (s 8000 [] [a, haniwa] mirrorForce) (u 0 0 ++ k 0 [0]),
      see (s 8000 [] [a, haniwa] mirrorForce) (u 0 0 ++ k 0 [1]),
      see (s 8000 [a, a] [haniwa] mirrorForce) (k 0 [0] ++ k 0 [0]),
      see (s 8000 [] [a, a] mirrorForce) (u 0 0 ++ [.activate 0 none]),
      see (s 8000 [] [a, a] magicJammer) (n ++ k 0 [0]),
      see (s 8000 [] [a, a] magicJammer) (n ++ [.activate 0 none]),
      see (s 500 [] [e, e] mirrorForce) (u 0 1 ++ h 0 0),
      see (s 500 [heroicChance] [e, e] mirrorForce) (u 0 1 ++ h 1 0),
      see (s 501 [heroicChance] [e, e] mirrorForce) (u 0 1 ++ h 1 0),
      see (s 500 [heroicChance, haniwa] [e, e] mirrorForce) (u 0 1 ++ h 2 1),
      see (s 500 [heroicChance] [e, e] magicJammer) (n ++ [.activate 0 none]),
      see (s 8000 [w] [] mirrorForce) (k 0 [] ++ [.choose (some (.deck 2 false)), .choose (some (.discard [0]))]),
      see (s 8000 [w] [] mirrorForce) (k 0 [] ++ [.choose (some (.deck 3 false))]),
      see (s 8000 [w] [a, a] magicJammer) c,
      see (s 8000 [w] [a, a] magicJammer)
        (c ++ k 0 [] ++ [.choose (some (.deck 1 false)), .choose (some (.discard [0]))]),
      see (s 8000 [] [a, a] magicJammer) (c ++ k 0 [])] =
    [some [["魔救之奇石-狮子晶石", "魔救之合缘"], [], ["埴轮"], []], some [["埴轮", "魔救之合缘"], [], ["魔救之奇石-狮子晶石"], []], none, none,
      some [["魔救之合缘"], [], ["魔救之合缘"], []], none, none, some [["英豪使者", "英豪挑战者 剑盾兵", "英豪机会"], [], ["魔救之奇石-狮子晶石"],
      ["英豪使者"]], none, none, none, some [[], ["黑魔术师"], ["魔救之奇石-狮子晶石"], ["魔女术的歪曲"]], none, some [["魔救之合缘",
      "魔救之奇石-狮子晶石"], ["魔女术的歪曲", "魔女术的歪曲", "魔救之合缘"], ["英豪挑战者 剑盾兵"], []], some [["魔救之奇石-狮子晶石", "黑魔术师"], ["魔女术的歪曲",
      "魔救之合缘", "魔救之合缘"], ["英豪挑战者 剑盾兵"], ["魔女术的歪曲"]], none] := by decide +kernel

/-- 双三角龙（Twin Triangle Dragon）· 连接·效果怪兽 · 密码 66015185

连接召唤成功时支付 500 基本分，把墓地的 5 星以上的怪兽特殊召唤到所连接区。

导入不了（所连接区的特殊召唤）；这里只从墓地把它特殊召唤，不是连接召唤，用不到它的效果。 -/
def twinTriangleDragon : Card :=
  { name := "双三角龙",
    kind := .monster { level := 0, atk := 1200, dfn := 0, race := .dragon, attr := .dark,
                       extra := some (.link [.bottom, .right] 2 false {}) } }

/-- 海晶少女 海马（Marincess Sea Horse）· 效果怪兽 · 密码 36492575

可以从手卡特殊召唤到「海晶少女」连接怪兽所连接区；把送去墓地的回合以外的这张卡从墓地除外，从手卡把 1 只水属性怪兽特殊召唤到
所连接区。

导入不了，这里照着它的数值写：用到它的规则里没有连接怪兽。 -/
def marincessSeaHorse : Card :=
  { name := "海晶少女 海马",
    kind := .monster { level := 3, atk := 1400, dfn := 1000, race := .cyberse, attr := .water },
    series := ["Marincess"] }

/-- 海晶少女波动（Marincess Wave）· 通常陷阱 · 密码 52945066

自己场上有「海晶少女」连接怪兽的场合，以对方场上 1 只表侧表示怪兽为对象才能发动。那只怪兽的效果无效。

导入不了，这里只写它是一张「海晶少女」陷阱卡：用到它的规则只把它从墓地加入手卡，不发动它。 -/
def marincessWave : Card :=
  { name := "海晶少女波动", kind := .trap .normal .free .nothing, series := ["Marincess"] }

/-- 堕天使 杰胡提：召唤成功的场合从卡组把别的「堕天使」怪兽守备表示特殊召唤，那之后不能特殊召唤天使族以外的怪兽；墓地的效果要自己场上有天使族·暗属性
的融合怪兽（无之毕竟），对象是「堕天使」卡或者「禁忌的」速攻魔法卡。海晶少女 紫红拟花鮨从手卡特殊召唤别的「海晶少女」怪兽，在墓地把「海晶少女」魔法·
陷阱卡加入手卡，刚送去墓地的不行。休眠龙：把墓地的龙族·暗属性的连接怪兽特殊召唤，要正规召唤过的，自己场上不能有连接怪兽；召唤成功的场合把墓地
4 星以下的龙族怪兽加入手卡 -/
theorem puzzle670_summon_rules :
    let s := fun (m g h : List Card) (d : List Card) => State.setup
      { monsters := m.map (·.toMonster), hand := h, grave := g, deck := d, spellTraps := [raigekiBreak.toSet] }
      { monsters := [axeRaider.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.hand, t.me.grave].map fun l => l.map (·.name), t.me.monsters.map fun m => (m.name, m.pos));
    let p2 := [Action.pass, .pass];
    let k := fun i t => Action.activateGrave i t :: p2;
    let n := [Action.summon 0 [], .trigger 0 none] ++ p2;
    let j := darklordDjehuty;
    let q := marincessPascalus;
    let y := hibernationDragon;
    let v := { twinTriangleDragon with proper := true };
    [see (s [] [hyo] [j, monsterReborn] [j, darklordUkoback]) (n ++ [.choose (some (.deck 1 true))]),
      see (s [] [hyo] [j, monsterReborn] [j, darklordUkoback])
        (n ++ [.choose (some (.deck 1 true)), .activate 0 (some (.grave .mine 0))]),
      see (s [allvainTheEssenceOfVanity] [j, forbiddenChalice] [] []) (k 0 (some (.grave .mine 0))),
      see (s [allvainTheEssenceOfVanity] [j, darklordUkoback] [] []) (k 0 (some (.grave .mine 0))),
      see (s [allvainTheEssenceOfVanity] [j, hyo] [] []) (k 0 (some (.grave .mine 0))),
      see (s [darklordUkoback] [j, forbiddenChalice] [] []) (k 0 (some (.grave .mine 0))),
      see (s [] [] [q, q, marincessSeaHorse] []) (n ++ [.choose (some (.hand 1 true))]),
      see (s [] [] [q, q, marincessSeaHorse] []) (n ++ [.choose (some (.hand 0 true))]),
      see (s [] [q, marincessWave, marincessSeaHorse] [] []) (k 0 (some (.grave .mine 0))),
      see (s [] [q, marincessWave, marincessSeaHorse] [] []) (k 0 (some (.grave .mine 1))),
      see (s [] [marincessWave] [foolishBurial] [q])
        (.activate 0 none :: p2 ++ .choose (some (.deck 0 false)) :: k 1 (some (.grave .mine 0))),
      see (s [] [y, v] [] []) (k 0 (some (.grave .mine 0 (.col 2)))),
      see (s [] [y, twinTriangleDragon] [] []) (k 0 (some (.grave .mine 0 (.col 2)))),
      see (s [trafficGhost] [y, v] [] []) (k 0 (some (.grave .mine 0 (.col 2)))),
      see (s [] [galaxySerpent, y] [y] []) (.summon 0 [] :: .trigger 0 (some (.grave .mine 0)) :: p2)] =
    [some ([["死者苏生"], ["冰"]], [("堕天使 杰胡提", .attack), ("堕天使 乌科巴克", .defense)]), none, some ([["禁忌的圣杯"], []],
      [("无之毕竟", .attack)]), some ([["堕天使 乌科巴克"], []], [("无之毕竟", .attack)]), none, none, some ([["海晶少女 紫红拟花鮨"],
      []], [("海晶少女 紫红拟花鮨", .attack), ("海晶少女 海马", .defense)]), none, some ([["海晶少女波动"], ["海晶少女 海马"]], []), none,
      none, some ([[], []], [("双三角龙", .attack)]), none, none,
      some ([["银河海蛇"], ["休眠龙"]], [("休眠龙", .attack)])] := by decide +kernel

/-- 幻影骑士团 脆铠甲：把墓地的这张卡除外，手卡 1 张「幻影骑士团」卡送去墓地，抽 1 张（冰不行），同名卡 1 回合 1 次；自己场上的「幻影骑士团」怪兽被破坏的场合
从手卡特殊召唤（巨斧袭击者被破坏不行），两个效果 1 回合可以各用 1 次 -/
theorem puzzle670_phantom_rules :
    let s := fun (m g h : List Card) => State.setup
      { monsters := m.map (·.toMonster), hand := h, grave := g, deck := [ookazi, hyo],
        spellTraps := [raigekiBreak.toSet] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.grave, t.me.monsters.map (·.toCard)].map fun l => l.map (·.name);
    let k := fun i c => [Action.activateGrave i none c, .pass, .pass];
    let r := [Action.activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass, .trigger 0 none, .pass, .pass];
    let a := thePhantomKnightsOfFragileArmor;
    let b := thePhantomKnightsOfSilentBoots;
    [see (s [] [a] [hyo, b]) (k 0 [1]), see (s [] [a] [hyo, b]) (k 0 [0]),
      see (s [] [a, a] [b, b]) (k 0 [0] ++ [.activateGrave 0 none [0]]),
      see (s [b] [] [hyo, a]) r, see (s [axeRaider] [] [hyo, a]) r,
      see (s [b] [a] [hyo, a, b]) (r ++ k 0 [0])] =
    [some [["冰", "昼夜的大火灾"], ["幻影骑士团 无声靴"], []], none, none, some [[], ["冰", "幻影骑士团 无声靴", "雷破"], ["幻影骑士团 脆铠甲"]],
      none, some [["昼夜的大火灾"], ["冰", "幻影骑士团 无声靴", "雷破", "幻影骑士团 无声靴"], ["幻影骑士团 脆铠甲"]]] := by decide +kernel

/-! ## 残局 671：真红眼看破、七星宝刀

自己手卡有真红眼看破（从手卡·卡组把 1 只「真红眼」怪兽送去墓地，从卡组把真红眼看破以外的 1 张「真红眼」魔法·陷阱卡加入手卡）、死者苏生和
七星宝刀（从手卡·场上把 1 只 7 星怪兽除外，抽 2 张），卡组有真红眼之魂、昼夜的大火灾（给与对方 800 伤害）、真红眼黑龙（7 星，攻 2400）和
火球（给与对方 500 伤害）；对手场上有冰（攻 800），基本分 2900。

把卡组的真红眼黑龙送去墓地作代价，真红眼之魂加入手卡，死者苏生把真红眼黑龙特殊召唤，破坏冰（1600）；主要阶段 2 再把它除外，抽到的正好是
昼夜的大火灾和火球。 -/

def puzzle671 (lp : Nat) : State :=
  State.setup { hand := [redEyesInsight, monsterReborn, sacredSwordOfSevenStars],
                deck := [redEyesSpirit, ookazi, redEyesBlackDragon, hinotama] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle671_line :
    (puzzle671 2900).isLethal [.activate 0 none [11], .pass, .pass, .choose (some (.deck 0 false)),
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .toMain2, .activate 0 none [0], .pass, .pass, .activate 1 none, .pass, .pass,
      .activate 1 none, .pass, .pass] = true := by decide +kernel

theorem puzzle671_wins : (puzzle671 2900).Wins := by win_search

theorem puzzle671_lp2901 : ¬ (puzzle671 2901).Wins := by no_win_search

/-- **代价从手卡·卡组里选**（真红眼看破）：手卡的、卡组的「真红眼」怪兽都可以，冰、陷阱卡真红眼之魂不行，只能选 1 只；卡组里除了同名卡以外没有「真红眼」
魔法·陷阱卡的话不能发动；1 回合只能发动 1 张。结果是（自己的手卡、墓地、卡组） -/
theorem puzzle671_rules :
    let s := fun (h d : List Card) => State.setup { hand := h, deck := d }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.grave, t.me.deck].map fun l => l.map (·.name);
    let k := fun c => [Action.activate 0 none c, .pass, .pass];
    let p := fun i => [Action.choose (some (.deck i false))];
    let d := [hyo, redEyesBlackDragon, redEyesSpirit, redEyesDarknessDragon];
    [see (s [redEyesInsight, hyo, redEyesBlackDragon] d) (k [6] ++ p 2),
      see (s [redEyesInsight, hyo] d) (k [7] ++ p 1), see (s [redEyesInsight, hyo] d) (k [15] ++ p 2),
      see (s [redEyesInsight, hyo] d) (k [3]), see (s [redEyesInsight, hyo] d) (k [2]),
      see (s [redEyesInsight, hyo] d) (k [11]), see (s [redEyesInsight, hyo] d) (k [7, 15]),
      see (s [redEyesInsight, hyo] [redEyesBlackDragon, redEyesInsight]) (k [3]),
      see (s [redEyesInsight, redEyesInsight] (d ++ [redEyesSpirit])) (k [7] ++ p 1 ++ k [7])] =
    [some [["冰", "真红眼之魂"], ["真红眼黑龙", "真红眼看破"], ["冰", "真红眼黑龙", "真红眼暗龙"]], some [["冰", "真红眼之魂"], ["真红眼黑龙",
      "真红眼看破"], ["冰", "真红眼暗龙"]], some [["冰", "真红眼之魂"], ["真红眼暗龙", "真红眼看破"], ["冰", "真红眼黑龙"]], none, none, none,
      none, none, none] := by decide +kernel

/-- **代价从手卡·场上里选**：七星宝刀把 7 星怪兽除外，手卡的、场上的都可以，里侧表示的、8 星的不行，卡组只有 1 张卡的话不能发动，1 回合只能发动 1 张；
九字切咒符是 9 星怪兽，怒怒怒抽卡是「怒怒怒」怪兽，都是送去墓地。结果是（自己的手卡、怪兽、墓地、除外的卡） -/
theorem puzzle671_draw_rules :
    let s := fun (h : List Card) (m : List Monster) (d : List Card) => State.setup
      { hand := h, monsters := m, deck := d } { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let k := fun c => [Action.activate 0 none c, .pass, .pass];
    let d := [hyo, haniwa, keyMace, clownZombie];
    let w := sacredSwordOfSevenStars;
    [see (s [w, redEyesBlackDragon] [] d) (k [2]),
      see (s [w] [axeRaider.toMonster, darkMagician.toMonster] d) (k [4]),
      see (s [w] [darkMagician.toMonster .faceDown] d) (k [0]), see (s [w, blueEyesWhiteDragon] [] d) (k [2]),
      see (s [w, darkMagician] [] [hyo]) (k [2]),
      see (s [w, w, darkMagician, redEyesBlackDragon] [] d) (k [6] ++ k [2]),
      see (s [kujiKiriCurse, redEyesDarknessDragon] [] d) (k [2]), see (s [kujiKiriCurse, darkMagician] [] d) (k [2]),
      see (s [dodododraw, hyo] [dododoBot.toMonster] d) (k [0]),
      see (s [dodododraw, hyo] [dododoBot.toMonster] d) (k [2]),
      see (s [dodododraw, dododoBot] [] d) (k [2])] =
    [some [["冰", "埴轮"], [], ["七星宝刀"], ["真红眼黑龙"]], some [["冰", "埴轮"], ["巨斧袭击者"], ["七星宝刀"], ["黑魔术师"]], none, none,
      none, none, some [["冰", "埴轮"], [], ["真红眼暗龙", "九字切咒符"], []], none, some [["冰", "冰", "埴轮"], [], ["怒怒怒机器人",
      "怒怒怒抽卡"], []], none, some [["冰", "埴轮"], [], ["怒怒怒机器人", "怒怒怒抽卡"], []]] := by decide +kernel

/-! ## 残局 672：自奏圣乐的主音

自己场上有巨斧袭击者（攻 1700），手卡有自奏圣乐的主音（从手卡·场上把 1 只「自奏圣乐」怪兽或者「星遗物」怪兽送去墓地，抽 2 张）和
自奏圣乐·嬉游曲恶魔（攻 1700；把墓地的这张卡除外，从卡组把 1 只「自奏圣乐」怪兽特殊召唤），卡组有火球（给与对方 500 伤害）、双生精灵（攻 1900）、
自奏圣乐·卡农曲大炮和自奏圣乐·谐谑曲骷髅；对手场上有冰（攻 800），基本分 4500。

作代价的自奏圣乐·嬉游曲恶魔在墓地还能用；抽到的火球给与 500 伤害，双生精灵召唤，三只怪兽一起攻击。 -/

def puzzle672 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster], hand := [orcustratedReturn, orcustHarpHorror],
                deck := [hinotama, geminiElf, orcustBrassBombard, orcustCymbalSkeleton] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle672_line :
    (puzzle672 4500).isLethal [.activate 0 none [2], .pass, .pass, .activate 0 none, .pass, .pass,
      .activateGrave 0 none [], .pass, .pass, .choose (some (.deck 1 false)), .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass,
      .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle672_wins : (puzzle672 4500).Wins := by win_search

theorem puzzle672_lp4501 : ¬ (puzzle672 4501).Wins := by no_win_search

/-- 星遗物-『星盾』（World Legacy - "World Shield"）· 效果怪兽 · 密码 55787576

不受额外卡组特殊召唤的怪兽发动的效果影响；和它同一列的自己的「星遗物」卡不会成为对方的效果的对象；等等。

导入不了（同一列），这里照着它的数值写：用到它的规则只把它从手卡送去墓地。 -/
def worldLegacyWorldShield : Card :=
  { name := "星遗物-『星盾』",
    kind := .monster { level := 6, atk := 0, dfn := 3000, race := .machine, attr := .dark },
    series := ["World Legacy"] }


/-- 自奏圣乐的主音：「自奏圣乐」怪兽、「星遗物」怪兽都可以（巨斧袭击者、另一张自奏圣乐的主音不行），场上的要表侧表示，1 回合只能发动 1 张 -/
theorem puzzle672_rules :
    let s := fun (h : List Card) (m : List Monster) => State.setup
      { hand := h, monsters := m, deck := [hyo, haniwa, keyMace, clownZombie] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let k := fun c => [Action.activate 0 none c, .pass, .pass];
    let w := orcustratedReturn;
    [see (s [w, axeRaider, orcustHarpHorror] []) (k [6]), see (s [w, axeRaider, orcustHarpHorror] []) (k [2]),
      see (s [w] [axeRaider.toMonster, orcustCymbalSkeleton.toMonster .defense]) (k [4]),
      see (s [w] [orcustCymbalSkeleton.toMonster .faceDown]) (k [0]), see (s [w, w] []) (k [2]),
      see (s [w, worldLegacyWorldShield] []) (k [2]),
      see (s [w, w, orcustHarpHorror, orcustBrassBombard] []) (k [6] ++ k [2])] =
    [some [["巨斧袭击者", "冰", "埴轮"], [], ["自奏圣乐·嬉游曲恶魔", "自奏圣乐的主音"]], none, some [["冰", "埴轮"], ["巨斧袭击者"],
      ["自奏圣乐·谐谑曲骷髅", "自奏圣乐的主音"]], none, none, some [["冰", "埴轮"], [], ["星遗物-『星盾』", "自奏圣乐的主音"]],
      none] := by decide +kernel

/-! ## 残局 673：胡萝卜人

自己手卡有曼陀林草龙（5 星，植物族，攻 2500）、软糖豆人（攻 1750）和死者苏生，墓地有胡萝卜人（攻 1900；从手卡·场上把胡萝卜人以外的 1 只植物族怪兽
送去墓地，从墓地特殊召唤）；对手场上有冰（攻 800），基本分 5350。

召唤软糖豆人，手卡的曼陀林草龙送去墓地作胡萝卜人的代价，再用死者苏生把它特殊召唤。 -/

def puzzle673 (lp : Nat) : State :=
  State.setup { hand := [mandragon, jerryBeansMan, monsterReborn], grave := [worldCarrotweightChampion] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle673_line :
    (puzzle673 5350).isLethal [.summon 1 [], .pass, .pass, .rise true 0 none [2], .pass, .pass,
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle673_wins : (puzzle673 5350).Wins := by win_search

theorem puzzle673_lp5351 : ¬ (puzzle673 5351).Wins := by no_win_search

/-- 胡萝卜人的代价是手卡、场上表侧表示的植物族怪兽，胡萝卜人自己不行；自己场上有 5 只怪兽的话，只能把场上的怪兽送去墓地，空出来的格子放它；
同名卡 1 回合 1 次。结果是（自己的手卡、怪兽、墓地） -/
theorem puzzle673_rules :
    let s := fun (m : List Monster) (h g : List Card) => State.setup { monsters := m, hand := h, grave := g }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let k := fun i c => [Action.rise true i none c, .pass, .pass];
    let w := worldCarrotweightChampion;
    let f := [axeRaider, hyo, haniwa, keyMace, beanSoldier].map (·.toMonster);
    [see (s [beanSoldier.toMonster] [] [haniwa, w]) (k 1 [0]), see (s [] [axeRaider, mandragon] [w]) (k 0 [6]),
      see (s [] [axeRaider, mandragon] [w]) (k 0 [2]), see (s [beanSoldier.toMonster .faceDown] [] [w]) (k 0 [0]),
      see (s [w.toMonster] [w] [w]) (k 0 [0]), see (s [w.toMonster] [w] [w]) (k 0 [2]),
      see (s f [mandragon] [w]) (k 0 [16]), see (s f [mandragon] [w]) (k 0 [2]),
      see (s [] [mandragon, beanSoldier] [w, w]) (k 0 [2] ++ k 0 [2])] =
    [some [[], ["胡萝卜人"], ["埴轮", "豌豆战士"]], some [["巨斧袭击者"], ["胡萝卜人"], ["曼陀林草龙"]], none, none, none, none,
      some [["曼陀林草龙"], ["巨斧袭击者", "冰", "埴轮", "心钥妖精", "胡萝卜人"], ["豌豆战士"]], none, none] := by decide +kernel

/-- 复仇死者·归来者（Vendread Revenants）· 效果怪兽 · 密码 31772684

被对方破坏送去墓地的场合可以把自己特殊召唤（离场的场合除外）；用场上的它仪式召唤的「复仇死者」怪兽得到效果。

导入不了（作为仪式素材给别的怪兽效果），这里照着它的数值写：用到它的规则里它没有被破坏，也不仪式召唤。 -/
def vendreadRevenants : Card :=
  { name := "复仇死者·归来者",
    kind := .monster { level := 4, atk := 1800, dfn := 200, race := .zombie, attr := .dark },
    series := ["Vendread"] }

/-- 复仇死者的突击：手卡、场上表侧表示的不死族怪兽送去墓地，从卡组只能特殊召唤「复仇死者」怪兽（铠武者僵尸不行，没有的话不能发动）；场上有 5 只怪兽的话
代价要用场上的；1 回合只能发动 1 张 -/
theorem puzzle673_vendread_rules :
    let s := fun (m : List Monster) (h d : List Card) => State.setup { monsters := m, hand := h, deck := d }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave].map fun l => l.map (·.name);
    let k := fun c => [Action.activate 0 none c, .pass, .pass];
    let p := fun i => [Action.choose (some (.deck i false))];
    let w := vendreadCharge;
    let d := [hyo, vendreadRevenants, armoredZombie];
    let f := [axeRaider, hyo, haniwa, keyMace, clownZombie].map (·.toMonster);
    [see (s [] [w, armoredZombie] d) (k [2] ++ p 1), see (s [] [w, armoredZombie] d) (k [2] ++ p 2),
      see (s [clownZombie.toMonster] [w] d) (k [0] ++ p 1), see (s [clownZombie.toMonster .faceDown] [w] d) (k [0]),
      see (s [axeRaider.toMonster] [w] d) (k [0]), see (s f [w, armoredZombie] d) (k [16] ++ p 1),
      see (s f [w, armoredZombie] d) (k [2]), see (s [] [w, armoredZombie] [hyo, armoredZombie]) (k [2]),
      see (s [] [w, w, armoredZombie, clownZombie] (vendreadRevenants :: d)) (k [6] ++ p 0 ++ k [2])] =
    [some [[], ["复仇死者·归来者"], ["铠武者僵尸", "复仇死者的突击"]], none, some [[], ["复仇死者·归来者"], ["杀人小丑僵尸", "复仇死者的突击"]], none,
      none, some [["铠武者僵尸"], ["巨斧袭击者", "冰", "埴轮", "心钥妖精", "复仇死者·归来者"], ["杀人小丑僵尸", "复仇死者的突击"]],
      none, none, none] := by decide +kernel

/-- 月光苍猫（Lunalight Blue Cat）· 效果怪兽 · 密码 11439455

特殊召唤成功的场合可以让别的 1 只「月光」怪兽的攻击力变成原本的 2 倍；在场上被破坏的场合可以从卡组把 1 只「月光」怪兽特殊召唤。

导入不了（在场上被破坏的场合从卡组特殊召唤），这里照着它的数值写：用到它的规则里它没有被特殊召唤，也没有被破坏。 -/
def lunalightBlueCat : Card :=
  { name := "月光苍猫",
    kind := .monster { level := 4, atk := 1600, dfn := 1200, race := .beastWarrior, attr := .dark },
    series := ["Lunalight"] }

/-- 月光轮回舞踊（Lunalight Reincarnation Dance）· 通常陷阱 · 密码 11193246

自己场上的怪兽被破坏的场合，把最多 2 只「月光」怪兽从卡组加入手卡；1 回合只能发动 1 张。

导入不了（最多 2 只），这里只写卡名和种类：用到它的规则只把它从卡组加入手卡。 -/
def lunalightReincarnationDance : Card :=
  { name := "月光轮回舞踊", kind := .trap .normal .free .nothing, series := ["Lunalight"] }

/-- 月光黄鼬：先让自己场上 1 张别的「月光」卡回到手卡，再从手卡·墓地特殊召唤（场上有 5 只怪兽也可以），离场的场合除外；对象是里侧表示的怪兽、别的怪兽、
月光黄鼬自己都不行；同名卡 1 回合 1 次。被效果送去墓地的场合把「月光」魔法·陷阱卡加入手卡。结果是（自己的手卡、怪兽、墓地、除外的卡） -/
theorem puzzle673_marten_rules :
    let s := fun (m : List Monster) (h g : List Card) => State.setup
      { monsters := m, hand := h, grave := g, deck := [hyo, lunalightYellowMarten, lunalightReincarnationDance] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let k := fun g i => [Action.rise g 0 (some (.monster .mine i)) [], .pass, .pass];
    let w := lunalightYellowMarten;
    let c := lunalightBlueCat;
    let f := [axeRaider, hyo, haniwa, keyMace, c].map (·.toMonster);
    [see (s [axeRaider.toMonster, c.toMonster] [w] []) (k false 1),
      see (s [axeRaider.toMonster, c.toMonster] [w] []) (k false 0),
      see (s [c.toMonster .faceDown] [w] []) (k false 0), see (s [w.toMonster] [w] []) (k false 0),
      see (s f [] [w]) (k true 4), see (s [c.toMonster] [darkHole] [w]) (k true 0 ++ [.activate 0 none, .pass, .pass]),
      see (s [c.toMonster, c.toMonster] [w] [w]) (k false 1 ++ k true 0),
      see (s [] [foolishBurial] []) [.activate 0 none, .pass, .pass, .choose (some (.deck 1 false)),
        .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false))]] =
    [some [["月光苍猫"], ["巨斧袭击者", "月光黄鼬"], [], []], none, none, none, some [["月光苍猫"], ["巨斧袭击者", "冰", "埴轮", "心钥妖精",
      "月光黄鼬"], [], []], some [["月光苍猫"], [], ["黑洞"], ["月光黄鼬"]], none, some [["月光轮回舞踊"], [], ["月光黄鼬", "愚蠢的埋葬"],
      []]] := by decide +kernel

/-! ## 残局 674：杀炎星-牛逵

自己场上有两张炎舞-「玉衡」（自己场上的兽战士族怪兽的攻击力上升 100），手卡有机炎星-吴郊狼（攻 2000；自己场上有「炎舞」魔法·陷阱卡存在，没有怪兽或者
只有「炎星」怪兽的场合，可以从手卡特殊召唤）和巨斧袭击者（攻 1700），墓地有杀炎星-牛逵（攻 1700；从手卡·场上把合计 2 张「炎星」「炎舞」卡送去墓地，
从墓地特殊召唤）；对手场上有冰（攻 800），基本分 4600。

机炎星-吴郊狼特殊召唤之后，两张炎舞-「玉衡」只剩下增加攻击力的用处，送去墓地换杀炎星-牛逵。 -/

def puzzle674 (lp : Nat) : State :=
  State.setup { hand := [brotherhoodOfTheFireFistCoyote, axeRaider], grave := [brotherhoodOfTheFireFistBuffalo],
                spellTraps := [faceUp fireFormationGyokkou, faceUp fireFormationGyokkou] }
    { lp, monsters := [hyo.toMonster] }

theorem puzzle674_line :
    (puzzle674 4600).isLethal [.proc 0 false [], .pass, .pass, .summon 0 [], .pass, .pass,
      .rise true 0 none [1, 5], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle674_wins : (puzzle674 4600).Wins := by win_search

theorem puzzle674_lp4601 : ¬ (puzzle674 4601).Wins := by no_win_search

/-- **代价合计 2 张，怪兽、魔法陷阱卡都可以**（杀炎星-牛逵）：场上的 1 只加 1 张、手卡的 2 张、手卡加场上都可以，盖放的炎舞-「玉衡」、冰不行，1 张、3 张、
同一张选两次也不行；自己场上有 5 只怪兽的话至少要用 1 只场上的怪兽；同名卡 1 回合 1 次。结果是（自己的手卡、怪兽、魔法陷阱卡、墓地） -/
theorem puzzle674_rules :
    let s := fun (m : List Monster) (t : List SetCard) (h g : List Card) => State.setup
      { monsters := m, spellTraps := t, hand := h, grave := g } { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.spellTraps.map (·.card), t.me.grave].map fun l => l.map (·.name);
    let k := fun c => [Action.rise true 0 none c, .pass, .pass];
    let w := brotherhoodOfTheFireFistBuffalo;
    let c := brotherhoodOfTheFireFistCoyote;
    let y := fireFormationGyokkou;
    let f := [axeRaider, hyo, haniwa, keyMace].map (·.toMonster);
    [see (s [c.toMonster] [faceUp y] [] [w]) (k [0, 1]), see (s [c.toMonster] [y.toSet] [] [w]) (k [0, 1]),
      see (s [] [] [c, hyo, ultimateFireFormationSinto] [w]) (k [2, 10]), see (s [] [] [c, hyo, y] [w]) (k [2]),
      see (s [] [] [c, hyo, y] [w]) (k [2, 6]), see (s [] [] [c, hyo, y] [w]) (k [2, 2]),
      see (s [c.toMonster] [] [c, y, y] [w]) (k [0, 2, 6]), see (s (f ++ [c.toMonster]) [faceUp y] [] [w]) (k [1, 16]),
      see (s (f ++ [hyo.toMonster]) [faceUp y] [c] [w]) (k [1, 2]),
      see (s [] [] [c, c, y, y] [w, w]) (k [2, 6] ++ k [2, 6])] =
    [some [[], ["杀炎星-牛逵"], [], ["机炎星-吴郊狼", "炎舞-「玉衡」"]], none, some [["冰"], ["杀炎星-牛逵"], [], ["机炎星-吴郊狼",
      "极炎舞-「辰斗」"]], none, none, none, none, some [[], ["巨斧袭击者", "冰", "埴轮", "心钥妖精", "杀炎星-牛逵"], [], ["机炎星-吴郊狼",
      "炎舞-「玉衡」"]], none, none] := by decide +kernel

/-! ## 残局 675：DD 拉弥亚

自己场上有岩石巨兵（3 星）、冰（3 星）和地狱门的契约书（从卡组把 1 只「DD」怪兽加入手卡），卡组有 DD 拉弥亚（1 星调整，攻 100；从手卡·场上把
这张卡以外的 1 张「DD」卡或者「契约书」卡送去墓地，从手卡·墓地特殊召唤，离场的场合除外），额外卡组有 DDD 疾风王 亚历山大（7 星，攻 2500）；
对手场上有巨斧袭击者（攻 1700），基本分 900。

DD 拉弥亚加入手卡，召唤，三只怪兽同调召唤 DDD 疾风王 亚历山大；墓地的 DD 拉弥亚用地狱门的契约书作代价特殊召唤，补上最后的 100。 -/

def puzzle675 (lp : Nat) : State :=
  State.setup { monsters := [giantSoldierOfStone.toMonster, hyo.toMonster],
                spellTraps := [faceUp darkContractWithTheGate],
                deck := [dDLamia], extra := [dDDGustKingAlexander] }
    { lp, monsters := [axeRaider.toMonster] }

theorem puzzle675_line :
    (puzzle675 900).isLethal [.activateField 0 0 none [], .pass, .pass, .choose (some (.deck 0 false)),
      .summon 0 [], .pass, .pass, .extraSummon 0 [0, 1, 2] false, .pass, .pass, .rise true 2 none [1], .pass,
      .pass, .pass, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle675_wins : (puzzle675 900).Wins := by win_search

theorem puzzle675_lp901 : ¬ (puzzle675 901).Wins := by no_win_search

/-- DD 拉弥亚从手卡、墓地都可以发动，代价是手卡、场上表侧表示的「DD」卡或者「契约书」卡：盖放的女武神的契约书、另一只 DD 拉弥亚、巨斧袭击者不行；
这样特殊召唤的被破坏的话除外；同名卡 1 回合 1 次。结果是（自己的手卡、怪兽、墓地、除外的卡） -/
theorem puzzle675_rules :
    let s := fun (m : List Monster) (t : List SetCard) (h g : List Card) => State.setup
      { monsters := m, spellTraps := t, hand := h, grave := g } { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me.hand, t.me.monsters.map (·.toCard), t.me.grave, t.me.banished].map fun l => l.map (·.name);
    let k := fun g c => [Action.rise g 0 none c, .pass, .pass];
    let w := dDLamia;
    let c := darkContractWithTheGate;
    [see (s [] [] [w, hyo, c] []) (k false [6]), see (s [] [faceUp c] [w] []) (k false [1]),
      see (s [] [darkContractWithTheWitch.toSet] [w] []) (k false [1]), see (s [] [] [w, w] []) (k false [2]),
      see (s [dDDGustKingAlexander.toMonster] [] [] [w]) (k true [0]),
      see (s [axeRaider.toMonster] [] [w] []) (k false [0]),
      see (s [] [] [w, c, darkHole] []) (k false [2] ++ [.activate 0 none, .pass, .pass]),
      see (s [] [] [w, c, c] [w]) (k false [2] ++ k true [2])] =
    [some [["冰"], ["DD 拉弥亚"], ["地狱门的契约书"], []], some [[], ["DD 拉弥亚"], ["地狱门的契约书"], []], none, none, some [[],
      ["DD 拉弥亚"], ["DDD 疾风王 亚历山大"], []], none, some [[], [], ["地狱门的契约书", "黑洞"], ["DD 拉弥亚"]], none] := by decide +kernel

end YuGiOh.Puzzles
