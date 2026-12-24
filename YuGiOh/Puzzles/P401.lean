import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 401～425

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 401：电子界白帽客

自己场上有 X-剑士 安娜佩瑞拉（攻 1800）和精灵剑士（攻 1400），都是战士族，手卡是电子界白帽客（攻 1800；自己场上有 2 只以上同种族的
怪兽存在的场合可以从手卡特殊召唤，1 回合只能有 1 次；作为连接素材送去墓地的场合，可以让对方场上的全部怪兽的攻击力直到回合结束时
下降 1000），额外卡组是 LAN喙嘴龙（LINK-2，攻 1200）。对手场上有恶魔召唤（攻 2500），基本分 1500。

特殊召唤白帽客，和精灵剑士一起连接召唤 LAN喙嘴龙，恶魔召唤变成 1500：(1800 − 1500) + 1200 = 1500。 -/

def puzzle401 (lp : Nat) : State :=
  State.setup { monsters := [xSaberAnuPiranha.toMonster, celticGuardian.toMonster], hand := [cyberseWhiteHat],
                extra := [lANphorhynchus] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle401_line :
    (puzzle401 1500).isLethal [.proc 0 false [], .pass, .pass, .extraSummon 0 [1, 2] false (.emz false),
      .trigger 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle401_wins : (puzzle401 1500).Wins := by win_search

theorem puzzle401_lp1501 : ¬ (puzzle401 1501).Wins := by no_win_search

/-- 里侧表示的怪兽不算「同种族」，种族不同的怪兽不行。2 只白帽客作为素材的话下降 2000，里侧表示的怪兽不变；对方场上没有表侧表示的
怪兽的话不能发动。作为同调素材的话不诱发 -/
theorem puzzle401_rules :
    (let s := fun ms om => State.setup { monsters := ms, hand := [cyberseWhiteHat],
                                         extra := [lANphorhynchus, scrapArchfiend] } { monsters := om };
      let hats := [cyberseWhiteHat.toMonster, cyberseWhiteHat.toMonster, waterSpirit.toMonster];
      ((s [celticGuardian.toMonster, xSaberAnuPiranha.toMonster] []).run [.proc 0 false []]).isSome = true ∧
      ((s [celticGuardian.toMonster, xSaberAnuPiranha.toMonster .faceDown] []).run [.proc 0 false []]).isSome = false ∧
      ((s [celticGuardian.toMonster, babyDragon.toMonster] []).run [.proc 0 false []]).isSome = false ∧
      ((s hats [summonedSkull.toMonster, summonedSkull.toMonster .faceDown]).run
        [.extraSummon 0 [0, 1] false (.emz false), .trigger 0 none, .trigger 0 none, .pass, .pass]).map
        (·.atksOf .opp) = some [500, 2500] ∧
      ((s hats [summonedSkull.toMonster .faceDown]).run
        [.extraSummon 0 [0, 1] false (.emz false), .trigger 0 none]).isSome = false ∧
      ((s hats [summonedSkull.toMonster]).run [.extraSummon 1 [0, 2] false, .trigger 0 none]).isSome = false) := by
  decide +kernel

/-! ## 残局 402：骷髅骑士

自己场上有骷髅骑士（3 星，攻 1000；把这张卡解放对恶魔族怪兽上级召唤的场合，从卡组把 1 只「骷髅骑士」特殊召唤），手卡是恶魔召唤
（6 星，恶魔族，攻 2500），卡组里还有 1 只骷髅骑士。对手场上什么也没有，基本分 3500。

解放骷髅骑士召唤恶魔召唤：2500 + 1000 = 3500。 -/

def puzzle402 (lp : Nat) : State :=
  State.setup { monsters := [skullKnight2.toMonster], hand := [summonedSkull], deck := [skullKnight2] } { lp }

theorem puzzle402_line :
    (puzzle402 3500).isLethal [.summon 0 [0], .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle402_wins : (puzzle402 3500).Wins := by win_search

theorem puzzle402_lp3501 : ¬ (puzzle402 3501).Wins := by no_win_search

/-- 拉长石龙不是恶魔族，不诱发；盖放恶魔召唤、召唤被神之宣告无效的话也不诱发。侵入魔鬼的呼唤者要「侵入魔鬼」怪兽才诱发。必发：不能不
发动 -/
theorem puzzle402_rules :
    (let s := fun m h st => State.setup { monsters := [m], hand := [h], deck := [skullKnight2, steelswarmCaller] }
        { spellTraps := st };
      let t := Action.trigger 0 none;
      ((s skullKnight2.toMonster summonedSkull []).run [.summon 0 [0], t, .pass, .pass,
        .choose (some (.deck 0 true))]).map (·.atksOf .mine) = some [2500, 1000] ∧
      ((s skullKnight2.toMonster summonedSkull []).run [.summon 0 [0], .pass]).isSome = false ∧
      ((s skullKnight2.toMonster labradoriteDragon []).run [.summon 0 [0], t]).isSome = false ∧
      ((s skullKnight2.toMonster summonedSkull []).run [.set 0 [0], t]).isSome = false ∧
      ((s skullKnight2.toMonster summonedSkull [solemnJudgment.toSet]).run [.summon 0 [0], .activateSet 0 none, .pass,
        .pass, t]).isSome = false ∧
      ((s steelswarmCaller.toMonster summonedSkull []).run [.summon 0 [0], t]).isSome = false) := by
  decide +kernel

/-! ## 残局 403：念力王牌机师

自己场上有念力王牌机师（2 星，攻 1000；怪兽区域的这张卡被解放的场合，可以把场上 1 张卡破坏）和精灵剑士（攻 1400），手卡是恶魔召唤
（6 星，攻 2500）。对手场上有青眼白龙（攻 3000），基本分 3900。

解放念力王牌机师召唤恶魔召唤，破坏青眼白龙：2500 + 1400 = 3900。 -/

def puzzle403 (lp : Nat) : State :=
  State.setup { monsters := [psychicAce.toMonster, celticGuardian.toMonster], hand := [summonedSkull] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle403_line :
    (puzzle403 3900).isLethal [.summon 0 [0], .trigger 0 (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle403_wins : (puzzle403 3900).Wins := by win_search

theorem puzzle403_lp3901 : ¬ (puzzle403 3901).Wins := by no_win_search

/-- 为盖放而解放、作为加农炮兵的代价解放（500 伤害之后再发动）也诱发；可以破坏盖放的卡，也可以不发动。作为同调素材、被黑洞破坏的话不是
被解放，不诱发。进化虫·圣诱蛇：卡组里没有「进化龙」怪兽的话不能发动 -/
theorem puzzle403_rules :
    (let s := fun ms h => State.setup
        { monsters := ms, hand := [h], deck := [evoltileWestlo], extra := [magicalAndroid] }
        { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := [mirrorForce.toSet] };
      let f := fun s : State => (s.atksOf .opp, (s.player .opp).spellTraps.length, (s.player .opp).lp);
      let mirror := Action.trigger 0 (some (.spellTrap .opp 0));
      ((s [psychicAce.toMonster] summonedSkull).run [.set 0 [0], mirror, .pass, .pass]).map f =
        some ([3000], 0, 8000) ∧
      ((s [psychicAce.toMonster] summonedSkull).run [.summon 0 [0], .pass, .pass, .pass, .toBattle]).map f =
        some ([3000], 1, 8000) ∧
      ((s [psychicAce.toMonster, cannonSoldier.toMonster] summonedSkull).run [.ignite 1 [0] none, .pass, .pass,
        .trigger 0 (some (.monster .opp 0)), .pass, .pass]).map f = some ([], 1, 7500) ∧
      ((s [psychicAce.toMonster, tuneWarrior.toMonster] summonedSkull).run [.extraSummon 0 [0, 1] false,
        mirror]).isSome = false ∧
      ((s [psychicAce.toMonster] darkHole).run [.activate 0 none, .pass, .pass, mirror]).isSome = false ∧
      ((s [evoltileNajasho.toMonster] summonedSkull).run [.summon 0 [0], .trigger 0 none]).isSome = false) := by
  decide +kernel

/-! ## 残局 404：正义盟军 核灭虫和吸血鬼杀手

自己场上有正义盟军 核灭虫（攻 1200；和光属性怪兽战斗的伤害步骤开始时，那只怪兽破坏）、吸血鬼杀手（攻 1600；对暗属性怪兽也一样）和
暗黑骑士 盖亚（攻 2300）。对手场上有电子龙（光属性，攻 2100）和恶魔召唤（暗属性，攻 2500），基本分 2300。

核灭虫攻击电子龙，吸血鬼杀手攻击恶魔召唤：两只都在伤害步骤开始时被破坏，没有伤害计算。盖亚直接攻击，2300。 -/

def puzzle404 (lp : Nat) : State :=
  State.setup { monsters := [allyOfJusticeCoreDestroyer.toMonster, vampireHunter.toMonster,
                             gaiaTheFierceKnight.toMonster] }
    { lp, monsters := [cyberDragon.toMonster, summonedSkull.toMonster] }

theorem puzzle404_line :
    (puzzle404 2300).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .trigger 0 none, .pass,
      .pass, .attack 1 (some 0), .pass, .pass, .trigger 0 none, .pass, .pass, .attack 2 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle404_wins : (puzzle404 2300).Wins := by win_search

theorem puzzle404_lp2301 : ¬ (puzzle404 2301).Wins := by no_win_search

/-- 核灭虫攻击暗属性的恶魔召唤的话不诱发，照常战斗。被光属性怪兽攻击的时候也诱发，攻击的青眼白龙被破坏。里侧表示的光属性怪兽
（光辉深渊，守 1800）不算：伤害步骤开始时还没有翻开 -/
theorem puzzle404_rules :
    let s := fun m o => State.setup { monsters := m } { monsters := o };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, (s.player .mine).lp, (s.player .opp).lp);
    let a := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass];
    ((s [allyOfJusticeCoreDestroyer.toMonster] [summonedSkull.toMonster]).run (a ++ [.trigger 0 none])).isSome =
      false ∧
    ((s [allyOfJusticeCoreDestroyer.toMonster] [summonedSkull.toMonster]).run (a ++ [.pass, .pass])).map f =
      some ([], [2500], 6700, 8000) ∧
    ((s [blueEyesWhiteDragon.toMonster] [allyOfJusticeCoreDestroyer.toMonster]).run
      (a ++ [.trigger 0 none, .pass, .pass])).map f = some ([], [1200], 8000, 8000) ∧
    ((s [allyOfJusticeCoreDestroyer.toMonster] [shiningAbyss.toMonster .faceDown]).run
      (a ++ [.trigger 0 none])).isSome = false ∧
    ((s [allyOfJusticeCoreDestroyer.toMonster] [shiningAbyss.toMonster .faceDown]).run (a ++ [.pass, .pass])).map f =
      some ([1200], [1600], 7400, 8000) := by
  decide +kernel

/-! ## 残局 405：正义盟军 灾亡虫

自己场上有科技属 喷气猎鹰（3 星调整；作为同调素材送去墓地的场合，给与对方 500 伤害）、同调融合者（2 星）和血腥魔兽人（攻 1900），
额外卡组是魔力人造人（5 星，攻 2400）和正义盟军 灾亡虫（5 星，攻 2200；和暗属性以外的表侧表示怪兽战斗的伤害步骤开始时，那只怪兽
破坏）。对手场上有青眼白龙（攻 3000），基本分 2400。

同调召唤灾亡虫（500），灾亡虫攻击青眼白龙，把它破坏，血腥魔兽人直接攻击：500 + 1900 = 2400。 -/

def puzzle405 (lp : Nat) : State :=
  State.setup { monsters := [tGJetFalcon.toMonster, synchroFusionist.toMonster, vorseRaider.toMonster],
                extra := [magicalAndroid, allyOfJusticeCatastor] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster] }

theorem puzzle405_line :
    (puzzle405 2400).isLethal [.extraSummon 1 [0, 1] false, .trigger 0 none, .pass, .pass, .pass, .toBattle, .pass,
      .pass, .attack 1 (some 0), .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle405_wins : (puzzle405 2400).Wins := by win_search

theorem puzzle405_lp2401 : ¬ (puzzle405 2401).Wins := by no_win_search

/-- 暗属性的恶魔召唤不会被破坏，照常战斗。被攻击的时候也诱发。守备表示的也可以，里侧表示的不行（光辉深渊翻开，守 1800，被战斗破坏） -/
theorem puzzle405_rules :
    let s := fun m o => State.setup { monsters := m } { monsters := o };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, (s.player .mine).lp, (s.player .opp).lp);
    let a := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass];
    ((s [allyOfJusticeCatastor.toMonster] [summonedSkull.toMonster]).run (a ++ [.pass, .pass])).map f =
      some ([], [2500], 7700, 8000) ∧
    ((s [blueEyesWhiteDragon.toMonster] [allyOfJusticeCatastor.toMonster]).run
      (a ++ [.trigger 0 none, .pass, .pass])).map f = some ([], [2200], 8000, 8000) ∧
    ((s [allyOfJusticeCatastor.toMonster] [blueEyesWhiteDragon.toMonster .defense]).run
      (a ++ [.trigger 0 none, .pass, .pass])).map f = some ([2200], [], 8000, 8000) ∧
    ((s [allyOfJusticeCatastor.toMonster] [shiningAbyss.toMonster .faceDown]).run
      (a ++ [.trigger 0 none])).isSome = false ∧
    ((s [allyOfJusticeCatastor.toMonster] [shiningAbyss.toMonster .faceDown]).run (a ++ [.pass, .pass])).map f =
      some ([2200], [], 8000, 8000) := by
  decide +kernel

/-! ## 残局 406：黑羽-空风之精

自己场上有黑羽-空风之精（攻 600；和守备力在这张卡的攻击力以下的表侧表示怪兽战斗的场合，伤害步骤开始时那只怪兽破坏）和血腥魔兽人
（攻 1900），手卡有突进（攻击力上升 700）。对手场上有恶魔召唤（攻 2500 / 守 1200），基本分 1900。

突进给空风之精：攻击力 1300，不低于恶魔召唤的守备力 1200。空风之精攻击恶魔召唤，把它破坏，血腥魔兽人直接攻击。 -/

def puzzle406 (lp : Nat) : State :=
  State.setup { monsters := [blackwingJinTheRainShadow.toMonster, vorseRaider.toMonster], hand := [rushRecklessly] }
    { lp, monsters := [summonedSkull.toMonster] }

theorem puzzle406_line :
    (puzzle406 1900).isLethal [.activate 0 (some (.monster .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .trigger 0 none, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle406_wins : (puzzle406 1900).Wins := by win_search

theorem puzzle406_lp1901 : ¬ (puzzle406 1901).Wins := by no_win_search

/-- 不用突进的话守备力 1200 比 600 高，不诱发。守备表示的怪兽也看守备力。攻击宣言时发动突进也来得及。被守备力 0 的幻壳龙（攻 2000）
攻击的时候也诱发 -/
theorem puzzle406_rules :
    let s := fun h m o => State.setup { monsters := m, hand := h } { monsters := o };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, (s.player .mine).lp, (s.player .opp).lp);
    let a := [Action.toBattle, .pass, .pass, .attack 0 (some 0)];
    let jin := blackwingJinTheRainShadow.toMonster;
    ((s [] [jin] [summonedSkull.toMonster]).run (a ++ [.pass, .pass, .trigger 0 none])).isSome = false ∧
    ((s [] [jin] [summonedSkull.toMonster]).run (a ++ [.pass, .pass, .pass, .pass])).map f =
      some ([], [2500], 6100, 8000) ∧
    ((s [] [jin] [mysteryShellDragon.toMonster .defense]).run
      (a ++ [.pass, .pass, .trigger 0 none, .pass, .pass])).map f = some ([600], [], 8000, 8000) ∧
    ((s [rushRecklessly] [jin] [summonedSkull.toMonster]).run (a ++ [.activate 0 (some (.monster .mine 0)), .pass,
      .pass, .trigger 0 none, .pass, .pass])).map f = some ([1300], [], 8000, 8000) ∧
    ((s [] [mysteryShellDragon.toMonster] [jin]).run (a ++ [.pass, .pass, .trigger 0 none, .pass, .pass])).map f =
      some ([], [600], 8000, 8000) := by
  decide +kernel

/-! ## 残局 407：剃刀蜥蜴

自己场上有剃刀蜥蜴（攻 1500；自己场上有这张卡以外的爬虫类族怪兽存在，这张卡攻击里侧守备表示的怪兽的场合，不翻开，不进行伤害计算，把
它破坏）和外星人士兵（爬虫类族，攻 1900），手卡是恶魔召唤（6 星，攻 2500）。对手场上有里侧守备表示的棉花糖（不会被战斗破坏），基本分
1900。

不要为恶魔召唤解放外星人士兵：剃刀蜥蜴攻击棉花糖，把它破坏，外星人士兵直接攻击。 -/

def puzzle407 (lp : Nat) : State :=
  State.setup { monsters := [razorLizard.toMonster, alienShocktrooper.toMonster], hand := [summonedSkull] }
    { lp, monsters := [marshmallon.toMonster .faceDown] }

theorem puzzle407_line :
    (puzzle407 1900).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .trigger 0 none, .pass,
      .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle407_wins : (puzzle407 1900).Wins := by win_search

theorem puzzle407_lp1901 : ¬ (puzzle407 1901).Wins := by no_win_search

/-- 没有别的爬虫类族怪兽，或者别的爬虫类族怪兽是里侧表示的话不诱发。表侧守备表示的怪兽不行。棉花糖没有翻开，它的效果不诱发 -/
theorem puzzle407_rules :
    let s := fun m o => State.setup { monsters := m } { monsters := o };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, (s.player .mine).lp, (s.player .opp).lp);
    let a := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass];
    let z := razorLizard.toMonster;
    ((s [z, alienShocktrooper.toMonster] [marshmallon.toMonster .faceDown]).run
      (a ++ [.trigger 0 none, .pass, .pass])).map f = some ([1500, 1900], [], 8000, 8000) ∧
    ((s [z, vorseRaider.toMonster] [marshmallon.toMonster .faceDown]).run (a ++ [.trigger 0 none])).isSome = false ∧
    ((s [z, alienShocktrooper.toMonster .faceDown] [marshmallon.toMonster .faceDown]).run
      (a ++ [.trigger 0 none])).isSome = false ∧
    ((s [z, alienShocktrooper.toMonster] [marshmallon.toMonster .defense]).run
      (a ++ [.trigger 0 none])).isSome = false := by
  decide +kernel

/-! ## 残局 408：电气金毛鼹和棉花糖

自己基本分只有 1000，场上有电气金毛鼹（攻 0；战斗阶段可以攻击 2 次，攻击里侧守备表示的怪兽的场合，可以不翻开，不进行伤害计算，把它
破坏）和血腥魔兽人（攻 1900）。对手场上有里侧守备表示的棉花糖（不会被战斗破坏，里侧表示被攻击的场合给与攻击的玩家 1000 伤害）和
光辉深渊，基本分 1900。

用血腥魔兽人攻击棉花糖的话自己会输。电气金毛鼹攻击 2 次，把两只都破坏，血腥魔兽人直接攻击。 -/

def puzzle408 (lp : Nat) : State :=
  State.setup { lp := 1000, monsters := [wattmole.toMonster, vorseRaider.toMonster] }
    { lp, monsters := [marshmallon.toMonster .faceDown, shiningAbyss.toMonster .faceDown] }

theorem puzzle408_line :
    (puzzle408 1900).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .trigger 0 none, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .trigger 0 none, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by
  decide +kernel

theorem puzzle408_wins : (puzzle408 1900).Wins := by win_search

theorem puzzle408_lp1901 : ¬ (puzzle408 1901).Wins := by no_win_search

/-- 电气金毛鼹可以不发动：棉花糖翻开，伤害计算后诱发，加上战斗的 500 一共受到 1500 伤害。血腥魔兽人攻击里侧表示的棉花糖：棉花糖不会
被战斗破坏，受到 1000 伤害；攻击表侧守备表示的棉花糖没有伤害。谜之剑士 LV2 的效果必发。谜之剑士 LV4 不能通常召唤，可以盖放 -/
theorem puzzle408_rules :
    let s := fun m o => State.setup { monsters := m } { monsters := o };
    let h := State.setup { hand := [mysticSwordsmanLV4] } {};
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, [(s.player .mine).lp, (s.player .opp).lp]);
    let a := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass];
    let m := marshmallon.toMonster .faceDown;
    ((s [wattmole.toMonster] [m]).run (a ++ [.pass, .pass, .pass, .pass, .pass, .trigger 0 none, .pass,
      .pass])).map f = some ([0], [300], [6500, 8000]) ∧
    ((s [vorseRaider.toMonster] [m]).run (a ++ [.pass, .pass, .trigger 0 none, .pass, .pass])).map f =
      some ([1900], [300], [7000, 8000]) ∧
    ((s [vorseRaider.toMonster] [marshmallon.toMonster .defense]).run (a ++ [.pass, .pass])).map f =
      some ([1900], [300], [8000, 8000]) ∧
    ((s [mysticSwordsmanLV2.toMonster] [m]).run (a ++ [.pass])).isSome = false ∧
    ((s [mysticSwordsmanLV2.toMonster] [m]).run (a ++ [.trigger 0 none, .pass, .pass])).map f =
      some ([900], [], [8000, 8000]) ∧
    ((s [mysticSwordsmanLV4.toMonster] [m]).run (a ++ [.trigger 0 none, .pass, .pass])).map f =
      some ([1900], [], [8000, 8000]) ∧
    (h.run [.summon 0 []]).isSome = false ∧
    (h.run [.set 0 []]).map (fun s => s.me.monsters.map Monster.pos) = some [.faceDown] := by
  decide +kernel

/-! ## 残局 409：异次元的女战士

自己场上有异次元的女战士（攻 1500；和对方怪兽战斗的伤害计算后，可以把那只怪兽和这张卡除外）和血腥魔兽人（攻 1900）。对手场上有杀人番茄
（攻 1400；被战斗破坏送去墓地时，可以从卡组把 1 只攻击力 1500 以下的暗属性怪兽特殊召唤），卡组里还有 1 只，基本分 2000。

女战士攻击番茄，伤害计算后把两只都除外：番茄没有被战斗破坏，效果不诱发。血腥魔兽人直接攻击：100 + 1900 = 2000。 -/

def puzzle409 (lp : Nat) : State :=
  State.setup { monsters := [dDWarriorLady.toMonster, vorseRaider.toMonster] }
    { lp, monsters := [mysticTomato.toMonster], deck := [mysticTomato] }

theorem puzzle409_line :
    (puzzle409 2000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle409_wins : (puzzle409 2000).Wins := by win_search

theorem puzzle409_lp2001 : ¬ (puzzle409 2001).Wins := by no_win_search

/-- 不发动的话番茄被战斗破坏，它的效果诱发。被青眼白龙打败的话也把两只都除外，自己受到 1500 伤害；异次元的战士的效果必发；超念导体
比蒙巨兽（攻 2400）和异次元的女战士一样。直接攻击不诱发 -/
theorem puzzle409_rules :
    let s := fun m o d => State.setup { monsters := m } { monsters := o, deck := d };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, [(s.player .mine).lp, (s.player .opp).lp,
      (s.player .mine).banished.length, (s.player .opp).banished.length]);
    let a := fun t => [Action.toBattle, .pass, .pass, .attack 0 t, .pass, .pass, .pass, .pass];
    let b := blueEyesWhiteDragon.toMonster;
    ((s [dDWarriorLady.toMonster] [mysticTomato.toMonster] [mysticTomato]).run (a (some 0) ++ [.pass, .pass,
      .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))])).map f =
      some ([1500], [1400], [8000, 7900, 0, 0]) ∧
    ((s [dDWarriorLady.toMonster] [b] []).run (a (some 0) ++ [.trigger 0 none, .pass, .pass])).map f =
      some ([], [], [6500, 8000, 1, 1]) ∧
    ((s [dDWarrior.toMonster] [b] []).run (a (some 0) ++ [.pass])).isSome = false ∧
    ((s [dDWarrior.toMonster] [b] []).run (a (some 0) ++ [.trigger 0 none, .pass, .pass])).map f =
      some ([], [], [6200, 8000, 1, 1]) ∧
    ((s [hTSPsyhemuth.toMonster] [b] []).run (a (some 0) ++ [.trigger 0 none, .pass, .pass])).map f =
      some ([], [], [7400, 8000, 1, 1]) ∧
    ((s [dDWarriorLady.toMonster] [] []).run (a none ++ [.trigger 0 none])).isSome = false ∧
    ((s [dDWarriorLady.toMonster] [] []).run (a none)).map f = some ([1500], [], [8000, 6500, 0, 0]) := by
  decide +kernel

/-! ## 残局 410：D.D.暗杀者

自己基本分只有 1400，场上有 D.D.暗杀者（攻 1700；被和对方怪兽的战斗破坏的场合，伤害计算后把那只怪兽和这张卡除外）、异次元的女战士（攻
1500）和血腥魔兽人（攻 1900）。对手场上有青眼白龙（攻 3000）和杀人番茄（攻 1400），卡组里还有 1 只番茄，基本分 2000。

D.D.暗杀者攻击青眼白龙（受到 1300 伤害），女战士攻击番茄，血腥魔兽人直接攻击。反过来的话，女战士攻击青眼白龙会受到 1500 伤害。 -/

def puzzle410 (lp : Nat) : State :=
  State.setup { lp := 1400, monsters := [dDAssailant.toMonster, dDWarriorLady.toMonster, vorseRaider.toMonster] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, mysticTomato.toMonster], deck := [mysticTomato] }

theorem puzzle410_line :
    (puzzle410 2000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle410_wins : (puzzle410 2000).Wins := by win_search

theorem puzzle410_lp2001 : ¬ (puzzle410 2001).Wins := by no_win_search

/-- 没有被战斗破坏的话不诱发：攻击番茄的时候番茄照常被破坏。攻击力相同、两只都被战斗破坏的话诱发，两只都除外。守备表示的 D.D.暗杀者
（守 1600）被攻击也一样 -/
theorem puzzle410_rules :
    let s := fun m o => State.setup { monsters := m } { monsters := o };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, [(s.player .mine).lp, (s.player .opp).lp,
      (s.player .mine).banished.length, (s.player .opp).banished.length]);
    let a := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    ((s [dDAssailant.toMonster] [celticGuardian.toMonster]).run (a ++ [.trigger 0 none])).isSome = false ∧
    ((s [dDAssailant.toMonster] [celticGuardian.toMonster]).run a).map f = some ([1700], [], [8000, 7700, 0, 0]) ∧
    ((s [dDAssailant.toMonster] [kabazauls.toMonster]).run (a ++ [.trigger 0 none, .pass, .pass])).map f =
      some ([], [], [8000, 8000, 1, 1]) ∧
    ((s [blueEyesWhiteDragon.toMonster] [dDAssailant.toMonster .defense]).run
      (a ++ [.trigger 0 none, .pass, .pass])).map f = some ([], [], [8000, 8000, 1, 1]) := by
  decide +kernel

/-! ## 残局 411：圣导骑士 伊什扎克

自己场上有精灵剑士（攻 1400）和血腥魔兽人（攻 1900），手卡是恶魔召唤（6 星，攻 2500）和圣导骑士 伊什扎克（6 星，攻 2300；战斗破坏
怪兽的场合，伤害计算后把那只怪兽除外）。对手场上有巨大老鼠（攻 1400；被战斗破坏送去墓地时，可以从卡组把 1 只攻击力 1500 以下的地属性
怪兽特殊召唤），卡组里还有 1 只，基本分 2800。

解放精灵剑士召唤攻击力低一点的伊什扎克：它攻击巨大老鼠，把老鼠除外，老鼠的效果不诱发。血腥魔兽人直接攻击：900 + 1900 = 2800。 -/

def puzzle411 (lp : Nat) : State :=
  State.setup { monsters := [celticGuardian.toMonster, vorseRaider.toMonster],
                hand := [summonedSkull, divineKnightIshzark] }
    { lp, monsters := [giantRat.toMonster], deck := [giantRat] }

theorem puzzle411_line :
    (puzzle411 2800).isLethal [.summon 1 [0], .pass, .pass, .toBattle, .pass, .pass, .attack 1 (some 0), .pass,
      .pass, .pass, .pass, .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle411_wins : (puzzle411 2800).Wins := by win_search

theorem puzzle411_lp2801 : ¬ (puzzle411 2801).Wins := by no_win_search

/-- 没有战斗破坏的话不诱发：攻击青眼白龙被破坏；棉花糖不会被战斗破坏。攻击力相同、两只都被战斗破坏的话，只除外盖亚。对手的伊什扎克被
巨大老鼠攻击，老鼠被除外，效果不诱发 -/
theorem puzzle411_rules :
    let s := fun m o d => State.setup { monsters := m, deck := d } { monsters := o };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, [(s.player .mine).lp, (s.player .opp).lp,
      (s.player .mine).banished.length, (s.player .opp).banished.length]);
    let a := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let k := divineKnightIshzark.toMonster;
    ((s [k] [blueEyesWhiteDragon.toMonster] []).run a).map f = some ([], [3000], [7300, 8000, 0, 0]) ∧
    ((s [k] [marshmallon.toMonster] []).run a).map f = some ([2300], [300], [8000, 6000, 0, 0]) ∧
    ((s [k] [gaiaTheFierceKnight.toMonster] []).run (a ++ [.trigger 0 none, .pass, .pass])).map f =
      some ([], [], [8000, 8000, 0, 1]) ∧
    ((s [giantRat.toMonster] [k] [giantRat]).run (a ++ [.trigger 0 none, .pass, .pass])).map f =
      some ([], [2300], [7100, 8000, 1, 0]) ∧
    ((s [giantRat.toMonster] [k] [giantRat]).run (a ++ [.trigger 0 none, .pass, .pass, .trigger 0 none])).isSome =
      false := by
  decide +kernel

/-! ## 残局 412：纹章兽 巴西利斯克和机巧蜘蛛

自己基本分 2200，场上有纹章兽 巴西利斯克（攻 1000；和对方怪兽战斗的伤害计算后，那只怪兽破坏）、机巧蜘蛛（攻 400；攻击暗属性怪兽的
场合，伤害计算后那只怪兽破坏）和血腥魔兽人（攻 1900）。对手场上有表侧守备表示的棉花糖（守 500，不会被战斗破坏）和恶魔召唤（暗属性，攻
2500），基本分 1900。

巴西利斯克攻击棉花糖，机巧蜘蛛攻击恶魔召唤（受到 2100 伤害）：两只都被效果破坏，血腥魔兽人直接攻击。 -/

def puzzle412 (lp : Nat) : State :=
  State.setup { lp := 2200, monsters := [heraldicBeastBasilisk.toMonster, karakuriSpider.toMonster,
                                         vorseRaider.toMonster] }
    { lp, monsters := [marshmallon.toMonster .defense, summonedSkull.toMonster] }

theorem puzzle412_line :
    (puzzle412 1900).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle412_wins : (puzzle412 1900).Wins := by win_search

theorem puzzle412_lp1901 : ¬ (puzzle412 1901).Wins := by no_win_search

/-- 要被战斗破坏的怪兽先被效果破坏的话是被效果破坏：军队龙（攻 700）「被战斗破坏送去墓地时」的效果不诱发。巴西利斯克被攻击也诱发，自己
被战斗破坏也照样破坏对方的怪兽；机巧蜘蛛被攻击不诱发，攻击光属性的棉花糖也不诱发 -/
theorem puzzle412_rules :
    let s := fun m o d => State.setup { monsters := m } { monsters := o, deck := d };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, [(s.player .mine).lp, (s.player .opp).lp,
      (s.player .opp).grave.length]);
    let a := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let b := heraldicBeastBasilisk.toMonster;
    ((s [b] [troopDragon.toMonster] [troopDragon]).run (a ++ [.trigger 0 none, .pass, .pass])).map f =
      some ([1000], [], [8000, 7700, 1]) ∧
    ((s [b] [troopDragon.toMonster] [troopDragon]).run (a ++ [.trigger 0 none, .pass, .pass,
      .trigger 0 none])).isSome = false ∧
    ((s [vorseRaider.toMonster] [troopDragon.toMonster] [troopDragon]).run (a ++ [.trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false))])).map f = some ([1900], [700], [8000, 6800, 1]) ∧
    ((s [blueEyesWhiteDragon.toMonster] [b] []).run (a ++ [.trigger 0 none, .pass, .pass])).map f =
      some ([], [], [8000, 6000, 1]) ∧
    ((s [summonedSkull.toMonster] [karakuriSpider.toMonster] []).run a).map f = some ([2500], [], [8000, 5900, 1]) ∧
    ((s [karakuriSpider.toMonster] [marshmallon.toMonster .defense] []).run a).map f =
      some ([400], [300], [7900, 8000, 0]) := by
  decide +kernel

/-! ## 残局 413：正义盟军 未知轰击象

自己场上有正义盟军 未知轰击象（攻 1200；和光属性怪兽战斗的场合，伤害计算后那只怪兽除外）和血腥魔兽人（攻 1900）。对手场上有光辉天使（光
属性，攻 1400；被战斗破坏送去墓地时，可以从卡组把 1 只攻击力 1500 以下的光属性怪兽特殊召唤），卡组里还有 1 只，基本分 1900。

未知轰击象攻击光辉天使：自己被战斗破坏，受到 200 伤害，光辉天使被除外。血腥魔兽人直接攻击。 -/

def puzzle413 (lp : Nat) : State :=
  State.setup { monsters := [allyOfJusticeUnknownCrusher.toMonster, vorseRaider.toMonster] }
    { lp, monsters := [shiningAngel.toMonster], deck := [shiningAngel] }

theorem puzzle413_line :
    (puzzle413 1900).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle413_wins : (puzzle413 1900).Wins := by win_search

theorem puzzle413_lp1901 : ¬ (puzzle413 1901).Wins := by no_win_search

/-- 自己没有被破坏的话留在场上（攻击棉花糖）。暗属性的番茄不诱发。被光属性的青眼白龙攻击也诱发 -/
theorem puzzle413_rules :
    let s := fun m o => State.setup { monsters := m } { monsters := o };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, [(s.player .mine).lp, (s.player .opp).lp,
      (s.player .mine).banished.length, (s.player .opp).banished.length]);
    let a := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    let u := allyOfJusticeUnknownCrusher.toMonster;
    ((s [u] [marshmallon.toMonster .defense]).run (a ++ [.trigger 0 none, .pass, .pass])).map f =
      some ([1200], [], [8000, 8000, 0, 1]) ∧
    ((s [u] [mysticTomato.toMonster]).run (a ++ [.trigger 0 none])).isSome = false ∧
    ((s [u] [mysticTomato.toMonster]).run a).map f = some ([], [1400], [7800, 8000, 0, 0]) ∧
    ((s [blueEyesWhiteDragon.toMonster] [u]).run (a ++ [.trigger 0 none, .pass, .pass])).map f =
      some ([], [], [8000, 6200, 1, 0]) := by
  decide +kernel

/-! ## 残局 414：千根针

自己场上有小角龙（攻 500；被卡的效果破坏送去墓地的场合，从卡组把 1 只 4 星以下的恐龙族怪兽特殊召唤），卡组是小霸王龙（攻 1100）、
剑角龙（攻 1900）和冰霜腕龙（6 星）。对手场上有表侧守备表示的千根针（守 1800；这张卡守备表示被攻击，攻击怪兽的攻击力比这张卡的守备力
低的场合，伤害步骤结束时把攻击怪兽破坏）和义豪灵蜥（攻 350），基本分 1550。

让小角龙攻击千根针（受到 1300 伤害）：小角龙被千根针的效果破坏，从卡组把剑角龙特殊召唤，剑角龙攻击义豪灵蜥：1900 - 350 = 1550。 -/

def puzzle414 (lp : Nat) : State :=
  State.setup { monsters := [babycerasaurus.toMonster], deck := [littleD, sabersaurus, frostosaurus] }
    { lp, monsters := [thousandNeedles.toMonster .defense, gigobyte.toMonster] }

theorem puzzle414_line :
    (puzzle414 1550).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false)),
      .attack 0 (some 1), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle414_wins : (puzzle414 1550).Wins := by win_search

theorem puzzle414_lp1551 : ¬ (puzzle414 1551).Wins := by no_win_search

/-- 攻击力正好 1800 的话不诱发，血腥魔兽人（攻 1900）照常把千根针战斗破坏。攻击表示被攻击的话不诱发。两千根针、三千根针一样。被效果破坏的
巨大老鼠「被战斗破坏送去墓地时」的效果不诱发 -/
theorem puzzle414_rules :
    let s := fun m o => State.setup { monsters := m, deck := [giantRat] } { monsters := o };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, [(s.player .mine).lp, (s.player .opp).lp]);
    let a := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    ((s [flameTiger.toMonster] [thousandNeedles.toMonster .defense]).run (a ++ [.trigger 0 none])).isSome = false ∧
    ((s [flameTiger.toMonster] [thousandNeedles.toMonster .defense]).run a).map f =
      some ([1800], [1000], [8000, 8000]) ∧
    ((s [vorseRaider.toMonster] [thousandNeedles.toMonster .defense]).run a).map f = some ([1900], [], [8000, 8000]) ∧
    ((s [celticGuardian.toMonster] [threeThousandNeedles.toMonster]).run a).map f = some ([], [3000], [6400, 8000]) ∧
    ((s [kabazauls.toMonster] [twoThousandNeedles.toMonster .defense]).run (a ++ [.trigger 0 none, .pass,
      .pass])).map f = some ([], [2000], [7900, 8000]) ∧
    ((s [giantRat.toMonster] [threeThousandNeedles.toMonster .defense]).run (a ++ [.trigger 0 none, .pass,
      .pass])).map f = some ([], [3000], [7600, 8000]) ∧
    ((s [giantRat.toMonster] [threeThousandNeedles.toMonster .defense]).run (a ++ [.trigger 0 none, .pass, .pass,
      .trigger 0 none])).isSome = false := by
  decide +kernel

/-! ## 残局 415：亚马逊贤者

自己场上有亚马逊贤者（攻 1400；这张卡攻击的伤害步骤结束时，把对方场上 1 张魔法·陷阱卡破坏）和青眼白龙（攻 3000）。对手场上有除虫网（对方
场上的昆虫族怪兽不能攻击）和和平使者（攻击力 1500 以上的怪兽不能攻击），基本分 4400。

亚马逊贤者可以攻击：直接攻击，伤害步骤结束时破坏和平使者，青眼白龙接着攻击：1400 + 3000 = 4400。 -/

def puzzle415 (lp : Nat) : State :=
  State.setup { monsters := [amazonessSage.toMonster, blueEyesWhiteDragon.toMonster] }
    { lp, spellTraps := [Puzzles.faceUp insectBarrier, Puzzles.faceUp messengerOfPeace] }

theorem puzzle415_line :
    (puzzle415 4400).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .trigger 0 (some (.spellTrap .opp 1)), .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle415_wins : (puzzle415 4400).Wins := by win_search

theorem puzzle415_lp4401 : ¬ (puzzle415 4401).Wins := by no_win_search

/-- 盖放的卡也可以作为对象。必发：不能不发动。自己被战斗破坏的话不诱发；被攻击的时候也不诱发 -/
theorem puzzle415_rules :
    let s := fun m o st => State.setup { monsters := m, spellTraps := [Puzzles.faceUp insectBarrier] }
      { monsters := o, spellTraps := st };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, [(s.player .mine).lp, (s.player .opp).lp,
      (s.player .opp).spellTraps.length]);
    let a := fun t => [Action.toBattle, .pass, .pass, .attack 0 t, .pass, .pass, .pass, .pass];
    let g := amazonessSage.toMonster;
    let st := [solemnJudgment.toSet];
    ((s [g] [] st).run (a none ++ [.pass])).isSome = false ∧
    ((s [g] [] st).run (a none ++ [.trigger 0 (some (.spellTrap .mine 0))])).isSome = false ∧
    ((s [g] [] st).run (a none ++ [.trigger 0 (some (.spellTrap .opp 0)), .pass, .pass])).map f =
      some ([1400], [], [8000, 6600, 0]) ∧
    ((s [g] [gigobyte.toMonster] st).run (a (some 0) ++ [.trigger 0 (some (.spellTrap .opp 0)), .pass,
      .pass])).map f = some ([1400], [], [8000, 6950, 0]) ∧
    ((s [g] [vorseRaider.toMonster] st).run (a (some 0) ++ [.trigger 0 (some (.spellTrap .opp 0))])).isSome =
      false ∧
    ((s [gigobyte.toMonster] [g] []).run (a (some 0) ++ [.trigger 0 (some (.spellTrap .mine 0))])).isSome =
      false := by
  decide +kernel

/-! ## 残局 416：月风魔和龙骨鬼

自己基本分只有 1000，场上有月风魔（攻 1700；和恶魔族、不死族怪兽战斗的场合，伤害步骤结束时那只怪兽破坏）、龙骨鬼（攻 2400；对战士族、
魔法师族怪兽也一样）和血腥魔兽人（攻 1900）。对手场上有恶魔召唤（恶魔族，攻 2500）和黑魔术师（魔法师族，攻 2500），基本分 1900。

月风魔攻击恶魔召唤（受到 800 伤害），龙骨鬼攻击黑魔术师（受到 100 伤害）：自己被战斗破坏，对方的怪兽在伤害步骤结束时也被破坏。
血腥魔兽人直接攻击。 -/

def puzzle416 (lp : Nat) : State :=
  State.setup { lp := 1000, monsters := [getsuFuhma.toMonster, ryuKokki.toMonster, vorseRaider.toMonster] }
    { lp, monsters := [summonedSkull.toMonster, darkMagician.toMonster] }

theorem puzzle416_line :
    (puzzle416 1900).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle416_wins : (puzzle416 1900).Wins := by win_search

theorem puzzle416_lp1901 : ¬ (puzzle416 1901).Wins := by no_win_search

/-- 别的种族不诱发（月风魔攻击黑魔术师）。对方的怪兽已经被战斗破坏的话不诱发（龙骨鬼攻击盖亚）。被攻击的时候也诱发。月风魔攻击棉花糖不诱发，
攻击里侧守备表示的恶魔召唤（守 1200）的话，战斗中翻开、被战斗破坏 -/
theorem puzzle416_rules :
    let s := fun m o => State.setup { monsters := m } { monsters := o };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, (s.player .mine).lp, (s.player .opp).lp);
    let a := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass];
    ((s [getsuFuhma.toMonster] [darkMagician.toMonster]).run (a ++ [.trigger 0 none])).isSome = false ∧
    ((s [getsuFuhma.toMonster] [darkMagician.toMonster]).run a).map f = some ([], [2500], 7200, 8000) ∧
    ((s [ryuKokki.toMonster] [gaiaTheFierceKnight.toMonster]).run (a ++ [.trigger 0 none])).isSome = false ∧
    ((s [ryuKokki.toMonster] [gaiaTheFierceKnight.toMonster]).run a).map f = some ([2400], [], 8000, 7900) ∧
    ((s [darkMagician.toMonster] [ryuKokki.toMonster]).run (a ++ [.trigger 0 none, .pass, .pass])).map f =
      some ([], [], 8000, 7900) ∧
    ((s [getsuFuhma.toMonster] [summonedSkull.toMonster .faceDown]).run a).map f = some ([1700], [], 8000, 8000) := by
  decide +kernel

/-! ## 残局 417：电动刃虫

自己场上有电动刃虫（攻 2400；这张卡战斗的场合，伤害步骤结束时对方抽 1 张）和血腥魔兽人（攻 1900）。对手场上什么也没有，卡组最上面是
栗子球（可以丢弃，让这次战斗的伤害变成 0），基本分 4300。

先用血腥魔兽人攻击，再用电动刃虫攻击：1900 + 2400 = 4300。反过来的话，对手抽到栗子球，血腥魔兽人的伤害变成 0。 -/

def puzzle417 (lp : Nat) : State :=
  State.setup { monsters := [chainsawInsect.toMonster, vorseRaider.toMonster] } { lp, deck := [kuriboh] }

theorem puzzle417_line :
    (puzzle417 4300).isLethal [.toBattle, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle417_wins : (puzzle417 4300).Wins := by win_search

theorem puzzle417_lp4301 : ¬ (puzzle417 4301).Wins := by no_win_search

/-- 和怪兽战斗也抽；自己被战斗破坏也抽；被攻击的时候也抽（抽卡的是电动刃虫的控制者的对方）。战斗里的诱发效果每次战斗都诱发：
守备表示的假面魔道士（守 1400；给与对方战斗伤害时抽 1 张）被攻击 2 次，抽 2 张 -/
theorem puzzle417_rules :
    let s := fun m o => State.setup { monsters := m, deck := [kuriboh, kuriboh] }
      { monsters := o, deck := [kuriboh, kuriboh] };
    let f := fun s : State => (s.atksOf .mine, s.atksOf .opp, [(s.player .mine).lp, (s.player .opp).lp,
      (s.player .mine).hand.length, (s.player .opp).hand.length]);
    let a := fun t => [Action.toBattle, .pass, .pass, .attack 0 t, .pass, .pass, .pass, .pass, .trigger 0 none, .pass,
      .pass];
    let c := chainsawInsect.toMonster;
    ((s [c] []).run (a none)).map f = some ([2400], [], [8000, 5600, 0, 1]) ∧
    ((s [c] [vorseRaider.toMonster]).run (a (some 0))).map f = some ([2400], [], [8000, 7500, 0, 1]) ∧
    ((s [c] [blueEyesWhiteDragon.toMonster]).run (a (some 0))).map f = some ([], [3000], [7400, 8000, 0, 1]) ∧
    ((s [blueEyesWhiteDragon.toMonster] [c]).run (a (some 0))).map f = some ([3000], [], [8000, 7400, 1, 0]) ∧
    ((s [petitAngel.toMonster, gigobyte.toMonster] [maskedSorcerer.toMonster .defense]).run (a (some 0) ++
      [.attack 1 (some 0), .pass, .pass, .pass, .pass, .trigger 0 none, .pass, .pass])).map f =
      some ([600, 350], [900], [6150, 8000, 0, 2]) := by
  decide +kernel

/-! ## 残局 418：袋鼠冠军

自己基本分只有 1600，场上有袋鼠冠军（攻 800；和这张卡战斗的怪兽变成守备表示）和长枪龙（攻 1900，贯穿伤害）。对手场上有哥布林突击部队
（攻 2300 / 守 0），基本分 1900。

袋鼠冠军攻击哥布林突击部队（受到 1500 伤害），哥布林突击部队变成守备表示，长枪龙攻击它：1900 - 0 = 1900。 -/

def puzzle418 (lp : Nat) : State :=
  State.setup { lp := 1600, monsters := [kangarooChamp.toMonster, spearDragon.toMonster] }
    { lp, monsters := [goblinAttackForce.toMonster] }

theorem puzzle418_line :
    (puzzle418 1900).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle418_wins : (puzzle418 1900).Wins := by win_search

theorem puzzle418_lp1901 : ¬ (puzzle418 1901).Wins := by no_win_search

/-- 被攻击的时候也诱发，攻击的青眼白龙变成守备表示。棘之妖精（守 2000）一样；它在场的时候，对方不能选择别的昆虫族怪兽作为攻击对象 -/
theorem puzzle418_rules :
    let s := fun m o => State.setup { monsters := m } { monsters := o };
    let f := fun s : State => (s.me.monsters.map Monster.pos, [s.opp.monsters.length, s.me.lp, s.opp.lp]);
    let a := fun t => [Action.toBattle, .pass, .pass, .attack 0 (some t), .pass, .pass, .pass, .pass];
    let b := blueEyesWhiteDragon.toMonster;
    ((s [b] [kangarooChamp.toMonster]).run (a 0 ++ [.trigger 0 none, .pass, .pass])).map f =
      some ([.defense], [0, 8000, 5800]) ∧
    ((s [b] [chainsawInsect.toMonster, prickleFairy.toMonster .defense]).run (a 1 ++ [.trigger 0 none, .pass,
      .pass])).map f = some ([.defense], [1, 8000, 8000]) ∧
    ((s [vorseRaider.toMonster] [chainsawInsect.toMonster, prickleFairy.toMonster .defense]).run (a 1 ++
      [.trigger 0 none, .pass, .pass])).map f = some ([.defense], [2, 7900, 8000]) ∧
    ((s [b] [chainsawInsect.toMonster, prickleFairy.toMonster .defense]).run [.toBattle, .pass, .pass,
      .attack 0 (some 0)]).isSome = false := by
  decide +kernel

end YuGiOh.Puzzles
