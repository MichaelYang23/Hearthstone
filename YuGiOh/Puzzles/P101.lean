import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 101～125

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 101：恶魔驯服者

自己场上有上一回合盖放的恶魔驯服者（反转：以对方场上 1 只恶魔族怪兽为对象，得到控制权；800 攻），
对手场上有恶魔召唤（恶魔族，2500 攻），3300 基本分。

反转召唤恶魔驯服者，它的效果得到恶魔召唤，对手场上没有怪兽了，两只直接攻击：800 + 2500 = 3300。 -/

def puzzle101 (lp : Nat) : State :=
  State.setup { monsters := [shadowTamer.toMonster .faceDown] } { lp, monsters := [summonedSkull.toMonster] }

/-- 反转召唤恶魔驯服者，以恶魔召唤为对象得到控制权，两只直接攻击 -/
theorem puzzle101_line :
    (puzzle101 3300).isLethal [.changePosition 0, .trigger 0 (some (.take .opp 0 .main)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle101_wins : (puzzle101 3300).Wins := by win_search

theorem puzzle101_lp3301 : ¬ (puzzle101 3301).Wins := by no_win_search

/-- 恶魔驯服者只能拿恶魔族怪兽：对手场上是青眼白龙（龙族）的话，它的效果没有对象 -/
theorem puzzle101_fiendOnly :
    (State.setup { monsters := [shadowTamer.toMonster .faceDown] } { monsters := [blueEyesWhiteDragon.toMonster] }
      |>.run [.changePosition 0, .trigger 0 (some (.take .opp 0 .main))]) = none := by decide

/-! # 第三十四部分：衍生物

动态密码、替罪羊、迷途的羔羊（魔法卡）和竹头木屑（陷阱卡）把衍生物守备表示特殊召唤（`Effect.tokens`）：
发动时那一边的主要怪兽区要空着足够的格子，结算时格子不够的话一只也不特殊召唤。衍生物是表侧守备表示的，
这回合不能攻击，也不能改变表示形式；它可以解放（替罪羊的「羊衍生物」不能为上级召唤而解放，作为代价解放可以），
可以作为连接素材，不能作为超量素材；离场的话直接消失，不进墓地。

替罪羊和迷途的羔羊的「这张卡发动的回合，自己不能用这张卡的效果以外把怪兽召唤·反转召唤·特殊召唤」
是誓约（`Oath.noSummon`）：这回合已经通常召唤（表侧）、反转召唤或者特殊召唤过的话不能发动，
发动之后不能通常召唤、反转召唤、特殊召唤；盖放不受限制。 -/

/-! ## 残局 102：动态密码，再上级召唤

自己场上没有怪兽，手卡是动态密码（通常魔法：把 1 只「安全令牌衍生物」守备表示特殊召唤）和恶魔召唤（6 星，2500 攻）。
对手场上没有怪兽，2500 基本分。

恶魔召唤要解放 1 只怪兽。先用动态密码特殊召唤衍生物，解放它上级召唤恶魔召唤，直接攻击：2500。 -/

def puzzle102 (lp : Nat) : State :=
  State.setup { hand := [oneTimePasscode, summonedSkull] } { lp }

/-- 动态密码特殊召唤衍生物，解放它上级召唤恶魔召唤，直接攻击 -/
theorem puzzle102_line :
    (puzzle102 2500).isLethal [.activate 0 none, .pass, .pass, .summon 0 [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle102_wins : (puzzle102 2500).Wins := by win_search

theorem puzzle102_lp2501 : ¬ (puzzle102 2501).Wins := by no_win_search

/-- 衍生物是表侧守备表示的，这回合不能攻击；解放之后它不进墓地，墓地里只有动态密码 -/
theorem puzzle102_token :
    ((puzzle102 2500).run [.activate 0 none, .pass, .pass]).map
      (fun s => s.me.monsters.map fun m => (m.name, m.pos, m.token)) =
      some [("安全令牌衍生物", .defense, true)] ∧
    ((puzzle102 2500).run [.activate 0 none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none]).isSome = false ∧
    ((puzzle102 2500).run [.activate 0 none, .pass, .pass, .summon 0 [0], .pass, .pass]).map (·.me.grave) =
      some [oneTimePasscode] := by decide

/-- 「动态密码」在 1 回合只能发动 1 张 -/
theorem puzzle102_once :
    ((State.setup { hand := [oneTimePasscode, oneTimePasscode] } {}).run [.activate 0 none, .pass, .pass,
      .activate 0 none]).isSome = false := by decide

/-! ## 残局 103：迷途的羔羊和加农炮兵

自己场上有加农炮兵（解放 1 只怪兽：给与对方 500 伤害；1400 攻），手卡是迷途的羔羊（通常魔法：
把 2 只「羔羊衍生物」守备表示特殊召唤）。对手场上没有怪兽，2900 基本分。

用迷途的羔羊特殊召唤 2 只衍生物，加农炮兵解放它们：500 + 500；加农炮兵直接攻击：1400；
第二个主要阶段再解放加农炮兵自己：500。一共 2900。 -/

def puzzle103 (lp : Nat) : State :=
  State.setup { monsters := [cannonSoldier.toMonster], hand := [strayLambs] } { lp }

/-- 迷途的羔羊，加农炮兵解放两只衍生物，直接攻击，第二个主要阶段解放自己 -/
theorem puzzle103_line :
    (puzzle103 2900).isLethal [.activate 0 none, .pass, .pass, .ignite 0 [1] none, .pass, .pass,
      .ignite 0 [1] none, .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .toMain2, .ignite 0 [0] none, .pass, .pass] = true := by decide

theorem puzzle103_wins : (puzzle103 2900).Wins := by win_search

theorem puzzle103_lp2901 : ¬ (puzzle103 2901).Wins := by no_win_search

/-- 残局 103 的手卡多了豌豆战士和恶魔召唤 -/
def puzzle103b : State :=
  State.setup { monsters := [cannonSoldier.toMonster], hand := [strayLambs, beanSoldier, summonedSkull] } {}

/-- 迷途的羔羊发动之后不能通常召唤豌豆战士，可以盖放它；羔羊衍生物可以解放来盖放恶魔召唤 -/
theorem puzzle103_set :
    [(puzzle103b.run [.activate 0 none, .pass, .pass, .summon 0 []]).isSome,
      (puzzle103b.run [.activate 0 none, .pass, .pass, .set 0 []]).isSome,
      (puzzle103b.run [.activate 0 none, .pass, .pass, .set 1 [1]]).isSome] = [false, true, true] := by decide

/-! ## 残局 104：替罪羊的衍生物作为代价

先攻的第一个回合（不能进行战斗阶段）。自己场上有亚马逊射手（解放 2 只怪兽：给与对方 1200 伤害），
手卡是替罪羊（速攻魔法：把 4 只「羊衍生物」守备表示特殊召唤）。对手 2400 基本分。

羊衍生物不能为上级召唤而解放，但是可以作为亚马逊射手的代价解放：两次 1200，一共 2400。 -/

def puzzle104 (lp : Nat) : State :=
  State.setup { monsters := [amazonessArcher.toMonster], hand := [scapegoat] } { lp } (firstTurn := true)

/-- 替罪羊，亚马逊射手两次各解放两只衍生物 -/
theorem puzzle104_line :
    (puzzle104 2400).isLethal [.activate 0 none, .pass, .pass, .ignite 0 [1, 2] none, .pass, .pass,
      .ignite 0 [1, 2] none, .pass, .pass] = true := by decide

theorem puzzle104_wins : (puzzle104 2400).Wins := by win_search

theorem puzzle104_lp2401 : ¬ (puzzle104 2401).Wins := by no_win_search

/-- 替罪羊和恶魔召唤（不是先攻的第一个回合） -/
def puzzle104b : State :=
  State.setup { monsters := [amazonessArcher.toMonster], hand := [scapegoat, summonedSkull] } {}

/-- 替罪羊和豌豆战士 -/
def puzzle104c : State :=
  State.setup { hand := [scapegoat, beanSoldier] } {}

/-- 羊衍生物不能解放来盖放恶魔召唤（解放亚马逊射手可以）；通常召唤（表侧）豌豆战士之后不能发动替罪羊，
盖放之后可以；自己场上已经有 2 只怪兽（主要怪兽区只空着 3 格）的话不能发动替罪羊 -/
theorem puzzle104_rules :
    [(puzzle104b.run [.activate 0 none, .pass, .pass, .set 0 [1]]).isSome,
      (puzzle104b.run [.activate 0 none, .pass, .pass, .set 0 [0]]).isSome] = [false, true] ∧
    [(puzzle104c.run [.summon 1 [], .pass, .pass, .activate 0 none]).isSome,
      (puzzle104c.run [.set 1 [], .activate 0 none]).isSome] = [false, true] ∧
    ((State.setup { monsters := [amazonessArcher.toMonster, beanSoldier.toMonster], hand := [scapegoat] } {}).run
      [.activate 0 none]).isSome = false := by decide

/-- 竹头木屑解放豌豆战士，在对手场上把 2 只植物衍生物守备表示特殊召唤；对手场上已经有 4 只怪兽的话不能发动 -/
theorem puzzle104_bambooScrap :
    ((State.setup { monsters := [beanSoldier.toMonster], spellTraps := [bambooScrap.toSet] } {}).run
      [.activateSet 0 none [0], .pass, .pass]).map (fun s => (s.opp.monsters.map fun m => (m.name, m.pos),
        s.me.monsters.length, s.me.grave)) =
      some ([("植物衍生物", .defense), ("植物衍生物", .defense)], 0,
        [{ beanSoldier with proper := true }, bambooScrap]) ∧
    ((State.setup { monsters := [beanSoldier.toMonster], spellTraps := [bambooScrap.toSet] }
      { monsters := List.replicate 4 mysticalElf.toMonster }).run [.activateSet 0 none [0]]).isSome = false := by
  decide

/-! # 第三十五部分：召唤规则的特殊召唤

电子龙（「只有对方场上有怪兽存在的场合，这张卡可以从手卡特殊召唤」）这样的卡用自己的规则从手卡特殊召唤
（`MonsterSpec.proc`，动作 `Action.proc`）：不入连锁，不是效果，也不占通常召唤的次数；特殊召唤之后和别的特殊召唤
一样有一次响应的机会。条件有：自己场上没有怪兽（只有对方场上有怪兽）、对方场上没有怪兽、对方的怪兽比自己多 n 只以上、
对方场上有攻击力 n 以上的怪兽、自己场上有 n 只表侧表示的某种怪兽（「除了……以外」）。数怪兽的数目时里侧表示的也算，
「自己场上有……怪兽」要表侧表示的。代价有丢弃 1 张手卡（诡术师）和解放自己 1 只怪兽（触腕鲨，里侧表示的也行）。
有的卡只能表侧攻击表示或者表侧守备表示特殊召唤（古代的齿车、先史遗产 摩艾石像），没写的话两种都行；
「这个方法的特殊召唤 1 回合只能有 1 次」按卡名计（乌爪鸦）。「不能特殊召唤」的誓约也管这种特殊召唤。 -/

/-! ## 残局 105：电子龙和诡术师

自己场上没有怪兽，手卡是诡术师（丢弃 1 张手卡，从手卡特殊召唤；2000 攻）、电子龙（只有对方场上有怪兽的场合，
从手卡特殊召唤；2100 攻）和豌豆战士（1400 攻）。对手场上有守备表示的圣精灵（守备力 2000），2000 基本分。

电子龙要先特殊召唤：自己场上有了怪兽就不行了。然后诡术师丢弃豌豆战士特殊召唤。
电子龙战斗破坏圣精灵，诡术师直接攻击：2000。通常召唤豌豆战士的话，诡术师就没有可以丢弃的手卡了。 -/

def puzzle105 (lp : Nat) : State :=
  State.setup { hand := [theTricky, cyberDragon, beanSoldier] } { monsters := [mysticalElf.toMonster .defense], lp }

/-- 电子龙，诡术师丢弃豌豆战士；电子龙攻击圣精灵，诡术师直接攻击 -/
theorem puzzle105_line :
    (puzzle105 2000).isLethal [.proc 1 false [], .pass, .pass, .proc 0 false [0], .pass, .pass, .toBattle, .pass,
      .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle105_wins : (puzzle105 2000).Wins := by win_search

theorem puzzle105_lp2001 : ¬ (puzzle105 2001).Wins := by no_win_search

/-- 诡术师或者豌豆战士先上场的话，自己场上有了怪兽，电子龙就不能特殊召唤了 -/
theorem puzzle105_order :
    ((puzzle105 2000).run [.proc 0 false [1], .pass, .pass, .proc 0 false []]).isSome = false ∧
    ((puzzle105 2000).run [.summon 2 [], .pass, .pass, .proc 1 false []]).isSome = false := by decide

/-- 电子龙可以表侧守备表示特殊召唤，之后还能通常召唤；对方场上没有怪兽、自己场上有里侧表示的怪兽的话
电子龙不能特殊召唤；诡术师没有别的手卡可以丢弃的话不能特殊召唤 -/
theorem puzzle105_rules :
    ((puzzle105 2000).run [.proc 1 true [], .pass, .pass, .summon 1 [], .pass, .pass]).map
      (fun s => (s.me.monsters.map fun m => (m.name, m.pos), s.me.hand.map Card.name)) =
      some ([("电子龙", .defense), ("豌豆战士", .attack)], ["诡术师"]) ∧
    ((State.setup { hand := [cyberDragon] } {}).run [.proc 0 false []]).isSome = false ∧
    ((State.setup { monsters := [beanSoldier.toMonster .faceDown], hand := [cyberDragon] }
      { monsters := [mysticalElf.toMonster] }).run [.proc 0 false []]).isSome = false ∧
    [((State.setup { hand := [theTricky] } {}).run [.proc 0 false []]).isSome,
      ((State.setup { hand := [theTricky] } {}).run [.proc 0 false [0]]).isSome] = [false, false] := by decide

/-! ## 残局 106：废品前锋和触腕鲨

自己场上没有怪兽，手卡是废品前锋（自己场上没有怪兽的场合，从手卡特殊召唤；900 攻）、触腕鲨（解放自己 1 只水属性怪兽，
从手卡特殊召唤；6 星，2400 攻）和狂鱼（水属性 4 星，1600 攻）。对手 3300 基本分，场上什么都没有。

废品前锋特殊召唤，通常召唤狂鱼，解放狂鱼特殊召唤触腕鲨：900 + 2400 = 3300。
上级召唤触腕鲨（解放废品前锋）只有 2400；狂鱼先上场的话废品前锋就不能特殊召唤了。 -/

def puzzle106 (lp : Nat) : State :=
  State.setup { hand := [junkForward, sharkraken, crazyFish] } { lp }

/-- 废品前锋，通常召唤狂鱼，解放它特殊召唤触腕鲨，两只直接攻击 -/
theorem puzzle106_line :
    (puzzle106 3300).isLethal [.proc 0 false [], .pass, .pass, .summon 1 [], .pass, .pass, .proc 0 false [1], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle106_wins : (puzzle106 3300).Wins := by win_search

theorem puzzle106_lp3301 : ¬ (puzzle106 3301).Wins := by no_win_search

/-- 触腕鲨可以解放里侧表示的狂鱼（狂鱼进墓地），不能解放地属性的废品前锋；
自己场上有里侧表示的怪兽的话废品前锋不能特殊召唤 -/
theorem puzzle106_rules :
    ((State.setup { monsters := [crazyFish.toMonster .faceDown], hand := [sharkraken] } {}).run
      [.proc 0 false [0], .pass, .pass]).map (fun s => (s.me.monsters.map Monster.name, s.me.grave.map Card.name)) =
      some (["触腕鲨"], ["狂鱼"]) ∧
    ((State.setup { monsters := [junkForward.toMonster], hand := [sharkraken] } {}).run
      [.proc 0 false [0]]).isSome = false ∧
    ((State.setup { monsters := [crazyFish.toMonster .faceDown], hand := [junkForward] } {}).run
      [.proc 0 false []]).isSome = false := by decide

/-! ## 残局 107：乌爪鸦 1 回合 1 次

自己场上没有怪兽，手卡是 2 张乌爪鸦（暗属性 2 星，900 攻；自己场上有表侧表示的暗属性怪兽的场合，从手卡特殊召唤，
这个方法的特殊召唤 1 回合只能有 1 次）和恶魔士兵（暗属性 4 星，1900 攻）。对手 2800 基本分，场上什么都没有。

通常召唤恶魔士兵，乌爪鸦特殊召唤：1900 + 900 = 2800。第二张乌爪鸦不能用同样的方法特殊召唤了；
没有 1 回合 1 次的限制的话（假想的卡）两张乌爪鸦都能特殊召唤，打出 3700。 -/

def puzzle107 (lp : Nat) : State :=
  State.setup { hand := [caligoClawCrow, caligoClawCrow, archfiendSoldier] } { lp }

/-- 通常召唤恶魔士兵，乌爪鸦特殊召唤，两只直接攻击 -/
theorem puzzle107_line :
    (puzzle107 2800).isLethal [.summon 2 [], .pass, .pass, .proc 0 false [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle107_wins : (puzzle107 2800).Wins := by win_search

theorem puzzle107_lp2801 : ¬ (puzzle107 2801).Wins := by no_win_search

/-- 没有「1 回合只能有 1 次」的假想的乌爪鸦 -/
def caligoClawCrowNoOnce : Card :=
  { caligoClawCrow with
    kind := .monster { level := 2, atk := 900, dfn := 600, race := .wingedBeast, attr := .dark,
                       proc := some { cond := .control { attrs := [.dark] } 1 false } } }

/-- 假想的乌爪鸦两张都能特殊召唤：1900 + 900 + 900 = 3700 -/
theorem puzzle107_no_once :
    (State.setup { hand := [caligoClawCrowNoOnce, caligoClawCrowNoOnce, archfiendSoldier] } { lp := 3700 }).Wins := by
  win_search

/-- 第二张乌爪鸦不能用这个方法特殊召唤；里侧表示的暗属性怪兽不算 -/
theorem puzzle107_once :
    ((puzzle107 2800).run [.summon 2 [], .pass, .pass, .proc 0 false [], .pass, .pass, .proc 0 false []]).isSome =
      false ∧
    ((State.setup { monsters := [archfiendSoldier.toMonster .faceDown], hand := [caligoClawCrow] } {}).run
      [.proc 0 false []]).isSome = false := by decide

/-- 先史遗产 摩艾石像只能表侧守备表示、古代的齿车只能表侧攻击表示特殊召唤；我我我书记要「我我我书记」以外的
「我我我」怪兽；似耳怪要对方场上有怪兽（自己场上有 3 星的魔天老） -/
theorem puzzle107_conditions :
    [((State.setup { monsters := [chronomalyMoai.toMonster], hand := [chronomalyMoai] } {}).run
        [.proc 0 false []]).isSome,
      ((State.setup { monsters := [chronomalyMoai.toMonster], hand := [chronomalyMoai] } {}).run
        [.proc 0 true []]).isSome,
      ((State.setup { monsters := [ancientGear.toMonster], hand := [ancientGear] } {}).run
        [.proc 0 false []]).isSome,
      ((State.setup { monsters := [ancientGear.toMonster], hand := [ancientGear] } {}).run
        [.proc 0 true []]).isSome,
      ((State.setup { monsters := [gagagaClerk.toMonster], hand := [gagagaClerk] } {}).run
        [.proc 0 false []]).isSome,
      ((State.setup { monsters := [ancientBrain.toMonster], hand := [mimimic] } {}).run
        [.proc 0 false []]).isSome,
      ((State.setup { monsters := [ancientBrain.toMonster], hand := [mimimic] }
        { monsters := [mysticalElf.toMonster] }).run [.proc 0 false []]).isSome] =
      [false, true, true, false, false, false, true] := by decide

/-- 自己场上有黑羽-东云之东风，手卡是黑羽之宝札、黑羽-东云之东风和黑羽-黑枪之布拉斯特（自己场上有布拉斯特以外的
「黑羽」怪兽的场合，从手卡特殊召唤） -/
def puzzle107b : State :=
  State.setup { monsters := [blackwingKochiTheDaybreak.toMonster],
                hand := [cardsForBlackFeathers, blackwingKochiTheDaybreak, blackwingBoraTheSpear],
                deck := [beanSoldier, beanSoldier] } {}

/-- 黑羽之宝札的「不能特殊召唤」也管召唤规则的特殊召唤：发动之后布拉斯特不能特殊召唤，
布拉斯特特殊召唤之后黑羽之宝札不能发动 -/
theorem puzzle107_oath :
    [(puzzle107b.run [.activate 0 none [0], .pass, .pass, .proc 2 false []]).isSome,
      (puzzle107b.run [.proc 2 false [], .pass, .pass, .activate 0 none [0]]).isSome,
      (puzzle107b.run [.proc 2 false [], .pass, .pass]).isSome] = [false, false, true] := by decide

/-! ## 残局 108：超级流星

自己场上没有怪兽，手卡是电子龙（只有对方场上有怪兽的场合，从手卡特殊召唤；光属性 2100 攻）和超级流星（光属性 2 星，
500 攻；场上的光属性怪兽攻击力上升 500，暗属性怪兽攻击力下降 400）。对手场上有攻击表示的恶魔士兵（暗属性 1900 攻），
2100 基本分。

电子龙先特殊召唤，再通常召唤超级流星：电子龙 2600、超级流星自己也是光属性 1000，恶魔士兵只剩 1500。
电子龙战斗破坏恶魔士兵（1100），超级流星直接攻击（1000）。超级流星先攻击的话它会被战斗破坏，电子龙也就回到 2100。 -/

def puzzle108 (lp : Nat) : State :=
  State.setup { hand := [cyberDragon, hoshiningen] } { monsters := [archfiendSoldier.toMonster], lp }

/-- 电子龙，超级流星；电子龙攻击恶魔士兵，超级流星直接攻击 -/
theorem puzzle108_line :
    (puzzle108 2100).isLethal [.proc 0 false [], .pass, .pass, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle108_wins : (puzzle108 2100).Wins := by win_search

theorem puzzle108_lp2101 : ¬ (puzzle108 2101).Wins := by no_win_search

/-- 双方场上的怪兽的攻击力：表侧表示的超级流星让光属性的电子龙和它自己上升 500、暗属性的恶魔士兵下降 400；
里侧表示的超级流星不适用；小奇美拉让炎属性的怪兽上升 500、水属性的怪兽下降 400 -/
theorem puzzle108_rules :
    (let s := State.setup { monsters := [hoshiningen.toMonster, cyberDragon.toMonster] }
        { monsters := [archfiendSoldier.toMonster] };
      (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.atkOf .opp))) = ([1000, 2600], [1500]) ∧
    (let s := State.setup { monsters := [hoshiningen.toMonster .faceDown, cyberDragon.toMonster] }
        { monsters := [archfiendSoldier.toMonster] };
      (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.atkOf .opp))) = ([500, 2100], [1900]) ∧
    (let s := State.setup { monsters := [littleChimera.toMonster] } { monsters := [crazyFish.toMonster] };
      (s.me.monsters.map (s.atkOf .mine), s.opp.monsters.map (s.atkOf .opp))) = ([1100], [1200]) := by decide

/-! ## 残局 109：机械王

自己场上有完美机械王（双方场上每有 1 只这张卡以外的表侧表示的机械族怪兽，攻击力上升 500；原本 2700）和
机械王（双方场上每有 1 只表侧表示的机械族怪兽，攻击力上升 100，也数自己；原本 2200），手卡是机械王-原型
（3 星，原本 1600；这张卡以外的机械族怪兽每有 1 只，攻击力·守备力上升 100）。对手场上有攻击表示的电子龙（机械族 2100 攻），
6400 基本分。

通常召唤机械王-原型，双方场上有 4 只机械族怪兽：完美机械王 4200、机械王 2600、机械王-原型 1900。
完美机械王攻击电子龙（2100），电子龙不在了，机械王 2500、机械王-原型 1800 直接攻击：6400。
机械王先攻击电子龙的话只有 500 + 3700 + 1800 = 6000。 -/

def puzzle109 (lp : Nat) : State :=
  State.setup { monsters := [perfectMachineKing.toMonster, machineKing.toMonster], hand := [machineKingPrototype] }
    { monsters := [cyberDragon.toMonster], lp }

/-- 机械王-原型，完美机械王攻击电子龙，另外两只直接攻击 -/
theorem puzzle109_line :
    (puzzle109 6400).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle109_wins : (puzzle109 6400).Wins := by win_search

theorem puzzle109_lp6401 : ¬ (puzzle109 6401).Wins := by no_win_search

/-- 张数只数表侧表示的怪兽：对方的电子龙里侧表示的话不算；完美机械王、机械王-原型不数自己，机械王数自己；
机械王-原型的守备力也上升 -/
theorem puzzle109_rules :
    (let s := State.setup { monsters := [perfectMachineKing.toMonster, machineKing.toMonster,
          machineKingPrototype.toMonster] } { monsters := [cyberDragon.toMonster .faceDown] };
      (s.me.monsters.map (s.atkOf .mine), s.me.monsters.map (s.defOf .mine))) =
      ([3700, 2500, 1800], [1500, 2000, 1700]) ∧
    (let s := State.setup { monsters := [perfectMachineKing.toMonster, machineKing.toMonster] } {};
      s.me.monsters.map (s.atkOf .mine)) = [3200, 2400] := by decide

/-! ## 残局 110：弱体化之假面

自己场上有电子龙（2100 攻），盖放着能量提升（丢弃 1 张手卡，以场上 1 只表侧表示怪兽为对象，攻击力上升 1500），
手卡是豌豆战士（1400 攻）。对手场上没有怪兽，盖放着弱体化之假面（以攻击的怪兽为对象，攻击力下降 700），2900 基本分。

对手会对攻击的怪兽发动弱体化之假面。通常召唤豌豆战士一起攻击的话是 2100 + 1400 − 700 = 2800；
留着豌豆战士作为能量提升的代价丢弃，电子龙是 2100 + 1500 − 700 = 2900。 -/

def puzzle110 (lp : Nat) : State :=
  State.setup { monsters := [cyberDragon.toMonster], spellTraps := [risingEnergy.toSet], hand := [beanSoldier] }
    { spellTraps := [maskOfWeakness.toSet], lp }

/-- 丢弃豌豆战士发动能量提升，电子龙直接攻击；对手发动弱体化之假面 -/
theorem puzzle110_line :
    (puzzle110 2900).isLethal [.activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .activateSet 0 (some (.monster .mine 0)) [], .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle110_wins : (puzzle110 2900).Wins := by win_search

theorem puzzle110_lp2901 : ¬ (puzzle110 2901).Wins := by no_win_search

/-- 弱体化之假面在没有攻击的怪兽时不能发动；鼓舞只能以自己的怪兽为对象；喷水引擎只能以自己的鱼族·海龙族·水族怪兽为对象；
盾矛让守备力也上升 400；突进上升的攻击力在怪兽变成里侧表示之后就没有了（月之书） -/
theorem puzzle110_rules :
    ((State.setup { monsters := [cyberDragon.toMonster] } { spellTraps := [maskOfWeakness.toSet] }).run
      [.toBattle, .pass, .activateSet 0 (some (.monster .mine 0)) []]).isSome = false ∧
    [((State.setup { spellTraps := [inspiration.toSet] } { monsters := [cyberDragon.toMonster] }).run
        [.activateSet 0 (some (.monster .opp 0)) []]).isSome,
      ((State.setup { monsters := [cyberDragon.toMonster], spellTraps := [inspiration.toSet] } {}).run
        [.activateSet 0 (some (.monster .mine 0)) []]).isSome,
      ((State.setup { monsters := [cyberDragon.toMonster], hand := [aquaJet] } {}).run
        [.activate 0 (some (.monster .mine 0)) []]).isSome,
      ((State.setup { monsters := [crazyFish.toMonster], hand := [aquaJet] } {}).run
        [.activate 0 (some (.monster .mine 0)) []]).isSome] = [false, true, false, true] ∧
    ((State.setup { monsters := [cyberDragon.toMonster], spellTraps := [shieldSpear.toSet] } {}).run
      [.activateSet 0 (some (.monster .mine 0)) [], .pass, .pass]).map
      (fun s => (s.me.monsters.map (s.atkOf .mine), s.me.monsters.map (s.defOf .mine))) = some ([2500], [2000]) ∧
    ((State.setup { monsters := [cyberDragon.toMonster], hand := [rushRecklessly, bookOfMoon] } {}).run
      [.activate 0 (some (.monster .mine 0)) [], .pass, .pass, .activate 0 (some (.monster .mine 0)) [], .pass,
        .pass]).map (fun s => s.me.monsters.map fun m => (m.pos, m.atkBonus)) = some [(.faceDown, 0)] := by
  decide +kernel

/-- 进入战斗阶段，自己的第 1 只怪兽攻击对手的第 1 只怪兽，双方都不发动卡（残局 111～113 的规则检查用） -/
def battleOnce : List Action := [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]

/-! ## 残局 111：翻弄敌人的精灵剑士

自己场上有电子龙（2100 攻）和枪兵龙人（1500 攻）。对手场上有攻击表示的翻弄敌人的精灵剑士（1400 攻；
不会被和攻击力 1900 以上的怪兽的战斗破坏），2200 基本分。

电子龙攻击的话精灵剑士不会被破坏（700 伤害），还挡着直接攻击。先用枪兵龙人战斗破坏它（100），
电子龙再直接攻击（2100）。 -/

def puzzle111 (lp : Nat) : State :=
  State.setup { monsters := [cyberDragon.toMonster, lancerDragonute.toMonster] }
    { monsters := [obnoxiousCelticGuard.toMonster], lp }

/-- 枪兵龙人攻击翻弄敌人的精灵剑士，电子龙直接攻击 -/
theorem puzzle111_line :
    (puzzle111 2200).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle111_wins : (puzzle111 2200).Wins := by win_search

theorem puzzle111_lp2201 : ¬ (puzzle111 2201).Wins := by no_win_search

/-- 攻击力 1900 的恶魔士兵破坏不了翻弄敌人的精灵剑士（伤害照样有），1800 的长枪鳞虫可以；
精灵剑士攻击电子龙的话也不会被破坏，只是自己受到伤害；自然蜻蜓要对方攻击力 2000 以上才不会被破坏 -/
theorem puzzle111_rules :
    [(State.setup { monsters := [archfiendSoldier.toMonster] } { monsters := [obnoxiousCelticGuard.toMonster] }).run
        battleOnce,
      (State.setup { monsters := [lancerLindwurm.toMonster] } { monsters := [obnoxiousCelticGuard.toMonster] }).run
        battleOnce,
      (State.setup { monsters := [obnoxiousCelticGuard.toMonster] } { monsters := [cyberDragon.toMonster] }).run
        battleOnce,
      (State.setup { monsters := [archfiendSoldier.toMonster] } { monsters := [naturiaDragonfly.toMonster] }).run
        battleOnce].map
      (·.map fun s => (s.me.lp, s.opp.lp, s.me.monsters.map (·.name), s.opp.monsters.map (·.name))) =
      [some (8000, 7500, ["恶魔士兵"], ["翻弄敌人的精灵剑士"]), some (8000, 7600, ["长枪鳞虫"], []),
        some (7300, 8000, ["翻弄敌人的精灵剑士"], ["电子龙"]), some (8000, 7300, ["恶魔士兵"], [])] := by decide

/-! ## 残局 112：旋翼机人

自己场上有电子龙（2100 攻）、长枪鳞虫（1800 攻，贯穿）和枪兵龙人（1500 攻，贯穿）。对手场上有表侧守备表示的
旋翼机人（守备力 1000；每回合第一次要被战斗破坏时不会被破坏），3400 基本分。

旋翼机人要攻击两次才能破坏。让两只贯穿的怪兽去攻击它（800 + 500），电子龙留着直接攻击（2100）。
电子龙去攻击旋翼机人的话没有伤害，只有 800 + 1500 = 2300。 -/

def puzzle112 (lp : Nat) : State :=
  State.setup { monsters := [cyberDragon.toMonster, lancerLindwurm.toMonster, lancerDragonute.toMonster] }
    { monsters := [gyroid.toMonster .defense], lp }

/-- 长枪鳞虫、枪兵龙人攻击旋翼机人，电子龙直接攻击 -/
theorem puzzle112_line :
    (puzzle112 3400).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 2 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle112_wins : (puzzle112 3400).Wins := by win_search

theorem puzzle112_lp3401 : ¬ (puzzle112 3401).Wins := by no_win_search

/-- 盾翼怪鸟每回合 2 次不会被战斗破坏，第 3 次才被破坏；隆隆隆石人只在守备表示时不会被破坏；
和睦的使者保护着的话不用掉次数；变成里侧表示（月之书）之后次数重新计算 -/
theorem puzzle112_rules :
    (let s := State.setup {} { monsters := [shieldWing.toMonster .defense] };
      let s1 := s.battleDestroy .opp 0 2000;
      let s2 := s1.battleDestroy .opp 0 2000;
      let s3 := s2.battleDestroy .opp 0 2000;
      [s1, s2, s3].map (·.opp.monsters.map (·.proofUsed))) = [[1], [2], []] ∧
    [(State.setup { monsters := [cyberDragon.toMonster] } { monsters := [gogogoGolem.toMonster] }).run battleOnce,
      (State.setup { monsters := [cyberDragon.toMonster] } { monsters := [gogogoGolem.toMonster .defense] }).run
        battleOnce].map (·.map fun s => s.opp.monsters.map (·.proofUsed)) = [some [], some [1]] ∧
    (let s := State.setup {} { monsters := [gyroid.toMonster], battleProtected := true };
      (s.battleDestroy .opp 0 2000).opp.monsters.map (·.proofUsed)) = [0] ∧
    ((State.setup { hand := [bookOfMoon] } { monsters := [{ gyroid.toMonster with proofUsed := 1 }] }).run
      [.activate 0 (some (.monster .opp 0)) [], .pass, .pass]).map
      (·.opp.monsters.map fun m => (m.pos, m.proofUsed)) = some [(.faceDown, 0)] := by decide +kernel

/-! ## 残局 113：再生僵尸

自己场上有电子龙（2100 攻）和长枪鳞虫（1800 攻，贯穿），手卡是月之书。对手场上有攻击表示的再生僵尸
（1000 攻 / 1600 守；自己没有手卡、这张卡攻击表示时不会被战斗破坏），没有手卡，2300 基本分。

直接攻击再生僵尸只有 1100 + 800 = 1900 伤害，它也不会被破坏。用月之书把它变成里侧守备表示：长枪鳞虫攻击它，
翻开是守备表示，不再受保护，被破坏并造成 200 贯穿伤害，电子龙再直接攻击（2100）。 -/

def puzzle113 (lp : Nat) : State :=
  State.setup { monsters := [cyberDragon.toMonster, lancerLindwurm.toMonster], hand := [bookOfMoon] }
    { monsters := [rebornZombie.toMonster], lp }

/-- 月之书让再生僵尸变成里侧表示，长枪鳞虫攻击它，电子龙直接攻击 -/
theorem puzzle113_line :
    (puzzle113 2300).isLethal [.activate 0 (some (.monster .opp 0)) [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle113_wins : (puzzle113 2300).Wins := by win_search

theorem puzzle113_lp2301 : ¬ (puzzle113 2301).Wins := by no_win_search

/-- 再生僵尸在对手有手卡时被破坏；亚马逊格斗战士进行的战斗中对手不受伤害，亚马逊女王表侧表示时它（和女王自己）
不会被战斗破坏，女王里侧表示时不保护；武神器-足保护自己场上的兽战士族怪兽（牛头人），不保护自己；
重型战士攻击电子龙时自己不受伤害、也不被破坏（每回合 1 次） -/
theorem puzzle113_rules :
    [(State.setup { monsters := [cyberDragon.toMonster] } { monsters := [rebornZombie.toMonster] }).run battleOnce,
      (State.setup { monsters := [cyberDragon.toMonster] }
        { monsters := [rebornZombie.toMonster], hand := [beanSoldier] }).run battleOnce,
      (State.setup { monsters := [cyberDragon.toMonster] } { monsters := [amazonessFighter.toMonster] }).run
        battleOnce,
      (State.setup { monsters := [cyberDragon.toMonster] }
        { monsters := [amazonessFighter.toMonster, amazonessQueen.toMonster] }).run battleOnce,
      (State.setup { monsters := [cyberDragon.toMonster] }
        { monsters := [amazonessQueen.toMonster .faceDown, amazonessFighter.toMonster] }).run
        [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass],
      (State.setup { monsters := [cyberDragon.toMonster] }
        { monsters := [bujingiWolf.toMonster, battleOx.toMonster] }).run battleOnce,
      (State.setup { monsters := [cyberDragon.toMonster] }
        { monsters := [battleOx.toMonster, bujingiWolf.toMonster] }).run battleOnce,
      (State.setup { monsters := [fortressWarrior.toMonster] } { monsters := [cyberDragon.toMonster] }).run
        battleOnce].map
      (·.map fun s => (s.me.lp, s.opp.lp, s.me.monsters.map (·.name), s.opp.monsters.map (·.name))) =
      [some (8000, 6900, ["电子龙"], ["再生僵尸"]), some (8000, 6900, ["电子龙"], []), some (8000, 8000, ["电子龙"], []),
        some (8000, 8000, ["电子龙"], ["亚马逊格斗战士", "亚马逊女王"]), some (8000, 8000, ["电子龙"], ["亚马逊女王"]),
        some (8000, 7000, ["电子龙"], ["牛头人"]), some (8000, 7600, ["电子龙"], ["牛头人", "武神器-足"]),
        some (8000, 8000, ["重型战士"], ["电子龙"])] := by decide

/-! # 第三十六部分：仪式召唤

仪式怪兽（`MonsterSpec.ritual`）不能通常召唤，要用对应的仪式魔法（`SpellType.ritual`，效果 `.ritual f e`）仪式召唤：
从自己的手卡·场上解放等级合计足够的怪兽（里侧表示的也可以），从手卡把仪式怪兽特殊召唤。
仪式怪兽和素材在结算时选（`.choose (some (.ritual i hs fs d))`：手卡的第 `i` 张仪式怪兽，解放第 `hs` 张手卡和
自己的第 `fs` 只怪兽，`d` 为真时守备表示；编号都是仪式魔法离开手卡之后的）。

* 「等级合计直到 N 以上」（`e = false`，大部分仪式魔法）：合计不少于仪式怪兽的等级，而且去掉哪一只都不够，
  多余的素材不能解放；
* 「等级合计直到变成和仪式召唤的怪兽相同」（`e = true`，与奈落的契约这样的）：合计正好等于等级。

仪式怪兽没有正规仪式召唤过的话不能用其他方法特殊召唤（`Card.proper`）：从手卡丢弃、从卡组送去墓地的不能用死者苏生
复活；正规召唤过之后送去墓地或者除外的可以；回到手卡、卡组的话重新算作没有正规召唤过。 -/

/-! ## 残局 114：混沌的仪式

手卡是混沌的仪式（「混沌战士」的降临必需。从手卡·场上把等级合计直到 8 以上的怪兽解放）、
混沌战士（8 星仪式怪兽，3000 攻）和冥界的番人（4 星，1000 攻），这回合已经通常召唤过。自己场上有
电子龙（5 星，2100 攻）和里侧守备表示的战斗橄榄球员（4 星，1000 攻）。对手 5100 基本分，场上没有怪兽。

不仪式召唤的话，反转召唤战斗橄榄球员，一共 2100 + 1000 = 3100。解放电子龙的话只剩 3000 + 1000。
解放手卡的冥界的番人和里侧表示的战斗橄榄球员（4 + 4 = 8），混沌战士和电子龙一起攻击：5100 正好。
三只都解放不行：去掉一只还有 8 以上，多余的素材不能解放。 -/

def puzzle114 (lp : Nat) : State :=
  State.setup { hand := [blackLusterRitual, blackLusterSoldier5405694, guardianOfTheLabyrinth],
                monsters := [cyberDragon.toMonster, battleFootballer.toMonster .faceDown], normalSummoned := true }
    { lp }

/-- 发动混沌的仪式；结算时选手卡的混沌战士（仪式魔法离开之后是第 0 张），解放第 1 张手卡（冥界的番人）和
自己的第 1 只怪兽（战斗橄榄球员），攻击表示；电子龙和混沌战士直接攻击 -/
theorem puzzle114_line :
    (puzzle114 5100).isLethal [.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [1] [1] false)),
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle114_wins : (puzzle114 5100).Wins := by win_search

theorem puzzle114_lp5101 : ¬ (puzzle114 5101).Wins := by no_win_search

/-- 仪式召唤之后：两只素材和混沌的仪式在墓地，混沌战士在场上、算作正规召唤过 -/
theorem puzzle114_grave :
    ((puzzle114 5100).run [.activate 0 none, .pass, .pass, .choose (some (.ritual 0 [1] [1] false))]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.grave.map Card.name, s.me.hand.length,
        s.me.monsters.map (·.toCard.proper))) =
      some (["电子龙", "混沌战士"], ["冥界的番人", "战斗橄榄球员", "混沌的仪式"], 0, [true, true]) := by decide

/-- 仪式召唤的规则：多余的素材（三只合计 13，去掉一只还有 8 以上）和不够的素材（4）都不行；
手卡·场上的等级合计不够 8 的话混沌的仪式发动不了，手卡没有混沌战士的话也发动不了；
混沌战士不能解放两只通常召唤或者盖放 -/
theorem puzzle114_rules :
    [[.ritual 0 [1] [0, 1] false], [.ritual 0 [] [1] false], [.ritual 0 [1] [] false],
        [.ritual 0 [1] [0] false], [.ritual 0 [] [0, 1] true]].map
      (fun ts => ((puzzle114 5100).run ([.activate 0 none, .pass, .pass] ++ ts.map (.choose ∘ some))).isSome) =
      [false, false, false, true, true] ∧
    ((State.setup { hand := [blackLusterRitual, blackLusterSoldier5405694, guardianOfTheLabyrinth] } {}).step
      (.activate 0 none)).isNone ∧
    ((State.setup { hand := [blackLusterRitual, guardianOfTheLabyrinth, guardianOfTheLabyrinth] } {}).step
      (.activate 0 none)).isNone ∧
    [Action.summon 0 [0, 1], .set 0 [0, 1]].map (fun a =>
      ((State.setup { hand := [blackLusterSoldier5405694], monsters := [cyberDragon.toMonster, lancerDragonute.toMonster] }
        {}).step a).isSome) = [false, false] := by
  decide

/-! ## 残局 115：假面魔兽的仪式和与奈落的契约

手卡是一张仪式魔法、假面魔兽 鬼面修道士（暗属性 8 星仪式怪兽，3200 攻）和冥界的番人（4 星，1000 攻），
这回合已经通常召唤过。自己场上有电子龙（5 星，2100 攻）和岩石巨兵（3 星，1300 攻）。对手场上没有怪兽。

* 仪式魔法是假面魔兽的仪式（等级合计直到 8 以上）：解放电子龙和手卡的冥界的番人（5 + 4 = 9，去掉哪一只都不够 8），
  假面魔兽和岩石巨兵攻击：3200 + 1300 = 4500。
* 仪式魔法是与奈落的契约（等级合计正好等于仪式怪兽的等级）：合计正好 8 只有电子龙和岩石巨兵（5 + 3），
  只有 3200，不如不仪式召唤：2100 + 1300 = 3400。 -/

def puzzle115 (spell : Card) (lp : Nat) : State :=
  State.setup { hand := [spell, theMaskedBeast, guardianOfTheLabyrinth],
                monsters := [cyberDragon.toMonster, giantSoldierOfStone.toMonster], normalSummoned := true } { lp }

/-- 发动假面魔兽的仪式，解放手卡的冥界的番人和电子龙；岩石巨兵和假面魔兽直接攻击 -/
theorem puzzle115_line :
    (puzzle115 curseOfTheMaskedBeast 4500).isLethal [.activate 0 none, .pass, .pass,
      .choose (some (.ritual 0 [1] [0] false)), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle115_wins : (puzzle115 curseOfTheMaskedBeast 4500).Wins := by win_search

theorem puzzle115_lp4501 : ¬ (puzzle115 curseOfTheMaskedBeast 4501).Wins := by no_win_search

/-- 换成与奈落的契约的话只有 3400 -/
theorem puzzle115_contract :
    (puzzle115 contractWithTheAbyss 3400).Wins ∧ ¬ (puzzle115 contractWithTheAbyss 3401).Wins :=
  ⟨by win_search, by no_win_search⟩

/-- 与奈落的契约只能解放合计正好 8 的电子龙和岩石巨兵（守备表示也可以），电子龙和冥界的番人（9）不行；
假面魔兽的仪式两种都可以 -/
theorem puzzle115_rules :
    [contractWithTheAbyss, curseOfTheMaskedBeast].map (fun spell =>
      [Target.ritual 0 [1] [0] false, .ritual 0 [] [0, 1] true].map fun t =>
        ((puzzle115 spell 4500).run [.activate 0 none, .pass, .pass, .choose (some t)]).isSome) =
      [[false, true], [true, true]] := by decide

/-! ## 残局 116：仪式怪兽和死者苏生

手卡是死者苏生，自己场上有电子龙（2100 攻）。自己墓地有混沌战士（仪式怪兽，3000 攻；仪式召唤之后被破坏的），
对手墓地有假面魔兽 鬼面修道士（仪式怪兽，3200 攻；从手卡送去墓地的，没有正规召唤过）。对手 5100 基本分。

攻击力更高的假面魔兽没有正规仪式召唤过，死者苏生不能以它为对象；特殊召唤自己墓地的混沌战士，
和电子龙一起攻击：5100 正好。 -/

def puzzle116 (lp : Nat) : State :=
  State.setup { hand := [monsterReborn], monsters := [cyberDragon.toMonster],
                grave := [{ blackLusterSoldier5405694 with proper := true }] }
    { grave := [theMaskedBeast], lp }

/-- 死者苏生特殊召唤自己墓地的混沌战士；电子龙和混沌战士直接攻击 -/
theorem puzzle116_line :
    (puzzle116 5100).isLethal [.activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle116_wins : (puzzle116 5100).Wins := by win_search

theorem puzzle116_lp5101 : ¬ (puzzle116 5101).Wins := by no_win_search

/-- 混沌的仪式的场面（残局 114），再加上几张手卡和盖放的卡 -/
def chaosRitual (hand : List Card) (sts : List SetCard := []) : State :=
  State.setup { hand := [blackLusterRitual, blackLusterSoldier5405694, guardianOfTheLabyrinth] ++ hand,
                monsters := [cyberDragon.toMonster, battleFootballer.toMonster .faceDown], spellTraps := sts } {}

/-- 死者苏生不能以没有正规召唤过的假面魔兽为对象；仪式召唤的混沌战士被黑洞破坏之后可以用死者苏生复活；
被强制脱出装置送回手卡的话重新算作没有正规召唤过 -/
theorem puzzle116_rules :
    ((puzzle116 5100).step (.activate 0 (some (.grave .opp 0)))).isNone ∧
    ((chaosRitual [darkHole, monsterReborn]).run [.activate 0 none, .pass, .pass,
      .choose (some (.ritual 0 [1] [1] false)), .activate 0 none, .pass, .pass,
      .activate 0 (some (.grave .mine 4)), .pass, .pass]).map (·.me.monsters.map Monster.name) = some ["混沌战士"] ∧
    ((chaosRitual [] [compulsoryEvacuationDevice.toSet]).run [.activate 0 none, .pass, .pass,
      .choose (some (.ritual 0 [1] [1] false)), .activateSet 0 (some (.monster .mine 1)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.hand.map fun c => (c.name, c.proper))) =
      some (["电子龙"], [("混沌战士", false)]) := by decide

/-! # 第三十七部分：召唤无效

对手盖放的反击陷阱可以在回合玩家召唤怪兽之际（召唤之际的窗口 `Event.summoning`）把召唤无效
（时点 `Trigger.summoning`，效果 `.negateSummon f fate`）：通常召唤（上级召唤）、反转召唤和规则上的特殊召唤
（额外卡组的怪兽、诡术师这样的召唤手续、灵摆召唤）可以；死者苏生这样用效果的特殊召唤不行。召唤之际只能发动这样的卡，
而且只能作为连锁的第 1 环（ygopro 的 `aux.NegateSummonCondition`）。模型只在对手盖放着这样的卡的时候打开召唤之际的窗口，
只有对手可以发动（回合玩家不会无效自己的召唤），对手放弃的话召唤成功，和以前一样。

召唤被无效的怪兽没有召唤成功：

* 破坏（送去墓地）、除外，或者回到手卡（反冲）；不算正规召唤过（`Card.proper`），额外卡组的怪兽和仪式怪兽不能用
  死者苏生这样的效果复活；不算从场上离开（「从场上送去墓地时」的效果不诱发），灵摆怪兽送去墓地而不是额外卡组，
  超量素材送去墓地；反转召唤被无效的怪兽本来就在场上，和别的效果破坏一样；
* 通常召唤照样用掉了；「1 回合 1 次」的召唤手续还可以再用；这回合不算召唤过、特殊召唤过；
* 召唤成功时诱发的效果不发动，作为解放、素材的怪兽诱发的效果照样发动。

神之宣告、神之警告、神之通告这样的卡也可以在（某些）卡的效果发动时发动（`SumWhen.alt`），和魔宫的贿赂一样，
那个发动无效并破坏。 -/

/-! ## 残局 117：诡术师和基因狼人

手卡是诡术师（风属性 5 星，2000 攻。丢弃 1 张手卡，可以从手卡特殊召唤）、基因狼人（地属性 4 星，2000 攻）和
豌豆战士。双方场上都没有怪兽，对手盖放着 1 张反击陷阱。

丢弃豌豆战士特殊召唤诡术师，再通常召唤基因狼人：4000。对手盖放的是

* 反冲（通常召唤·反转召唤无效，回到手卡）：基因狼人的通常召唤被无效、回到手卡，这回合不能再通常召唤，
  只有诡术师的 2000；先通常召唤基因狼人也一样；
* 升天之黑角笛（对方只把 1 只怪兽特殊召唤之际）：诡术师被无效、破坏，只有基因狼人的 2000；
* 神之通告（特殊召唤，支付 1500 基本分）：无效诡术师的话对手的基本分少 1500，3500 以下还能赢；
* 神之宣告（支付一半基本分）：无效哪一只，剩下的 2000 都要打掉对手剩下的一半：4000，和没有陷阱一样；
* 混沌落穴（光·暗属性）：哪一只都无效不了；升天之角笛（解放自己的 1 只怪兽）：对手场上没有怪兽，发动不了：都是 4000。 -/

def puzzle117 (trap : Card) (lp : Nat) : State :=
  State.setup { hand := [theTricky, geneWarpedWarwolf, beanSoldier] } { lp, spellTraps := [trap.toSet] }

/-- 丢弃豌豆战士（诡术师离开手卡之后是第 1 张）特殊召唤诡术师，反冲无效不了特殊召唤；通常召唤基因狼人，
对手发动反冲，基因狼人回到手卡；诡术师直接攻击 -/
theorem puzzle117_line :
    (puzzle117 forcedBack 2000).isLethal [.proc 0 false [1], .pass, .pass, .summon 0 [], .activateSet 0 none [],
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle117_wins : (puzzle117 forcedBack 2000).Wins := by win_search

theorem puzzle117_lp2001 : ¬ (puzzle117 forcedBack 2001).Wins := by no_win_search

/-- 换成升天之黑角笛是 2000，神之通告是 3500 -/
theorem puzzle117_horn_strike :
    (puzzle117 blackHornOfHeaven 2000).Wins ∧ ¬ (puzzle117 blackHornOfHeaven 2001).Wins ∧
    (puzzle117 solemnStrike 3500).Wins ∧ ¬ (puzzle117 solemnStrike 3501).Wins :=
  ⟨by win_search, by no_win_search, by win_search, by no_win_search⟩

/-- 换成神之宣告、混沌落穴、升天之角笛都是 4000，和没有陷阱一样 -/
theorem puzzle117_judgment :
    (puzzle117 solemnJudgment 4000).Wins ∧ ¬ (puzzle117 solemnJudgment 4001).Wins ∧
    (puzzle117 chaosTrapHole 4000).Wins ∧ ¬ (puzzle117 chaosTrapHole 4001).Wins ∧
    (puzzle117 hornOfHeaven 4000).Wins ∧ ¬ (puzzle117 hornOfHeaven 4001).Wins :=
  ⟨by win_search, by no_win_search, by win_search, by no_win_search, by win_search, by no_win_search⟩

/-- 召唤之际的窗口只有对手能发动，只在对手盖放着能无效这种召唤的卡时打开：通常召唤基因狼人，盖放着反冲的话对手先行动，
盖放着升天之黑角笛的话直接召唤成功（轮到自己）。反冲无效的基因狼人回到手卡（放在最后），这回合的通常召唤已经用掉；
升天之黑角笛无效的诡术师送去墓地（作为代价丢弃的豌豆战士已经在墓地），不算这回合特殊召唤过，还可以通常召唤 -/
theorem puzzle117_rules :
    [forcedBack, blackHornOfHeaven].map (fun t => ((puzzle117 t 8000).run [.summon 1 []]).map State.actor) =
      [some .opp, some .mine] ∧
    ((puzzle117 forcedBack 8000).run [.summon 1 [], .activateSet 0 none [], .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.hand.map Card.name, s.me.normalSummoned, (s.step (.summon 1 [])).isSome)) =
      some (0, ["诡术师", "豌豆战士", "基因狼人"], true, false) ∧
    ((puzzle117 blackHornOfHeaven 8000).run [.proc 0 false [1], .activateSet 0 none [], .pass, .pass]).map
      (fun s => (s.me.monsters.length, s.me.grave.map Card.name, s.me.specials.length, (s.step (.summon 0 [])).isSome)) =
      some (0, ["豌豆战士", "诡术师"], 0, true) := by decide

/-! ## 残局 118：神之警告

手卡是死者苏生和基因狼人（2000 攻），自己墓地有恶魔召唤（2500 攻），双方场上都没有怪兽。对手盖放着神之警告
（支付 2000 基本分：怪兽的召唤·反转召唤·特殊召唤无效并破坏，或者包含特殊召唤怪兽效果的卡的发动无效并破坏）。

没有神之警告的话死者苏生特殊召唤恶魔召唤，通常召唤基因狼人：4500。神之警告无效不了死者苏生的特殊召唤
（效果的特殊召唤），但是可以无效死者苏生的发动：对手支付 2000，只剩基因狼人的 2000：4000。先通常召唤基因狼人的话，
对手留着神之警告等死者苏生：还是 4000。
换成神之通告（只能无效特殊召唤和怪兽效果的发动）什么都无效不了：4500；神之宣告：4000；反冲（无效通常召唤）：2500。 -/

def puzzle118 (trap : Card) (lp : Nat) : State :=
  State.setup { hand := [monsterReborn, geneWarpedWarwolf], grave := [summonedSkull] } { lp, spellTraps := [trap.toSet] }

/-- 发动死者苏生，对手连锁神之警告（支付 2000）把它无效；通常召唤基因狼人直接攻击 -/
theorem puzzle118_line :
    (puzzle118 solemnWarning 4000).isLethal [.activate 0 (some (.grave .mine 0)), .activateSet 0 none [], .pass, .pass,
      .summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle118_wins : (puzzle118 solemnWarning 4000).Wins := by win_search

theorem puzzle118_lp4001 : ¬ (puzzle118 solemnWarning 4001).Wins := by no_win_search

/-- 换成神之通告是 4500，神之宣告是 4000，反冲是 2500 -/
theorem puzzle118_others :
    (puzzle118 solemnStrike 4500).Wins ∧ ¬ (puzzle118 solemnStrike 4501).Wins ∧
    (puzzle118 solemnJudgment 4000).Wins ∧ ¬ (puzzle118 solemnJudgment 4001).Wins ∧
    (puzzle118 forcedBack 2500).Wins ∧ ¬ (puzzle118 forcedBack 2501).Wins :=
  ⟨by win_search, by no_win_search, by win_search, by no_win_search, by win_search, by no_win_search⟩

/-- 两只暗黑之剑超量召唤的宝石骑士·珍珠，召唤被神之通告无效（对手支付 1500）：珍珠送去墓地，没有正规召唤过，
死者苏生不能以它为对象（只能选第 1、2 张，两只超量素材）；超量素材也送去墓地。
对手盖放着神之宣告和和睦的使者的话，召唤之际只能发动神之宣告；对手放弃之后召唤成功，轮到自己 -/
theorem puzzle118_rules :
    let s := State.setup { hand := [monsterReborn], monsters := [darkBlade.toMonster, darkBlade.toMonster],
                           extra := [gemKnightPearl] } { spellTraps := [solemnStrike.toSet] }
    (s.run [.extraSummon 0 [0, 1] false, .activateSet 0 none [], .pass, .pass]).map
        (fun s => (s.me.monsters.length, s.me.grave.map fun c => (c.name, c.proper), s.opp.lp,
          [0, 1, 2].map fun i => (s.step (.activate 0 (some (.grave .mine i)))).isSome)) =
      some (0, [("宝石骑士·珍珠", false), ("暗魔界的战士 暗黑之剑", true), ("暗魔界的战士 暗黑之剑", true)], 6500,
        [false, true, true]) ∧
    let t := State.setup { hand := [geneWarpedWarwolf] } { spellTraps := [solemnJudgment.toSet, waboku.toSet] }
    [Action.activateSet 0 none [], .activateSet 1 none []].map (fun a => ((t.run [.summon 0 []]).bind (·.step a)).isSome) =
      [true, false] ∧
    ((t.run [.summon 0 [], .pass]).map State.actor) = some .mine := by decide

/-! # 第三十八部分：改变表示形式

改变表示形式的效果：`Effect.positions` 改变一方或双方场上的所有怪兽，`Effect.repos` 改变作为对象的 1 只怪兽，
`PosMap` 写着每种表示形式变成什么。魔法陷阱有伊塔库亚的暴风、重力解除（表侧表示的怪兽攻击 ↔ 守备）、地震、
进入禁止！No Entry！！（攻击表示的变成守备表示）、沙漠之光（自己的怪兽都变成表侧守备表示）、卡片反转者（对方的怪兽：
里侧表示的变成表侧攻击表示，其他的攻击 ↔ 守备）、『攻击』封禁、太阳之书；怪兽有重力球（反转）、巴尔萨斯异虫
（通常召唤成功时，必须发动）、星圣·毕星团和侍刀男爵（起动效果）。和 ygopro 一样：

* 连接怪兽不会改变表示形式；没有会改变的怪兽的话不能发动；
* 里侧表示的怪兽被效果翻成表侧表示时，反转效果诱发（`State.flipTo`）；
* 被效果改变表示形式不算「改变过表示形式」：这回合没有召唤、没有手动改变过表示形式、没有攻击过的怪兽，
  还可以在主要阶段手动改回来；
* 攻击宣言之后攻击怪兽变成守备表示的话攻击取消（`State.attackValid`），战斗阶段不能手动改回来。 -/

/-! ## 残局 119：进入禁止！No Entry！！

自己场上有暗魔界的战士 暗黑之剑（1800 攻，攻击表示，不是这回合召唤的），手卡是旋风和豌豆战士（1400 攻）；
对手场上没有怪兽，盖放着进入禁止！No Entry！！（场上的攻击表示怪兽全部变成守备表示）。

直接攻击的话，对手在攻击宣言时发动：攻击取消，怪兽都变成守备表示，战斗阶段改不回来，一点伤害都没有。
先发动旋风：对手连锁发动，暗黑之剑变成守备表示，但是被效果改变表示形式不妨碍手动改回来；再通常召唤豌豆战士：
1800 + 1400 = 3200。先召唤豌豆战士的话，对手在召唤成功后发动，这回合召唤的豌豆战士改不回来：只有 1800。
换成伊塔库亚的暴风、重力解除也是 3200；沙漠之光只改变对手自己的怪兽，发动不了，也是 3200。 -/

def puzzle119 (trap : Card) (lp : Nat) : State :=
  State.setup { hand := [mysticalSpaceTyphoon, beanSoldier], monsters := [darkBlade.toMonster] }
    { lp, spellTraps := [trap.toSet] }

/-- 发动旋风，对手连锁进入禁止！No Entry！！；暗黑之剑改回攻击表示，通常召唤豌豆战士，两只直接攻击 -/
theorem puzzle119_line :
    (puzzle119 noEntry 3200).isLethal [.activate 0 (some (.spellTrap .opp 0)), .activateSet 0 none [], .pass, .pass,
      .changePosition 0, .summon 0 [], .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide +kernel

theorem puzzle119_wins : (puzzle119 noEntry 3200).Wins := by win_search

theorem puzzle119_lp3201 : ¬ (puzzle119 noEntry 3201).Wins := by no_win_search

/-- 换成伊塔库亚的暴风也是 3200 -/
theorem puzzle119_windstorm :
    (puzzle119 windstormOfEtaqua 3200).Wins ∧ ¬ (puzzle119 windstormOfEtaqua 3201).Wins :=
  ⟨by win_search, by no_win_search⟩

/-- 换成重力解除也是 3200 -/
theorem puzzle119_zeroGravity :
    (puzzle119 zeroGravity 3200).Wins ∧ ¬ (puzzle119 zeroGravity 3201).Wins := ⟨by win_search, by no_win_search⟩

/-- 换成沙漠之光（发动不了）也是 3200 -/
theorem puzzle119_desertSunlight :
    (puzzle119 desertSunlight 3200).Wins ∧ ¬ (puzzle119 desertSunlight 3201).Wins := ⟨by win_search, by no_win_search⟩

/-- 攻击宣言时对手发动进入禁止！No Entry！！：暗黑之剑变成守备表示，攻击取消（对手的基本分不变），轮到自己，
也不能再攻击了。召唤豌豆战士之后对手发动的话，暗黑之剑还可以手动改回攻击表示，这回合召唤的豌豆战士不行。
伊塔库亚的暴风改变不了连接怪兽（流量幽灵）的表示形式，自己场上只有它的话对手发动不了 -/
theorem puzzle119_rules :
    ((puzzle119 noEntry 8000).run [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none [], .pass,
      .pass]).map (fun s => (s.me.monsters.map (·.pos), s.opp.lp, s.actor, (s.step (.attack 0 none)).isSome)) =
      some ([.defense], 8000, .mine, false) ∧
    ((puzzle119 noEntry 8000).run [.summon 1 [], .pass, .activateSet 0 none [], .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.pos), [0, 1].map fun i => (s.step (.changePosition i)).isSome)) =
      some ([.defense, .defense], [true, false]) ∧
    [trafficGhost, darkBlade].map (fun c =>
      ((State.setup { monsters := [c.toMonster] } { spellTraps := [windstormOfEtaqua.toSet] }).run [.toBattle, .pass]).map
        fun s => (s.step (.activateSet 0 none [])).isSome) = [some false, some true] := by decide

/-! ## 残局 120：卡片反转者和重力球

自己场上有基因狼人（2000 攻，攻击表示，不是这回合召唤的）；手卡是卡片反转者（把 1 张手卡送去墓地发动：
对方场上的怪兽全部改变表示形式，里侧守备表示的变成表侧攻击表示）和蟹龟（仪式怪兽，不能通常召唤）。
对手场上有里侧守备表示的重力球（1100 攻 / 700 守。反转：对方场上的表侧表示怪兽全部改变表示形式）和
守备表示的人造木人18（500 攻 / 2500 守）。

攻击守备表示的怪兽没有伤害。把蟹龟送去墓地发动卡片反转者：重力球和人造木人18 都变成表侧攻击表示；
重力球被翻开，反转效果诱发（对手的效果），基因狼人变成守备表示。它不是这回合召唤的，还可以手动改回攻击表示，
攻击人造木人18：1500。换成太阳之书只能翻开重力球（人造木人18 还是守备表示），攻击重力球：900；
『攻击』封禁（对方的表侧攻击表示怪兽）、暗之拜访（要丢弃 2 张手卡）发动不了，一点伤害都没有。 -/

def puzzle120 (spell : Card) (lp : Nat) : State :=
  State.setup { hand := [spell, crabTurtle], monsters := [geneWarpedWarwolf.toMonster] }
    { lp, monsters := [graviticOrb.toMonster .faceDown, woodborgInpachi.toMonster .defense] }

/-- 把蟹龟送去墓地发动卡片反转者；对手的重力球的反转效果把基因狼人变成守备表示，手动改回来，攻击人造木人18 -/
theorem puzzle120_line :
    (puzzle120 cardRotator 1500).isLethal [.activate 0 none [0], .pass, .pass, .trigger 0 none, .pass, .pass,
      .changePosition 0, .toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle120_wins : (puzzle120 cardRotator 1500).Wins := by win_search

theorem puzzle120_lp1501 : ¬ (puzzle120 cardRotator 1501).Wins := by no_win_search

/-- 换成太阳之书是 900；『攻击』封禁、暗之拜访发动不了，一点伤害都没有 -/
theorem puzzle120_others :
    (puzzle120 bookOfTaiyou 900).Wins ∧ ¬ (puzzle120 bookOfTaiyou 901).Wins ∧
    ¬ (puzzle120 blockAttack 1).Wins ∧ ¬ (puzzle120 darknessApproaches 1).Wins :=
  ⟨by win_search, by no_win_search, by no_win_search, by no_win_search⟩

/-- 卡片反转者处理完：对手的两只怪兽都是表侧攻击表示，被翻开的重力球的反转效果等着对手发动；
它把基因狼人变成守备表示之后，基因狼人还可以手动改变表示形式 -/
theorem puzzle120_rules :
    ((puzzle120 cardRotator 8000).run [.activate 0 none [0], .pass, .pass]).map
      (fun s => (s.opp.monsters.map (·.pos), s.me.grave.map Card.name, s.actor, s.pending.length)) =
      some ([.attack, .attack], ["蟹龟", "卡片反转者"], .opp, 1) ∧
    ((puzzle120 cardRotator 8000).run [.activate 0 none [0], .pass, .pass, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.monsters.map (·.pos), (s.step (.changePosition 0)).isSome)) = some ([.defense], true) := by
  decide

/-! ## 残局 121：侍刀男爵和巴尔萨斯异虫

自己场上有侍刀男爵（1600 攻，不是这回合召唤的。1 回合 1 次：对方场上 1 只守备表示的怪兽变成表侧攻击表示），
手卡是巴尔萨斯异虫（1400 攻。通常召唤成功时必须发动：场上 1 只守备表示的怪兽变成表侧攻击表示）。
对手场上只有里侧守备表示的重力球（1100 攻 / 700 守。反转：对方场上的表侧表示怪兽全部改变表示形式）。

先用侍刀男爵的效果翻开重力球：它的反转效果只把侍刀男爵变成守备表示，手动改回来；再通常召唤巴尔萨斯异虫，
场上没有守备表示的怪兽，它的效果不发动：侍刀男爵攻击重力球（500），巴尔萨斯异虫直接攻击（1400）：1900。
先召唤巴尔萨斯异虫的话，它的效果必须以重力球为对象，重力球翻开时巴尔萨斯异虫也变成守备表示，
这回合召唤的改不回来：只有 500。战斗阶段攻击里侧表示的重力球的话，反转效果在战斗之后把攻击怪兽变成守备表示。 -/

def puzzle121 (lp : Nat) : State :=
  State.setup { hand := [wormBarses], monsters := [samuraiSwordBaron.toMonster] }
    { lp, monsters := [graviticOrb.toMonster .faceDown] }

/-- 侍刀男爵的效果翻开重力球，重力球的反转效果把侍刀男爵变成守备表示，手动改回来；通常召唤巴尔萨斯异虫
（效果没有对象，不能发动，放弃）；侍刀男爵攻击重力球，巴尔萨斯异虫直接攻击 -/
theorem puzzle121_line :
    (puzzle121 1900).isLethal [.ignite 0 [] (some (.monster .opp 0)), .pass, .pass, .trigger 0 none, .pass, .pass,
      .changePosition 0, .summon 0 [], .pass, .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle121_wins : (puzzle121 1900).Wins := by win_search

theorem puzzle121_lp1901 : ¬ (puzzle121 1901).Wins := by no_win_search

/-- 先召唤巴尔萨斯异虫的话，它的效果必须发动（不能放弃），只能以里侧守备表示的重力球为对象；重力球的反转效果
把自己的两只怪兽都变成守备表示，侍刀男爵可以手动改回来，这回合召唤的巴尔萨斯异虫不行 -/
theorem puzzle121_rules :
    ((puzzle121 8000).run [.summon 0 []]).map
      (fun s => ([some (Target.monster .opp 0), some (.monster .mine 0), some (.monster .mine 1), none].map
        fun t => (s.step (.trigger 0 t)).isSome, (s.step .pass).isSome)) =
      some ([true, false, false, false], false) ∧
    ((puzzle121 8000).run [.summon 0 [], .trigger 0 (some (.monster .opp 0)), .pass, .pass, .trigger 0 none, .pass,
      .pass]).map (fun s => (s.me.monsters.map (·.pos), [0, 1].map fun i => (s.step (.changePosition i)).isSome)) =
      some ([.defense, .defense], [true, false]) := by decide

/-! # 第三十九部分：抽卡和丢弃

抽卡和丢弃的效果：天使的施舍（`Effect.drawDiscard`：抽 3 张，然后从抽卡之后的手卡里选 2 张丢弃）、成金哥布林和
强欲的赠物（`Effect.draws`：自己抽、对方抽，自己真的抽到了的话对方回复基本分）、手札抹杀和变形壶
（`Effect.handReset`：双方丢弃全部手卡，再抽丢弃的张数或者 5 张）、骸骨天使（反转：抽 1 张）、冰结界的番人 冰凤
（被战斗破坏送去墓地时抽 1 张）。和 ygopro 一样：

* 发动时要卡组的张数够：天使的施舍 3 张，成金哥布林 1 张，强欲的赠物是对方 2 张，手札抹杀是自己手卡的张数
  （这张卡不算）而且双方手卡合计 1 张以上；
* 天使的施舍抽到 3 张才丢弃，丢弃的卡在结算时从抽卡之后的手卡里选（`.choose (some (.discard 编号))`，
  抽到的卡排在原来的手卡后面）；成金哥布林抽到了才让对方回复；
* 卡组不够时 ygopro 的玩家会输，这个模型只是抽完为止（见 `YuGiOh/Basic.lean` 的简化）。 -/

/-! ## 残局 122：天使的施舍

自己场上没有怪兽，手卡是天使的施舍和蟹龟（仪式怪兽，不能通常召唤）；卡组从上往下是豌豆战士（1400 攻）、死者苏生、
青眼白龙（3000 攻，8 星：没有解放的怪兽不能通常召唤）。对手场上什么都没有。

发动天使的施舍抽 3 张：手卡是蟹龟、豌豆战士、死者苏生、青眼白龙，选 2 张丢弃。丢弃蟹龟和青眼白龙，用死者苏生
特殊召唤青眼白龙，再通常召唤豌豆战士：3000 + 1400 = 4400。丢弃豌豆战士的话只有 3000，丢弃死者苏生的话只有 1400。
卡组只有 2 张的话天使的施舍发动不了。 -/

def puzzle122 (deck : List Card) (lp : Nat) : State :=
  State.setup { hand := [gracefulCharity, crabTurtle], deck } { lp }

/-- 卡组：豌豆战士、死者苏生、青眼白龙 -/
def puzzle122Deck : List Card := [beanSoldier, monsterReborn, blueEyesWhiteDragon]

/-- 发动天使的施舍，丢弃第 0 张（蟹龟）和第 3 张（青眼白龙）；死者苏生特殊召唤青眼白龙，通常召唤豌豆战士 -/
theorem puzzle122_line :
    (puzzle122 puzzle122Deck 4400).isLethal [.activate 0 none, .pass, .pass, .choose (some (.discard [0, 3])),
      .activate 1 (some (.grave .mine 1)), .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] =
      true := by decide

theorem puzzle122_wins : (puzzle122 puzzle122Deck 4400).Wins := by win_search

theorem puzzle122_lp4401 : ¬ (puzzle122 puzzle122Deck 4401).Wins := by no_win_search

/-- 天使的施舍结算时要选 2 张丢弃（编号是抽卡之后的手卡：蟹龟、豌豆战士、死者苏生、青眼白龙），不能不选，
不能只选 1 张；丢弃的 2 张和天使的施舍进墓地。卡组只有 2 张的话不能发动 -/
theorem puzzle122_rules :
    ((puzzle122 puzzle122Deck 8000).run [.activate 0 none, .pass, .pass]).map
      (fun s => ([none, some (Target.discard [3]), some (.discard [0, 3]), some (.discard [1, 2]),
          some (.discard [0, 4])].map fun t => (s.step (.choose t)).isSome)) =
      some [false, false, true, true, false] ∧
    ((puzzle122 puzzle122Deck 8000).run [.activate 0 none, .pass, .pass, .choose (some (.discard [0, 3]))]).map
      (fun s => (s.me.hand.map Card.name, s.me.grave.map Card.name, s.me.deck.length)) =
      some (["豌豆战士", "死者苏生"], ["蟹龟", "青眼白龙", "天使的施舍"], 0) ∧
    ((puzzle122 [monsterReborn, blueEyesWhiteDragon] 8000).step (.activate 0 none)).isSome = false := by decide

/-! ## 残局 123：冰结界的番人 冰凤和成金哥布林

自己场上有冰结界的番人 冰凤（300 攻）和暗魔界的战士 暗黑之剑（1800 攻），都不是这回合召唤的；手卡是成金哥布林；
卡组只有 1 张火球（给与对方 500 伤害）。对手场上有攻击表示的杂技猴（1000 攻）。

冰凤先攻击杂技猴，被战斗破坏送去墓地，效果抽 1 张：火球。暗黑之剑攻击杂技猴（800），第二主要阶段发动火球（500）：
1300。先发动成金哥布林的话抽到火球，对手回复 1000：800 + 300 + 500 − 1000 = 600。
暗黑之剑先攻击的话杂技猴没了，冰凤只能直接攻击：800 + 300 = 1100。 -/

def puzzle123 (lp : Nat) : State :=
  State.setup { hand := [upstartGoblin], deck := [hinotama],
                monsters := [blizzedDefenderOfTheIceBarrier.toMonster, darkBlade.toMonster] }
    { lp, monsters := [acrobatMonkey.toMonster] }

/-- 冰凤攻击杂技猴，被破坏，抽到火球；暗黑之剑攻击杂技猴；第二主要阶段发动火球 -/
theorem puzzle123_line :
    (puzzle123 1300).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass, .toMain2,
      .activate 1 none, .pass, .pass] = true := by decide

theorem puzzle123_wins : (puzzle123 1300).Wins := by win_search

theorem puzzle123_lp1301 : ¬ (puzzle123 1301).Wins := by no_win_search

/-- 成金哥布林：自己抽 1 张，对手回复 1000；卡组没有卡的话不能发动。冰凤被战斗破坏之后抽卡的效果必须发动 -/
theorem puzzle123_rules :
    ((puzzle123 8000).run [.activate 0 none, .pass, .pass]).map (fun s => (s.me.hand.map Card.name, s.opp.lp)) =
      some (["火球"], 9000) ∧
    ((State.setup { hand := [upstartGoblin] } {}).step (.activate 0 none)).isSome = false ∧
    ((puzzle123 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map Pend.name, (s.step .pass).isSome)) = some (["冰结界的番人 冰凤"], false) := by decide

/-! ## 残局 124：手札抹杀和栗子球

自己场上有暗魔界的战士 暗黑之剑（1800 攻，不是这回合召唤的），手卡是手札抹杀、蟹龟（仪式怪兽，不能通常召唤）和
青眼白龙（没有解放的怪兽不能通常召唤）；卡组从上往下是豌豆战士（1400 攻）、基因狼人（2000 攻）。
对手手卡是栗子球（伤害计算时丢弃：那次战斗的伤害变成 0），卡组是 2 张杂技猴。

不发动手札抹杀的话，暗黑之剑的攻击被栗子球挡住，一点伤害都没有。发动手札抹杀：自己丢弃蟹龟和青眼白龙抽 2 张
（豌豆战士、基因狼人），对手丢弃栗子球抽 1 张杂技猴。通常召唤基因狼人：1800 + 2000 = 3800。
对手卡组最上面是另一张栗子球的话，对手又拿到栗子球：只有 1800（对手挡住基因狼人的攻击）。
换成变形壶（自己场上里侧守备表示，不是这回合放的，反转召唤：双方丢弃全部手卡，各抽 5 张）也能丢掉栗子球。 -/

def puzzle124 (oppDeck : List Card) (lp : Nat) : State :=
  State.setup { hand := [cardDestruction, crabTurtle, blueEyesWhiteDragon], deck := [beanSoldier, geneWarpedWarwolf],
                monsters := [darkBlade.toMonster] }
    { lp, hand := [kuriboh], deck := oppDeck }

/-- 发动手札抹杀；通常召唤基因狼人，两只直接攻击 -/
theorem puzzle124_line :
    (puzzle124 [acrobatMonkey, acrobatMonkey] 3800).isLethal [.activate 0 none, .pass, .pass, .summon 1 [], .pass,
      .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide

theorem puzzle124_wins : (puzzle124 [acrobatMonkey, acrobatMonkey] 3800).Wins := by win_search

theorem puzzle124_lp3801 : ¬ (puzzle124 [acrobatMonkey, acrobatMonkey] 3801).Wins := by no_win_search

/-- 对手卡组最上面是栗子球的话只有 1800 -/
theorem puzzle124_kuriboh :
    (puzzle124 [kuriboh, acrobatMonkey] 1800).Wins ∧ ¬ (puzzle124 [kuriboh, acrobatMonkey] 1801).Wins :=
  ⟨by win_search, by no_win_search⟩

/-- 手札抹杀：自己丢弃 2 张抽 2 张，对手丢弃 1 张抽 1 张，丢弃的卡按手卡的顺序进墓地。
双方都没有别的手卡的话不能发动（手札抹杀自己不算）。变形壶反转召唤：双方丢弃全部手卡，各抽 5 张（卡组不够就抽完） -/
theorem puzzle124_rules :
    ((puzzle124 [acrobatMonkey, acrobatMonkey] 8000).run [.activate 0 none, .pass, .pass]).map
      (fun s => (s.me.hand.map Card.name, s.me.grave.map Card.name, s.opp.hand.map Card.name, s.opp.grave.map Card.name,
        s.opp.deck.length)) =
      some (["豌豆战士", "基因狼人"], ["蟹龟", "青眼白龙", "手札抹杀"], ["杂技猴"], ["栗子球"], 1) ∧
    ((State.setup { hand := [cardDestruction], deck := [beanSoldier] } { deck := [beanSoldier] }).step
      (.activate 0 none)).isSome = false ∧
    ((State.setup { hand := [crabTurtle], deck := [beanSoldier, geneWarpedWarwolf], monsters := [morphingJar.toMonster .faceDown] }
      { hand := [kuriboh], deck := [acrobatMonkey] }).run [.changePosition 0, .trigger 0 none, .pass, .pass]).map
      (fun s => (s.me.hand.map Card.name, s.me.grave.map Card.name, s.opp.hand.map Card.name)) =
      some (["豌豆战士", "基因狼人"], ["蟹龟"], ["杂技猴"]) := by decide

/-! # 第四十部分：战斗破坏对方怪兽时

「这张卡战斗破坏对方怪兽时」的诱发效果（`TrigWhen.destroysByBattle`）：死魔袋獾（从卡组把 1 只 4 星以下的兽族怪兽
加入手卡）、长毛兽化石（战斗破坏对方怪兽送去墓地时，给与对方 400 伤害）。和 ygopro 一样：

* 和被破坏的怪兽「送去墓地时」的效果一起处理（按 SEGOC 的顺序组成连锁）；
* 这张卡要还在场上：两只怪兽互相破坏的话不诱发（ygopro 的条件 `aux.bdocon`、`aux.bdogcon` 要 `c:IsRelateToBattle()`）；
* 「送去墓地时」的效果在被破坏的是衍生物、灵摆怪兽（表侧表示加入额外卡组）时不诱发。 -/

/-! ## 残局 125：死魔袋獾和加农炮兵

自己场上有死魔袋獾（1700 攻）和加农炮兵（1400 攻。解放自己 1 只怪兽：给与对方 500 伤害），都不是这回合召唤的，
这回合还没有通常召唤，手卡没有卡；卡组是豌豆战士（战士族）和暗黑之狂犬（4 星兽族）。
对手场上有攻击表示的斩首的美女（1600 攻）。

死魔袋獾攻击斩首的美女（100），效果把暗黑之狂犬加入手卡；加农炮兵直接攻击（1400）。第二主要阶段通常召唤暗黑之狂犬，
加农炮兵解放暗黑之狂犬、死魔袋獾和自己（1500）：一共 3000。加农炮兵打不过斩首的美女，要死魔袋獾先破坏它。
卡组里没有兽族怪兽的话只有 2500。 -/

def puzzle125 (deck : List Card) (lp : Nat) : State :=
  State.setup { deck, monsters := [desmanianDevil.toMonster, cannonSoldier.toMonster] }
    { lp, monsters := [beautifulHeadhuntress.toMonster] }

/-- 卡组：豌豆战士、暗黑之狂犬 -/
def puzzle125Deck : List Card := [beanSoldier, madDogOfDarkness]

/-- 死魔袋獾攻击斩首的美女，效果把暗黑之狂犬（卡组第 1 张）加入手卡；加农炮兵直接攻击；第二主要阶段通常召唤暗黑之狂犬，
加农炮兵（第 1 只）解放暗黑之狂犬（第 2 只）、死魔袋獾（第 0 只），最后解放自己 -/
theorem puzzle125_line :
    (puzzle125 puzzle125Deck 3000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 1 false)), .attack 1 none, .pass, .pass, .pass, .pass,
      .toMain2, .summon 0 [], .pass, .pass, .ignite 1 [2] none, .pass, .pass, .ignite 1 [0] none, .pass, .pass,
      .ignite 0 [0] none, .pass, .pass] = true := by decide

theorem puzzle125_wins : (puzzle125 puzzle125Deck 3000).Wins := by win_search

theorem puzzle125_lp3001 : ¬ (puzzle125 puzzle125Deck 3001).Wins := by no_win_search

/-- 卡组里没有兽族怪兽的话只有 2500 -/
theorem puzzle125_noBeast : (puzzle125 [beanSoldier] 2500).Wins ∧ ¬ (puzzle125 [beanSoldier] 2501).Wins :=
  ⟨by win_search, by no_win_search⟩

/-- 死魔袋獾的效果是选发效果（可以不发动）；结算时只能选兽族怪兽（豌豆战士是战士族）。
和攻击力相同的暗杀者（1700 攻）互相破坏的话不诱发 -/
theorem puzzle125_rules :
    ((puzzle125 puzzle125Deck 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun s => (s.pending.map Pend.name, (s.step .pass).isSome)) = some (["死魔袋獾"], true) ∧
    ((puzzle125 puzzle125Deck 8000).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass]).map
      (fun s => [0, 1].map fun i => (s.step (.choose (some (.deck i false)))).isSome) = some [false, true] ∧
    ((State.setup { monsters := [desmanianDevil.toMonster], deck := [madDogOfDarkness] }
      { monsters := [ansatsu.toMonster] }).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass]).map (fun s => (s.me.monsters.length, s.opp.monsters.length, s.pending.length)) = some (0, 0, 0) := by
  decide

end YuGiOh.Puzzles
