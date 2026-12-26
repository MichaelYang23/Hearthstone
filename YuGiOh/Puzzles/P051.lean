import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 51～75

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 51：篝火和月之书

手卡是两张篝火，盖着魔法干扰阵；卡组里有火炎木人18（1850 攻）。对手盖着月之书（以场上 1 只表侧表示怪兽为对象，
那只怪兽变成里侧守备表示）。

发动篝火拿火炎木人18，通常召唤；对手发动月之书的话，丢弃第二张篝火发动魔法干扰阵：1850 正好。
第二张篝火这回合不能发动，但还能作为魔法干扰阵的代价丢弃。只有一张篝火的话，召唤之后手卡空了，
魔法干扰阵发动不了，1 点伤害也打不出。 -/

def puzzle51 (hand : List Card) (lp : Nat) : State :=
  State.setup { hand, deck := [blazingInpachi], spellTraps := [magicJammer.toSet] }
    { lp, spellTraps := [bookOfMoon.toSet] }

/-- 篝火拿火炎木人18，通常召唤；对手发动月之书，丢弃篝火发动魔法干扰阵；直接攻击 -/
theorem puzzle51_line :
    (puzzle51 [bonfire, bonfire] 1850).isLethal [.activate 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .summon 1 [], .pass, .activateSet 0 (some (.monster .mine 0)), .activateSet 0 none [0], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle51_wins : (puzzle51 [bonfire, bonfire] 1850).Wins := by win_search

theorem puzzle51_lp1851 : ¬ (puzzle51 [bonfire, bonfire] 1851).Wins := by no_win_search

theorem puzzle51_one : ¬ (puzzle51 [bonfire] 1).Wins := by no_win_search

/-! # 第十四部分：按卡名计算的「1 回合 1 次」

「这个卡名的效果 1 回合只能使用 1 次」按卡名记：同名的另一只怪兽、离场之后再回来的这一只，这回合都不能再用这个效果
（诱发效果是 `TrigAbility.once`，起动效果和诱发即时效果是 `nameOnce`）。只写「1 回合 1 次」的起动效果记在怪兽上，
离场之后再回来又能发动。 -/

/-! ## 残局 52：两只游击风筝

自己场上有两只游击风筝（恶魔族 4 星，1600 攻。这张卡从场上送去墓地的场合，给与对方 500 伤害。
「游击风筝」的效果 1 回合只能使用 1 次），手卡是青眼白龙。对手什么都没有。

两只游击风筝先直接攻击（3200），到主要阶段 2 再解放它们两只上级召唤青眼白龙：两只同时送去墓地，效果只有一只能发动，
500，一共 3700 正好。主要阶段 1 就上级召唤的话，青眼白龙攻击加上 500 只有 3500。
如果游击风筝没有这个限制，两只的效果都能发动，能打出 4200。 -/

def puzzle52 (kite : Card) (lp : Nat) : State :=
  State.setup { hand := [blueEyesWhiteDragon], monsters := [kite.toMonster, kite.toMonster] } { lp }

/-- 两只游击风筝直接攻击；主要阶段 2 解放它们上级召唤青眼白龙，发动其中一只的效果，另一只的效果跳过 -/
theorem puzzle52_line :
    (puzzle52 guerillaKite 3700).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .toMain2, .summon 0 [0, 1], .trigger 0 none, .pass, .pass,
      .pass] = true := by decide

theorem puzzle52_wins : (puzzle52 guerillaKite 3700).Wins := by win_search

theorem puzzle52_lp3701 : ¬ (puzzle52 guerillaKite 3701).Wins := by no_win_search

/-- 第一只游击风筝的效果发动之后，第二只的效果不能发动 -/
theorem puzzle52_second :
    ((puzzle52 guerillaKite 3700).run [.summon 0 [0, 1], .trigger 0 none]).map
      (fun s => (s.pending.length, (s.step (.trigger 0 none)).isSome)) = some (1, false) := by decide

/-- 没有这个限制的话（假想的卡），两只的效果都能发动，能打出 4200 -/
def unlimitedKite : Card :=
  { guerillaKite with
    kind := .monster { level := 4, atk := 1600, dfn := 200, race := .fiend, attr := .fire,
                       trigger := some { when := .toGrave, effect := .damage 500 0 } } }

theorem puzzle52_unlimited : (puzzle52 unlimitedKite 4200).Wins := by win_search

/-! ## 光子蜥蜴

光子蜥蜴（光属性 3 星。把这张卡解放才能发动。从卡组把 1 只 4 星以下的名字带有「光子」的怪兽加入手卡。
「光子蜥蜴」的效果 1 回合只能使用 1 次）：自己场上的两只光子蜥蜴只有一只能发动效果；
用死者苏生把解放了的那只特殊召唤回来，它是一张新的卡（没有用过「1 回合 1 次」），但是效果照样不能发动。
如果只写「1 回合 1 次」（假想的卡），第二只就能发动。 -/

/-- 自己场上两只光子蜥蜴，手卡是死者苏生，卡组里两只光子蜥蜴 -/
def lizardField : List Monster := [photonLizard.toMonster, photonLizard.toMonster]

def lizards : State := State.setup { hand := [monsterReborn], monsters := lizardField, deck := [photonLizard, photonLizard] } {}

/-- 第一只光子蜥蜴解放自己检索之后，卡名记了下来，另一只的效果不能发动 -/
theorem photonLizard_twice :
    (lizards.run [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.hand.map Card.name, s.used, (s.step (.ignite 0 [0] none)).isSome)) =
      some (["死者苏生", "光子蜥蜴"], [(.mine, "光子蜥蜴", .ignition)], false) := by decide

/-- 用死者苏生把解放了的光子蜥蜴特殊召唤回来：它没有用过「1 回合 1 次」，但是效果照样不能发动 -/
theorem photonLizard_reborn :
    (lizards.run [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 false)),
      .activate 0 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.monsters.map Monster.onceUsed, (s.step (.ignite 1 [1] none)).isSome)) =
      some (["光子蜥蜴", "光子蜥蜴"], [false, false], false) := by decide

/-- 只写「1 回合 1 次」的假想的光子蜥蜴：第二只还能发动 -/
def softLizard : Card :=
  { photonLizard with
    kind := .monster { level := 3, atk := 900, dfn := 1200, race := .dragon, attr := .light,
                       ignition := some { effect := .trig (.search { series := some "Photon", maxLevel := 4 } false),
                                          cost := .self, once := true } } }

theorem softLizard_twice :
    ((State.setup { monsters := [softLizard.toMonster, softLizard.toMonster], deck := [photonLizard, photonLizard] } {}).run
      [.ignite 0 [0] none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.step (.ignite 0 [0] none)).isSome) = some true := by decide

/-! # 第十五部分：融合、同调、超量、连接召唤

额外卡组（`Player.extra`）的怪兽不能通常召唤，要用各自的方法特殊召唤：

* **融合召唤**：用融合（自己的手卡·场上的怪兽作为融合素材）这样的魔法卡，把融合怪兽卡写着的素材送去墓地，
  从额外卡组融合召唤。素材在结算时选（`.choose (some (.fusion i hs fs d))`：额外卡组的第 `i` 张，
  第 `hs` 张手卡和第 `fs` 只自己的怪兽作为素材，`d` 为真时守备表示）。
* **同调召唤**：自己场上表侧表示的 1 只调整和调整以外的怪兽，等级合计等于同调怪兽的等级，送去墓地。
* **超量召唤**：自己场上表侧表示的、等级相同的怪兽，重叠起来放在超量怪兽下面作为超量素材（不送去墓地）。
  超量怪兽离场的话，超量素材送去墓地。
* **连接召唤**：自己场上表侧表示的怪兽送去墓地；连接怪兽可以算作和它的连接标记一样多的素材。连接怪兽总是攻击表示。

同调、超量、连接召唤是 `.extraSummon i ts d z`：额外卡组的第 `i` 张，素材是自己的第 `ts` 只怪兽（编号从小到大），
放在 `z`（不写的话是主要怪兽区 `.main`；连接怪兽要放在额外怪兽区 `.emz r` 或者有连接标记指着的一格 `.col c`，
见第十六部分），只能在自己的主要阶段、开放状态下进行，召唤成功之后打开响应窗口。 -/

/-! ## 残局 53：青眼究极龙

手卡是融合和两只青眼白龙，场上有一只青眼白龙（3000 攻），额外卡组是青眼究极龙
（光属性龙族 12 星，4500 攻。「青眼白龙」＋「青眼白龙」＋「青眼白龙」）。对手 4500 基本分，场上没有怪兽。

场上的青眼白龙直接攻击只有 3000；融合手卡的两只和场上的一只，青眼究极龙直接攻击：4500 正好。 -/

def puzzle53 (lp : Nat) : State :=
  State.setup { hand := [polymerization, blueEyesWhiteDragon, blueEyesWhiteDragon],
                monsters := [blueEyesWhiteDragon.toMonster], extra := [blueEyesUltimateDragon] } { lp }

/-- 发动融合；结算时选额外卡组的青眼究极龙，素材是第 0、1 张手卡和自己的第 0 只怪兽，攻击表示；直接攻击 -/
theorem puzzle53_line :
    (puzzle53 4500).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [0] false)),
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle53_wins : (puzzle53 4500).Wins := by win_search

theorem puzzle53_lp4501 : ¬ (puzzle53 4501).Wins := by no_win_search

/-- 融合召唤之后：三只青眼白龙和融合都在墓地 -/
theorem puzzle53_grave :
    ((puzzle53 4500).run [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [0] false))]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.grave.map Card.name, s.me.extra.length)) =
      some (["青眼究极龙"], ["青眼白龙", "青眼白龙", "青眼白龙", "融合"], 0) := by decide

/-! ## 残局 54：瞬间融合

自己场上有暗黑骑士 盖亚（2300 攻）和诅咒之龙（2000 攻），手卡是瞬间融合（速攻魔法。从自己场上把融合怪兽卡决定的
融合素材怪兽送去墓地，把那 1 只融合怪兽从额外卡组融合召唤），额外卡组是龙骑士 盖亚
（2600 攻。「暗黑骑士 盖亚」＋「诅咒之龙」）。对手 6900 基本分，场上没有怪兽。

两只怪兽先直接攻击（4300），然后在战斗阶段发动瞬间融合：已经攻击过的两只作为素材，龙骑士 盖亚还没有攻击过，
再直接攻击 2600：6900 正好。融合是通常魔法，战斗阶段发动不了，最多只有 4300。
（瞬间融合融合召唤的怪兽在结束阶段破坏，不在这个回合的模型里。） -/

def puzzle54 (spell : Card) (lp : Nat) : State :=
  State.setup { hand := [spell], monsters := [gaiaTheFierceKnight.toMonster, curseOfDragon.toMonster],
                extra := [gaiaTheDragonChampion] } { lp }

/-- 两只怪兽直接攻击；在战斗阶段发动瞬间融合，素材是自己的第 0、1 只怪兽；龙骑士 盖亚直接攻击 -/
theorem puzzle54_line :
    (puzzle54 flashFusion 6900).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .activate 0 none, .pass, .pass,
      .choose (some (.fusion 0 [] [0, 1] false)), .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle54_wins : (puzzle54 flashFusion 6900).Wins := by win_search

theorem puzzle54_lp6901 : ¬ (puzzle54 flashFusion 6901).Wins := by no_win_search

/-- 换成融合的话只有 4300 -/
theorem puzzle54_polymerization : (puzzle54 polymerization 4300).Wins ∧ ¬ (puzzle54 polymerization 4301).Wins :=
  ⟨by win_search, by no_win_search⟩

/-- 手卡是融合魔法和诅咒之龙，场上是暗黑骑士 盖亚 -/
def curseInHand (spell : Card) : State :=
  State.setup { hand := [spell, curseOfDragon], monsters := [gaiaTheFierceKnight.toMonster],
                extra := [gaiaTheDragonChampion] } {}

/-- 瞬间融合只能用场上的怪兽作为素材：诅咒之龙在手卡的话，瞬间融合发动不了（融合可以） -/
theorem flashFusion_field_only :
    ((curseInHand flashFusion).step (.activate 0 none)).isNone ∧
    ((curseInHand polymerization).step (.activate 0 none)).isSome := by decide

/-- **宝石骑士·仿钻**（「宝石骑士」怪兽＋岩石族怪兽）：素材要一张对一个地满足条件。
宝石骑士·红榴（炎族）和宝石骑士·小琉（岩石族）可以；红榴和宝石骑士·青玉（水族）不行，两个都是「宝石骑士」但都不是岩石族；
两只小琉可以；宝石骑士·白晶和岩石巨兵（岩石族）也可以 -/
theorem zirconia_materials :
    [[gemKnightGarnet, gemKnightLapis], [gemKnightGarnet, gemKnightSapphire], [gemKnightLapis, gemKnightLapis],
      [gemKnightCrystal, giantSoldierOfStone]].map (matchMats [{ series := some "Gem-Knight" }, { races := [.rock] }]) =
      [true, false, true, true] := by decide

/-! ## 残局 55：废铁死亡恶魔

自己场上有游击风筝（调整，4 星，1600 攻。从场上送去墓地的场合，给与对方 500 伤害）和格斗战士 阿提米特（3 星，700 攻），
额外卡组是废铁死亡恶魔（7 星同调怪兽，2700 攻。调整＋调整以外的怪兽 1 只以上）。对手 3200 基本分，场上没有怪兽。

4 + 3 = 7，同调召唤废铁死亡恶魔：同调素材送去墓地，游击风筝的效果给与 500 伤害，废铁死亡恶魔直接攻击 2700：3200 正好。
两只先直接攻击（2300）再到主要阶段 2 同调召唤的话，只有 2800。 -/

def puzzle55 (lp : Nat) : State :=
  State.setup { monsters := [guerillaKite.toMonster, battleWarrior.toMonster], extra := [scrapArchfiend] } { lp }

/-- 同调召唤废铁死亡恶魔，发动游击风筝的效果；直接攻击 -/
theorem puzzle55_line :
    (puzzle55 3200).isLethal [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle55_wins : (puzzle55 3200).Wins := by win_search

theorem puzzle55_lp3201 : ¬ (puzzle55 3201).Wins := by no_win_search

/-- 同调召唤的条件：两只都是调整（游击风筝和调整战士，4 + 3 = 7）不行；调整以外的怪兽里侧表示不行；
等级合计 7 不能同调召唤 6 星的大地之骑士 盖亚骑士；连接怪兽（LAN喙嘴龙）没有等级，不能作为同调素材 -/
theorem synchro_conditions :
    ((State.setup { monsters := [guerillaKite.toMonster, tuneWarrior.toMonster], extra := [scrapArchfiend] } {}).step
      (.extraSummon 0 [0, 1] false)).isNone ∧
    ((State.setup { monsters := [guerillaKite.toMonster, battleWarrior.toMonster .faceDown], extra := [scrapArchfiend] } {}).step
      (.extraSummon 0 [0, 1] false)).isNone ∧
    ((State.setup { monsters := [guerillaKite.toMonster, battleWarrior.toMonster], extra := [gaiaKnightTheForceOfEarth] } {}).step
      (.extraSummon 0 [0, 1] false)).isNone ∧
    ((State.setup { monsters := [lANphorhynchus.toMonster, guerillaKite.toMonster], extra := [scrapArchfiend] } {}).step
      (.extraSummon 0 [0, 1] false)).isNone := by decide

/-! ## 残局 56：宝石骑士·珍珠

自己场上有两只暗魔界的战士 暗黑之剑（4 星，1800 攻），手卡还有一只；额外卡组是宝石骑士·珍珠（阶级 4，2600 攻。4 星怪兽 × 2）。
对手 1900 基本分，场上有攻击表示的黑魔术师（2500 攻）。

暗黑之剑打不过黑魔术师。场上的两只超量召唤宝石骑士·珍珠，再通常召唤手卡的暗黑之剑：珍珠战斗破坏黑魔术师（100），
暗黑之剑直接攻击（1800）：1900 正好。（珍珠可以放在主要怪兽区或者任意一个额外怪兽区，求解器每种都要试。） -/

def puzzle56 (lp : Nat) : State :=
  State.setup { hand := [darkBlade], monsters := [darkBlade.toMonster, darkBlade.toMonster],
                extra := [gemKnightPearl] }
    { lp, monsters := [darkMagician.toMonster] }

/-- 超量召唤宝石骑士·珍珠，通常召唤暗黑之剑；珍珠攻击黑魔术师，暗黑之剑直接攻击 -/
theorem puzzle56_line :
    (puzzle56 1900).isLethal [.extraSummon 0 [0, 1] false, .pass, .pass, .summon 0 [], .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle56_wins : (puzzle56 1900).Wins := by win_search

theorem puzzle56_lp1901 : ¬ (puzzle56 1901).Wins := by no_win_search

/-- 超量素材放在宝石骑士·珍珠下面，不送去墓地；珍珠被黑洞破坏的话，两个超量素材也送去墓地 -/
theorem xyz_overlay :
    let s := State.setup { hand := [darkHole], monsters := [darkBlade.toMonster, darkBlade.toMonster],
                           extra := [gemKnightPearl] } {}
    (s.run [.extraSummon 0 [0, 1] false, .pass, .pass]).map
        (fun s => (s.me.monsters.map Monster.name, s.me.monsters.map (·.xyzMats.length), s.me.grave.length)) =
      some (["宝石骑士·珍珠"], [2], 0) ∧
    (s.run [.extraSummon 0 [0, 1] false, .pass, .pass, .activate 0 none, .pass, .pass]).map
        (fun s => (s.me.monsters.length, s.me.grave.map Card.name)) =
      some (0, ["宝石骑士·珍珠", "暗魔界的战士 暗黑之剑", "暗魔界的战士 暗黑之剑", "黑洞"]) := by decide

/-! ## 残局 57：电影之骑士 盖亚剑士

自己场上有 LAN喙嘴龙（连接 2，1200 攻，在左边的额外怪兽区）和游击风筝（1600 攻），额外卡组是电影之骑士 盖亚剑士
（连接 3，2600 攻。怪兽 2 只以上）。对手 3300 基本分，场上没有怪兽。

两只怪兽只能算作 2 个素材，但 LAN喙嘴龙可以算作 2 个：LAN喙嘴龙和游击风筝正好能连接召唤盖亚剑士。
主要阶段 1 连接召唤的话 2600 + 500 = 3100；两只先直接攻击（2800），到主要阶段 2 再连接召唤，游击风筝送去墓地，500：
3300 正好。（LAN喙嘴龙作为素材离场，左边的额外怪兽区空出来，盖亚剑士放在那里。） -/

def puzzle57 (lp : Nat) : State :=
  State.setup { monsters := [lANphorhynchus.toMonster (zone := .emz false), guerillaKite.toMonster],
                extra := [gaiaSaberTheLightningShadow] } { lp }

/-- 两只怪兽直接攻击；主要阶段 2 用它们连接召唤盖亚剑士（放在左边的额外怪兽区），发动游击风筝的效果 -/
theorem puzzle57_line :
    (puzzle57 3300).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .toMain2, .extraSummon 0 [0, 1] false (.emz false),
      .trigger 0 none, .pass, .pass] = true := by decide

theorem puzzle57_wins : (puzzle57 3300).Wins := by win_search

theorem puzzle57_lp3301 : ¬ (puzzle57 3301).Wins := by no_win_search

/-- 连接召唤的条件：连接怪兽不能守备表示；两只不是连接怪兽的怪兽（格斗战士 阿提米特和游击风筝）只能算作 2 个素材，
连接召唤不了连接 3；连接怪兽没有等级，不能作为超量素材；连接怪兽不能改变表示形式 -/
theorem link_conditions :
    ((puzzle57 3300).step (.extraSummon 0 [0, 1] true (.emz false))).isNone ∧
    ((State.setup { monsters := [battleWarrior.toMonster, guerillaKite.toMonster], extra := [gaiaSaberTheLightningShadow] } {}).step
      (.extraSummon 0 [0, 1] false (.emz false))).isNone ∧
    ((State.setup { monsters := [lANphorhynchus.toMonster, darkBlade.toMonster], extra := [gemKnightPearl] } {}).step
      (.extraSummon 0 [0, 1] false)).isNone ∧
    ((State.setup { monsters := [lANphorhynchus.toMonster] } {}).step (.changePosition 0)).isNone := by decide

/-! # 第十六部分：额外怪兽区和连接标记

每一方有 5 个主要怪兽区；两方之间有两个额外怪兽区（`Zone.emz r`：`r` 为假是左边的，为真是右边的，都从回合玩家看。
左边的在回合玩家的第 1 格、对手的第 3 格的上面，从 0 数起）。

* 从额外卡组特殊召唤的怪兽放在额外怪兽区，或者主要怪兽区：同调、超量、融合怪兽放在主要怪兽区的哪一格都可以，
  **连接怪兽只能放在有连接标记指着的一格**（`.col c`）；
* 每一方最多用 1 个额外怪兽区，对方在用的那个不能用；
* 连接标记（`Arrow`）：主要怪兽区的连接怪兽的左右的连接标记指着旁边的格，额外怪兽区的连接怪兽的左下、下、右下的
  连接标记指着自己下面的三格，左上、上、右上的指着对方那边的三格（`linkedCols`）；
* 从墓地特殊召唤的怪兽放在主要怪兽区（连接怪兽也是，不用有连接标记指着）。

（简化：不是连接怪兽的怪兽在主要怪兽区不记格子，相当于事后再定它在哪一格；见 `Basic.lean` 开头。） -/

/-- **连接标记指着哪里**（从各自的控制者看，主要怪兽区从左往右是第 0～4 格）：
盖亚剑士（⬅⬇➡）在主要怪兽区第 2 格，指着第 1、3 格；在第 0 格只指着第 1 格；
LAN喙嘴龙（↙↘）在左边的额外怪兽区，指着回合玩家的第 0、2 格；
流量幽灵（↙⬇↘）在右边的额外怪兽区，指着回合玩家的第 2、3、4 格；对手的流量幽灵在左边的额外怪兽区，
从对手看那是第 3 格的上面，指着对手的第 2、3、4 格，不指着回合玩家的格 -/
theorem link_arrows :
    linkedCols .mine [gaiaSaberTheLightningShadow.toMonster (zone := .col 2)] [] = [1, 3] ∧
    linkedCols .mine [gaiaSaberTheLightningShadow.toMonster (zone := .col 0)] [] = [1] ∧
    linkedCols .mine [lANphorhynchus.toMonster (zone := .emz false)] [] = [0, 2] ∧
    linkedCols .mine [trafficGhost.toMonster (zone := .emz true)] [] = [2, 3, 4] ∧
    linkedCols .opp [trafficGhost.toMonster (zone := .emz false)] [] = [2, 3, 4] ∧
    linkedCols .mine [] [trafficGhost.toMonster (zone := .emz false)] = [] := by decide

/-! ## 残局 58：流量幽灵的连接标记

自己场上有流量幽灵（连接 3，1800 攻，↙⬇↘，在左边的额外怪兽区）和游击风筝（1600 攻。从场上送去墓地的场合，
给与对方 500 伤害），还有这回合特殊召唤的格斗战士 阿提米特和比特机灵（守备表示，这回合不能改变表示形式）。
额外卡组是电影之骑士 盖亚剑士（连接 3，2600 攻。怪兽 2 只以上）。对手 4900 基本分，场上没有怪兽。

自己已经在用额外怪兽区了，但流量幽灵指着自己的第 0、1、2 格：用主要怪兽区的三只连接召唤盖亚剑士，放在其中一格，
游击风筝的效果 500，流量幽灵和盖亚剑士直接攻击 4400：4900 正好。
两只直接攻击只有 3400，到主要阶段 2 再连接召唤也只有 3900；用流量幽灵作为素材的话，盖亚剑士可以放在
额外怪兽区，但流量幽灵就不能攻击了，最多 4200。 -/

/-- 这回合特殊召唤的守备表示的怪兽（不能攻击，这回合不能改变表示形式） -/
def thisTurnDefense (c : Card) : Monster := { c.toMonster .defense with summoned := true }

def puzzle58 (lp : Nat) : State :=
  State.setup { monsters := [trafficGhost.toMonster (zone := .emz false), guerillaKite.toMonster,
                             thisTurnDefense battleWarrior, thisTurnDefense bitron],
                extra := [gaiaSaberTheLightningShadow] } { lp }

/-- 用第 1、2、3 只怪兽连接召唤盖亚剑士，放在流量幽灵指着的第 0 格，发动游击风筝的效果；两只直接攻击 -/
theorem puzzle58_line :
    (puzzle58 4900).isLethal [.extraSummon 0 [1, 2, 3] false (.col 0), .trigger 0 none, .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle58_wins : (puzzle58 4900).Wins := by win_search

theorem puzzle58_lp4901 : ¬ (puzzle58 4901).Wins := by no_win_search

/-- 盖亚剑士能放在哪里：流量幽灵指着的第 0、1、2 格可以；第 3、4 格没有连接标记指着，不行；
左边的额外怪兽区有流量幽灵，自己已经在用额外怪兽区了，右边的也不能用 -/
theorem puzzle58_zones :
    [Zone.col 0, .col 1, .col 2, .col 3, .col 4, .emz false, .emz true].map
      (fun z => ((puzzle58 4900).step (.extraSummon 0 [1, 2, 3] false z)).isSome) =
      [true, true, true, false, false, false, false] := by decide

/-- 用流量幽灵作为素材的话，它的连接标记就不算了：盖亚剑士只能放在空出来的额外怪兽区 -/
theorem puzzle58_material_arrows :
    [Zone.col 0, .col 1, .col 2, .emz false, .emz true].map
      (fun z => ((puzzle58 4900).step (.extraSummon 0 [0, 1, 2] false z)).isSome) =
      [false, false, false, true, true] := by decide

/-! ## 残局 59：第 6 只怪兽

这回合已经通常召唤过了，自己的主要怪兽区放满了 5 只这回合特殊召唤的岩石巨兵（守备表示，这回合不能改变表示形式）。
手卡是融合、暗黑骑士 盖亚和诅咒之龙，额外卡组是龙骑士 盖亚（2600 攻。「暗黑骑士 盖亚」＋「诅咒之龙」）。
对手 2600 基本分，场上没有怪兽。

主要怪兽区满了，但从额外卡组特殊召唤的怪兽可以放在额外怪兽区：用手卡的两只融合召唤龙骑士 盖亚，直接攻击。 -/

/-- 这回合特殊召唤的守备表示的岩石巨兵 -/
def stoneThisTurn : Monster := thisTurnDefense giantSoldierOfStone

/-- 主要怪兽区是 5 只这回合特殊召唤的岩石巨兵（再加上 `more`），手卡是融合、暗黑骑士 盖亚和诅咒之龙 -/
def fullField (more : List Monster) (opp : Player) : State :=
  State.setup { hand := [polymerization, gaiaTheFierceKnight, curseOfDragon],
                monsters := [stoneThisTurn, stoneThisTurn, stoneThisTurn, stoneThisTurn, stoneThisTurn] ++ more,
                extra := [gaiaTheDragonChampion], normalSummoned := true } opp

def puzzle59 (lp : Nat) : State := fullField [] { lp }

/-- 发动融合；结算时选龙骑士 盖亚，素材是第 0、1 张手卡，放在左边的额外怪兽区；直接攻击 -/
theorem puzzle59_line :
    (puzzle59 2600).isLethal [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false (.emz false))),
      .toBattle, .pass, .pass, .attack 5 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle59_wins : (puzzle59 2600).Wins := by win_search

theorem puzzle59_lp2601 : ¬ (puzzle59 2601).Wins := by no_win_search

/-- 融合召唤的位置：主要怪兽区满了，不行；左右两个额外怪兽区都可以 -/
theorem puzzle59_zones :
    [Zone.main, .emz false, .emz true].map (fun z =>
      ((puzzle59 2600).run [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false z))]).isSome) =
      [false, true, true] := by decide +kernel

/-- **每一方最多用 1 个额外怪兽区**：右边的额外怪兽区已经有一只自己的怪兽（LAN喙嘴龙）的话，主要怪兽区满了就不能再
融合召唤（融合发动不了）；对方在用左边的额外怪兽区的话，只能放在右边的 -/
theorem emz_limits :
    ((fullField [lANphorhynchus.toMonster (zone := .emz true)] {}).step (.activate 0 none)).isNone ∧
    [Zone.emz false, .emz true].map (fun z =>
      ((fullField [] { monsters := [lANphorhynchus.toMonster (zone := .emz false)] }).run
        [.activate 0 none, .pass, .pass, .choose (some (.fusion 0 [0, 1] [] false z))]).isSome) =
      [false, true] := by decide +kernel

/-! # 第十七部分：取除超量素材

超量怪兽的效果的代价常常是「把这张卡 n 个超量素材取除」（`IgnCost.detach`，诱发即时效果的 `QuickAbility.cost` 也是）：
超量素材不够就不能发动；取除哪几个由发动的一方选（`.ignite 第几只怪兽 [第几个素材] 对象`，
诱发即时效果是 `.quick 第几只怪兽 对象 [第几个素材]`）；取除的素材送去持有者的墓地，这不是「从场上送去墓地」，
什么都不诱发。没有「1 回合 1 次」的（手甲射手）只要还有素材就可以一直发动。 -/

/-! ## 残局 60：手甲射手

自己场上有两只恶魔召唤（6 星，2500 攻），额外卡组是手甲射手（阶级 6，2400 攻。6 星怪兽 × 2。
把这张卡 1 个超量素材取除，选择对方场上 1 只怪兽才能发动：那只怪兽破坏）。
对手 2400 基本分，场上有攻击表示的青眼白龙（3000 攻）和黑魔术师（2500 攻）。

恶魔召唤打不过青眼白龙，和黑魔术师同归于尽。超量召唤手甲射手，取除 1 个素材破坏青眼白龙，再取除 1 个破坏黑魔术师
（手甲射手的效果没有「1 回合 1 次」），直接攻击 2400。两个素材都取除之后就不能再发动了。 -/

def puzzle60 (more : List Monster) (lp : Nat) : State :=
  State.setup { monsters := [summonedSkull.toMonster, summonedSkull.toMonster], extra := [gauntletLauncher] }
    { lp, monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster] ++ more }

/-- 超量召唤手甲射手；取除 1 个素材破坏青眼白龙，再取除 1 个破坏黑魔术师；直接攻击 -/
theorem puzzle60_line :
    (puzzle60 [] 2400).isLethal [.extraSummon 0 [0, 1] false, .pass, .pass,
      .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle60_wins : (puzzle60 [] 2400).Wins := by win_search

theorem puzzle60_lp2401 : ¬ (puzzle60 [] 2401).Wins := by no_win_search

/-- 取除的超量素材（恶魔召唤）送去自己的墓地，手甲射手留在场上，少了一个素材；两个都取除之后，
素材没有了，不能再发动 -/
theorem puzzle60_detach :
    let s := puzzle60 [giantSoldierOfStone.toMonster .defense] 2400
    (s.run [.extraSummon 0 [0, 1] false, .pass, .pass, .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass]).map
        (fun s => (s.me.monsters.map fun m => (m.name, m.xyzMats.length), s.me.grave.map Card.name,
          s.opp.monsters.map Monster.name)) =
      some ([("手甲射手", 1)], ["恶魔召唤"], ["黑魔术师", "岩石巨兵"]) ∧
    ((s.run [.extraSummon 0 [0, 1] false, .pass, .pass, .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass,
        .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .ignite 0 [0] (some (.monster .opp 0))])).isNone := by
  decide

/-! ## 残局 61：取除哪一个

自己场上有恶魔召唤（2500 攻）和机械巨兵（6 星，1750 攻），手卡是死者苏生，额外卡组是手甲射手。
对手 4900 基本分，场上有守备表示的岩石巨兵（1300 攻，2000 守）。

超量召唤手甲射手，**取除恶魔召唤**破坏岩石巨兵，再用死者苏生把墓地的恶魔召唤特殊召唤：2400 + 2500 = 4900。
取除机械巨兵的话，苏生它（或者岩石巨兵）不够；不超量召唤的话，恶魔召唤破坏岩石巨兵，只有机械巨兵的 1750。 -/

def puzzle61 (lp : Nat) : State :=
  State.setup { hand := [monsterReborn], monsters := [summonedSkull.toMonster, giantMechSoldier.toMonster],
                extra := [gauntletLauncher] }
    { lp, monsters := [giantSoldierOfStone.toMonster .defense] }

/-- 超量召唤手甲射手（素材是恶魔召唤、机械巨兵）；取除第 0 个素材（恶魔召唤）破坏岩石巨兵；死者苏生恶魔召唤；
两只直接攻击 -/
theorem puzzle61_line :
    (puzzle61 4900).isLethal [.extraSummon 0 [0, 1] false, .pass, .pass,
      .ignite 0 [0] (some (.monster .opp 0)), .pass, .pass, .activate 0 (some (.grave .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle61_wins : (puzzle61 4900).Wins := by win_search

theorem puzzle61_lp4901 : ¬ (puzzle61 4901).Wins := by no_win_search

/-- 取除第 1 个素材（机械巨兵）的话，就赢不了了 -/
theorem puzzle61_wrong_material :
    ∀ t, (puzzle61 4900).run [.extraSummon 0 [0, 1] false, .pass, .pass,
      .ignite 0 [1] (some (.monster .opp 0)), .pass, .pass] = some t → ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-! ## 残局 62：风纪宫司 祝词

对手场上有风纪宫司 祝词（阶级 6，2700 攻。1 回合 1 次，对方把魔法·陷阱卡发动时，把这张卡 1 个超量素材取除才能发动：
那个发动无效并破坏），下面有 `n` 个超量素材。自己场上有恶魔召唤（2500 攻），手卡是 `k` 张突进（速攻魔法：
1 只怪兽的攻击力上升 700）。对手 500 基本分。

恶魔召唤要 + 700 才打得过祝词（3200 - 2700 = 500）。祝词的效果 1 回合 1 次：两张突进的话，第一张被无效，
第二张就过去了；只有一张的话被无效，赢不了；祝词没有超量素材的话不能发动，一张就够。 -/

def puzzle62 (k n : Nat) : State :=
  State.setup { hand := List.replicate k rushRecklessly, monsters := [summonedSkull.toMonster] }
    { lp := 500, monsters := [{ noritoTheMoralLeader.toMonster with
        xyzMats := List.replicate n (darkMagician, false) }] }

theorem puzzle62_wins : (puzzle62 2 1).Wins := by win_search

theorem puzzle62_one : ¬ (puzzle62 1 1).Wins := by no_win_search

theorem puzzle62_no_mats : (puzzle62 1 0).Wins := by win_search

/-- 对手用祝词无效第一张突进：取除的超量素材送去对手的墓地，突进被破坏；之后第二张突进祝词不能再无效了 -/
theorem puzzle62_negate :
    let s := puzzle62 2 1
    (s.run [.activate 0 (some (.monster .mine 0)), .quick 0 none [0], .pass, .pass]).map
        (fun s => (s.opp.monsters.map (·.xyzMats.length), s.opp.grave.map Card.name, s.me.grave.map Card.name,
          s.me.monsters.map (s.atkOf .mine))) =
      some ([0], ["黑魔术师"], ["突进"], [2500]) ∧
    ((s.run [.activate 0 (some (.monster .mine 0)), .quick 0 none [0], .pass, .pass,
        .activate 0 (some (.monster .mine 0)), .quick 0 none [0]])).isNone := by decide

/-! # 第十八部分：从手卡或卡组特殊召唤

「从手卡或卡组特殊召唤」的效果（`SummonFrom.handOrDeck`）结算时才选拿哪一张：手卡的（`.choose (some (.hand 第几张 守备表示))`）
和卡组的（`.choose (some (.deck 第几张 守备表示))`）都可以，有可以选的卡就必须选（`State.canChoose_handOrDeck`）。
只「从手卡」的效果（光子引导）选不到卡组的卡，只「从卡组」的（巨大老鼠）选不到手卡（`State.choiceRef_wrong_zone`）。 -/

/-! ## 残局 63：光子帝王

自己场上有两只念力河童（2 星，400 攻），手卡是光子帝王（8 星，2000 攻。这张卡召唤·反转召唤成功时，
可以从自己的手卡·卡组把 1 只「光子帝王」特殊召唤），另一张光子帝王在手卡或者卡组里。对手 4000 基本分，场上什么都没有。

两只念力河童直接攻击只有 800。解放它们上级召唤光子帝王，效果把另一张光子帝王特殊召唤：2000 + 2000 = 4000。
另一张在手卡、在卡组都行。 -/

def puzzle63 (hand deck : List Card) (lp : Nat) : State :=
  State.setup { hand := photonCaesar :: hand, deck, monsters := [psychicKappa.toMonster, psychicKappa.toMonster] }
    { lp }

/-- 解放两只念力河童上级召唤光子帝王；发动效果，从卡组特殊召唤另一张；两只直接攻击 -/
theorem puzzle63_line :
    (puzzle63 [] [photonCaesar] 4000).isLethal [.summon 0 [0, 1], .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle63_deck : (puzzle63 [] [photonCaesar] 4000).Wins := by win_search

theorem puzzle63_hand : (puzzle63 [photonCaesar] [] 4000).Wins := by win_search

/-- 手卡、卡组各有一张也只能多特殊召唤一只（效果只有通常召唤·反转召唤成功时才诱发） -/
theorem puzzle63_lp4001 : ¬ (puzzle63 [photonCaesar] [photonCaesar] 4001).Wins := by no_win_search

/-- 手卡、卡组各有一张时，选手卡的那张，卡组的留着；选卡组的那张，手卡的留着。有可以选的卡时不能不选 -/
theorem puzzle63_from :
    let s := puzzle63 [photonCaesar] [photonCaesar] 4000
    let pre : List Action := [.summon 0 [0, 1], .trigger 0 none, .pass, .pass]
    let view := fun (t : State) => (t.me.hand.map Card.name, t.me.deck.map Card.name, t.me.monsters.map Monster.name)
    (s.run (pre ++ [.choose (some (.hand 0 false))])).map view = some ([], ["光子帝王"], ["光子帝王", "光子帝王"]) ∧
    (s.run (pre ++ [.choose (some (.deck 0 true))])).map view = some (["光子帝王"], [], ["光子帝王", "光子帝王"]) ∧
    (s.run (pre ++ [.choose none])).isNone := by decide

/-! ## 残局 64：网络小龙拿哪一张

手卡是网络小龙（3 星，1400 攻。这张卡召唤成功时才能发动：从手卡·卡组把 1 只 2 星以下的通常怪兽守备表示特殊召唤）、
光子引导（速攻魔法：从手卡把 1 只 4 星以下的光属性怪兽攻击表示特殊召唤）和神圣球体（光属性 2 星通常怪兽，500 攻），
卡组里还有一张神圣球体，额外卡组是电影之骑士 盖亚剑士（LINK-3，2600 攻，怪兽 2 只以上）。对手 2600 基本分，场上什么都没有。

要凑齐 3 只怪兽连接召唤盖亚剑士。通常召唤网络小龙，效果**从卡组**拿神圣球体，光子引导再把手卡的神圣球体特殊召唤，
三只作为素材连接召唤盖亚剑士，直接攻击 2600。网络小龙拿了手卡的神圣球体的话，光子引导就没有可以特殊召唤的怪兽了：
只有两只怪兽，守备表示的神圣球体不能攻击，最多 1400。卡组里没有神圣球体的话，网络小龙的效果没有可以选的卡，
同样只有两只（1400 + 500）。 -/

def puzzle64 (deck : List Card) (lp : Nat) : State :=
  State.setup { hand := [draconnet, photonLead, mysticalShineBall], deck,
                extra := [gaiaSaberTheLightningShadow] }
    { lp }

/-- 通常召唤网络小龙；发动效果，从卡组把神圣球体守备表示特殊召唤；光子引导把手卡的神圣球体攻击表示特殊召唤；
连接召唤盖亚剑士（放在左边的额外怪兽区）；直接攻击 -/
theorem puzzle64_line :
    (puzzle64 [mysticalShineBall] 2600).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass,
      .choose (some (.deck 0 true)), .activate 0 none, .pass, .pass, .choose (some (.hand 0 false)),
      .extraSummon 0 [0, 1, 2] false (.emz false), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle64_wins : (puzzle64 [mysticalShineBall] 2600).Wins := by win_search

theorem puzzle64_lp2601 : ¬ (puzzle64 [mysticalShineBall] 2601).Wins := by no_win_search

theorem puzzle64_empty_deck : ¬ (puzzle64 [] 2600).Wins := by no_win_search

/-- 网络小龙拿了手卡的神圣球体：卡组的那张还在，可是光子引导不能发动了（它只能从手卡特殊召唤） -/
theorem puzzle64_wrong_choice_state :
    ((puzzle64 [mysticalShineBall] 2600).run [.summon 0 [], .trigger 0 none, .pass, .pass,
      .choose (some (.hand 1 true))]).map (fun t => (t.me.hand.map Card.name, t.me.deck.map Card.name,
        t.me.monsters.map Monster.name, (t.step (.activate 0 none)).isNone)) =
      some (["光子引导"], ["神圣球体"], ["网络小龙", "神圣球体"], true) := by decide

/-- 这样就赢不了了 -/
theorem puzzle64_wrong_choice :
    ∀ t, (puzzle64 [mysticalShineBall] 2600).run [.summon 0 [], .trigger 0 none, .pass, .pass,
      .choose (some (.hand 1 true))] = some t → ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-! ## 残局 65：紧急瞬间移动

自己场上有黑魔术师（2500 攻），手卡是紧急瞬间移动（速攻魔法：从手卡·卡组把 1 只 3 星以下的念动力族怪兽特殊召唤，
结束阶段除外），卡组（或者手卡）里有被星杯所选中者（念动力族 3 星通常怪兽，1600 攻）。
对手 1600 基本分，盖着神圣防护罩 -反射镜力-（对方怪兽攻击宣言时：对方场上攻击表示的怪兽全部破坏）。

主要阶段就特殊召唤的话，第一次攻击宣言时反射镜力把两只一起破坏。先用黑魔术师攻击：对手用反射镜力的话，
**战斗阶段**再发动紧急瞬间移动（速攻魔法），特殊召唤的被星杯所选中者还没有攻击过，直接攻击 1600；
对手不用的话黑魔术师就造成 2500。 -/

def puzzle65 (hand deck : List Card) (lp : Nat) : State :=
  State.setup { hand := emergencyTeleport :: hand, deck, monsters := [darkMagician.toMonster] }
    { lp, spellTraps := [mirrorForce.toSet] }

/-- 黑魔术师攻击宣言；对手发动反射镜力，黑魔术师被破坏；战斗阶段发动紧急瞬间移动，
从卡组特殊召唤被星杯所选中者；直接攻击 -/
theorem puzzle65_line :
    (puzzle65 [] [chosenByTheWorldChalice] 1600).isLethal [.toBattle, .pass, .pass, .attack 0 none,
      .pass, .activateSet 0 none, .pass, .pass,
      .activate 0 none, .pass, .pass, .choose (some (.deck 0 false)),
      .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle65_deck : (puzzle65 [] [chosenByTheWorldChalice] 1600).Wins := by win_search

theorem puzzle65_hand : (puzzle65 [chosenByTheWorldChalice] [] 1600).Wins := by win_search

theorem puzzle65_lp1601 : ¬ (puzzle65 [] [chosenByTheWorldChalice] 1601).Wins := by no_win_search

/-- 主要阶段就发动紧急瞬间移动的话赢不了 -/
theorem puzzle65_main_phase :
    ∀ t, (puzzle65 [] [chosenByTheWorldChalice] 1600).run [.activate 0 none, .pass, .pass,
      .choose (some (.deck 0 false))] = some t → ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-! # 第十九部分：从卡组或墓地、手卡或墓地特殊召唤

「从卡组或墓地」（`SummonFrom.deckOrGrave`）、「从手卡或墓地」（`SummonFrom.handOrGrave`）特殊召唤的效果
结算时还可以选自己墓地的怪兽（`.choose (some (.gy 第几张 守备表示))`，`State.choiceRef_gy`），选的是**那时**墓地里的卡；
没写「墓地」的效果选不到墓地的卡，「从卡组或墓地」选不到手卡，「从手卡或墓地」选不到卡组（`State.choiceRef_grave_zone`）。
墓地的卡不算在回合长度的预算里，所以会从墓地特殊召唤的诱发效果每发动一次用掉一个 `Player.effectsLeft`
（`State.trigger_spends`），用完了这回合就不能再发动；开局给的次数在实际对局里用不完（`State.setup_enough`）。 -/

/-! ## 残局 66：迅捷河狸留一只给死者苏生

手卡是迅捷河狸（2 星，400 攻。这张卡召唤成功时才能发动：从自己的卡组·墓地选 1 只 3 星以下的「迅捷」怪兽特殊召唤）
和死者苏生，卡组和墓地里各有一只迅捷河狸。对手 1200 基本分，场上什么都没有。

要三只迅捷河狸一起直接攻击。通常召唤迅捷河狸，效果**从卡组**拿另一只，墓地的那只留给死者苏生。
效果拿了墓地的那只的话，死者苏生就没有对象了（对手的墓地也是空的），只有两只（800）。
第二只迅捷河狸在手卡的话也不行：效果不能从手卡特殊召唤。 -/

def puzzle66 (hand deck grave : List Card) (lp : Nat) : State :=
  State.setup { hand := nimbleBeaver :: hand, deck, grave } { lp }

/-- 通常召唤迅捷河狸；发动效果，从卡组特殊召唤另一只；死者苏生把墓地的那只特殊召唤；三只直接攻击 -/
theorem puzzle66_line :
    (puzzle66 [monsterReborn] [nimbleBeaver] [nimbleBeaver] 1200).isLethal [.summon 0 [], .trigger 0 none,
      .pass, .pass, .choose (some (.deck 0 false)), .activate 0 (some (.grave .mine 0)), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle66_wins : (puzzle66 [monsterReborn] [nimbleBeaver] [nimbleBeaver] 1200).Wins := by win_search

theorem puzzle66_lp1201 : ¬ (puzzle66 [monsterReborn] [nimbleBeaver] [nimbleBeaver] 1201).Wins := by no_win_search

/-- 第二只在手卡的话赢不了：效果只能从卡组、墓地特殊召唤 -/
theorem puzzle66_not_hand : ¬ (puzzle66 [monsterReborn, nimbleBeaver] [] [nimbleBeaver] 1200).Wins := by no_win_search

/-- 效果拿了墓地的那只：卡组的那只还在，可是死者苏生没有对象了 -/
theorem puzzle66_wrong_choice_state :
    ((puzzle66 [monsterReborn] [nimbleBeaver] [nimbleBeaver] 1200).run [.summon 0 [], .trigger 0 none, .pass, .pass,
      .choose (some (.gy 0 false))]).map (fun t => (t.me.deck.map Card.name, t.me.grave.map Card.name,
        t.me.monsters.map Monster.name, (t.step (.activate 0 (some (.grave .mine 0)))).isNone)) =
      some (["迅捷河狸"], [], ["迅捷河狸", "迅捷河狸"], true) := by decide

/-- 这样就赢不了了 -/
theorem puzzle66_wrong_choice :
    ∀ t, (puzzle66 [monsterReborn] [nimbleBeaver] [nimbleBeaver] 1200).run [.summon 0 [], .trigger 0 none,
      .pass, .pass, .choose (some (.gy 0 false))] = some t → ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-! ## 残局 67：黑魔术的帷幕

手卡是黑魔术的帷幕（通常魔法：支付 1000 基本分才能发动。从自己的手卡·墓地选 1 只魔法师族·暗属性怪兽特殊召唤）
和黑魔族的幕帘（暗属性魔法师族 2 星通常怪兽，600 攻），墓地里有青眼白龙和黑魔术师（2500 攻）。
对手 3100 基本分，场上什么都没有。

帷幕从**墓地**叫出黑魔术师，手卡的黑魔族的幕帘留着通常召唤：2500 + 600 = 3100。
帷幕叫了手卡的幕帘的话只有 600。墓地的青眼白龙是光属性龙族，帷幕选不到。 -/

def puzzle67 (lp : Nat) : State :=
  State.setup { hand := [darkMagicVeil, curtainOfTheDarkOnes], grave := [blueEyesWhiteDragon, darkMagician] }
    { lp }

/-- 发动黑魔术的帷幕，从墓地把黑魔术师特殊召唤；通常召唤黑魔族的幕帘；两只直接攻击 -/
theorem puzzle67_line :
    (puzzle67 3100).isLethal [.activate 0 none, .pass, .pass, .choose (some (.gy 1 false)), .summon 0 [],
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle67_wins : (puzzle67 3100).Wins := by win_search

theorem puzzle67_lp3101 : ¬ (puzzle67 3101).Wins := by no_win_search

/-- 发动时支付 1000 基本分；墓地的青眼白龙选不到；选了黑魔术师的话它离开墓地，帷幕结算之后才送去墓地 -/
theorem puzzle67_choices :
    let pre : List Action := [.activate 0 none, .pass, .pass]
    ((puzzle67 3100).run pre).map (fun t => t.me.lp) = some 7000 ∧
    ((puzzle67 3100).run (pre ++ [.choose (some (.gy 0 false))])).isNone ∧
    ((puzzle67 3100).run (pre ++ [.choose (some (.gy 1 false))])).map
      (fun t => (t.me.hand.map Card.name, t.me.grave.map Card.name, t.me.monsters.map Monster.name)) =
      some (["黑魔族的幕帘"], ["青眼白龙", "黑魔术的帷幕"], ["黑魔术师"]) := by decide

/-- 帷幕叫了手卡的幕帘的话赢不了 -/
theorem puzzle67_wrong_choice :
    ∀ t, (puzzle67 3100).run [.activate 0 none, .pass, .pass, .choose (some (.hand 0 false))] = some t →
      ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-! ## 残局 68：加把劲枪兵凑连接素材

自己场上有两只念力河童（2 星，400 攻），手卡是加把劲枪兵（5 星，1000 攻。这张卡召唤成功时，
可以从自己的手卡·墓地选 1 只「加把劲枪兵」表侧守备表示特殊召唤），另一只加把劲枪兵在墓地（或者手卡）里，
额外卡组是电影之骑士 盖亚剑士（LINK-3，2600 攻，怪兽 2 只以上）。对手 2600 基本分，场上什么都没有。

解放一只念力河童上级召唤加把劲枪兵，效果把另一只守备表示特殊召唤（只能守备表示），
三只怪兽作为素材连接召唤盖亚剑士，直接攻击 2600。不用效果的话最多 1000 + 400。
另一只在墓地、在手卡都行，在卡组的话叫不出来。 -/

def puzzle68 (hand deck grave : List Card) (lp : Nat) : State :=
  State.setup { hand := ganbaraLancer :: hand, deck, grave, monsters := [psychicKappa.toMonster, psychicKappa.toMonster],
                extra := [gaiaSaberTheLightningShadow] }
    { lp }

/-- 解放一只念力河童上级召唤加把劲枪兵；发动效果，从墓地把另一只守备表示特殊召唤；三只怪兽连接召唤盖亚剑士；直接攻击 -/
theorem puzzle68_line :
    (puzzle68 [] [] [ganbaraLancer] 2600).isLethal [.summon 0 [0], .trigger 0 none, .pass, .pass,
      .choose (some (.gy 0 true)), .extraSummon 0 [0, 1, 2] false (.emz false), .pass, .pass,
      .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle68_grave : (puzzle68 [] [] [ganbaraLancer] 2600).Wins := by win_search

theorem puzzle68_hand : (puzzle68 [ganbaraLancer] [] [] 2600).Wins := by win_search

/-- 另一只在卡组的话赢不了：效果只能从手卡、墓地特殊召唤 -/
theorem puzzle68_deck : ¬ (puzzle68 [] [ganbaraLancer] [] 2600).Wins := by no_win_search

theorem puzzle68_lp2601 : ¬ (puzzle68 [] [] [ganbaraLancer] 2601).Wins := by no_win_search

/-- 效果只能守备表示特殊召唤 -/
theorem puzzle68_defense :
    ((puzzle68 [] [] [ganbaraLancer] 2600).run [.summon 0 [0], .trigger 0 none, .pass, .pass,
      .choose (some (.gy 0 false))]).isNone := by decide

/-! # 第二十部分：从卡组或墓地检索，破坏之剑士

「从卡组或墓地加入手卡」的检索（龙破坏之证：`Effect.search` 的 `fromGrave`）结算时还可以选自己墓地的卡
（`.choose (some (.gy 第几张 false))`，`State.choiceRef_search_gy`）。墓地的卡不算在回合长度的预算里，从墓地加入手卡会让预算增加，
魔法陷阱卡在手卡里比怪兽卡多算 4，发动魔法卡减少的预算不够付，所以能从墓地检索魔法陷阱卡的只有怪兽的效果
（见 `TurnBound.lean`）。

破坏之剑士（7 星，2600 攻）：对方场上表侧表示的和对方墓地里的龙族怪兽每有 1 只，攻击力上升 500
（`MonsterSpec.atkPer`，`State.atkOf_atkPer`）。攻击里侧表示的怪兽时先翻开再计算伤害，
翻开的是龙族怪兽的话，伤害计算时它已经算进去了。 -/

/-! ## 残局 69：龙破坏之证该拿哪一只

手卡是龙破坏之证（通常魔法：从自己的卡组·墓地选 1 只「破坏之剑士」加入手卡）和死者苏生，
卡组和墓地里各有一只破坏之剑士。自己场上有两只这回合特殊召唤的念力河童（守备表示，不能攻击，也不能改变表示形式）。
对手 7200 基本分，场上什么都没有，墓地里有两只青眼白龙。

龙破坏之证**从卡组**拿破坏之剑士，解放两只念力河童上级召唤；死者苏生把墓地的那只特殊召唤。
对手墓地里有两只龙族怪兽，两只破坏之剑士都是 3600：7200。
龙破坏之证拿了墓地的那只的话，死者苏生只能叫对手的青眼白龙（3000），对手墓地只剩一只龙族怪兽，
破坏之剑士只有 3100：6100。两只都在墓地也行（龙破坏之证拿一只，死者苏生叫另一只）；两只都在卡组就不行。 -/

def puzzle69 (deck grave : List Card) (lp : Nat) : State :=
  let kappa : Monster := { psychicKappa.toMonster .defense with summoned := true }
  State.setup { hand := [emblemOfDragonDestroyer, monsterReborn], deck, grave, monsters := [kappa, kappa] }
    { lp, grave := [blueEyesWhiteDragon, blueEyesWhiteDragon] }

/-- 发动龙破坏之证，从卡组拿破坏之剑士；死者苏生把墓地的破坏之剑士特殊召唤；解放两只念力河童上级召唤手卡的那只；
两只直接攻击 -/
theorem puzzle69_line :
    (puzzle69 [busterBlader] [busterBlader] 7200).isLethal [.activate 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .activate 0 (some (.grave .mine 0)), .pass, .pass, .summon 0 [0, 1],
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

/-- 两只破坏之剑士都是 2600 + 2 × 500 -/
theorem puzzle69_atk :
    ((puzzle69 [busterBlader] [busterBlader] 7200).run [.activate 0 none, .pass, .pass,
      .choose (some (.deck 0 false)), .activate 0 (some (.grave .mine 0)), .pass, .pass, .summon 0 [0, 1],
      .pass, .pass]).map (fun t => t.me.monsters.map (t.atkOf .mine)) = some [3600, 3600] := by decide

theorem puzzle69_wins : (puzzle69 [busterBlader] [busterBlader] 7200).Wins := by win_search

theorem puzzle69_lp7201 : ¬ (puzzle69 [busterBlader] [busterBlader] 7201).Wins := by no_win_search

/-- 两只都在墓地也行：龙破坏之证从墓地拿一只 -/
theorem puzzle69_both_grave : (puzzle69 [] [busterBlader, busterBlader] 7200).Wins := by win_search

/-- 两只都在卡组就不行：死者苏生没有破坏之剑士可以叫 -/
theorem puzzle69_both_deck : ¬ (puzzle69 [busterBlader, busterBlader] [] 7200).Wins := by no_win_search

/-- 龙破坏之证拿了墓地的那只，死者苏生叫对手的青眼白龙：青眼白龙 3000，破坏之剑士只有 3100 -/
theorem puzzle69_wrong_state :
    ((puzzle69 [busterBlader] [busterBlader] 7200).run [.activate 0 none, .pass, .pass,
      .choose (some (.gy 0 false)), .activate 0 (some (.grave .opp 0)), .pass, .pass, .summon 0 [0, 1],
      .pass, .pass]).map (fun t => (t.me.monsters.map Monster.name, t.me.monsters.map (t.atkOf .mine))) =
      some (["青眼白龙", "破坏之剑士"], [3000, 3100]) := by decide

/-- 龙破坏之证拿了墓地的那只就赢不了了 -/
theorem puzzle69_wrong_choice :
    ∀ t, (puzzle69 [busterBlader] [busterBlader] 7200).run [.activate 0 none, .pass, .pass,
      .choose (some (.gy 0 false))] = some t → ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-- 墓地里的魔法卡（死者苏生）选不到，只能选破坏之剑士 -/
theorem puzzle69_no_spell :
    ((puzzle69 [] [monsterReborn, busterBlader] 7200).run [.activate 0 none, .pass, .pass,
      .choose (some (.gy 0 false))]).isNone ∧
    ((puzzle69 [] [monsterReborn, busterBlader] 7200).run [.activate 0 none, .pass, .pass,
      .choose (some (.gy 1 false))]).map (fun t => (t.me.hand.map Card.name, t.me.grave.map Card.name)) =
      some (["死者苏生", "破坏之剑士"], ["死者苏生", "龙破坏之证"]) := by decide

/-! ## 残局 70：破坏之剑士打里侧的龙

自己场上有破坏之剑士和念力河童（400 攻），对手场上有一只里侧守备表示的钻石龙（7 星龙族，守备力 2800），400 基本分。

破坏之剑士攻击里侧的钻石龙：先翻开，这时它是对方场上表侧表示的龙族怪兽，破坏之剑士 3100，钻石龙被破坏；
对手场上没有怪兽了，念力河童直接攻击 400。念力河童先攻击的话被弹回来（自己受到 2400 的伤害），
破坏之剑士再破坏钻石龙也没有用了。 -/

def puzzle70 (lp : Nat) : State :=
  State.setup { monsters := [busterBlader.toMonster, psychicKappa.toMonster] }
    { lp, monsters := [hyozanryu.toMonster .faceDown] }

/-- 破坏之剑士攻击钻石龙；念力河童直接攻击 -/
theorem puzzle70_line :
    (puzzle70 400).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide

/-- 翻开之后才算龙族怪兽：破坏之剑士 3100，钻石龙被破坏、送去墓地（在墓地里也算），自己不受伤害 -/
theorem puzzle70_flip :
    ((puzzle70 400).run [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]).map
      (fun t => (t.me.lp, t.opp.monsters.length, t.opp.grave.map Card.name, t.me.monsters.map (t.atkOf .mine))) =
      some (8000, 0, ["钻石龙"], [3100, 400]) := by decide

theorem puzzle70_wins : (puzzle70 400).Wins := by win_search

theorem puzzle70_lp401 : ¬ (puzzle70 401).Wins := by no_win_search

/-- 念力河童先攻击就赢不了了 -/
theorem puzzle70_wrong_order :
    ∀ t, (puzzle70 400).run [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass] = some t →
      ¬ t.Wins :=
  State.no_win_after (by decide +kernel)

/-! # 第二十一部分：以墓地的卡为对象加入手卡（魔法石采掘、魔法再生）

「以自己墓地 1 张……为对象，加入手卡」（`Effect.recover`）：发动时选对象（`.activate 第几张 (some (.grave .mine 第几张))`），
结算时那张卡还在墓地里的话加入手卡（`State.resolve_recover`）。魔法石采掘「丢弃 2 张手卡，然后以自己墓地 1 张魔法卡为对象」、
魔法再生「从手卡把 2 张魔法卡送去墓地，然后……」**先支付代价再选对象**（`State.targetState_recover`）：
作为代价丢弃的卡已经在墓地里了（接在原来的墓地后面），可以选它们；不过支付代价之前墓地里就要有可以选的卡
（官方的补充说明，`State.recover_needs_target`）。丢弃的手卡在动作里写成编号的列表
（发动的卡离开手卡之后的编号，从小到大：`.activate 0 t [0, 1]`）。

墓地的卡不算在回合长度的预算里，把魔法陷阱卡加入手卡会让预算增加 30，比发动一张魔法卡减少的还多：
所以能把魔法陷阱卡从墓地加入手卡的卡都要有丢弃手卡的代价（`CardKind.effect?`、`Card.effect?_recover_cost`），
不然两张这样的卡可以互相加入手卡，一回合永远不结束（见 `TurnBound.lean`）。这里收录的魔法石采掘、魔法再生都有。
只能选怪兽卡的（死者转生、战士生还）和以前从墓地加入手卡的效果一样（+26）。 -/

/-! ## 残局 71：先丢弃，再选对象

手卡是魔法石采掘、死者苏生和青眼白龙，墓地里只有一张火球（500 伤害）。对手 3000 基本分，场上什么都没有。

青眼白龙（8 星）没有祭品不能通常召唤，死者苏生没有能叫的怪兽；魔法石采掘以火球为对象的话只有 500。
但是魔法石采掘先丢弃 2 张手卡：把死者苏生和青眼白龙丢弃，**然后**再选对象，可以选刚丢弃的死者苏生；
死者苏生把墓地的青眼白龙特殊召唤，直接攻击 3000。

火球不能少：支付代价之前墓地里就要有魔法卡（官方的补充说明）。墓地是空的话魔法石采掘不能发动，
1 点伤害也打不出。 -/

def puzzle71 (grave hand : List Card) (lp : Nat) : State :=
  State.setup { hand := magicalStoneExcavation :: hand, grave } { lp }

/-- 魔法石采掘丢弃死者苏生和青眼白龙，以墓地第 1 张（死者苏生）为对象；死者苏生叫青眼白龙；直接攻击 -/
theorem puzzle71_line :
    (puzzle71 [hinotama] [monsterReborn, blueEyesWhiteDragon] 3000).isLethal
      [.activate 0 (some (.grave .mine 1)) [0, 1], .pass, .pass, .activate 0 (some (.grave .mine 1)), .pass, .pass,
        .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by decide

/-- 发动之前墓地里只有火球；支付代价之后丢弃的两张卡接在后面，选得到死者苏生。结算之后死者苏生回到手卡，
魔法石采掘送去墓地 -/
theorem puzzle71_cost_first :
    ((puzzle71 [hinotama] [monsterReborn, blueEyesWhiteDragon] 3000).run
      [.activate 0 (some (.grave .mine 1)) [0, 1]]).map
      (fun t => (t.me.hand.map Card.name, t.me.grave.map Card.name)) = some ([], ["火球", "死者苏生", "青眼白龙"]) ∧
    ((puzzle71 [hinotama] [monsterReborn, blueEyesWhiteDragon] 3000).run
      [.activate 0 (some (.grave .mine 1)) [0, 1], .pass, .pass]).map
      (fun t => (t.me.hand.map Card.name, t.me.grave.map Card.name)) =
      some (["死者苏生"], ["火球", "青眼白龙", "魔法石采掘"]) := by decide

/-- 只能选魔法卡：以墓地的青眼白龙为对象不行 -/
theorem puzzle71_spell_only :
    ((puzzle71 [hinotama] [monsterReborn, blueEyesWhiteDragon] 3000).run
      [.activate 0 (some (.grave .mine 2)) [0, 1]]).isNone := by
  decide

theorem puzzle71_wins : (puzzle71 [hinotama] [monsterReborn, blueEyesWhiteDragon] 3000).Wins := by win_search

theorem puzzle71_lp3001 : ¬ (puzzle71 [hinotama] [monsterReborn, blueEyesWhiteDragon] 3001).Wins := by no_win_search

/-- 墓地是空的话，魔法石采掘不能发动（支付代价之后才有的死者苏生不算），1 点伤害也打不出 -/
theorem puzzle71_empty_grave :
    ((puzzle71 [] [monsterReborn, blueEyesWhiteDragon] 3000).run [.activate 0 (some (.grave .mine 0)) [0, 1]]).isNone ∧
    ¬ (puzzle71 [] [monsterReborn, blueEyesWhiteDragon] 1).Wins := by
  refine ⟨by decide, by decide +kernel⟩

/-- 手卡不够 2 张丢弃的话，魔法石采掘不能发动 -/
theorem puzzle71_one_card :
    ((puzzle71 [hinotama] [monsterReborn] 3000).run [.activate 0 (some (.grave .mine 0)) [0]]).isNone ∧
    ¬ (puzzle71 [hinotama] [monsterReborn] 3000).Wins := by
  refine ⟨by decide, by decide +kernel⟩

/-! ## 残局 72：先让魔法干扰阵用掉

手卡是死者苏生、魔法再生和两张强欲之壶（卡组是空的，强欲之壶不能发动），墓地里有青眼白龙。
对手 3000 基本分，场上盖放着魔法干扰阵（魔法卡发动时，丢弃 1 张手卡，那次发动无效并破坏），手卡有一张黑魔术师。

先发动死者苏生：对手不无效的话青眼白龙直接攻击就赢了，所以对手要用魔法干扰阵无效它，死者苏生被破坏、送去墓地。
然后魔法再生把两张强欲之壶送去墓地，以墓地的死者苏生为对象加入手卡，再发动一次。
先发动魔法再生是不行的：墓地里还没有魔法卡，不能发动（送去墓地的强欲之壶是支付代价之后才有的）。 -/

def puzzle72 (junk : List Card) (lp : Nat) : State :=
  State.setup { hand := [monsterReborn, spellReproduction] ++ junk, grave := [blueEyesWhiteDragon] }
    { lp, hand := [darkMagician], spellTraps := [magicJammer.toSet] }

/-- 死者苏生被魔法干扰阵无效；魔法再生把它拿回来；再发动死者苏生；直接攻击 -/
theorem puzzle72_line :
    (puzzle72 [potOfGreed, potOfGreed] 3000).isLethal [.activate 0 (some (.grave .mine 0)),
      .activateSet 0 none [0], .pass, .pass, .activate 0 (some (.grave .mine 1)) [0, 1], .pass, .pass,
      .activate 0 (some (.grave .mine 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none,
      .pass, .pass, .pass, .pass] = true := by decide

/-- 被无效的死者苏生被破坏、送去墓地（对手丢弃了黑魔术师）；魔法再生发动时两张强欲之壶送去墓地，
对象是墓地第 1 张的死者苏生 -/
theorem puzzle72_negated :
    ((puzzle72 [potOfGreed, potOfGreed] 3000).run [.activate 0 (some (.grave .mine 0)),
      .activateSet 0 none [0], .pass, .pass]).map
      (fun t => (t.me.hand.map Card.name, t.me.grave.map Card.name, t.opp.grave.map Card.name)) =
      some (["魔法再生", "强欲之壶", "强欲之壶"], ["青眼白龙", "死者苏生"], ["黑魔术师", "魔法干扰阵"]) ∧
    ((puzzle72 [potOfGreed, potOfGreed] 3000).run [.activate 0 (some (.grave .mine 0)),
      .activateSet 0 none [0], .pass, .pass, .activate 0 (some (.grave .mine 1)) [0, 1]]).map
      (fun t => (t.me.hand.map Card.name, t.me.grave.map Card.name)) =
      some ([], ["青眼白龙", "死者苏生", "强欲之壶", "强欲之壶"]) := by decide

theorem puzzle72_wins : (puzzle72 [potOfGreed, potOfGreed] 3000).Wins := by win_search

theorem puzzle72_lp3001 : ¬ (puzzle72 [potOfGreed, potOfGreed] 3001).Wins := by no_win_search

/-- 魔法再生送去墓地的要是魔法卡：手卡是强欲之壶和青眼白龙的话不能发动，赢不了 -/
theorem puzzle72_spells_only : ¬ (puzzle72 [potOfGreed, blueEyesWhiteDragon] 3000).Wins := by no_win_search

/-- 先发动魔法再生不行：墓地里只有青眼白龙，不能以送去墓地的强欲之壶为对象 -/
theorem puzzle72_wrong_order :
    ((puzzle72 [potOfGreed, potOfGreed] 3000).run [.activate 1 (some (.grave .mine 1)) [1, 2]]).isNone := by
  decide

/-! # 第二十二部分：「发动的回合，自己不能……」

黑羽之宝札（从手卡把 1 只「黑羽」怪兽除外发动。抽 2 张卡。这张卡发动的回合，自己不能把怪兽特殊召唤）、
休战增援（从卡组把 1 只 2 星以下的战士族怪兽特殊召唤。这张卡发动的回合，自己不能进行战斗阶段）
这样的限制（`Card.oath`）有两面：

* 这回合**已经**特殊召唤过（进入过战斗阶段）的话，这张卡不能发动（`State.oath_no_activate`）；
* 发动之后，这回合不能再特殊召唤（进入战斗阶段）（`State.activateFrom_swear`、`State.reborn_oath`、
  `State.extraSummon_maySpecial`、`State.toBattle_noBattle`）。

发动被无效的话，这个限制也不算（`State.resolveBody_negated_oath`）。对手在自己的回合发动休战增援不受影响：
不能进行战斗阶段的是发动的玩家「自己」的回合。 -/

/-! ## 残局 73：先抽卡，还是先苏生

手卡是黑羽之宝札、黑羽-东云之东风（暗属性鸟兽族 4 星调整，700 攻）和死者苏生；墓地里有多隆（900 攻），
卡组从上往下是火炎地狱（给对手 1000 伤害，自己受到 500 伤害）和另一只黑羽-东云之东风。对手 1700 基本分，场上什么都没有。

死者苏生叫多隆、通常召唤黑羽-东云之东风，一共只有 900 + 700 = 1600；苏生之后黑羽之宝札就不能发动了。
先发动黑羽之宝札：除外手卡的黑羽-东云之东风，抽到火炎地狱和另一只，1000 + 700 = 1700。这之后死者苏生不能发动。
没有这个限制的话（假想的卡）可以全都用上，打出 2600。 -/

def puzzle73 (feathers : Card) (lp : Nat) (oppST : List SetCard := []) (oppHand : List Card := []) : State :=
  State.setup { hand := [feathers, blackwingKochiTheDaybreak, monsterReborn], grave := [doron],
                deck := [tremendousFire, blackwingKochiTheDaybreak] }
    { lp, spellTraps := oppST, hand := oppHand }

/-- 黑羽之宝札除外黑羽-东云之东风，抽 2 张；火炎地狱；通常召唤抽到的另一只，直接攻击 -/
theorem puzzle73_line :
    (puzzle73 cardsForBlackFeathers 1700).isLethal [.activate 0 none [0], .pass, .pass, .activate 1 none, .pass, .pass,
      .summon 1 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass] = true := by
  decide

theorem puzzle73_wins : (puzzle73 cardsForBlackFeathers 1700).Wins := by win_search

theorem puzzle73_lp1701 : ¬ (puzzle73 cardsForBlackFeathers 1701).Wins := by no_win_search

/-- 黑羽之宝札结算之后：黑羽-东云之东风除外了，记下了限制，死者苏生不能发动 -/
theorem puzzle73_after :
    ((puzzle73 cardsForBlackFeathers 1700).run [.activate 0 none [0], .pass, .pass]).map
      (fun s => (s.me.hand.map Card.name, s.me.banished.map Card.name, s.me.oaths,
        (s.step (.activate 0 (some (.grave .mine 0)))).isSome)) =
      some (["死者苏生", "火炎地狱", "黑羽-东云之东风"], ["黑羽-东云之东风"], [{ noSpecial := true }], false) := by decide

/-- 先用死者苏生特殊召唤的话，黑羽之宝札不能发动 -/
theorem puzzle73_reborn_first :
    ((puzzle73 cardsForBlackFeathers 1700).run [.activate 2 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.specialSummoned, (s.step (.activate 0 none [0])).isSome)) =
      some (["多隆"], true, false) := by decide

/-- 没有「不能特殊召唤」的假想的黑羽之宝札：抽卡之后还能苏生，1000 + 900 + 700 = 2600 -/
theorem puzzle73_no_oath : (puzzle73 { cardsForBlackFeathers with oath := {} } 2600).Wins := by win_search

/-- 对手用魔法干扰阵把黑羽之宝札无效的话（作为代价除外的黑羽-东云之东风回不来），限制不算，死者苏生可以发动 -/
theorem puzzle73_negated :
    ((puzzle73 cardsForBlackFeathers 1700 [magicJammer.toSet] [doron]).run
      [.activate 0 none [0], .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.me.banished.map Card.name, s.me.oaths, s.me.locked,
        (s.step (.activate 0 (some (.grave .mine 0)))).isSome)) =
      some (["黑羽-东云之东风"], [], [], true) := by decide

/-! ## 残局 74：休战增援的代价

自己场上有加农炮兵（1400 攻。解放自己 1 只怪兽才能发动：给对手 500 伤害），盖着休战增援；
卡组里有暗影战士（战士族 2 星，800 攻）。对手 1900 基本分，场上什么都没有。

休战增援能多叫一只怪兽，但是发动的回合不能进行战斗阶段：只能解放两只给 1000 伤害。
不发动它：加农炮兵直接攻击 1400，主要阶段 2 解放自己 500，一共 1900。战斗阶段之后休战增援就不能发动了。
没有这个限制的话（假想的卡）：两只直接攻击 2200，再解放两只 1000，一共 3200。 -/

def puzzle74 (truth : Card) (lp : Nat) : State :=
  State.setup { monsters := [cannonSoldier.toMonster], spellTraps := [truth.toSet], deck := [kageningen] } { lp }

/-- 加农炮兵直接攻击；主要阶段 2 解放自己，给 500 伤害 -/
theorem puzzle74_line :
    (puzzle74 reinforceTruth 1900).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .toMain2, .ignite 0 [0] none, .pass, .pass] = true := by decide

theorem puzzle74_wins : (puzzle74 reinforceTruth 1900).Wins := by win_search

theorem puzzle74_lp1901 : ¬ (puzzle74 reinforceTruth 1901).Wins := by no_win_search

/-- 休战增援叫出暗影战士之后，不能进入战斗阶段 -/
theorem puzzle74_no_battle :
    ((puzzle74 reinforceTruth 1900).run [.activateSet 0 none, .pass, .pass, .choose (some (.deck 0 false))]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.oaths, (s.step .toBattle).isSome)) =
      some (["加农炮兵", "暗影战士"], [{ noBattle := true }], false) := by decide

/-- 进入过战斗阶段的话，主要阶段 2 不能发动休战增援 -/
theorem puzzle74_after_battle :
    ((puzzle74 reinforceTruth 1900).run [.toBattle, .pass, .pass, .toMain2]).map
      (fun s => (s.step (.activateSet 0 none)).isSome) = some false := by decide

/-- 没有「不能进行战斗阶段」的假想的休战增援：1400 + 800 + 500 + 500 = 3200 -/
theorem puzzle74_no_oath : (puzzle74 { reinforceTruth with oath := {} } 3200).Wins := by win_search

/-! # 第二十三部分：「除了……以外不能特殊召唤」

幻奏的音姬 天才之莫扎特（1 回合 1 次，从手卡把 1 只光属性天使族怪兽特殊召唤。这个效果发动的回合，
自己不是光属性怪兽不能特殊召唤）、独奏的第1乐章（自己场上没有怪兽的场合才能发动。从手卡·卡组把 1 只
4 星以下的「幻奏」怪兽特殊召唤。这张卡发动的回合，自己不是「幻奏」怪兽不能特殊召唤）这样的限制带着例外
（`Oath.spExcept`）：

* 例外的怪兽不受限制：发动之后还能特殊召唤它们（`Oath.forbids_except`、`State.reborn_oath`）；
* 只有不是例外的特殊召唤才挡住发动：这回合特殊召唤过的怪兽全都是例外的话，照样能发动
  （`State.oathOk_except`）。ygopro 里这是只数不符合例外的特殊召唤的计数器（`GetCustomActivityCount`）。

怪兽的起动效果也可以带这种限制（`IgnAbility.oath`）：效果发动的时候记下（`State.ignite_swear`），
这回合已经有过不允许的特殊召唤的话不能发动（`State.ignite_oath`）；效果的发动被无效的话限制不算
（`State.resolveBody_negated_oath_effect`）。

「自己场上没有怪兽的场合才能发动」（`Card.ifNoMonsters`）只在发动的时候看（`State.activateFrom_cond`）：
叫出来的怪兽不影响结算。 -/

/-! ## 残局 75：莫扎特的回合

自己场上有幻奏的音姬 天才之莫扎特（2600 攻）；手卡是织翼者（光属性天使族 7 星，2750 攻）和死者苏生，
墓地里有真红眼黑龙（暗属性，2400 攻）和北风与太阳（光属性天使族，1000 攻）。对手 6350 基本分，场上什么都没有。

莫扎特的效果叫出织翼者之后，死者苏生不能叫真红眼黑龙，只能叫北风与太阳：2600 + 2750 + 1000 = 6350。
先用死者苏生叫真红眼黑龙的话，莫扎特的效果就不能发动了；先叫北风与太阳（光属性）不影响。
没有这个限制的话（假想的卡）：2600 + 2750 + 2400 = 7750。 -/

def puzzle75 (maestra : Card) (lp : Nat) (oppST : List SetCard := []) (oppHand : List Card := []) : State :=
  State.setup { monsters := [maestra.toMonster], hand := [wingweaver, monsterReborn],
                grave := [redEyesBlackDragon, rayTemperature] }
    { lp, spellTraps := oppST, hand := oppHand }

/-- 没有「不是光属性怪兽不能特殊召唤」的假想的莫扎特 -/
def mozartaNoOath : Card :=
  { mozartaTheMelodiousMaestra with
    kind := .monster { level := 8, atk := 2600, dfn := 2000, race := .fairy, attr := .light,
                       ignition := some { effect := .trig (.summonCard .hand { attrs := [.light], races := [.fairy] } none),
                                          once := true } } }

/-- 莫扎特叫出织翼者；死者苏生叫北风与太阳；三只直接攻击 -/
theorem puzzle75_line :
    (puzzle75 mozartaTheMelodiousMaestra 6350).isLethal [.ignite 0 [] none, .pass, .pass, .choose (some (.hand 0 false)),
      .activate 0 (some (.grave .mine 1)), .pass, .pass, .toBattle, .pass, .pass,
      .attack 0 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide

theorem puzzle75_wins : (puzzle75 mozartaTheMelodiousMaestra 6350).Wins := by win_search

theorem puzzle75_lp6351 : ¬ (puzzle75 mozartaTheMelodiousMaestra 6351).Wins := by no_win_search

/-- 莫扎特的效果结算之后：记下了带例外的限制，死者苏生能叫北风与太阳，不能叫真红眼黑龙 -/
theorem puzzle75_after :
    ((puzzle75 mozartaTheMelodiousMaestra 6350).run [.ignite 0 [] none, .pass, .pass, .choose (some (.hand 0 false))]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.oaths,
        (s.step (.activate 0 (some (.grave .mine 0)))).isSome, (s.step (.activate 0 (some (.grave .mine 1)))).isSome)) =
      some (["幻奏的音姬 天才之莫扎特", "织翼者"], [{ noSpecial := true, spExcept := some { attrs := [.light] } }],
        false, true) := by decide

/-- 先用死者苏生叫真红眼黑龙的话，莫扎特的效果不能发动 -/
theorem puzzle75_dark_first :
    ((puzzle75 mozartaTheMelodiousMaestra 6350).run [.activate 1 (some (.grave .mine 0)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, (s.step (.ignite 0 [] none)).isSome)) =
      some (["幻奏的音姬 天才之莫扎特", "真红眼黑龙"], false) := by decide

/-- 先叫光属性的北风与太阳不影响：莫扎特的效果照样能发动 -/
theorem puzzle75_light_first :
    ((puzzle75 mozartaTheMelodiousMaestra 6350).run [.activate 1 (some (.grave .mine 1)), .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, (s.step (.ignite 0 [] none)).isSome)) =
      some (["幻奏的音姬 天才之莫扎特", "北风与太阳"], true) := by decide

/-- 没有限制的假想的莫扎特：2600 + 2750 + 2400 = 7750 -/
theorem puzzle75_no_oath : (puzzle75 mozartaNoOath 7750).Wins := by win_search

/-- 对手用天罚（丢弃 1 张手卡）把莫扎特的效果的发动无效并破坏的话，限制不算：死者苏生能叫真红眼黑龙 -/
theorem puzzle75_negated :
    ((puzzle75 mozartaTheMelodiousMaestra 6350 [divineWrath.toSet] [doron]).run
      [.ignite 0 [] none, .activateSet 0 none [0], .pass, .pass]).map
      (fun s => (s.me.monsters.map Monster.name, s.me.grave.map Card.name, s.me.oaths,
        (s.step (.activate 1 (some (.grave .mine 0)))).isSome)) =
      some ([], ["真红眼黑龙", "北风与太阳", "幻奏的音姬 天才之莫扎特"], [], true) := by decide

end YuGiOh.Puzzles
