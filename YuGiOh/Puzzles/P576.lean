import YuGiOh.Puzzles.Common

/-!
# 游戏王：用真实卡牌出的残局 576～600

说明见 `YuGiOh/Puzzles.lean`。
-/

namespace YuGiOh.Puzzles

open YuGiOh RealCards

/-! ## 残局 576：V形蛇T301

自己场上有 X-首领加农（光属性机械族，攻 1800）和电子双生龙（光属性机械族，攻 2800，可以攻击两次），墓地有 V形蛇T301（攻 1200，怪兽之间的攻击宣言时可以从手卡、墓地特殊召唤，自己场上其他的
光属性机械族怪兽攻击力上升 1200）；对手场上有银牙狼（攻 1200）和青眼白龙（攻 3000），基本分 8000。

X-首领加农攻击银牙狼时特殊召唤 V形蛇T301，电子双生龙就能破坏青眼白龙，再直接攻击一次：1800 + 1000 + 4000 + 1200 = 8000。 -/

def puzzle576 (lp : Nat) : State :=
  State.setup { monsters := [xHeadCannon.toMonster, cyberTwinDragon.toMonster], grave := [vicViperT301] }
    { lp, monsters := [silverFang.toMonster, blueEyesWhiteDragon.toMonster] }

theorem puzzle576_line :
    (puzzle576 8000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .trigger 0 none, .pass, .pass,
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle576_wins : (puzzle576 8000).Wins := by win_search

theorem puzzle576_lp8001 : ¬ (puzzle576 8001).Wins := by no_win_search

/-- V形蛇T301（怪兽和怪兽之间的攻击宣言时，可以从手卡、墓地特殊召唤，1 回合 1 次，离场时除外；自己场上其他的光属性机械族怪兽攻击力上升 1200）：直接攻击时不诱发；墓地有两张也只能特殊召唤一张；
对手手卡里的在自己攻击时也诱发，对手的 X-首领加农变成 3000，重新选择攻击对象时还选它的话，和青眼白龙同归于尽。场上有两只的话互相上升。被黑洞破坏的话除外。
结果是（双方的怪兽和是不是守备表示，[自己的攻击力，对手的攻击力，[对手的基本分，自己除外的张数]]） -/
theorem puzzle576_rules :
    let s := fun (y x g z h : List Card) => State.setup
      { monsters := y.map (·.toMonster), hand := x, grave := g }
      { monsters := z.map (·.toMonster), spellTraps := [mysticalSpaceTyphoon.toSet], hand := h };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense),
        [t.atksOf .mine, t.atksOf .opp, [t.opp.lp, t.me.banished.length]]);
    let snake := vicViperT301;
    let end2 := [Action.pass, .pass];
    let go := fun i j => [Action.toBattle, .pass, .pass, .attack i j];
    let a := s [xHeadCannon, geminiElf] [snake] [] [hyo, blueEyesWhiteDragon] [];
    let b := s [xHeadCannon, blueEyesWhiteDragon] [] [snake, snake] [geminiElf, hyo] [];
    let c := s [blueEyesWhiteDragon] [] [] [xHeadCannon] [snake];
    [see a (go 0 (some 0) ++ .trigger 0 none :: end2), see a (go 1 (some 0) ++ .trigger 0 (some (.alt 0)) :: end2),
      see b (go 0 (some 0) ++ .trigger 0 none :: end2 ++ end2),
      see b (go 0 (some 0) ++ .trigger 0 none :: end2 ++ end2 ++ [.attack 1 (some 0), .trigger 0 none]),
      see (s [xHeadCannon] [snake] [snake] [] []) (go 0 none ++ [.trigger 0 none]),
      see c (go 0 (some 0) ++ .trigger 0 none :: end2 ++ [.attack 0 (some 0)] ++ end2 ++ end2),
      see (s [snake, geminiElf] [] [snake] [hyo] []) (go 1 (some 0) ++ .trigger 0 none :: end2),
      see (s [xHeadCannon, geminiElf] [darkHole] [snake] [axeRaider, hyo] [])
        (go 0 (some 0) ++ .trigger 0 none :: end2 ++ end2 ++ [.toMain2, .activate 0 none] ++ end2)] =
    [some ([[("X-首领加农", false), ("双生精灵", false), ("V形蛇T301", false)], [("冰", false), ("青眼白龙", false)]], [[3000,
      1900, 1200], [800, 3000], [8000, 0]]), some ([[("X-首领加农", false), ("双生精灵", false), ("V形蛇T301", true)],
      [("冰", false), ("青眼白龙", false)]], [[3000, 1900, 1200], [800, 3000], [8000, 0]]), some ([[("X-首领加农",
      false), ("青眼白龙", false), ("V形蛇T301", false)], [("冰", false)]], [[3000, 3000, 1200], [800], [6900, 0]]),
      none, none, some ([[], [("V形蛇T301", false)]], [[], [1200], [8000, 0]]), some ([[("V形蛇T301", false),
      ("双生精灵", false), ("V形蛇T301", false)], [("冰", false)]], [[2400, 1900, 2400], [800], [8000, 0]]), some ([[],
      []], [[], [], [6700, 1]])] := by decide +kernel

/-! ## 残局 577：疾行机人 出局画片（对方的）

自己场上有巨斧袭击者（攻 1700）、双生精灵（攻 1900）和盖放的活死人的呼声，墓地有恶魔召唤（攻 2500）；对手场上没有怪兽，手卡有疾行机人 出局画片（攻 100，对方直接攻击宣言时可以特殊召唤，
对方场上攻击表示的怪兽全部变成守备表示），基本分 2400。

活死人的呼声要留到出局画片用掉之后再发动：恶魔召唤攻击出局画片，2500 - 100 = 2400。 -/

def puzzle577 (lp : Nat) : State :=
  State.setup { monsters := [axeRaider.toMonster, geminiElf.toMonster], grave := [summonedSkull],
                spellTraps := [callOfTheHaunted.toSet] }
    { lp, hand := [speedroidMenko] }

theorem puzzle577_line :
    (puzzle577 2400).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle577_wins : (puzzle577 2400).Wins := by win_search

theorem puzzle577_lp2401 : ¬ (puzzle577 2401).Wins := by no_win_search

/-- 对手手卡里看攻击宣言的五张：疾行机人 出局画片、废品防御者、黑羽-热风之基布利只看直接攻击，校验和龙（特殊召唤之后回复 1200）和美西螈绅士什么攻击都看。出局画片把自己攻击表示的怪兽全部变成守备表示，
它只能攻击表示特殊召唤；别的可以选守备表示。同一个连锁上只能发动一张。结果是（双方的怪兽和是不是守备表示，对手的基本分） -/
theorem puzzle577_rules :
    let s := fun (y : List Monster) (h : List Card) => State.setup
      { monsters := [geminiElf.toMonster, axeRaider.toMonster] }
      { monsters := y, hand := h, spellTraps := [sakuretsuArmor.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense), t.opp.lp);
    let end2 := [Action.pass, .pass];
    let go := fun j => [Action.toBattle, .pass, .pass, .attack 0 j];
    let menko := speedroidMenko;
    let elf := [mysticalElf.toMonster];
    [see (s [] [menko]) (go none ++ .trigger 0 none :: end2),
      see (s [] [menko]) (go none ++ [.trigger 0 (some (.alt 0))]),
      see (s [] [junkDefender]) (go none ++ .trigger 0 (some (.alt 0)) :: end2),
      see (s [] [blackwingGhibliTheSearingWind]) (go none ++ .trigger 0 none :: end2),
      see (s [] [checksumDragon]) (go none ++ .trigger 0 (some (.alt 0)) :: end2),
      see (s [] [gentlemander]) (go none ++ .trigger 0 none :: end2),
      see (s [] [menko, checksumDragon]) (go none ++ .pass :: .trigger 0 none :: end2),
      see (s [] [menko, checksumDragon]) (go none ++ [.trigger 0 none, .trigger 0 none]),
      see (s elf [menko]) (go (some 0) ++ [.trigger 0 none]),
      see (s elf [junkDefender]) (go (some 0) ++ [.trigger 0 none]),
      see (s elf [blackwingGhibliTheSearingWind]) (go (some 0) ++ [.trigger 0 none]),
      see (s elf [checksumDragon]) (go (some 0) ++ .trigger 0 none :: end2),
      see (s elf [gentlemander]) (go (some 0) ++ .trigger 0 (some (.alt 0)) :: end2)] =
    [some ([[("双生精灵", true), ("巨斧袭击者", true)], [("疾行机人 出局画片", false)]], 8000), none, some ([[("双生精灵", false),
      ("巨斧袭击者", false)], [("废品防御者", true)]], 8000), some ([[("双生精灵", false), ("巨斧袭击者", false)], [("黑羽-热风之基布利",
      false)]], 8000), some ([[("双生精灵", false), ("巨斧袭击者", false)], [("校验和龙", true)]], 9200), some ([[("双生精灵",
      false), ("巨斧袭击者", false)], [("美西螈绅士", false)]], 8000), some ([[("双生精灵", false), ("巨斧袭击者", false)],
      [("校验和龙", false)]], 9200), none, none, none, none, some ([[("双生精灵", false), ("巨斧袭击者", false)], [("圣精灵",
      false), ("校验和龙", false)]], 9200), some ([[("双生精灵", false), ("巨斧袭击者", false)], [("圣精灵", false), ("美西螈绅士",
      true)]], 8000)] := by decide +kernel

/-- 这几张卡在场上的效果：黑羽-热风之基布利交换原本的攻守（1 回合 1 次），废品防御者守备力上升 300（1 回合 1 次，对方回合也能用），校验和龙攻击表示时不会被战斗破坏，
美西螈绅士表侧表示在场上时，对方不能选别的怪兽（里侧表示的也不能）作为攻击对象。结果是（双方的怪兽，[自己的攻击力，自己的守备力，双方的基本分]） -/
theorem puzzle577_field_rules :
    let s := fun (x y : List Monster) => State.setup
      { monsters := x } { monsters := y, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me, t.opp].map fun p => p.monsters.map (·.name),
        [t.atksOf .mine, t.me.monsters.map (t.defOf .mine ·), [t.me.lp, t.opp.lp]]);
    let end2 := [Action.pass, .pass];
    let go := fun i j => [Action.toBattle, .pass, .pass, .attack i (some j), .pass, .pass, .pass, .pass];
    let elf := geminiElf.toMonster;
    [see (s [blackwingGhibliTheSearingWind.toMonster] []) (.ignite 0 [] none :: end2),
      see (s [blackwingGhibliTheSearingWind.toMonster] []) (.ignite 0 [] none :: end2 ++ [.ignite 0 [] none]),
      see (s [junkDefender.toMonster .defense] []) (.quick 0 none :: end2),
      see (s [junkDefender.toMonster .defense] []) (.quick 0 none :: end2 ++ [.quick 0 none]),
      see (s [elf] [checksumDragon.toMonster]) (go 0 0),
      see (s [blueEyesWhiteDragon.toMonster] [checksumDragon.toMonster .defense]) (go 0 0),
      see (s [elf] [gentlemander.toMonster, hyo.toMonster .faceDown]) (go 0 1),
      see (s [elf] [gentlemander.toMonster, hyo.toMonster .faceDown]) (go 0 0),
      see (s [elf] [gentlemander.toMonster .faceDown, hyo.toMonster .faceDown]) (go 0 1)] =
    [some ([["黑羽-热风之基布利"], []], [[1600], [0], [8000, 8000]]), none, some ([["废品防御者"], []], [[500], [2100],
      [8000, 8000]]), none, some ([["双生精灵"], ["校验和龙"]], [[1900], [900], [8000, 6500]]), some ([["青眼白龙"], []],
      [[3000], [2500], [8000, 8000]]), none, some ([["双生精灵"], ["冰"]], [[1900], [900], [8000, 7300]]),
      some ([["双生精灵"], ["美西螈绅士"]], [[1900], [900], [8000, 8000]])] := by decide +kernel

/-! ## 残局 578：同调磁铁头

自己场上有调整战士（3 星调整，战士族）和埴轮（2 星），手卡有同调磁铁头（3 星调整，自己同调召唤成功时可以从手卡特殊召唤），额外卡组有魔力人造人（5 星，攻 2400）和巨人斗士（8 星，攻 2800，
双方墓地每有 1 只战士族怪兽上升 100）；对手场上有黑魔术师（攻 2500），基本分 400。

先同调召唤魔力人造人，特殊召唤同调磁铁头，两只再同调召唤巨人斗士：2900 - 2500 = 400。 -/

def puzzle578 (lp : Nat) : State :=
  State.setup { monsters := [tuneWarrior.toMonster, haniwa.toMonster], hand := [synchroMagnet],
                extra := [magicalAndroid, colossalFighter] }
    { lp, monsters := [darkMagician.toMonster] }

theorem puzzle578_line :
    (puzzle578 400).isLethal [.extraSummon 0 [0, 1] false, .trigger 0 none, .pass, .pass,
      .extraSummon 0 [0, 1] false, .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass,
      .pass, .pass] = true := by decide +kernel

theorem puzzle578_wins : (puzzle578 400).Wins := by win_search

theorem puzzle578_lp401 : ¬ (puzzle578 401).Wins := by no_win_search

/-- 同调磁铁头（自己同调召唤成功时，可以从手卡特殊召唤；不能通常召唤）：特殊召唤之后可以当调整，超量召唤时不诱发。疯帽黑客（对方特殊召唤怪兽的场合，可以从手卡特殊召唤）和电子恐龙（对方从手卡把怪兽特殊召唤时，
可以从手卡特殊召唤）在对手手卡里：同调召唤时疯帽黑客诱发；死者苏生从墓地特殊召唤时电子恐龙不诱发，科技属 突击兵按召唤规则从手卡特殊召唤时诱发；通常召唤时都不诱发。
结果是双方的怪兽和是不是守备表示 -/
theorem puzzle578_rules :
    let s := fun (y : List Monster) (x h : List Card) => State.setup
      { monsters := y, hand := x, grave := [summonedSkull],
        extra := [gaiaKnightTheForceOfEarth, magicalAndroid, gemKnightPearl] }
      { monsters := [darkMagician.toMonster], hand := h, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense);
    let end2 := [Action.pass, .pass];
    let two := [tuneWarrior.toMonster, solitude.toMonster];
    let up := fun i => Action.extraSummon i [0, 1] false;
    [see (s two [synchroMagnet] []) (up 0 :: .trigger 0 (some (.alt 0)) :: end2),
      see (s (two ++ [haniwa.toMonster]) [synchroMagnet] [])
        (up 0 :: .trigger 0 none :: end2 ++ .extraSummon 0 [0, 2] false :: end2),
      see (s [geminiElf.toMonster, axeRaider.toMonster] [synchroMagnet] []) [up 2, .trigger 0 none],
      see (s two [synchroMagnet] []) [.summon 0 []],
      see (s two [synchroMagnet] [madHacker]) (up 0 :: .trigger 0 none :: .trigger 0 (some (.alt 0)) :: end2),
      see (s two [geminiElf] [madHacker]) [.summon 0 [], .trigger 0 none],
      see (s two [monsterReborn] [madHacker, cyberDinosaur])
        (.activate 0 (some (.grave .mine 0)) :: end2 ++ .trigger 0 none :: end2),
      see (s two [monsterReborn] [cyberDinosaur]) (.activate 0 (some (.grave .mine 0)) :: end2 ++ [.trigger 0 none]),
      see (s [] [tGStriker] [cyberDinosaur]) (.proc 0 false [] :: .trigger 0 none :: end2),
      see (s two [geminiElf] [cyberDinosaur]) [.summon 0 [], .trigger 0 none]] =
    [some [[("大地之骑士 盖亚骑士", false), ("同调磁铁头", true)], [("黑魔术师", false)]], some [[("大地之骑士 盖亚骑士", false), ("魔力人造人",
      false)], [("黑魔术师", false)]], none, none, some [[("大地之骑士 盖亚骑士", false), ("同调磁铁头", false)], [("黑魔术师",
      false), ("疯帽黑客", true)]], none, some [[("调整战士", false), ("孤寂", false), ("恶魔召唤", false)], [("黑魔术师", false),
      ("疯帽黑客", false)]], none, some [[("科技属 突击兵", false)], [("黑魔术师", false), ("电子恐龙", false)]], none] := by
      decide +kernel

/-! ## 残局 579：暗绿芽、除草兽

自己场上有除草兽（攻 100，解放 1 只植物族怪兽，破坏对方 1 张表侧表示的卡），手卡有曼陀罗天使号手（植物族调整，攻 1900），墓地有暗绿芽（植物族，自己场上通常召唤植物族调整成功时可以特殊召唤）；
对手场上有黑魔术师（攻 2500），基本分 2000。

召唤曼陀罗天使号手，特殊召唤暗绿芽，把它解放来破坏黑魔术师：100 + 1900 = 2000。 -/

def puzzle579 (lp : Nat) : State :=
  State.setup { monsters := [snyffus.toMonster], hand := [angelTrumpeter],
                grave := [darkVerger] }
    { lp, monsters := [darkMagician.toMonster] }

theorem puzzle579_line :
    (puzzle579 2000).isLethal [.summon 0 [], .trigger 0 none, .pass, .pass,
      .ignite 0 [2] (some (.monster .opp 0)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle579_wins : (puzzle579 2000).Wins := by win_search

theorem puzzle579_lp2001 : ¬ (puzzle579 2001).Wins := by no_win_search

/-- 墓地里的三张：暗绿芽（自己场上通常召唤植物族调整成功时，攻击表示特殊召唤）、再开的大朵蔷薇（自己场上 5 星以上的植物族怪兽被破坏的场合）和除草兽（场上的植物族怪兽被破坏的场合，离场时除外）：
暗绿芽不能选守备表示，召唤豌豆战士（不是调整）、调整战士（不是植物族）时不诱发；再开的大朵蔷薇不看 4 星的豌豆战士，也不看对手场上的曼陀林草龙；为上级召唤解放时都不诱发；
对手的豌豆战士被破坏时除草兽诱发，之后为上级召唤解放的话除外。结果是（双方的怪兽和是不是守备表示，自己除外的卡） -/
theorem puzzle579_rules :
    let s := fun (y : List Monster) (x g : List Card) (z : List Monster) => State.setup
      { monsters := y, hand := x, grave := g }
      { monsters := z, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense), t.me.banished.map (·.name));
    let end2 := [Action.pass, .pass];
    let hole := Action.activate 0 none :: end2;
    let a := s [] [angelTrumpeter, beanSoldier, tuneWarrior] [darkVerger] [];
    let grass := mandragon.toMonster;
    [see a (.summon 0 [] :: .trigger 0 none :: end2), see a [.summon 0 [], .trigger 0 (some (.alt 0))],
      see a [.summon 1 [], .trigger 0 none], see a [.summon 2 [], .trigger 0 none],
      see (s [grass] [darkHole] [revivalRose] []) (hole ++ .trigger 0 (some (.alt 0)) :: end2),
      see (s [grass, geminiElf.toMonster] [darkHole] [revivalRose] [hyo.toMonster])
        ([.toBattle, .pass, .pass, .attack 0 (some 0)] ++ end2 ++ end2 ++ [.toMain2] ++ hole ++
          .trigger 0 none :: end2),
      see (s [beanSoldier.toMonster] [darkHole] [revivalRose] []) (hole ++ [.trigger 0 none]),
      see (s [] [darkHole] [revivalRose] [grass]) (hole ++ [.trigger 0 none]),
      see (s [grass] [blueEyesWhiteDragon] [revivalRose, snyffus] []) [.summon 0 [0], .trigger 0 none],
      see (s [] [darkHole] [snyffus] [beanSoldier.toMonster]) (hole ++ .trigger 0 none :: end2),
      see (s [grass] [darkHole, summonedSkull] [snyffus] [])
        (hole ++ .trigger 0 none :: end2 ++ .summon 0 [0] :: end2)] =
    [some ([[("曼陀罗天使号手", false), ("暗绿芽", false)], []], []), none, none, none, some ([[("再开的大朵蔷薇", true)], []],
      []), some ([[("再开的大朵蔷薇", false)], []], []), none, none, none, some ([[("除草兽", false)], []], []),
      some ([[("恶魔召唤", false)], []], ["除草兽"])] := by decide +kernel

/-- 除草兽在场上的效果（解放 1 只植物族怪兽，破坏对方 1 张表侧表示的卡，1 回合 1 次）：不能解放双生精灵，不能选里侧表示的怪兽。自然甜菜菊（对方通常召唤、盖放怪兽时，可以从手卡特殊召唤）在对手手卡里时，
召唤、盖放都诱发，特殊召唤、反转召唤不诱发，自己手卡里的不看自己的召唤。结果是双方的怪兽和是不是守备表示 -/
theorem puzzle579_field_rules :
    let s := fun (y : List Monster) (x h : List Card) => State.setup
      { monsters := y, hand := x } { monsters := [darkMagician.toMonster, hyo.toMonster .faceDown], hand := h };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense);
    let end2 := [Action.pass, .pass];
    let a := s [snyffus.toMonster, beanSoldier.toMonster, copyPlant.toMonster, geminiElf.toMonster] [] [];
    let beet := naturiaCosmobeet;
    [see a (.ignite 0 [1] (some (.monster .opp 0)) :: end2), see a [.ignite 0 [3] (some (.monster .opp 0))],
      see a [.ignite 0 [1] (some (.monster .opp 1))],
      see a (.ignite 0 [1] (some (.monster .opp 0)) :: end2 ++ [.ignite 0 [1] (some (.monster .opp 0))]),
      see (s [] [axeRaider] [beet]) (.summon 0 [] :: .trigger 0 none :: end2),
      see (s [] [axeRaider] [beet]) (.set 0 [] :: .trigger 0 (some (.alt 0)) :: end2),
      see (s [] [tGStriker] [beet]) [.proc 0 false [], .trigger 0 none],
      see (s [axeRaider.toMonster .faceDown] [] [beet]) [.changePosition 0, .trigger 0 none],
      see (s [] [axeRaider, beet] []) [.summon 0 [], .trigger 0 none]] =
    [some [[("除草兽", false), ("复制植物", false), ("双生精灵", false)], [("冰", false)]], none, none, none,
      some [[("巨斧袭击者", false)], [("黑魔术师", false), ("冰", false), ("自然甜菜菊", false)]], some [[("巨斧袭击者", false)],
      [("黑魔术师", false), ("冰", false), ("自然甜菜菊", true)]], none, none, none] := by decide +kernel

/-! ## 残局 580：燃烧拳击手 脱险拳手（对方的）

自己场上有双生精灵（攻 1900）和冰（攻 800），手卡有加农炮兵（攻 1400，解放 1 只怪兽给与对方 500 伤害）；对手场上没有怪兽，手卡有燃烧拳击手 脱险拳手（受到战斗伤害时可以特殊召唤，
回复受到的伤害的数值），基本分 2900。

战斗伤害都会被回复，只有最后一次攻击算数。先召唤加农炮兵，解放冰和它自己，双生精灵再攻击：500 + 500 + 1900 = 2900。 -/

def puzzle580 (lp : Nat) : State :=
  State.setup { monsters := [geminiElf.toMonster, hyo.toMonster], hand := [cannonSoldier] }
    { lp, hand := [battlinBoxerVeil] }

theorem puzzle580_line :
    (puzzle580 2900).isLethal [.summon 0 [], .pass, .pass, .ignite 2 [1] none, .pass, .pass, .ignite 1 [1] none,
      .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle580_wins : (puzzle580 2900).Wins := by win_search

theorem puzzle580_lp2901 : ¬ (puzzle580 2901).Wins := by no_win_search

/-- 燃烧拳击手 脱险拳手（自己受到战斗伤害时，可以从手卡特殊召唤，回复受到的伤害的数值）：直接攻击、攻击表示的怪兽被攻击都算；第一次放弃了，第二次还可以发动，只回复那一次的 800；
昼夜的大火灾的效果伤害、攻击守备表示的怪兽时不诱发。自己攻击时受到的战斗伤害也算，这时诱发的是自己手卡里的。结果是（双方的怪兽和是不是守备表示，双方的基本分） -/
theorem puzzle580_rules :
    let s := fun (y : List Monster) (x h : List Card) (z : List Monster) => State.setup
      { lp := 5000, monsters := y, hand := x } { lp := 5000, monsters := z, hand := h };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense), [t.me.lp, t.opp.lp]);
    let end2 := [Action.pass, .pass];
    let go := fun i j => [Action.toBattle, .pass, .pass, .attack i j, .pass, .pass, .pass, .pass];
    let veil := battlinBoxerVeil;
    let a := s [geminiElf.toMonster, hyo.toMonster] [ookazi] [veil] [];
    [see a (go 0 none ++ .trigger 0 none :: end2), see a (go 0 none ++ .trigger 0 (some (.alt 0)) :: end2),
      see a (go 0 none ++ .pass :: end2 ++ .attack 1 none :: end2 ++ end2 ++ .trigger 0 none :: end2),
      see a [.activate 0 none, .pass, .pass, .trigger 0 none],
      see (s [geminiElf.toMonster] [] [veil] [hyo.toMonster]) (go 0 (some 0) ++ .trigger 0 (some (.alt 0)) :: end2),
      see (s [geminiElf.toMonster] [] [veil] [hyo.toMonster .defense]) (go 0 (some 0) ++ [.trigger 0 none]),
      see (s [hyo.toMonster] [veil] [veil] [geminiElf.toMonster]) (go 0 (some 0) ++ .trigger 0 none :: end2),
      see (s [hyo.toMonster] [veil] [veil] [geminiElf.toMonster]) (go 0 (some 0) ++ [.pass, .trigger 0 none])] =
    [some ([[("双生精灵", false), ("冰", false)], [("燃烧拳击手 脱险拳手", false)]], [5000, 5000]), some ([[("双生精灵", false),
      ("冰", false)], [("燃烧拳击手 脱险拳手", true)]], [5000, 5000]), some ([[("双生精灵", false), ("冰", false)],
      [("燃烧拳击手 脱险拳手", false)]], [5000, 3100]), none, some ([[("双生精灵", false)], [("燃烧拳击手 脱险拳手", true)]], [5000,
      5000]), none, some ([[("燃烧拳击手 脱险拳手", false)], [("双生精灵", false)]], [5000, 5000]), none] := by decide +kernel

/-- X-剑士 巴勒姆罗（自己场上的「剑士」怪兽被战斗破坏送去墓地时，付 500 基本分可以从墓地特殊召唤）：受到 100 战斗伤害之后还剩 500 以上（不到 500 的话不能发动）；
被黑洞破坏、不是「剑士」的怪兽被战斗破坏时不诱发。结果是（自己的基本分，自己的怪兽和是不是守备表示） -/
theorem puzzle580_saber_rules :
    let s := fun (y : List Monster) (x : List Card) (lp : Nat) => State.setup
      { lp, monsters := y, hand := x, grave := [xSaberPalomuro] }
      { monsters := [axeRaider.toMonster, geminiElf.toMonster] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.lp, t.me.monsters.map fun m => (m.name, m.pos == .defense));
    let end2 := [Action.pass, .pass];
    let go := [Action.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .pass, .pass, .pass];
    let y := [xSaberAnuPiranha.toMonster];
    [see (s y [] 8000) (go ++ .trigger 0 none :: end2), see (s y [] 8000) (go ++ .trigger 0 (some (.alt 0)) :: end2),
      see (s y [] 700) (go ++ .trigger 0 none :: end2), see (s y [] 599) (go ++ [.trigger 0 none]),
      see (s y [darkHole] 8000) [.activate 0 none, .pass, .pass, .trigger 0 none],
      see (s [axeRaider.toMonster] [] 8000) (go ++ [.trigger 0 none])] =
    [some (7400, [("X-剑士 巴勒姆罗", false)]), some (7400, [("X-剑士 巴勒姆罗", true)]), some (100, [("X-剑士 巴勒姆罗",
      false)]), none, none, none] := by decide +kernel

/-- 抢救代理驱动员（自己场上的电子界族连接怪兽被对方的效果破坏的场合，可以从手卡、墓地特殊召唤）：对手用雷破破坏 LAN喙嘴龙的话诱发，破坏骑狮机兽（不是连接怪兽）、自己用黑洞破坏、被战斗破坏的话不诱发。
它在场上可以丢弃 1 张魔法卡，从墓地把电子界族怪兽特殊召唤（不能直接攻击，攻击怪兽可以）。结果是（自己的怪兽和是不是守备表示，手卡的张数） -/
theorem puzzle580_link_rules :
    let link : Monster := { lANphorhynchus.toMonster with zone := .emz false };
    let s := fun (y : List Monster) (x g : List Card) (z : List SetCard) => State.setup
      { monsters := y, hand := x, grave := g }
      { monsters := [blueEyesWhiteDragon.toMonster], spellTraps := z, hand := [axeRaider] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      (t.me.monsters.map fun m => (m.name, m.pos == .defense), t.me.hand.length);
    let end2 := [Action.pass, .pass];
    let boss := salvagentDriver;
    let shot := [Action.toBattle, .pass, .activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass];
    [see (s [link] [boss] [] [raigekiBreak.toSet]) (shot ++ .trigger 0 none :: end2),
      see (s [link] [] [boss] [raigekiBreak.toSet]) (shot ++ .trigger 0 (some (.alt 0)) :: end2),
      see (s [leotron.toMonster] [boss] [] [raigekiBreak.toSet]) (shot ++ [.trigger 0 none]),
      see (s [link] [darkHole, boss] [] []) [.activate 0 none, .pass, .pass, .trigger 0 none],
      see (s [link] [boss] [] [])
        ([.toBattle, .pass, .pass, .attack 0 (some 0)] ++ end2 ++ end2 ++ [.trigger 0 none]),
      see (s [boss.toMonster] [darkHole] [leotron] []) (.ignite 0 [0] (some (.grave .mine 0)) :: end2),
      see (s [boss.toMonster] [darkHole] [leotron] [])
        (.ignite 0 [0] (some (.grave .mine 0)) :: end2 ++ [.toBattle, .pass, .pass, .attack 1 (some 0)]),
      see (s [boss.toMonster] [axeRaider] [leotron] []) [.ignite 0 [0] (some (.grave .mine 0))]] =
    [some ([("抢救代理驱动员", false)], 0), some ([("抢救代理驱动员", true)], 0), none, none, none, some ([("抢救代理驱动员", false),
      ("骑狮机兽", false)], 0), some ([("抢救代理驱动员", false), ("骑狮机兽", false)], 0), none] := by decide +kernel

/-! ## 残局 581：重新选择攻击对象（活死人的呼声）

自己场上有青眼白龙（攻 3000）和双生精灵（攻 1900）；对手场上没有怪兽，盖放着活死人的呼声，墓地有黑魔术师（攻 2500），基本分 2400。

青眼白龙先直接攻击。对手这时用活死人的呼声把黑魔术师特殊召唤的话，攻击的怪兽可以重新选择攻击对象：青眼白龙攻击黑魔术师，双生精灵再直接攻击，500 + 1900 = 2400。
双生精灵先攻击的话，黑魔术师出来之后只能停止攻击，基本分就不够了。 -/

def puzzle581 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, geminiElf.toMonster] }
    { lp, grave := [darkMagician], spellTraps := [callOfTheHaunted.toSet] }

theorem puzzle581_line :
    (puzzle581 2400).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 0 (some (.grave .opp 0)), .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle581_wins : (puzzle581 2400).Wins := by win_search

theorem puzzle581_lp2401 : ¬ (puzzle581 2401).Wins := by no_win_search

/-- 重新选择攻击对象：攻击宣言时对方场上的怪兽变多、变少了的话，攻击的怪兽可以再选一次攻击对象，或者停止攻击。对手有怪兽了就不能再直接攻击，对手没有怪兽了就可以直接攻击；
别的怪兽不能代替它攻击；选原来的怪兽也可以；停止攻击的话这次攻击也算用掉了。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle581_rules :
    let s := fun (o : List Monster) (x : List SetCard) => State.setup
      { monsters := [blueEyesWhiteDragon.toMonster, geminiElf.toMonster], hand := [hyo],
        spellTraps := [raigekiBreak.toSet] }
      { monsters := o, grave := [darkMagician, trent], spellTraps := x };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let end4 := [Action.pass, .pass, .pass, .pass];
    let call := fun i => [Action.pass, .activateSet 0 (some (.grave .opp i)), .pass, .pass];
    let a := s [] [callOfTheHaunted.toSet, mysticalSpaceTyphoon.toSet];
    let b := s [silverFang.toMonster] [callOfTheHaunted.toSet, mysticalSpaceTyphoon.toSet];
    [see a (go ++ .attack 0 none :: call 0 ++ .attack 0 (some 0) :: end4),
      see a (go ++ .attack 0 none :: call 0 ++ [.attack 0 none]),
      see a (go ++ .attack 0 none :: call 0 ++ [.attack 1 (some 0)]),
      see a (go ++ .attack 0 none :: call 0 ++ [.pass]),
      see a (go ++ .attack 0 none :: call 0 ++ [.pass, .attack 0 (some 0)]),
      see a (go ++ .attack 0 none :: call 1 ++ .pass :: .attack 1 (some 0) :: end4),
      see b (go ++ .attack 1 (some 0) :: call 0 ++ .attack 1 (some 0) :: end4),
      see b (go ++ .attack 1 (some 0) :: call 0 ++ .attack 1 (some 1) :: end4),
      see b (go ++ [.attack 0 (some 0), .activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass] ++
        .attack 0 none :: end4),
      see b (go ++
        [.attack 0 (some 0), .activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass, .attack 0 (some 0)])] =
    [some ([8000, 7500], [["青眼白龙", "双生精灵"], []]), none, none, some ([8000, 8000], [["青眼白龙", "双生精灵"], ["黑魔术师"]]),
      none, some ([8000, 7600], [["青眼白龙", "双生精灵"], []]), some ([8000, 7300], [["青眼白龙", "双生精灵"], ["黑魔术师"]]),
      some ([7400, 8000], [["青眼白龙"], ["银牙狼", "黑魔术师"]]), some ([8000, 5000], [["青眼白龙", "双生精灵"], []]), none] := by
      decide +kernel

/-- 重新选择攻击对象之后，不再是攻击宣言时：神圣防护罩 -反射镜力- 第一次的攻击宣言时可以发动，重新选择之后不能，炸裂装甲也不能；「被选择作为攻击对象时」的棘之壁反过来，直接攻击时不能发动，
重新选择了植物族的特伦特之后可以发动（选了黑魔术师的话不能）。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle581_window_rules :
    let s := fun (o : List Monster) (x : List SetCard) => State.setup
      { monsters := [blueEyesWhiteDragon.toMonster, geminiElf.toMonster], hand := [hyo],
        spellTraps := [raigekiBreak.toSet] }
      { monsters := o, grave := [darkMagician, trent], spellTraps := x };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let call := fun i => [Action.pass, .activateSet 0 (some (.grave .opp i)), .pass, .pass];
    let a := fun (x : Card) => s [] [callOfTheHaunted.toSet, x.toSet, mysticalSpaceTyphoon.toSet];
    let r := fun i => go ++ .attack 0 none :: call i ++ [.attack 0 (some 0), .pass];
    [see (a mirrorForce) (go ++ [.attack 0 none, .pass, .activateSet 1 none, .pass, .pass]),
      see (a mirrorForce) (r 0 ++ [.activateSet 0 none]),
      see (a wallOfThorns) (r 1 ++ [.activateSet 0 none, .pass, .pass]),
      see (a wallOfThorns) (r 0 ++ [.activateSet 0 none]),
      see (a wallOfThorns) (go ++ [.attack 0 none, .pass, .activateSet 1 none]),
      see (a sakuretsuArmor) (r 0 ++ [.activateSet 0 none])] =
    [some ([8000, 8000], [[], []]), none, some ([8000, 8000], [[], ["特伦特"]]), none, none, none] := by decide +kernel

/-! ## 残局 582：机巧兵 二三六、机巧大暴走

自己场上有机巧兵 二三六（攻 1400，可以攻击的场合必须攻击，被战斗破坏送去墓地时从卡组把 4 星以下的「机巧」怪兽攻击表示特殊召唤）和加农炮兵（攻 1400，解放 1 只怪兽给与 500 伤害），
卡组有机巧无双 八一八（攻 2100）和机巧忍者 九一九，手卡有机巧大暴走（「机巧」怪兽的攻击力上升 1000，效果无效）；对手场上有黑魔术师（攻 2500），基本分 3000。

二三六攻击黑魔术师，被破坏之后特殊召唤八一八，用机巧大暴走上升到 3100，再攻击：600 + 1400 + 500 + 500 = 3000。 -/

def puzzle582 (lp : Nat) : State :=
  State.setup { monsters := [karakuriSoldierMdl236Nisamu.toMonster, cannonSoldier.toMonster],
                deck := [karakuriMusoMdl818Haipa, karakuriNinjaMdl919Kuick], hand := [runawayKarakuri] }
    { lp, monsters := [darkMagician.toMonster] }

theorem puzzle582_line :
    (puzzle582 3000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 none, .pass, .pass, .choose (some (.deck 0 false)), .activate 0 (some (.monster .mine 1)),
      .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass,
      .toMain2, .ignite 0 [1] none, .pass, .pass, .ignite 0 [0] none, .pass, .pass] = true := by decide +kernel

theorem puzzle582_wins : (puzzle582 3000).Wins := by win_search

theorem puzzle582_lp3001 : ¬ (puzzle582 3001).Wins := by no_win_search

/-- 「可以攻击的场合必须作出攻击」（机巧兵 二三六）：有能攻击的二三六时不能进入主要阶段 2，别的怪兽先攻击没关系；特殊召唤出来的八一八也必须攻击；守备表示、里侧表示的话不用攻击。
重新选择攻击对象时，双生精灵可以停止攻击，二三六不能，必须再选一只攻击。结果是（双方的基本分，双方的怪兽和是不是守备表示） -/
theorem puzzle582_rules :
    let s := fun (x : List Monster) (o : List Monster) (d : List SetCard) => State.setup
      { monsters := x, deck := [karakuriMusoMdl818Haipa, geminiElf] }
      { monsters := o, grave := [darkMagician], spellTraps := d };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense));
    let go := [Action.toBattle, .pass, .pass];
    let end4 := [Action.pass, .pass, .pass, .pass];
    let a := s [karakuriSoldierMdl236Nisamu.toMonster, geminiElf.toMonster] [darkMagician.toMonster]
      [mysticalSpaceTyphoon.toSet];
    let b := s [karakuriSoldierMdl236Nisamu.toMonster] [] [callOfTheHaunted.toSet, mysticalSpaceTyphoon.toSet];
    let call := [Action.pass, .activateSet 0 (some (.grave .opp 0)), .pass, .pass];
    let up := [Action.trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))];
    [see a (go ++ [.toMain2]), see a (go ++ .attack 1 (some 0) :: end4 ++ [.toMain2]),
      see a (go ++ .attack 0 (some 0) :: end4 ++ [.pass, .pass, .pass, .toMain2]),
      see a (go ++ .attack 0 (some 0) :: end4 ++ up ++ [.toMain2]),
      see a (go ++ .attack 0 (some 0) :: end4 ++ up ++ .attack 1 (some 0) :: end4 ++ [.toMain2]),
      see a (.changePosition 0 :: go ++ [.toMain2]),
      see b (go ++ .attack 0 none :: call ++ [.pass]),
      see b (go ++ .attack 0 none :: call ++ .attack 0 (some 0) :: end4),
      see (s [geminiElf.toMonster] [] [callOfTheHaunted.toSet, mysticalSpaceTyphoon.toSet])
        (go ++ .attack 0 none :: call ++ [.pass, .toMain2]),
      see (s [{ karakuriSoldierMdl236Nisamu.toMonster with pos := .faceDown }] [darkMagician.toMonster]
        [mysticalSpaceTyphoon.toSet]) (go ++ [.toMain2])] =
    [none, none, some ([6900, 8000], [[("双生精灵", false)], [("黑魔术师", false)]]), none, some ([6500, 8000],
      [[("双生精灵", false)], [("黑魔术师", false)]]), some ([8000, 8000], [[("机巧兵 二三六", true), ("双生精灵", false)],
      [("黑魔术师", false)]]), none, some ([6900, 8000], [[], [("黑魔术师", false)]]), some ([8000, 8000], [[("双生精灵",
      false)], [("黑魔术师", false)]]), some ([8000, 8000], [[("机巧兵 二三六", false)], [("黑魔术师", false)]])] := by decide +kernel

/-! ## 残局 583：机巧忍者 九一九

自己基本分 1000，场上有机巧忍者 九一九（攻 1700，可以攻击的场合必须攻击，战斗破坏怪兽送去墓地时，从墓地把 4 星以下的「机巧」怪兽守备表示特殊召唤）和加农炮兵（解放 1 只怪兽给与 500 伤害），
墓地有机巧无双 八一八；对手场上有银牙狼（攻 1200）和黑魔术师（攻 2500），基本分 2000。

九一九攻击银牙狼，特殊召唤八一八，主要阶段 2 用加农炮兵解放三只：500 + 500 × 3 = 2000。 -/

def puzzle583 (lp : Nat) : State :=
  State.setup { lp := 1000, monsters := [karakuriNinjaMdl919Kuick.toMonster, cannonSoldier.toMonster],
                grave := [karakuriMusoMdl818Haipa] }
    { lp, monsters := [silverFang.toMonster, darkMagician.toMonster] }

theorem puzzle583_line :
    (puzzle583 2000).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 (some (.grave .mine 0)), .pass, .pass, .toMain2, .ignite 1 [0] none, .pass, .pass,
      .ignite 0 [1] none, .pass, .pass, .ignite 0 [0] none, .pass, .pass] = true := by decide +kernel

theorem puzzle583_wins : (puzzle583 2000).Wins := by win_search

theorem puzzle583_lp2001 : ¬ (puzzle583 2001).Wins := by no_win_search

/-- 机巧忍者 九一九：战斗破坏怪兽送去墓地时，必须从墓地把 4 星以下的「机巧」怪兽守备表示特殊召唤（7 星的无零、不是「机巧」的银牙狼不行，不能放弃）；自己被选择作为攻击对象时变更表示形式，
攻击表示变成守备表示，守备表示变成攻击表示，里侧表示的时候不诱发。已经是守备表示的八一八不诱发。结果是（双方的基本分，双方的怪兽和是不是守备表示） -/
theorem puzzle583_rules :
    let s := fun (x : List Monster) (g : List Card) (o : List Monster) => State.setup
      { monsters := x, grave := g } { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense));
    let go := [Action.toBattle, .pass, .pass];
    let end4 := [Action.pass, .pass, .pass, .pass];
    let k := karakuriNinjaMdl919Kuick;
    let a := s [k.toMonster] [karakuriShogunMdl00Burei, silverFang, karakuriMusoMdl818Haipa] [silverFang.toMonster];
    let b := fun (p : Position) => s [darkMagician.toMonster] [] [k.toMonster p];
    let hit := go ++ [.attack 0 (some 0), .trigger 0 none, .pass, .pass, .pass, .pass];
    [see a (go ++ .attack 0 (some 0) :: end4 ++ [.trigger 0 (some (.grave .mine 2)), .pass, .pass]),
      see a (go ++ .attack 0 (some 0) :: end4 ++ [.trigger 0 (some (.grave .mine 0))]),
      see a (go ++ .attack 0 (some 0) :: end4 ++ [.trigger 0 (some (.grave .mine 1))]),
      see a (go ++ .attack 0 (some 0) :: end4 ++ [.pass]),
      see (b .attack) hit, see (b .defense) hit, see (b .faceDown) (go ++ .attack 0 (some 0) :: end4),
      see (s [silverFang.toMonster] [] [karakuriMusoMdl818Haipa.toMonster .defense])
        (go ++ .attack 0 (some 0) :: end4)] =
    [some ([8000, 7500], [[("机巧忍者 九一九", false), ("机巧无双 八一八", true)], []]), none, none, none, some ([8000, 8000],
      [[("黑魔术师", false)], []]), some ([8000, 7200], [[("黑魔术师", false)], []]), some ([8000, 8000], [[("黑魔术师",
      false)], []]), some ([8000, 8000], [[("银牙狼", false)], []])] := by decide +kernel

/-! ## 残局 584：棘之壁

自己场上有黑魔术师、双生精灵和巨斧袭击者（攻 1700），盖放着活死人的呼声，墓地有电子科技翼龙（攻 2500）；对手场上有特伦特（植物族，攻 1500），
盖放着棘之壁（植物族怪兽被选择作为攻击对象时，对方攻击表示的怪兽全部破坏），基本分 1000。

活死人的呼声要留着：对手发动棘之壁之后，再在战斗阶段把电子科技翼龙特殊召唤，2500 - 1500 = 1000。 -/

def puzzle584 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster, axeRaider.toMonster],
                spellTraps := [callOfTheHaunted.toSet], grave := [cyberTechAlligator] }
    { lp, monsters := [trent.toMonster], spellTraps := [wallOfThorns.toSet] }

theorem puzzle584_line :
    (puzzle584 1000).isLethal [.toBattle, .pass, .pass, .attack 2 (some 0), .pass, .activateSet 0 none, .pass,
      .pass, .activateSet 0 (some (.grave .mine 0)), .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle584_wins : (puzzle584 1000).Wins := by win_search

theorem puzzle584_lp1001 : ¬ (puzzle584 1001).Wins := by no_win_search

/-- 「……被选择作为攻击对象时」的陷阱：棘之壁要表侧表示的植物族怪兽（守备表示也可以），只破坏攻击表示的怪兽；蛙类防护罩要「青蛙」怪兽；D-反击要「命运英雄」怪兽，破坏攻击的怪兽；
神圣之铠 -反射镜甲- 要表侧表示的怪兽，把攻击力变成和攻击的怪兽一样。没有攻击的时候都不能发动。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle584_rules :
    let s := fun (o : List Monster) (c : Card) => State.setup
      { monsters := [darkMagician.toMonster, geminiElf.toMonster .defense] }
      { monsters := o, spellTraps := [c.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := fun i => [Action.toBattle, .pass, .pass, .attack 0 (some i), .pass];
    let set := fun i => go i ++ [.activateSet 0 none, .pass, .pass];
    let hero := destinyHEROFearMonger;
    [see (s [trent.toMonster, silverFang.toMonster] wallOfThorns) (set 0),
      see (s [trent.toMonster, silverFang.toMonster] wallOfThorns) (set 1),
      see (s [{ trent.toMonster with pos := .faceDown }] wallOfThorns) (set 0),
      see (s [trent.toMonster .defense] wallOfThorns) (set 0),
      see (s [submarineFrog.toMonster] froggyForcefield) (set 0),
      see (s [silverFang.toMonster] froggyForcefield) (set 0),
      see (s [hero.toMonster] dCounter) (go 0 ++ [.activateSet 0 none, .pass, .pass]),
      see (s [silverFang.toMonster] dCounter) (set 0),
      see (s [silverFang.toMonster] mirrorMail) (set 0 ++ [.pass, .pass]),
      see (s [{ silverFang.toMonster with pos := .faceDown }] mirrorMail) (set 0),
      see (s [silverFang.toMonster] mirrorMail) [.toBattle, .activateSet 0 none]] =
    [some ([8000, 8000], [["双生精灵"], ["特伦特", "银牙狼"]]), none, none, some ([8000, 8000], [["双生精灵"], ["特伦特"]]),
      some ([8000, 8000], [["双生精灵"], ["未知青蛙"]]), none, some ([8000, 8000], [["双生精灵"], ["命运英雄 破灭人"]]), none,
      some ([8000, 8000], [["双生精灵"], []]), none, none] := by decide +kernel

/-! ## 残局 585：娱乐伙伴 小艇水黾

自己场上有黑魔术师、双生精灵（攻 1900）和银牙狼（攻 1200）；对手场上有娱乐伙伴 小艇水黾（攻 500 / 守 1600，攻击表示被选择作为攻击对象时，可以变成守备表示，那次攻击无效），基本分 2500。

先用银牙狼攻击。对手让那次攻击无效的话，小艇水黾已经是守备表示，不能再用效果：双生精灵把它破坏，黑魔术师直接攻击，2500。 -/

def puzzle585 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster, silverFang.toMonster] }
    { lp, monsters := [performapalSkeeterSkimmer.toMonster] }

theorem puzzle585_line :
    (puzzle585 2500).isLethal [.toBattle, .pass, .pass, .attack 2 (some 0), .trigger 0 none, .pass, .pass,
      .attack 1 (some 0), .pass, .pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle585_wins : (puzzle585 2500).Wins := by win_search

theorem puzzle585_lp2501 : ¬ (puzzle585 2501).Wins := by no_win_search

/-- 攻击表示被选择作为攻击对象时变成守备表示的怪兽：娱乐伙伴 小艇水黾可以选不发动，变了的话攻击无效，那只怪兽的攻击也用掉了，守备表示时不诱发；加把劲骑士可以选不发动，攻击继续；
暗黑剑龙、狂暴恶魔必须发动。恶忍攻击表示被选择时抽 1 张卡，守备表示时不抽。结果是（[双方的基本分，自己怪兽的数目，对手的手卡]，对手的怪兽和是不是守备表示） -/
theorem puzzle585_rules :
    let s := fun (o : Monster) => State.setup
      { monsters := [silverFang.toMonster, darkMagician.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := [o], deck := [geminiElf] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp, t.me.monsters.length, t.opp.hand.length],
        t.opp.monsters.map fun m => (m.name, m.pos == .defense));
    let go := [Action.toBattle, .pass, .pass];
    let hit := fun i => [Action.attack i (some 0), .trigger 0 none, .pass, .pass];
    let no := fun i => [Action.attack i (some 0), .pass, .pass, .pass, .pass];
    let k := performapalSkeeterSkimmer;
    let end2 := [Action.pass, .pass];
    [see (s k.toMonster) (go ++ hit 0 ++ no 1), see (s k.toMonster) (go ++ hit 0 ++ [.attack 0 (some 0)]),
      see (s k.toMonster) (go ++ hit 0 ++ [.attack 1 (some 0), .trigger 0 none]),
      see (s k.toMonster) (go ++ .attack 0 (some 0) :: .pass :: end2 ++ end2),
      see (s (k.toMonster .defense)) (go ++ [.attack 0 (some 0), .trigger 0 none]),
      see (s ganbaraKnight.toMonster) (go ++ hit 0 ++ end2),
      see (s ganbaraKnight.toMonster) (go ++ .attack 0 (some 0) :: .pass :: end2 ++ end2),
      see (s blackStego.toMonster) (go ++ hit 1 ++ end2),
      see (s blackStego.toMonster) (go ++ [.attack 1 (some 0), .pass]),
      see (s (blackStego.toMonster .defense)) (go ++ no 1),
      see (s madArchfiend.toMonster) (go ++ hit 0 ++ end2), see (s vengefulShinobi.toMonster) (go ++ hit 1 ++ end2),
      see (s (vengefulShinobi.toMonster .defense)) (go ++ no 1)] =
    [some ([8000, 8000, 2, 0], []), none, none, some ([8000, 7300, 2, 0], []), none, some ([7400, 8000, 2, 0],
      [("加把劲骑士", true)]), some ([8000, 6800, 2, 0], []), some ([8000, 8000, 2, 0], []), none, some ([8000, 8000,
      2, 0], []), some ([8000, 8000, 2, 0], []), some ([8000, 5900, 2, 1], []), some ([8000, 8000, 2, 0], [])] := by
      decide +kernel

/-! ## 残局 586：自然豆一族

自己基本分 1500，场上有黑魔术师、双生精灵和银牙狼；对手场上有两只自然豆一族（攻 100 / 守 1200，1 回合 1 次不会被战斗破坏，被选择作为攻击对象时给与对方 500 伤害），一只攻击表示，
一只守备表示，基本分 4200。

每攻击一次就受到 500 伤害，只能攻击两次。两次都攻击攻击表示的那只，第一次它不会被破坏：2400 + 1800 = 4200。 -/

def puzzle586 (lp : Nat) : State :=
  State.setup { lp := 1500, monsters := [darkMagician.toMonster, geminiElf.toMonster, silverFang.toMonster] }
    { lp, monsters := [naturiaBeans.toMonster, naturiaBeans.toMonster .defense] }

theorem puzzle586_line :
    (puzzle586 4200).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .trigger 0 none, .pass, .pass,
      .pass, .pass, .attack 1 (some 0), .trigger 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle586_wins : (puzzle586 4200).Wins := by win_search

theorem puzzle586_lp4201 : ¬ (puzzle586 4201).Wins := by no_win_search

/-- 自然豆一族被选择作为攻击对象时给与 500 伤害（必须发动，守备表示也可以，里侧表示时不诱发），1 回合 1 次不会被战斗破坏；重新选择攻击对象时又选了它的话，再诱发一次。
电子幼体被选择作为攻击对象之后，这回合对手不受战斗伤害（之后的直接攻击也是），被战斗破坏时从卡组把另一只特殊召唤。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle586_rules :
    let s := fun (o : List Monster) => State.setup
      { monsters := [silverFang.toMonster, darkMagician.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := o, grave := [geminiElf], deck := [cyberLarva, axeRaider],
        spellTraps := [callOfTheHaunted.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let hit := fun i => [Action.attack i (some 0), .trigger 0 none, .pass, .pass, .pass, .pass];
    let call := [Action.attack 1 (some 0), .trigger 0 none, .pass, .activateSet 0 (some (.grave .opp 0)), .pass, .pass];
    let b := s [naturiaBeans.toMonster];
    let c := s [cyberLarva.toMonster];
    [see b (go ++ hit 1), see b (go ++ hit 1 ++ hit 0), see (s [naturiaBeans.toMonster .defense]) (go ++ hit 1),
      see b (go ++ [.attack 1 (some 0), .pass]),
      see (s [{ naturiaBeans.toMonster with pos := .faceDown }])
        (go ++ [.attack 1 (some 0), .pass, .pass, .pass, .pass]),
      see b (go ++ call), see b (go ++ call ++ [.attack 1 (some 0), .trigger 0 none, .pass, .pass, .pass, .pass]),
      see b (go ++ call ++ [.attack 1 (some 1), .pass, .pass, .pass, .pass]),
      see c (go ++ hit 1), see c (go ++ hit 1 ++ [.trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))]),
      see c (go ++ hit 1 ++ [.trigger 0 none, .pass, .pass, .choose (some (.deck 0 false))] ++ hit 0),
      see c (go ++ hit 1 ++ [.pass, .pass, .pass, .attack 0 none, .pass, .pass, .pass, .pass])] =
    [some ([7500, 5600], [["银牙狼", "黑魔术师"], ["自然豆一族"]]), some ([7000, 4500], [["银牙狼", "黑魔术师"], []]), some ([7500,
      8000], [["银牙狼", "黑魔术师"], ["自然豆一族"]]), none, some ([8000, 8000], [["银牙狼", "黑魔术师"], ["自然豆一族"]]),
      some ([7500, 8000], [["银牙狼", "黑魔术师"], ["自然豆一族", "双生精灵"]]), some ([7000, 5600], [["银牙狼", "黑魔术师"], ["自然豆一族",
      "双生精灵"]]), some ([7500, 7400], [["银牙狼", "黑魔术师"], ["自然豆一族"]]), some ([8000, 8000], [["银牙狼", "黑魔术师"], []]),
      some ([8000, 8000], [["银牙狼", "黑魔术师"], ["电子幼体"]]), some ([8000, 8000], [["银牙狼", "黑魔术师"], []]), some ([8000,
      8000], [["银牙狼", "黑魔术师"], []])] := by decide +kernel

/-! ## 残局 587：发条骑士

自己场上有黑魔术师、双生精灵和银牙狼；对手场上有发条骑士（攻 1800，自己场上的「发条」怪兽被选择作为攻击对象时，可以让那次攻击无效，在场上表侧表示存在期间只能用 1 次）和发条犬（攻 1200），
基本分 1300。

先用双生精灵攻击发条骑士，不让攻击无效的话发条骑士就被破坏；攻击无效的话，这个效果已经用掉。之后黑魔术师攻击发条犬：1300。 -/

def puzzle587 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster, silverFang.toMonster] }
    { lp, monsters := [windUpKnight.toMonster, windUpDog.toMonster] }

theorem puzzle587_line :
    (puzzle587 1300).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .trigger 0 none, .pass, .pass,
      .attack 0 (some 1), .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle587_wins : (puzzle587 1300).Wins := by win_search

theorem puzzle587_lp1301 : ¬ (puzzle587 1301).Wins := by no_win_search

/-- 发条骑士：自己、别的「发条」怪兽被选择作为攻击对象时都可以让攻击无效，守备表示也可以；两只发条骑士各有一次；银牙狼、里侧表示的发条犬被攻击时不诱发，自己里侧表示时也不行。
发动之后发条骑士被雷破破坏，攻击还是无效。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle587_rules :
    let s := fun (o : List Monster) => State.setup
      { monsters := [silverFang.toMonster, darkMagician.toMonster], hand := [hyo],
        spellTraps := [raigekiBreak.toSet, mysticalSpaceTyphoon.toSet] } { monsters := o };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let stop := fun i j => [Action.attack i (some j), .trigger 0 none, .pass, .pass];
    let k := windUpKnight.toMonster;
    let d := windUpDog.toMonster;
    [see (s [k, d]) (go ++ stop 1 1), see (s [k, d]) (go ++ stop 1 0), see (s [k]) (go ++ stop 1 0 ++ [.toMain2]),
      see (s [k, d]) (go ++ stop 0 1 ++ [.attack 1 (some 1), .trigger 0 none]),
      see (s [k, k]) (go ++ [.attack 0 (some 0), .trigger 0 none, .pass, .pass, .pass] ++ stop 1 0),
      see (s [k, silverFang.toMonster]) (go ++ [.attack 1 (some 1), .trigger 0 none]),
      see (s [k, { d with pos := .faceDown }]) (go ++ [.attack 1 (some 1), .trigger 0 none]),
      see (s [{ k with pos := .defense }, { d with pos := .defense }]) (go ++ stop 1 1),
      see (s [{ k with pos := .faceDown }, d]) (go ++ [.attack 1 (some 1), .trigger 0 none]),
      see (s [k, d]) (go ++ [.attack 1 (some 1), .trigger 0 none,
        .activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass])] =
    [some ([8000, 8000], [["银牙狼", "黑魔术师"], ["发条骑士", "发条犬"]]), some ([8000, 8000], [["银牙狼", "黑魔术师"], ["发条骑士",
      "发条犬"]]), some ([8000, 8000], [["银牙狼", "黑魔术师"], ["发条骑士"]]), none, some ([8000, 8000], [["银牙狼", "黑魔术师"],
      ["发条骑士", "发条骑士"]]), none, none, some ([8000, 8000], [["银牙狼", "黑魔术师"], ["发条骑士", "发条犬"]]), none,
      some ([8000, 8000], [["银牙狼", "黑魔术师"], ["发条犬"]])] := by decide +kernel

/-! ## 残局 588：斗争本能

自己场上有黑魔术师、双生精灵和银牙狼；对手场上没有怪兽，手卡有暗黑之狂犬（兽族 4 星，攻 1900），盖放着斗争本能（对方直接攻击宣言时，自己场上没有怪兽的场合，从手卡把 4 星以下的兽族怪兽
攻击表示特殊召唤），基本分 3700。

黑魔术师先攻击，暗黑之狂犬出来之后重新选择它作为攻击对象：600 + 1900 + 1200 = 3700。 -/

def puzzle588 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster, silverFang.toMonster] }
    { lp, hand := [madDogOfDarkness], spellTraps := [battleInstinct.toSet] }

theorem puzzle588_line :
    (puzzle588 3700).isLethal [.toBattle, .pass, .pass, .attack 0 none, .pass, .activateSet 0 none, .pass,
      .pass, .choose (some (.hand 0 false)), .attack 0 (some 0), .pass, .pass, .pass, .pass, .attack 1 none,
      .pass, .pass, .pass, .pass, .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle588_wins : (puzzle588 3700).Wins := by win_search

theorem puzzle588_lp3701 : ¬ (puzzle588 3701).Wins := by no_win_search

/-- 斗争本能只能特殊召唤 4 星以下的兽族怪兽，只能攻击表示，手卡没有这样的怪兽、自己场上有怪兽、不是直接攻击的话不能发动。黑羽-反闪在直接攻击时、墓地有 5 只以上的「黑羽」怪兽才能发动，
对方场上的怪兽全部破坏。混沌炸裂解放 1 只怪兽（被攻击的那只也可以），破坏攻击的怪兽，再给与 1000 伤害；没有怪兽可以解放的话不能发动。结果是（双方的基本分，双方的怪兽和是不是守备表示） -/
theorem puzzle588_rules :
    let s := fun (o : List Monster) (c : Card) (h g : List Card) => State.setup
      { monsters := [darkMagician.toMonster, geminiElf.toMonster .defense] }
      { monsters := o, hand := h, grave := g, spellTraps := [c.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense));
    let go := [Action.toBattle, .pass, .pass];
    let direct := go ++ [.attack 0 none, .pass, .activateSet 0 none, .pass, .pass];
    let w := [blackwingGaleTheWhirlwind, blackwingBoraTheSpear, blackwingShuraTheBlueFlame, blackwingJinTheRainShadow];
    let i := battleInstinct;
    let hand := [hyo, madDogOfDarkness, bigKoala];
    [see (s [] i hand []) (direct ++ [.choose (some (.hand 1 false))]),
      see (s [] i hand []) (direct ++ [.choose (some (.hand 1 false)), .attack 0 (some 0), .pass, .pass, .pass, .pass]),
      see (s [] i hand []) (direct ++ [.choose (some (.hand 1 true))]),
      see (s [] i hand []) (direct ++ [.choose (some (.hand 0 false))]),
      see (s [] i hand []) (direct ++ [.choose (some (.hand 2 false))]), see (s [] i [hyo] []) direct,
      see (s [silverFang.toMonster] i hand []) (go ++ [.attack 0 (some 0), .pass, .activateSet 0 none]),
      see (s [] blackwingBacklash [] (blackwingOroshiTheSquall :: w)) direct, see (s [] blackwingBacklash [] w) direct,
      see (s [silverFang.toMonster] blackwingBacklash [] (blackwingOroshiTheSquall :: w))
        (go ++ [.attack 0 (some 0), .pass, .activateSet 0 none]),
      see (s [silverFang.toMonster] chaosBurst [] [])
        (go ++ [.attack 0 (some 0), .pass, .activateSet 0 none [0], .pass, .pass]),
      see (s [] chaosBurst [] []) (go ++ [.attack 0 none, .pass, .activateSet 0 none])] =
    [some ([8000, 8000], [[("黑魔术师", false), ("双生精灵", true)], [("暗黑之狂犬", false)]]), some ([8000, 7400],
      [[("黑魔术师", false), ("双生精灵", true)], []]), none, none, none, none, none, some ([8000, 8000], [[], []]),
      none, none, some ([7000, 8000], [[("双生精灵", true)], []]), none] := by decide +kernel

/-! ## 残局 589：机巧参谋 二四八

自己场上有黑魔术师，手卡有机巧参谋 二四八（攻 500，召唤成功时把场上 1 只怪兽的表示形式变更）和机巧大暴走（「机巧」怪兽的攻击力上升 1000，效果无效）；
对手场上有守备表示的岩石巨兵（攻 1300 / 守 2000），基本分 2700。

二四八把岩石巨兵变成攻击表示，黑魔术师攻击它，上升到 1500 的二四八直接攻击：1200 + 1500 = 2700。 -/

def puzzle589 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster], hand := [karakuriStrategistMdl248Nishipachi, runawayKarakuri] }
    { lp, monsters := [giantSoldierOfStone.toMonster .defense] }

theorem puzzle589_line :
    (puzzle589 2700).isLethal [.summon 0 [], .trigger 0 (some (.monster .opp 0)), .pass, .pass,
      .activate 0 (some (.monster .mine 1)), .pass, .pass, .toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle589_wins : (puzzle589 2700).Wins := by win_search

theorem puzzle589_lp2701 : ¬ (puzzle589 2701).Wins := by no_win_search

/-- 机巧参谋 二四八召唤成功时必须把场上 1 只怪兽（它自己也可以）的表示形式变更：攻击表示的变成守备表示，守备表示的变成攻击表示，里侧守备表示的变成表侧攻击表示。不能放弃；盖放时不诱发。
结果是双方的怪兽和表示形式 -/
theorem puzzle589_rules :
    let s := fun (h : List Card) (o : List Monster) => State.setup { hand := h }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      [t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos);
    let up := fun side i => [Action.summon 0 [], .trigger 0 (some (.monster side i)), .pass, .pass];
    let a := s [karakuriStrategistMdl248Nishipachi]
      [darkMagician.toMonster, { silverFang.toMonster with pos := .faceDown }, giantSoldierOfStone.toMonster .defense];
    [see a (up .opp 0), see a (up .opp 1), see a (up .opp 2), see a (up .mine 0), see a [.summon 0 [], .pass],
      see a [.set 0 [], .trigger 0 (some (.monster .opp 0))]] =
    [some [[("机巧参谋 二四八", .attack)], [("黑魔术师", .defense), ("银牙狼", .faceDown), ("岩石巨兵", .defense)]],
      some [[("机巧参谋 二四八", .attack)], [("黑魔术师", .attack), ("银牙狼", .attack), ("岩石巨兵", .defense)]],
      some [[("机巧参谋 二四八", .attack)], [("黑魔术师", .attack), ("银牙狼", .faceDown), ("岩石巨兵", .attack)]],
      some [[("机巧参谋 二四八", .defense)], [("黑魔术师", .attack), ("银牙狼", .faceDown), ("岩石巨兵", .defense)]], none, none] := by
      decide +kernel

/-- 机巧大暴走只能选「机巧」怪兽，攻击力上升 1000。机巧商人 一七七召唤成功时必须从卡组把 1 张「机巧」卡加入手卡（陷阱卡也可以，银牙狼不行），盖放时不诱发。
结果是（自己的攻击力，自己的手卡） -/
theorem puzzle589_deck_rules :
    let s := fun (x : List Monster) (h : List Card) => State.setup
      { monsters := x, hand := h, deck := [karakuriNinjaMdl919Kuick, silverFang, karakuriCashShed] }
      { monsters := [darkMagician.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t => (t.atksOf .mine, t.me.hand.map (·.name));
    let m := s [] [karakuriMerchantMdl177Inashichi];
    let burst := fun i => [Action.activate 0 (some (.monster .mine i)), .pass, .pass];
    let b := s [karakuriSoldierMdl236Nisamu.toMonster, silverFang.toMonster] [runawayKarakuri];
    let get := fun i => [Action.summon 0 [], .trigger 0 none, .pass, .pass, .choose (some (.deck i false))];
    [see b (burst 0), see b (burst 1), see m (get 2), see m (get 0), see m (get 1), see m [.summon 0 [], .pass],
      see m [.set 0 [], .trigger 0 none]] =
    [some ([2400, 1200], []), none, some ([500], ["借机巧整备藏"]), some ([500], ["机巧忍者 九一九"]), none, none, none] := by
      decide +kernel

/-! ## 残局 590：借机巧整备藏

自己场上有黑魔术师和双生精灵（攻 1900），手卡有地割（破坏对方攻击力最低的表侧表示怪兽），盖放着活死人的呼声，墓地有青眼白龙（攻 3000）；对手场上有守备表示的机巧无双 八一八（攻 2100 / 守 1100）和
银牙狼（攻 1200），盖放着借机巧整备藏（自己场上有表侧守备表示的「机巧」怪兽的场合，对方的魔法·陷阱卡的发动无效并破坏），基本分 4300。

八一八还在的时候，活死人的呼声会被无效。双生精灵先攻击八一八，把它破坏，之后再把青眼白龙特殊召唤：1300 + 3000 = 4300。先发动地割也可以，对手无效它的话，借机巧整备藏就用掉了。 -/

def puzzle590 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster], hand := [fissure],
                spellTraps := [callOfTheHaunted.toSet], grave := [blueEyesWhiteDragon] }
    { lp, monsters := [karakuriMusoMdl818Haipa.toMonster .defense, silverFang.toMonster],
      spellTraps := [karakuriCashShed.toSet] }

theorem puzzle590_line :
    (puzzle590 4300).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .activateSet 0 (some (.grave .mine 0)), .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle590_wins : (puzzle590 4300).Wins := by win_search

theorem puzzle590_lp4301 : ¬ (puzzle590 4301).Wins := by no_win_search

/-- 借机巧整备藏要自己场上有表侧守备表示的「机巧」怪兽：攻击表示的、里侧守备表示的九一九都不行，不是「机巧」的也不行。时限机巧爆弹要表侧守备表示的「机巧」怪兽被选择作为攻击对象：
攻击表示的九一九被选择时不能发动；真九六第一次被攻击时变成守备表示，不会被破坏，第二次被攻击时就可以发动。结果是（双方的怪兽和是不是守备表示，自己的墓地） -/
theorem puzzle590_rules :
    let s := fun (h : List Card) (o : List Monster) (c : Card) => State.setup
      { monsters := [darkMagician.toMonster, silverFang.toMonster], hand := h }
      { monsters := o, spellTraps := [c.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .defense), t.me.grave.map (·.name));
    let k := karakuriNinjaMdl919Kuick;
    let no := [Action.activate 0 none, .activateSet 0 none, .pass, .pass];
    let go := [Action.toBattle, .pass, .pass];
    let hit := fun i => [Action.attack 0 (some i), .trigger 0 none, .pass, .activateSet 0 none, .pass, .pass];
    let b := karakuriBarrelMdl96Shinkuro.toMonster;
    [see (s [fissure] [k.toMonster .defense] karakuriCashShed) no, see (s [fissure] [k.toMonster] karakuriCashShed) no,
      see (s [fissure] [{ k.toMonster with pos := .faceDown }, silverFang.toMonster] karakuriCashShed) no,
      see (s [fissure] [silverFang.toMonster .defense] karakuriCashShed) no,
      see (s [] [k.toMonster .defense] karakuriKlock) (go ++ hit 0),
      see (s [] [k.toMonster] karakuriKlock) (go ++ hit 0),
      see (s [] [k.toMonster .defense, silverFang.toMonster] karakuriKlock)
        (go ++ [.attack 0 (some 1), .pass, .activateSet 0 none]),
      see (s [] [b] karakuriKlock) (go ++ [.attack 0 (some 0), .trigger 0 none, .pass, .pass, .pass, .pass]),
      see (s [] [b] karakuriKlock) (go ++ [.attack 0 (some 0), .trigger 0 none, .pass, .pass, .pass, .pass,
        .attack 1 (some 0), .pass, .activateSet 0 none, .pass, .pass]),
      see (s [] [b] karakuriKlock) (go ++ [.attack 0 (some 0), .trigger 0 none, .pass, .pass, .pass, .pass,
        .attack 1 (some 0), .pass, .pass, .pass, .pass])] =
    [some ([[("黑魔术师", false), ("银牙狼", false)], [("机巧忍者 九一九", true)]], ["地割"]), none, none, none, some ([[],
      [("机巧忍者 九一九", false)]], ["黑魔术师", "银牙狼"]), none, none, some ([[("黑魔术师", false), ("银牙狼", false)],
      [("机巧桶 真九六", true)]], []), some ([[], [("机巧桶 真九六", true)]], ["黑魔术师", "银牙狼"]), some ([[("黑魔术师", false),
      ("银牙狼", false)], []], [])] := by decide +kernel

/-! ## 残局 591：星光体障壁、二重防御者

自己场上有元素英雄 火焰翼侠（攻 2100，战斗破坏怪兽送去墓地时给与那只怪兽的攻击力数值的伤害）、双生精灵（攻 1900）和狂暴恶魔（攻 1800，贯穿）；
对手场上有守备表示的恶魔召唤（攻 2500 / 守 1200）和岩石巨兵（守 2000），表侧表示的星光体障壁（对方怪兽攻击自己怪兽的场合，可以变成直接攻击）和
二重防御者（有 2 只以上守备表示怪兽时，1 回合 1 次可以让对方的攻击无效），基本分 2100。

双生精灵先攻击恶魔召唤，把二重防御者骗出来，火焰翼侠再攻击恶魔召唤：对手不用障壁的话受到 2500 的效果伤害，用了的话受到 2100 的直接攻击。 -/

def puzzle591 (lp : Nat) : State :=
  State.setup { monsters := [elementalHEROFlameWingman.toMonster, geminiElf.toMonster, madArchfiend.toMonster] }
    { lp, monsters := [summonedSkull.toMonster .defense, giantSoldierOfStone.toMonster .defense],
      spellTraps := [faceUp astralBarrier, faceUp doubleDefender] }

theorem puzzle591_line :
    (puzzle591 2100).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .pass, .trigger 0 none, .pass,
      .pass, .attack 0 (some 0), .trigger 0 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle591_wins : (puzzle591 2100).Wins := by win_search

theorem puzzle591_lp2101 : ¬ (puzzle591 2101).Wins := by no_win_search

/-- 星光体障壁把对怪兽的攻击变成直接攻击，每次攻击都可以用；处理时星光体障壁被破坏了的话攻击照常进行；直接攻击时不诱发。二重防御者要 2 只以上表侧守备表示的怪兽，让攻击无效，1 回合 1 次。
两张一起发动的话后发动的先处理，攻击无效之后星光体障壁不处理。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle591_rules :
    let s := fun (o : List Monster) (x : List SetCard) => State.setup
      { monsters := [elementalHEROFlameWingman.toMonster, geminiElf.toMonster, madArchfiend.toMonster],
        spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := o, spellTraps := x };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let d := [summonedSkull.toMonster .defense, giantSoldierOfStone.toMonster .defense];
    let a := s d [faceUp astralBarrier, mysticalSpaceTyphoon.toSet];
    let b := s d [faceUp doubleDefender, mysticalSpaceTyphoon.toSet];
    let c := s d [faceUp astralBarrier, faceUp doubleDefender, mysticalSpaceTyphoon.toSet];
    let one := s [summonedSkull.toMonster .defense, wattkid.toMonster]
      [faceUp doubleDefender, mysticalSpaceTyphoon.toSet];
    let use := [Action.trigger 0 none, .pass, .pass];
    [see a (go ++ .attack 0 (some 0) :: use ++ [.pass, .pass]),
      see a (go ++ .attack 0 (some 0) :: use ++ [.pass, .pass, .attack 1 (some 0)] ++ use ++ [.pass, .pass]),
      see a (go ++ [.attack 0 (some 0), .pass, .pass, .pass, .pass, .pass]),
      see a (go ++ [.attack 0 (some 0), .trigger 0 none, .activateSet 0 (some (.spellTrap .opp 0)), .pass, .pass,
        .pass, .pass]),
      see (s [] [faceUp astralBarrier, mysticalSpaceTyphoon.toSet]) (go ++ [.attack 0 none, .trigger 0 none]),
      see b (go ++ .attack 0 (some 0) :: use),
      see b (go ++ .attack 0 (some 0) :: use ++ [.attack 0 (some 0)]),
      see b (go ++ .attack 0 (some 0) :: use ++ [.attack 1 (some 0), .trigger 0 none]),
      see b (go ++ .attack 0 (some 0) :: use ++ [.attack 1 (some 0), .pass, .pass, .pass, .pass]),
      see one (go ++ [.attack 0 (some 0), .trigger 0 none]),
      see one (go ++ [.attack 0 (some 0), .pass, .pass, .pass, .pass]),
      see c (go ++ [.attack 0 (some 0), .trigger 0 none, .trigger 0 none, .pass, .pass]),
      see c (go ++ [.attack 0 (some 0), .trigger 1 none, .trigger 0 none, .pass, .pass]),
      see c (go ++ [.attack 0 (some 0), .pass, .trigger 0 none, .pass, .pass])] =
    [some ([8000, 5900], [["元素英雄 火焰翼侠", "双生精灵", "狂暴恶魔"], ["恶魔召唤", "岩石巨兵"]]), some ([8000, 4000], [["元素英雄 火焰翼侠",
      "双生精灵", "狂暴恶魔"], ["恶魔召唤", "岩石巨兵"]]), some ([8000, 8000], [["元素英雄 火焰翼侠", "双生精灵", "狂暴恶魔"], ["岩石巨兵"]]),
      some ([8000, 8000], [["元素英雄 火焰翼侠", "双生精灵", "狂暴恶魔"], ["岩石巨兵"]]), none, some ([8000, 8000], [["元素英雄 火焰翼侠",
      "双生精灵", "狂暴恶魔"], ["恶魔召唤", "岩石巨兵"]]), none, none, some ([8000, 8000], [["元素英雄 火焰翼侠", "双生精灵", "狂暴恶魔"],
      ["岩石巨兵"]]), none, some ([8000, 8000], [["元素英雄 火焰翼侠", "双生精灵", "狂暴恶魔"], ["电气小子"]]), some ([8000, 8000],
      [["元素英雄 火焰翼侠", "双生精灵", "狂暴恶魔"], ["恶魔召唤", "岩石巨兵"]]), some ([8000, 8000], [["元素英雄 火焰翼侠", "双生精灵", "狂暴恶魔"],
      ["恶魔召唤", "岩石巨兵"]]), some ([8000, 8000], [["元素英雄 火焰翼侠", "双生精灵", "狂暴恶魔"], ["恶魔召唤", "岩石巨兵"]])] := by decide +kernel

/-! ## 残局 592：地缚灵的引诱

自己场上有黑魔术师（攻 2500）、双生精灵（攻 1900）和银牙狼（攻 1200）；对手场上有幻壳龙（攻 2000）和电气小子（攻 1000），盖放着地缚灵的引诱
（对方怪兽攻击宣言时，由对手重新选择攻击对象），基本分 1500。

黑魔术师先攻击幻壳龙。对手把攻击对象换成电气小子的话受到 2500 - 1000 = 1500；不换的话是 500 + 900 + 1200。
双生精灵先攻击电气小子的话，对手会把攻击对象换成幻壳龙。 -/

def puzzle592 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster, silverFang.toMonster] }
    { lp, monsters := [mysteryShellDragon.toMonster, wattkid.toMonster], spellTraps := [callOfTheEarthbound.toSet] }

theorem puzzle592_line :
    (puzzle592 1500).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateSet 0 none, .pass,
      .pass, .choose (some (.monster .opp 1)), .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle592_wins : (puzzle592 1500).Wins := by win_search

theorem puzzle592_lp1501 : ¬ (puzzle592 1501).Wins := by no_win_search

/-- 地缚灵的引诱由对手重新选择攻击对象，里侧表示的怪兽也可以选，原来的对象不能选，对手有怪兽的话不能选直接攻击；没有别的可以选的话不能发动。换了对象之后可以再连锁一次（重新选择之后的窗口），
然后进行战斗。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle592_rules :
    let s := fun (o : List Monster) (x : List SetCard) => State.setup
      { monsters := [darkMagician.toMonster, geminiElf.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := o, spellTraps := x };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let x := [callOfTheEarthbound.toSet, mysticalSpaceTyphoon.toSet];
    let a := s [mysteryShellDragon.toMonster, wattkid.toMonster, giantSoldierOfStone.toMonster .faceDown] x;
    let act := [Action.pass, .activateSet 0 none, .pass, .pass];
    [see a (go ++ .attack 0 (some 1) :: act ++ [.choose (some (.monster .opp 0)), .pass, .pass, .pass, .pass]),
      see a (go ++ .attack 0 (some 1) :: act ++ [.choose (some (.monster .opp 2)), .pass, .pass, .pass, .pass]),
      see a (go ++ .attack 0 (some 1) :: act ++ [.choose (some (.monster .opp 0)), .pass, .pass]),
      see a (go ++ .attack 0 (some 1) :: act ++ [.choose (some (.monster .opp 1))]),
      see a (go ++ .attack 0 (some 1) :: act ++ [.choose (some (.alt 0))]),
      see (s [wattkid.toMonster] x) (go ++ [.attack 0 (some 0), .pass, .activateSet 0 none]),
      see (s [] x) (go ++ [.attack 0 none, .pass, .activateSet 0 none])] =
    [some ([8000, 7500], [["黑魔术师", "双生精灵"], ["电气小子", "岩石巨兵"]]), some ([8000, 8000], [["黑魔术师", "双生精灵"], ["幻壳龙",
      "电气小子"]]), some ([8000, 8000], [["黑魔术师", "双生精灵"], ["幻壳龙", "电气小子", "岩石巨兵"]]), none, none, none, none] := by
      decide +kernel

/-- 攻击的怪兽可以直接攻击的话（人造人7号），地缚灵的引诱可以把攻击变成直接攻击，也可以把直接攻击变成对怪兽的攻击；已经是直接攻击的话不能再选直接攻击。只有 1 只怪兽被攻击时可以选直接攻击。
结果是（双方的基本分，双方的怪兽） -/
theorem puzzle592_direct_rules :
    let s := fun (o : List Monster) => State.setup
      { monsters := [jinzo7.toMonster, geminiElf.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := o, spellTraps := [callOfTheEarthbound.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let act := [Action.pass, .activateSet 0 none, .pass, .pass];
    let a := s [mysteryShellDragon.toMonster, wattkid.toMonster];
    let b := s [wattkid.toMonster];
    [see a (go ++ .attack 0 none :: act ++ [.choose (some (.monster .opp 0)), .pass, .pass, .pass, .pass]),
      see a (go ++ .attack 0 none :: act ++ [.choose (some (.alt 0))]),
      see a (go ++ .attack 0 (some 1) :: act ++ [.choose (some (.alt 0)), .pass, .pass]),
      see a (go ++ .attack 0 (some 1) :: act ++ [.choose (some (.monster .opp 0)), .pass, .pass, .pass, .pass]),
      see b (go ++ .attack 0 (some 0) :: act ++ [.choose (some (.alt 0)), .pass, .pass]),
      see b (go ++ .attack 0 none :: act ++ [.choose (some (.monster .opp 0)), .pass, .pass, .pass, .pass])] =
    [some ([6500, 8000], [["双生精灵"], ["幻壳龙", "电气小子"]]), none, some ([8000, 7500], [["人造人7号", "双生精灵"], ["幻壳龙",
      "电气小子"]]), some ([6500, 8000], [["双生精灵"], ["幻壳龙", "电气小子"]]), some ([8000, 7500], [["人造人7号", "双生精灵"],
      ["电气小子"]]), some ([7500, 8000], [["双生精灵"], ["电气小子"]])] := by decide +kernel

/-! ## 残局 593：死体守卫者

自己场上有黑魔术师、双生精灵和巨斧袭击者（攻 1700）；对手场上有守备表示的死体守卫者（守 1900，别的怪兽被选择作为攻击对象时可以把攻击对象变成自己，
被破坏送去墓地时让对方 1 只怪兽的攻击力下降 1000）和银牙狼（攻 1200），基本分 1400。

黑魔术师先把死体守卫者破坏，对手让双生精灵的攻击力下降到 900：巨斧袭击者攻击银牙狼，双生精灵直接攻击，500 + 900 = 1400。
让巨斧袭击者下降的话是 700 + 700 = 1400。 -/

def puzzle593 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster, axeRaider.toMonster] }
    { lp, monsters := [ghostGardna.toMonster .defense, silverFang.toMonster] }

theorem puzzle593_line :
    (puzzle593 1400).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass,
      .trigger 0 (some (.monster .mine 1)), .pass, .pass, .attack 2 (some 0), .pass, .pass, .pass, .pass,
      .attack 1 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle593_wins : (puzzle593 1400).Wins := by win_search

theorem puzzle593_lp1401 : ¬ (puzzle593 1401).Wins := by no_win_search

/-- 死体守卫者只在别的表侧表示的怪兽被选择作为攻击对象时诱发，变成攻击对象之后不会再诱发一次；自己是里侧表示的话不诱发；处理时已经被破坏的话攻击对象不变。被战斗、效果破坏送去墓地时
让对方 1 只怪兽的攻击力下降 1000。两只死体守卫者可以互相代替。结果是（双方的基本分，自己的攻击力，双方的怪兽） -/
theorem puzzle593_rules :
    let s := fun (o : List Monster) => State.setup
      { monsters := [darkMagician.toMonster, geminiElf.toMonster, axeRaider.toMonster],
        spellTraps := [mysticalSpaceTyphoon.toSet, raigekiBreak.toSet], hand := [hyo] }
      { monsters := o, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], t.atksOf .mine, [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let g := ghostGardna.toMonster .defense;
    let a := s [g, silverFang.toMonster];
    let use := [Action.trigger 0 none, .pass, .pass];
    let fell := fun i => [Action.trigger 0 (some (.monster .mine i)), .pass, .pass];
    [see a (go ++ .attack 1 (some 1) :: use ++ [.pass, .pass, .pass, .pass]),
      see a (go ++ .attack 0 (some 1) :: use ++ [.pass, .pass, .pass, .pass] ++ fell 1),
      see a (go ++ .attack 0 (some 1) :: use ++ [.pass, .pass, .pass, .pass] ++ fell 0),
      see a (go ++ .attack 1 (some 1) :: use ++ [.pass, .pass]),
      see a (go ++ [.attack 1 (some 1), .pass, .pass, .pass, .pass, .pass]),
      see a (go ++ [.attack 1 (some 0), .trigger 0 none]),
      see (s [ghostGardna.toMonster .faceDown, silverFang.toMonster]) (go ++ [.attack 1 (some 1), .trigger 0 none]),
      see a (go ++ [.attack 1 (some 1), .trigger 0 none, .activateSet 1 (some (.monster .opp 0)) [0], .pass, .pass] ++
        fell 0),
      see a (.activateSet 1 (some (.monster .opp 0)) [0] :: .pass :: .pass :: fell 2),
      see (s [g, ghostGardna.toMonster .defense]) (go ++ [.attack 0 (some 0), .trigger 0 none]),
      see (s [g, ghostGardna.toMonster .defense]) (go ++ .attack 1 (some 0) :: use ++ [.pass, .pass])] =
    [some ([8000, 8000], [2500, 1900, 1700], [["黑魔术师", "双生精灵", "巨斧袭击者"], ["死体守卫者", "银牙狼"]]), some ([8000, 8000],
      [2500, 900, 1700], [["黑魔术师", "双生精灵", "巨斧袭击者"], ["银牙狼"]]), some ([8000, 8000], [1500, 1900, 1700],
      [["黑魔术师", "双生精灵", "巨斧袭击者"], ["银牙狼"]]), some ([8000, 8000], [2500, 1900, 1700], [["黑魔术师", "双生精灵", "巨斧袭击者"],
      ["死体守卫者", "银牙狼"]]), some ([8000, 7300], [2500, 1900, 1700], [["黑魔术师", "双生精灵", "巨斧袭击者"], ["死体守卫者"]]), none,
      none, some ([8000, 8000], [1500, 1900, 1700], [["黑魔术师", "双生精灵", "巨斧袭击者"], ["银牙狼"]]), some ([8000, 8000],
      [2500, 1900, 700], [["黑魔术师", "双生精灵", "巨斧袭击者"], ["银牙狼"]]), some ([8000, 8000], [2500, 1900, 1700],
      [["黑魔术师", "双生精灵", "巨斧袭击者"], ["死体守卫者", "死体守卫者"]]), some ([8000, 8000], [2500, 1900, 1700], [["黑魔术师",
      "双生精灵", "巨斧袭击者"], ["死体守卫者", "死体守卫者"]])] := by decide +kernel

/-! ## 残局 594：二重巴塞舞姿

自己基本分 1500，场上有黑魔术师、双生精灵和银牙狼；对手场上有幻壳龙（攻 2000）和电气小子（攻 1000），盖放着二重巴塞舞姿
（对方怪兽向攻击表示怪兽攻击宣言时，给与对方那只怪兽的攻击力数值的伤害，攻击变成直接攻击），基本分 1500。

攻击幻壳龙的话会受到 2000 伤害而输掉。黑魔术师攻击电气小子：对手发动的话受到 1000 伤害，再直接攻击 2500；不发动的话正好 1500。 -/

def puzzle594 (lp : Nat) : State :=
  State.setup { lp := 1500, monsters := [darkMagician.toMonster, geminiElf.toMonster, silverFang.toMonster] }
    { lp, monsters := [mysteryShellDragon.toMonster, wattkid.toMonster], spellTraps := [doblePasse.toSet] }

theorem puzzle594_line :
    (puzzle594 1500).isLethal [.toBattle, .pass, .pass, .attack 0 (some 1), .pass, .activateSet 0 none, .pass,
      .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle594_wins : (puzzle594 1500).Wins := by win_search

theorem puzzle594_lp1501 : ¬ (puzzle594 1501).Wins := by no_win_search

/-- 二重巴塞舞姿给与被攻击怪兽的攻击力数值的伤害，然后攻击变成直接攻击，那只怪兽不会被破坏；基本分被伤害减到 0 的话直接攻击之前就输了；守备表示、里侧表示的怪兽被攻击时、直接攻击时不能发动。
结果是（双方的基本分，双方的怪兽） -/
theorem puzzle594_rules :
    let s := fun (n : Nat) (o : List Monster) => State.setup
      { lp := n, monsters := [darkMagician.toMonster, geminiElf.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := o, spellTraps := [doblePasse.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let o := [mysteryShellDragon.toMonster, wattkid.toMonster .defense];
    let act := [Action.pass, .activateSet 0 none, .pass, .pass];
    [see (s 8000 o) (go ++ .attack 0 (some 0) :: act),
      see (s 8000 o) (go ++ .attack 0 (some 0) :: act ++ [.pass, .pass]),
      see (s 8000 o) (go ++ .attack 1 (some 0) :: act ++
        [.pass, .pass, .attack 0 (some 0), .pass, .pass, .pass, .pass]),
      see (s 2000 o) (go ++ .attack 0 (some 0) :: act),
      see (s 8000 o) (go ++ [.attack 0 (some 1), .pass, .activateSet 0 none]),
      see (s 8000 [mysteryShellDragon.toMonster .faceDown]) (go ++ [.attack 0 (some 0), .pass, .activateSet 0 none]),
      see (s 8000 []) (go ++ [.attack 0 none, .pass, .activateSet 0 none])] =
    [some ([6000, 8000], [["黑魔术师", "双生精灵"], ["幻壳龙", "电气小子"]]), some ([6000, 5500], [["黑魔术师", "双生精灵"], ["幻壳龙",
      "电气小子"]]), some ([6000, 5600], [["黑魔术师", "双生精灵"], ["电气小子"]]), some ([0, 8000], [["黑魔术师", "双生精灵"], ["幻壳龙",
      "电气小子"]]), none, none, none] := by decide +kernel

/-! ## 残局 595：诱饵龙

自己基本分 2000，场上有青眼白龙（攻 3000）、黑魔术师（攻 2500）和银牙狼（攻 1200）；对手场上有诱饵龙（攻 300，被选择作为攻击对象时从墓地把 7 星以上的龙族怪兽特殊召唤，
和那只怪兽进行伤害计算），墓地有真红眼黑龙（攻 2400）、新月龙（攻 2200）和邪恶骑士龙（攻 2350），基本分 750。

青眼白龙攻击诱饵龙，对手特殊召唤真红眼黑龙，600。这时真红眼黑龙又在墓地里了，黑魔术师直接攻击诱饵龙的话只有 100；先让银牙狼攻击，把真红眼黑龙引出来留在场上，
黑魔术师再攻击诱饵龙，对手只剩邪恶骑士龙，150。 -/

def puzzle595 (lp : Nat) : State :=
  State.setup { lp := 2000, monsters := [blueEyesWhiteDragon.toMonster, darkMagician.toMonster, silverFang.toMonster] }
    { lp, monsters := [decoyDragon.toMonster], grave := [redEyesBlackDragon, mikazukinoyaiba, serpentNightDragon] }

theorem puzzle595_line :
    (puzzle595 750).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .trigger 0 (some (.grave .opp 0)),
      .pass, .pass, .attack 2 (some 0), .trigger 0 (some (.grave .opp 2)), .pass, .pass, .attack 1 (some 0),
      .trigger 0 (some (.grave .opp 1)), .pass, .pass] = true := by decide +kernel

theorem puzzle595_wins : (puzzle595 750).Wins := by win_search

theorem puzzle595_lp751 : ¬ (puzzle595 751).Wins := by no_win_search

/-- 诱饵龙被选择作为攻击对象时必须发动，从墓地把 7 星以上的龙族怪兽特殊召唤，马上和它进行伤害计算（4 星的紫翠玉龙不行）。连锁中诱饵龙被破坏的话照样处理；攻击的怪兽变成里侧守备表示的话只特殊召唤。
银牙狼被攻击时不诱发。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle595_rules :
    let s := fun (m : Monster) => State.setup
      { monsters := [m, geminiElf.toMonster], hand := [hyo], spellTraps := [raigekiBreak.toSet, bookOfMoon.toSet] }
      { monsters := [decoyDragon.toMonster, silverFang.toMonster],
        grave := [blueEyesWhiteDragon, alexandriteDragon, triHornedDragon, mikazukinoyaiba, serpentNightDragon],
        spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let a := s darkMagician.toMonster;
    let call := fun i => [Action.trigger 0 (some (.grave .opp i)), .pass, .pass];
    let aim := [Action.trigger 0 (some (.grave .opp 0))];
    [see a (go ++ .attack 0 (some 0) :: call 0),
      see a (go ++ .attack 0 (some 0) :: call 2),
      see (s blueEyesWhiteDragon.toMonster) (go ++ .attack 0 (some 0) :: call 0),
      see (s blueEyesWhiteDragon.toMonster) (go ++ .attack 0 (some 0) :: call 2),
      see a (go ++ [.attack 0 (some 0), .trigger 0 (some (.grave .opp 1))]),
      see a (go ++ [.attack 0 (some 0), .pass]),
      see a (go ++ .attack 0 (some 0) :: aim ++ [.activateSet 0 (some (.monster .opp 0)) [0], .pass, .pass]),
      see a (go ++ .attack 0 (some 0) :: aim ++ [.activateSet 1 (some (.monster .mine 0)), .pass, .pass]),
      see a (go ++ .attack 0 (some 0) :: call 0 ++ .attack 0 (some 0) :: call 1),
      see a (go ++ .attack 0 (some 1) :: [.pass, .pass, .pass, .pass, .attack 1 (some 0)] ++ call 2),
      see a (go ++ .attack 0 (some 0) :: call 0 ++ [.attack 0 (some 0)])] =
    [some ([7500, 8000], [["双生精灵"], ["诱饵龙", "银牙狼", "青眼白龙"]]), some ([7650, 8000], [["双生精灵"], ["诱饵龙", "银牙狼",
      "三角魔龙"]]), some ([8000, 8000], [["双生精灵"], ["诱饵龙", "银牙狼"]]), some ([8000, 7850], [["青眼白龙", "双生精灵"], ["诱饵龙",
      "银牙狼"]]), none, none, some ([7500, 8000], [["双生精灵"], ["银牙狼", "青眼白龙"]]), some ([8000, 8000], [["黑魔术师",
      "双生精灵"], ["诱饵龙", "银牙狼", "青眼白龙"]]), some ([6550, 8000], [[], ["诱饵龙", "银牙狼", "青眼白龙", "三角魔龙"]]), some ([7050,
      6700], [["黑魔术师"], ["诱饵龙", "三角魔龙"]]), some ([7500, 8000], [["双生精灵"], ["诱饵龙", "银牙狼", "青眼白龙"]])] := by decide +kernel

/-- 诱饵龙的效果和星光体障壁、二重防御者一起诱发：必发的诱饵龙在连锁最下面，后处理。攻击先变成直接攻击的话，诱饵龙照样特殊召唤、进行伤害计算；先被无效的话只特殊召唤。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle595_chain_rules :
    let s := fun (o : List Card) => State.setup
      { monsters := [darkMagician.toMonster, geminiElf.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := [decoyDragon.toMonster, giantSoldierOfStone.toMonster .defense, mysticalElf.toMonster .defense],
        grave := [mikazukinoyaiba, blueEyesWhiteDragon], spellTraps := o.map (·.toFaceUp none) };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .trigger 0 (some (.grave .opp 0))];
    let a := s [astralBarrier];
    let d := s [doubleDefender];
    let both := s [astralBarrier, doubleDefender];
    [see a (go ++ [.trigger 0 none, .pass, .pass]), see a (go ++ [.pass, .pass, .pass]),
      see d (go ++ [.trigger 0 none, .pass, .pass]), see d (go ++ [.pass, .pass, .pass]),
      see both (go ++ [.trigger 0 none, .trigger 0 none, .pass, .pass]),
      see both (go ++ [.trigger 1 none, .trigger 0 none, .pass, .pass]),
      see d (go ++ [.trigger 0 none, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass, .pass])] =
    [some ([8000, 7700], [["黑魔术师", "双生精灵"], ["诱饵龙", "岩石巨兵", "圣精灵"]]), some ([8000, 7700], [["黑魔术师", "双生精灵"],
      ["诱饵龙", "岩石巨兵", "圣精灵"]]), some ([8000, 8000], [["黑魔术师", "双生精灵"], ["诱饵龙", "岩石巨兵", "圣精灵", "新月龙"]]),
      some ([8000, 7700], [["黑魔术师", "双生精灵"], ["诱饵龙", "岩石巨兵", "圣精灵"]]), some ([8000, 8000], [["黑魔术师", "双生精灵"],
      ["诱饵龙", "岩石巨兵", "圣精灵", "新月龙"]]), some ([8000, 8000], [["黑魔术师", "双生精灵"], ["诱饵龙", "岩石巨兵", "圣精灵", "新月龙"]]),
      some ([7900, 8000], [["黑魔术师", "双生精灵"], ["诱饵龙", "岩石巨兵", "圣精灵", "新月龙"]])] := by decide +kernel

/-! ## 残局 596：通向进化的吊桥

自己场上有黑魔术师、双生精灵和银牙狼；对手场上有电气小子（攻 1000），盖放着通向进化的吊桥（怪兽被选择作为攻击对象时，从墓地把「进化虫」怪兽特殊召唤，
和那只怪兽进行伤害计算），墓地有进化虫·圣诱蛇（攻 100）和进化虫·西洛仙蜥（攻 700），基本分 3900。

黑魔术师攻击电气小子，对手特殊召唤西洛仙蜥：2500 - 700 = 1800，双生精灵再攻击电气小子 900，银牙狼直接攻击 1200，一共 3900。 -/

def puzzle596 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster, silverFang.toMonster] }
    { lp, monsters := [wattkid.toMonster], grave := [evoltileNajasho, evoltileWestlo],
      spellTraps := [evolutionaryBridge.toSet] }

theorem puzzle596_line :
    (puzzle596 3900).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass,
      .activateSet 0 (some (.grave .opp 1)), .pass, .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass,
      .attack 2 none, .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle596_wins : (puzzle596 3900).Wins := by win_search

theorem puzzle596_lp3901 : ¬ (puzzle596 3901).Wins := by no_win_search

/-- 通向进化的吊桥只能选「进化虫」怪兽，里侧表示的怪兽被攻击也可以发动，直接攻击时不能发动；火焰翼侠在这次伤害计算中战斗破坏了怪兽，效果照样诱发。攻击的怪兽连锁中被破坏、变成里侧守备表示的话
只特殊召唤。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle596_rules :
    let s := fun (m : Monster) (o : List Monster) => State.setup
      { monsters := [m, geminiElf.toMonster], hand := [hyo], spellTraps := [raigekiBreak.toSet, bookOfMoon.toSet] }
      { monsters := o, grave := [evoltileNajasho, blueEyesWhiteDragon, evoltileWestlo],
        spellTraps := [evolutionaryBridge.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let a := s darkMagician.toMonster [wattkid.toMonster];
    let f := s elementalHEROFlameWingman.toMonster [wattkid.toMonster .faceDown];
    let call := fun i => [Action.pass, .activateSet 0 (some (.grave .opp i)), .pass, .pass];
    [see a (go ++ .attack 0 (some 0) :: call 0),
      see a (go ++ .attack 0 (some 0) :: call 2),
      see a (go ++ .attack 0 (some 0) :: call 0 ++ [.attack 1 (some 0), .pass, .pass, .pass, .pass]),
      see a (go ++ [.attack 0 (some 0), .pass, .activateSet 0 (some (.grave .opp 1))]),
      see f (go ++ .attack 0 (some 0) :: call 0 ++ [.trigger 0 none, .pass, .pass]),
      see f (go ++ .attack 0 (some 0) :: call 2 ++ [.trigger 0 none, .pass, .pass, .attack 1 (some 0)]),
      see (s darkMagician.toMonster []) (go ++ [.attack 0 none, .pass, .activateSet 0 (some (.grave .opp 0))]),
      see a (go ++ [.attack 0 (some 0), .pass, .activateSet 0 (some (.grave .opp 0)),
        .activateSet 0 (some (.monster .mine 0)) [0], .pass, .pass]),
      see a (go ++ [.attack 0 (some 0), .pass, .activateSet 0 (some (.grave .opp 0)),
        .activateSet 1 (some (.monster .mine 0)), .pass, .pass])] =
    [some ([8000, 5600], [["黑魔术师", "双生精灵"], ["电气小子"]]), some ([8000, 6200], [["黑魔术师", "双生精灵"], ["电气小子"]]),
      some ([8000, 4700], [["黑魔术师", "双生精灵"], []]), none, some ([8000, 5900], [["元素英雄 火焰翼侠", "双生精灵"], ["电气小子"]]),
      some ([8000, 5900], [["元素英雄 火焰翼侠", "双生精灵"], ["电气小子"]]), none, some ([8000, 8000], [["双生精灵"], ["电气小子",
      "进化虫·圣诱蛇"]]), some ([8000, 8000], [["黑魔术师", "双生精灵"], ["电气小子", "进化虫·圣诱蛇"]])] := by decide +kernel

/-- 在攻击无力化（反击陷阱）后面不能连锁通向进化的吊桥；连锁在魔法筒、吸收盾后面的话先进行伤害计算，然后魔法筒、吸收盾什么都不做（攻击已经不能无效了），
战斗的结果不变，火焰翼侠的效果照样诱发。诱饵龙和通向进化的吊桥在同一条连锁里的话只进行一次伤害计算。
结果是（双方的基本分，双方的怪兽） -/
theorem puzzle596_chain_rules :
    let s := fun (m : Monster) (o : Card) (d : Monster) => State.setup
      { monsters := [m, geminiElf.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := [d], grave := [evoltileWestlo, blueEyesWhiteDragon],
        spellTraps := [o.toSet, evolutionaryBridge.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass, .attack 0 (some 0)];
    let both := go ++ [.pass, .activateSet 0 none, .pass, .activateSet 0 (some (.grave .opp 0)), .pass, .pass];
    let a := darkMagician.toMonster;
    let e := wattkid.toMonster;
    let f := elementalHEROFlameWingman.toMonster;
    let call := go ++ [.trigger 0 (some (.grave .opp 1)), .pass, .activateSet 1 (some (.grave .opp 0)), .pass, .pass];
    [see (s a negateAttack e) both,
      see (s a magicCylinder e) both,
      see (s a magicCylinder e) (both ++ [.attack 1 (some 0), .pass, .pass, .pass, .pass]),
      see (s a magicCylinder e) (both ++ [.attack 0 (some 0)]),
      see (s f magicCylinder e) (both ++ [.trigger 0 none, .pass, .pass]),
      see (s a drainingShield e) both,
      see (s a magicCylinder decoyDragon.toMonster) call,
      see (s a magicCylinder decoyDragon.toMonster) (call ++ [.attack 0 (some 0)])] =
    [none, some ([8000, 6200], [["黑魔术师", "双生精灵"], ["电气小子"]]), some ([8000, 5300], [["黑魔术师", "双生精灵"], []]), none,
      some ([8000, 5900], [["元素英雄 火焰翼侠", "双生精灵"], ["电气小子"]]), some ([8000, 6200], [["黑魔术师", "双生精灵"], ["电气小子"]]),
      some ([8000, 6200], [["黑魔术师", "双生精灵"], ["诱饵龙", "青眼白龙"]]), none] := by decide +kernel

/-- 通向进化的吊桥连锁在神圣防护罩 -反射镜力量-、神圣标枪后面，先进行伤害计算，然后神圣防护罩照样破坏自己的攻击表示怪兽，
神圣标枪照样按攻击的怪兽的攻击力回复。结果是（双方的基本分，双方的怪兽） -/
theorem puzzle596_late_rules :
    let s := fun (o : Card) => State.setup
      { monsters := [darkMagician.toMonster, geminiElf.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := [wattkid.toMonster, mysticalElf.toMonster .defense], grave := [evoltileWestlo, blueEyesWhiteDragon],
        spellTraps := [o.toSet, evolutionaryBridge.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let both := [Action.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateSet 0 none, .pass,
      .activateSet 0 (some (.grave .opp 0)), .pass, .pass];
    [see (s mirrorForce) both, see (s enchantedJavelin) both] =
    [some ([8000, 6200], [[], ["电气小子", "圣精灵"]]), some ([8000, 8700], [["黑魔术师", "双生精灵"], ["电气小子", "圣精灵"]])] := by
      decide +kernel

/-! ## 残局 597：工作列车 红色信号

自己场上有黑魔术师、双生精灵和银牙狼；对手场上有电气小子（攻 1000），手卡有工作列车 红色信号（攻 1000 / 守 1300，对方怪兽攻击宣言时从手卡特殊召唤，
和攻击的怪兽进行伤害计算，不会被那次战斗破坏），基本分 900。

黑魔术师攻击电气小子，对手把工作列车 红色信号守备表示特殊召唤，没有伤害；双生精灵再攻击电气小子，900。 -/

def puzzle597 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster, silverFang.toMonster] }
    { lp, monsters := [wattkid.toMonster], hand := [constructionTrainSignalRed] }

theorem puzzle597_line :
    (puzzle597 900).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .trigger 0 (some (.alt 0)), .pass,
      .pass, .attack 1 (some 0), .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle597_wins : (puzzle597 900).Wins := by win_search

theorem puzzle597_lp901 : ¬ (puzzle597 901).Wins := by no_win_search

/-- 工作列车 红色信号在对方怪兽攻击宣言时可以从手卡特殊召唤（攻击表示、守备表示都可以，直接攻击时也可以），马上进行伤害计算，不会被那次战斗破坏（下一次攻击照样会）；狂暴恶魔有贯穿伤害；
攻击的怪兽变成里侧守备表示的话只特殊召唤。结果是（双方的基本分，双方的怪兽和是不是攻击表示） -/
theorem puzzle597_rules :
    let s := fun (o : List Monster) => State.setup
      { monsters := [darkMagician.toMonster, madArchfiend.toMonster, silverFang.toMonster],
        spellTraps := [mysticalSpaceTyphoon.toSet, bookOfMoon.toSet] }
      { monsters := o, hand := [constructionTrainSignalRed], spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map fun m => (m.name, m.pos == .attack));
    let go := [Action.toBattle, .pass, .pass];
    let a := s [wattkid.toMonster];
    let up := [Action.trigger 0 none, .pass, .pass];
    let down := [Action.trigger 0 (some (.alt 0)), .pass, .pass];
    [see a (go ++ .attack 0 (some 0) :: up), see a (go ++ .attack 0 (some 0) :: down),
      see a (go ++ .attack 1 (some 0) :: down), see a (go ++ .attack 2 (some 0) :: down),
      see (s []) (go ++ .attack 0 none :: up),
      see (s []) (go ++ .attack 0 none :: up ++ [.attack 1 (some 0), .pass, .pass, .pass, .pass]),
      see (s []) (go ++ .attack 0 none :: up ++ [.attack 1 none]),
      see a (go ++ [.attack 0 (some 0), .pass, .pass, .pass, .pass, .pass]),
      see a (go ++ [.attack 0 (some 0), .trigger 0 none, .activateSet 1 (some (.monster .mine 0)), .pass, .pass]),
      see a (go ++ .attack 0 (some 0) :: up ++ [.attack 0 (some 0)])] =
    [some ([8000, 6500], [[("黑魔术师", true), ("狂暴恶魔", true), ("银牙狼", true)], [("电气小子", true), ("工作列车 红色信号",
      true)]]), some ([8000, 8000], [[("黑魔术师", true), ("狂暴恶魔", true), ("银牙狼", true)], [("电气小子", true),
      ("工作列车 红色信号", false)]]), some ([8000, 7500], [[("黑魔术师", true), ("狂暴恶魔", true), ("银牙狼", true)], [("电气小子",
      true), ("工作列车 红色信号", false)]]), some ([7900, 8000], [[("黑魔术师", true), ("狂暴恶魔", true), ("银牙狼", true)],
      [("电气小子", true), ("工作列车 红色信号", false)]]), some ([8000, 6500], [[("黑魔术师", true), ("狂暴恶魔", true), ("银牙狼",
      true)], [("工作列车 红色信号", true)]]), some ([8000, 5700], [[("黑魔术师", true), ("狂暴恶魔", true), ("银牙狼", true)],
      []]), none, some ([8000, 6500], [[("黑魔术师", true), ("狂暴恶魔", true), ("银牙狼", true)], []]), some ([8000,
      8000], [[("黑魔术师", false), ("狂暴恶魔", true), ("银牙狼", true)], [("电气小子", true), ("工作列车 红色信号", true)]]), none] := by
      decide +kernel

/-! ## 残局 598：巧克力魔术少女、柠檬魔术少女

自己场上有青眼白龙、双生精灵和银牙狼；对手场上有巧克力魔术少女（攻 1600）和柠檬魔术少女（攻 800），墓地有黑魔术师，手卡有风之番人 精（攻 700），基本分 1800。
两只魔术少女被选择作为攻击对象时，1 回合 1 次，可以把魔法师族怪兽（巧克力从墓地，柠檬从手卡）特殊召唤，攻击对象转移为那只怪兽，攻击怪兽的攻击力变成一半。

先用双生精灵攻击巧克力魔术少女，把她的效果骗出来，再用银牙狼攻击柠檬魔术少女，最后青眼白龙攻击效果用完的那一只：400 + 1400 = 1800。 -/

def puzzle598 (lp : Nat) : State :=
  State.setup { monsters := [blueEyesWhiteDragon.toMonster, geminiElf.toMonster, silverFang.toMonster] }
    { lp, monsters := [chocolateMagicianGirl.toMonster, lemonMagicianGirl.toMonster], grave := [darkMagician],
      hand := [djinnTheWatcherOfTheWind] }

theorem puzzle598_line :
    (puzzle598 1800).isLethal [.toBattle, .pass, .pass, .attack 1 (some 0), .trigger 0 (some (.grave .opp 0)),
      .pass, .pass, .pass, .pass, .pass, .pass, .attack 1 (some 1), .pass, .pass, .pass, .pass, .pass,
      .attack 0 (some 0), .pass, .pass, .pass, .pass] = true := by decide +kernel

theorem puzzle598_wins : (puzzle598 1800).Wins := by win_search

theorem puzzle598_lp1801 : ¬ (puzzle598 1801).Wins := by no_win_search

/-- 巧克力魔术少女从墓地把别的魔法师族怪兽特殊召唤，攻击对象转移为那只怪兽，攻击力变成一半，攻击继续；1 回合 1 次。特殊召唤的是柠檬魔术少女的话，她也被选择作为攻击对象了，可以再从手卡特殊召唤，
攻击力再变成一半。不能选同名的、不是魔法师族的。柠檬魔术少女手卡没有魔法师族怪兽的话不能发动。结果是（双方的基本分，自己的攻击力，双方的怪兽） -/
theorem puzzle598_rules :
    let s := fun (o : List Monster) (h g : List Card) => State.setup
      { monsters := [blueEyesWhiteDragon.toMonster, geminiElf.toMonster, silverFang.toMonster],
        spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := o, hand := h, grave := g, spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], t.atksOf .mine, [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let end4 := [Action.pass, .pass, .pass, .pass];
    let a := s [chocolateMagicianGirl.toMonster] [djinnTheWatcherOfTheWind] [darkMagician, chocolateMagicianGirl,
      lemonMagicianGirl, geminiElf, trent];
    let b := s [lemonMagicianGirl.toMonster] [hyo, darkMagician] [];
    let call := fun i => [Action.trigger 0 (some (.grave .opp i)), .pass, .pass];
    let hand := fun i => [Action.trigger 0 none, .pass, .pass, .choose (some (.hand i false))];
    [see a (go ++ .attack 0 (some 0) :: call 0),
      see a (go ++ .attack 0 (some 0) :: call 0 ++ end4),
      see a (go ++ .attack 1 (some 0) :: call 0 ++ end4 ++ .attack 0 (some 0) :: end4),
      see a (go ++ .attack 0 (some 0) :: call 2 ++ hand 0),
      see a (go ++ .attack 0 (some 0) :: call 2 ++ hand 0 ++ end4),
      see a (go ++ [.attack 0 (some 0), .trigger 0 (some (.grave .opp 1))]),
      see a (go ++ [.attack 0 (some 0), .trigger 0 (some (.grave .opp 4))]),
      see a (go ++ [.attack 0 (some 0), .pass, .pass, .pass, .pass, .pass]),
      see b (go ++ .attack 0 (some 0) :: hand 1 ++ end4),
      see b (go ++ .attack 0 (some 0) :: hand 0),
      see (s [lemonMagicianGirl.toMonster] [hyo] []) (go ++ [.attack 0 (some 0), .trigger 0 none])] =
    [some ([8000, 8000], [1500, 1900, 1200], [["青眼白龙", "双生精灵", "银牙狼"], ["巧克力魔术少女", "黑魔术师"]]), some ([7000,
      8000], [1900, 1200], [["双生精灵", "银牙狼"], ["巧克力魔术少女", "黑魔术师"]]), some ([6450, 6600], [3000, 1200], [["青眼白龙",
      "银牙狼"], ["黑魔术师"]]), some ([8000, 8000], [750, 1900, 1200], [["青眼白龙", "双生精灵", "银牙狼"], ["巧克力魔术少女", "柠檬魔术少女",
      "风之番人 精"]]), some ([8000, 7950], [750, 1900, 1200], [["青眼白龙", "双生精灵", "银牙狼"], ["巧克力魔术少女", "柠檬魔术少女"]]),
      none, none, some ([8000, 6600], [3000, 1900, 1200], [["青眼白龙", "双生精灵", "银牙狼"], []]), some ([7000, 8000],
      [1900, 1200], [["双生精灵", "银牙狼"], ["柠檬魔术少女", "黑魔术师"]]), none, none] := by decide +kernel

/-- 巧克力魔术少女丢弃 1 只魔法师族怪兽抽 1 张卡（战士族不行，1 回合 1 次）；柠檬魔术少女解放「柠檬魔术少女」以外的「魔术少女」怪兽，从卡组把 1 只魔法师族怪兽加入手卡。
结果是（自己的手卡、卡组、墓地，自己的怪兽） -/
theorem puzzle598_ignite_rules :
    let a := State.setup
      { monsters := [chocolateMagicianGirl.toMonster, lemonMagicianGirl.toMonster],
        hand := [hyo, djinnTheWatcherOfTheWind],
        deck := [darkMagician, geminiElf, silverFang, mysticalElf] }
      { spellTraps := [mysticalSpaceTyphoon.toSet] };
    let see := fun l => (a.run l).map fun t =>
      ([t.me.hand, t.me.deck, t.me.grave].map fun g => g.map (·.name), t.me.monsters.map (·.name));
    [see [.ignite 0 [1] none, .pass, .pass], see [.ignite 0 [0] none],
      see [.ignite 0 [1] none, .pass, .pass, .ignite 0 [1] none],
      see [.ignite 1 [0] none, .pass, .pass, .choose (some (.deck 3 false))],
      see [.ignite 1 [0] none, .pass, .pass, .choose (some (.deck 1 false))],
      see [.ignite 1 [1] none]] =
    [some ([["冰", "黑魔术师"], ["双生精灵", "银牙狼", "圣精灵"], ["风之番人 精"]], ["巧克力魔术少女", "柠檬魔术少女"]), none, none, some ([["冰",
      "风之番人 精", "圣精灵"], ["黑魔术师", "双生精灵", "银牙狼"], ["巧克力魔术少女"]], ["柠檬魔术少女"]), some ([["冰", "风之番人 精", "双生精灵"],
      ["黑魔术师", "银牙狼", "圣精灵"], ["巧克力魔术少女"]], ["柠檬魔术少女"]), none] := by decide +kernel

/-! ## 残局 599：仇恨炸弹、黏土冲撞

自己基本分 5000，场上有青眼白龙、双生精灵和银牙狼；对手场上有恶魔召唤（攻 2500）和元素英雄 黏土侠（攻 800），盖放着仇恨炸弹
（恶魔族怪兽被选择作为攻击对象时，把它和攻击怪兽破坏，给与对方攻击怪兽的原本攻击力数值的伤害）和黏土冲撞（黏土侠被选择作为攻击对象时，把它和攻击怪兽破坏，
给与对方 800 伤害），基本分 1900。

青眼白龙攻击恶魔召唤，仇恨炸弹给与自己 3000 伤害；银牙狼攻击黏土侠，黏土冲撞再给与 800 伤害，还剩 1200；双生精灵直接攻击，1900。 -/

def puzzle599 (lp : Nat) : State :=
  State.setup { lp := 5000, monsters := [blueEyesWhiteDragon.toMonster, geminiElf.toMonster, silverFang.toMonster] }
    { lp, monsters := [summonedSkull.toMonster, elementalHEROClayman.toMonster],
      spellTraps := [hateBuster.toSet, clayCharge.toSet] }

theorem puzzle599_line :
    (puzzle599 1900).isLethal [.toBattle, .pass, .pass, .attack 0 (some 0), .pass, .activateSet 0 none, .pass,
      .pass, .attack 1 (some 0), .pass, .activateSet 0 none, .pass, .pass, .attack 0 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle599_wins : (puzzle599 1900).Wins := by win_search

theorem puzzle599_lp1901 : ¬ (puzzle599 1901).Wins := by no_win_search

/-- 仇恨炸弹要表侧表示的恶魔族怪兽被选择作为攻击对象，黏土冲撞要元素英雄 黏土侠（里侧表示也可以），把两只怪兽破坏；仇恨炸弹的伤害看破坏的怪兽原本的攻击力（连锁突进上升的 700 不算）。
结果是（双方的基本分，双方的怪兽） -/
theorem puzzle599_rules :
    let s := fun (m : Monster) (o : List Monster) => State.setup
      { monsters := [m, geminiElf.toMonster], spellTraps := [mysticalSpaceTyphoon.toSet, rushRecklessly.toSet] }
      { monsters := o, spellTraps := [hateBuster.toSet, clayCharge.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun (a : State) l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let act := fun i => [Action.pass, .activateSet i none, .pass, .pass];
    let b := blueEyesWhiteDragon.toMonster;
    let a := s b [summonedSkull.toMonster, elementalHEROClayman.toMonster, wattkid.toMonster];
    [see a (go ++ .attack 0 (some 0) :: act 0), see a (go ++ .attack 1 (some 1) :: act 1),
      see a (go ++ [.attack 0 (some 1), .pass, .activateSet 0 none]),
      see a (go ++ [.attack 0 (some 0), .pass, .activateSet 1 none]),
      see a (go ++ [.attack 0 (some 2), .pass, .activateSet 0 none]),
      see (s b [elementalHEROClayman.toMonster .faceDown]) (go ++ .attack 0 (some 0) :: act 1),
      see (s b [summonedSkull.toMonster .faceDown]) (go ++ [.attack 0 (some 0), .pass, .activateSet 0 none]),
      see a (go ++ [.attack 0 (some 0), .pass, .activateSet 0 none, .activateSet 1 (some (.monster .mine 0)), .pass,
        .pass]),
      see a (go ++ .attack 0 (some 0) :: act 0 ++ .attack 0 (some 0) :: act 0)] =
    [some ([5000, 8000], [["双生精灵"], ["元素英雄 黏土侠", "电气小子"]]), some ([7200, 8000], [["青眼白龙"], ["恶魔召唤", "电气小子"]]),
      none, none, none, some ([7200, 8000], [["双生精灵"], []]), none, some ([5000, 8000], [["双生精灵"], ["元素英雄 黏土侠",
      "电气小子"]]), some ([4200, 8000], [[], ["电气小子"]])] := by decide +kernel

/-! ## 残局 600：穿刺的落穴、神圣标枪

自己场上有黑魔术师和双生精灵，手卡有巨斧袭击者（攻 1700）；对手场上没有怪兽，盖放着穿刺的落穴（这回合召唤的怪兽攻击宣言时破坏，给与原本攻击力一半的伤害）和
神圣标枪（回复攻击怪兽的攻击力数值的基本分），基本分 1900。

黑魔术师直接攻击，神圣标枪回复 2500，抵消了伤害；双生精灵再直接攻击，1900。巨斧袭击者攻击的话会被穿刺的落穴破坏。 -/

def puzzle600 (lp : Nat) : State :=
  State.setup { monsters := [darkMagician.toMonster, geminiElf.toMonster], hand := [axeRaider] }
    { lp, spellTraps := [trapHoleOfSpikes.toSet, enchantedJavelin.toSet] }

theorem puzzle600_line :
    (puzzle600 1900).isLethal [.summon 0 [], .pass, .pass, .toBattle, .pass, .pass, .attack 0 none, .pass,
      .activateSet 1 none, .pass, .pass, .pass, .pass, .attack 1 none, .pass, .pass, .pass,
      .pass] = true := by decide +kernel

theorem puzzle600_wins : (puzzle600 1900).Wins := by win_search

theorem puzzle600_lp1901 : ¬ (puzzle600 1901).Wins := by no_win_search

/-- 穿刺的落穴只在这回合召唤、特殊召唤的怪兽攻击宣言时能发动，破坏那只怪兽，给与原本攻击力一半的伤害；神圣标枪回复攻击怪兽的攻击力数值的基本分，攻击继续；两张可以连锁发动。
结果是（双方的基本分，双方的怪兽） -/
theorem puzzle600_rules :
    let a := State.setup
      { monsters := [darkMagician.toMonster], hand := [axeRaider, monsterReborn], grave := [cyberTechAlligator],
        spellTraps := [mysticalSpaceTyphoon.toSet] }
      { monsters := [silverFang.toMonster], hand := [hyo],
        spellTraps := [trapHoleOfSpikes.toSet, enchantedJavelin.toSet, mysticalSpaceTyphoon.toSet] };
    let see := fun l => (a.run l).map fun t =>
      ([t.me.lp, t.opp.lp], [t.me, t.opp].map fun p => p.monsters.map (·.name));
    let go := [Action.toBattle, .pass, .pass];
    let act := fun i => [Action.pass, .activateSet i none, .pass, .pass];
    let sum := [Action.summon 0 [], .pass, .pass];
    let up := [Action.activate 1 (some (.grave .mine 0)), .pass, .pass];
    [see (sum ++ go ++ .attack 1 (some 0) :: act 0), see (up ++ go ++ .attack 1 (some 0) :: act 0),
      see (sum ++ go ++ [.attack 0 (some 0), .pass, .activateSet 0 none]),
      see (sum ++ go ++ .attack 1 (some 0) :: act 1 ++ [.pass, .pass]),
      see (go ++ .attack 0 (some 0) :: act 1),
      see (sum ++ go ++ [.attack 1 (some 0), .pass, .activateSet 0 none, .pass, .activateSet 0 none, .pass, .pass])] =
    [some ([7150, 8000], [["黑魔术师"], ["银牙狼"]]), some ([6750, 8000], [["黑魔术师"], ["银牙狼"]]), none, some ([8000,
      9200], [["黑魔术师", "巨斧袭击者"], []]), some ([8000, 10500], [["黑魔术师"], ["银牙狼"]]), some ([7150, 9700], [["黑魔术师"],
      ["银牙狼"]])] := by decide +kernel

end YuGiOh.Puzzles
