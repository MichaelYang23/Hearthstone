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
对手手卡里的在自己攻击时也诱发，对手的 X-首领加农变成 3000，和青眼白龙同归于尽。场上有两只的话互相上升。被黑洞破坏的话除外。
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
      see c (go 0 (some 0) ++ .trigger 0 none :: end2 ++ end2),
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

end YuGiOh.Puzzles
