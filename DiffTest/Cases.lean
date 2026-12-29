import Lean
import YuGiOh.Puzzles

/-!
# 差分测试：从残局定理里收集局面和打法

`YuGiOh/Puzzles/` 的定理（命名空间 `YuGiOh.Puzzles`）里出现的每一个 `State.run s as`、
`State.isLethal s as`（`s` 和 `as` 都是不含变量的项），以及 `State.Wins s`、`State.hasWin s`，都收集成一个测试用例：初始局面 `s` 和打法 `as`（只有局面的话打法是空的）。
陈述里用 `let` 起了名字的局面（`let s := State.setup …; (s.run …)`）把名字换成它的值再收集，编号排在同一条定理别的用例后面。
把 `State.run` 包在局部函数里的（`let go := fun m => ((s m).run …).map f; go x = …`）把函数展开之后再收集一遍，已经收集了的
不重复，编号排在最后。
收集是在编译这个文件的时候由元程序完成的，所以新加的残局不用另外登记。
-/

namespace YuGiOh.DiffTest

open Lean Meta Elab Command

/-- 一个测试用例：出自哪条定理，初始局面，打法（`hasLine` 为假时只有局面） -/
structure Case where
  name : String
  state : State
  line : List Action
  hasLine : Bool

/-- 不含变量的项 -/
private def closedTerm (e : Expr) : Bool := !e.hasLooseBVars && !e.hasFVar && !e.hasMVar

/-- 收集 `e` 里出现的局面和打法。`lets` 为真时把 `let` 的名字换成它的值（`d 1` 这样的函数也算出来） -/
private partial def collect (lets : Bool) (e : Expr) (acc : Array (Expr × Option Expr)) : Array (Expr × Option Expr) :=
  let fn := e.getAppFn
  let args := e.getAppArgs
  let acc :=
    if (fn.isConstOf ``State.run || fn.isConstOf ``State.isLethal) && args.size == 2
        && closedTerm args[0]! && closedTerm args[1]! then
      acc.push (args[0]!, some args[1]!)
    else if (fn.isConstOf ``State.Wins || fn.isConstOf ``State.hasWin) && args.size == 1 && closedTerm args[0]! then
      acc.push (args[0]!, none)
    else acc
  match e with
  | .app f a => collect lets a (collect lets f acc)
  | .lam _ t b _ | .forallE _ t b _ => collect lets b (collect lets t acc)
  | .letE _ t v b _ => collect lets (if lets then b.instantiate1 v else b) (collect lets v (collect lets t acc))
  | .mdata _ b => collect lets b acc
  | .proj _ _ b => collect lets b acc
  | _ => acc

/-- 名字的最后一段（`YuGiOh.Puzzles.puzzle12_line` 是 `puzzle12_line`） -/
private def lastPart : Name → String
  | .str _ s => s
  | _ => ""

/-- 残局的编号（`puzzle12_line` 是 12），用来排序 -/
private def puzzleNumber (n : Name) : Nat :=
  let s := lastPart n
  ((s.drop "puzzle".length).takeWhile Char.isDigit).toNat?.getD 0

/-- 定义 `YuGiOh.DiffTest.cases : List Case`：`YuGiOh.Puzzles` 里所有残局定理的用例 -/
elab "#difftest_collect_cases" : command => do
  let env ← getEnv
  let thms := env.constants.fold (init := #[]) fun acc n ci =>
    match ci with
    | .thmInfo _ =>
      if (`YuGiOh.Puzzles).isPrefixOf n && (lastPart n).startsWith "puzzle" then acc.push n else acc
    | _ => acc
  let thms := thms.qsort fun a b =>
    puzzleNumber a < puzzleNumber b || (puzzleNumber a == puzzleNumber b && a.toString < b.toString)
  let mut seen : Array (Expr × Option Expr) := #[]
  -- 收集了的局面和打法展开 `let` 和函数之后的样子
  let mut seenFlat : Std.HashSet (Expr × Option Expr) := {}
  let flat (e : Expr) : CommandElabM Expr := liftTermElabM do Core.betaReduce (← Meta.zetaReduce e)
  let mut items : Array Expr := #[]
  for n in thms do
    let some ci := env.find? n | continue
    let found := (collect false ci.type #[] ++ collect true ci.type #[]).map (·, false)
    let inner := (collect false (← flat ci.type) #[]).map (·, true)
    let mut k := 0
    for ((st, line), late) in found ++ inner do
      let key := (← flat st, ← line.mapM flat)
      if (if late then seenFlat.contains key else seen.contains (st, line)) then continue
      seen := seen.push (st, line)
      seenFlat := seenFlat.insert key
      let label := if k == 0 then lastPart n else s!"{lastPart n}#{k}"
      k := k + 1
      let lineE := line.getD (mkApp (mkConst ``List.nil [0]) (mkConst ``Action))
      items := items.push (mkAppN (mkConst ``Case.mk) #[toExpr label, st, lineE, toExpr line.isSome])
  -- 一千多个用例放在一个定义里的话，编译时的递归层数超过上限：每 256 个一个定义 `casesPart0`、`casesPart1`……，
  -- `cases` 把它们连起来
  let listTy := mkApp (mkConst ``List [0]) (mkConst ``Case)
  let mut parts : Array Expr := #[]
  for i in [0:(items.size + 255) / 256] do
    let name := (`YuGiOh.DiffTest).str s!"casesPart{i}"
    let value ← liftTermElabM do mkListLit (mkConst ``Case) (items.extract (i * 256) ((i + 1) * 256)).toList
    liftCoreM (addAndCompile (.defnDecl
      { name, levelParams := [], type := listTy, value, hints := .opaque, safety := .safe }))
    parts := parts.push (mkConst name)
  let value ← liftTermElabM do
    return mkApp2 (mkConst ``List.flatten [0]) (mkConst ``Case) (← mkListLit listTy parts.toList)
  let decl := Declaration.defnDecl
    { name := `YuGiOh.DiffTest.cases, levelParams := [], type := listTy, value, hints := .opaque, safety := .safe }
  liftCoreM (addAndCompile decl)

#difftest_collect_cases

/-- 导入的真卡（`RealCards.lean`） -/
def realCardList : List Card :=
  RealCards.monsters ++ RealCards.extraMonsters ++ RealCards.spells ++ RealCards.traps

/-- 导入不了、但在残局里照着数值写出来的真卡（文档注释里写着密码）：用到它们的残局用不到它们的效果，
ygopro 里放真卡比较 -/
def standIns : List Card :=
  [Puzzles.gagagaGardna, Puzzles.sForceEdgeRazor,
   Puzzles.lavalMagmaCannoneer, Puzzles.speedroidTriEyedDice,
   Puzzles.drytronBetaRastaban, Puzzles.graffMalebrancheOfTheBurningAbyss, Puzzles.twinTriangleDragon,
   Puzzles.marincessSeaHorse, Puzzles.marincessWave, Puzzles.adamancipatorCrystalLeonite,
   Puzzles.worldLegacyWorldShield, Puzzles.vendreadRevenants,
   Puzzles.lunalightReincarnationDance, Puzzles.doodlebookUhUhUh, Puzzles.libromancerBonded,
   Puzzles.performapalWhimWitch, Puzzles.ironCoreOfKoakiMeiru, Puzzles.machineAngelRitual, Puzzles.ritualSanctuary,
   Puzzles.goldenCastleOfStromberg, Puzzles.worldDinoWrestling,
   Puzzles.harrGeneraiderBossOfStorms, Puzzles.vampiresCurse, Puzzles.trickstarLycoris, Puzzles.harpiesHuntingGround,
   Puzzles.ninjitsuArtOfDecoy, Puzzles.scrapGoblin, Puzzles.blastJuggler, Puzzles.sacredPhoenixOfNephthys,
   Puzzles.feastOfTheWildLV5, Puzzles.obsidimTheAshenedCity, Puzzles.evilEyeDefeat, Puzzles.ogdoadicCalling,
   Puzzles.ghotiChain, Puzzles.gagakuPUNKWaGon, Puzzles.bianEarthOfTheYangZing, Puzzles.suanniFireOfTheYangZing,
   Puzzles.earthboundImmortalCcapacApu, Puzzles.prankKidsPranks, Puzzles.zombieWorld, Puzzles.neoSpace,
   Puzzles.outriggerExtension, Puzzles.spinTurn,
   Puzzles.superQuantalAlphanSpike, Puzzles.decodeTalker, Puzzles.eldlichTheGoldenLord,
   Puzzles.lunalightPantherDancer, Puzzles.scrapBeast, Puzzles.evolsaurTerias,
   Puzzles.zoodiacBunnyblast, Puzzles.raidraptorBlazeFalcon, Puzzles.inzektorExaStag,
   Puzzles.artorigusKingOfTheNobleKnights, Puzzles.sacredNobleKnightOfKingCustennin,
   Puzzles.number105BattlinBoxerStarCestus, Puzzles.magnarokketDragon, Puzzles.argostarsHomeStadium,
   Puzzles.cyberDragonNova, Puzzles.galaxyEyesPhotonDragon, Puzzles.galaxyEyesCipherDragon,
   Puzzles.lyriluscEnsemblueRobin, Puzzles.goblinBikerGrandEntrance,
   Puzzles.tellarknightPtolemaeus, Puzzles.allureQueenLV3, Puzzles.gearfriedTheIronKnight,
   Puzzles.gearfriedTheSwordmaster, Puzzles.elementalHEROKnospe, Puzzles.elementalHEROPoisonRose,
   Puzzles.windwitchSnowBell, Puzzles.shafuTheWheeledMayakashi, Puzzles.regenesisWarrior,
   Puzzles.cyclamenTheRikkaFairy, Puzzles.liveTwinKiSikilFrost, Puzzles.liveTwinLilLaTreat,
   Puzzles.evilTwinsKiSikilLilLa, Puzzles.evilTwinPresent, Puzzles.supremeKingGateZero, Puzzles.supremeKingZARC,
   Puzzles.theSanctuaryInTheSky, Puzzles.masterHyperion, Puzzles.fossilFusion, Puzzles.gGolemRockHammer,
   Puzzles.sinfulSpoilsOfSubversion, Puzzles.sinfulSpoilsSubdual, Puzzles.diabellzeTheWhiteWitch,
   Puzzles.nekrozOfUnicore, Puzzles.houndOfTheTistina, Puzzles.tindangleHound,
   Puzzles.tearlamentsHavnis, Puzzles.mediusThePure, Puzzles.dragonRavine, Puzzles.redEyesFusion,
   Puzzles.fAAutoNavigator, Puzzles.salamangreatJackJaguar, Puzzles.mementotlanShleepy,
   Puzzles.bixiWaterOfTheYangZing, Puzzles.tsuchigumoThePoisonousMayakashi,
   Puzzles.icejadeCreationKingfisher, Puzzles.zombieWorldField, Puzzles.dinomorphiaTherizia,
   Puzzles.dinomorphiaDiplos, Puzzles.dinomorphiaStealthbergia, Puzzles.zoodiacRatpier, Puzzles.zoodiacRamram,
   Puzzles.zoodiacKataroost, Puzzles.zoodiacThoroughblade, Puzzles.shiranuiSpectralsword, Puzzles.crystronRion,
   Puzzles.crystronCitree, Puzzles.crystronEntry, Puzzles.worldLegacyWorldArmor, Puzzles.drytronAlphaThuban,
   Puzzles.triBrigadeMercourier, Puzzles.triBrigadeOath, Puzzles.adamancipatorSeeker, Puzzles.vanquishSoulRazen,
   Puzzles.bootSectorLaunch, Puzzles.trickstarFusion, Puzzles.goukiSheikOgre, Puzzles.salamangreatHeatleo,
   Puzzles.chimeraFusion, Puzzles.twinPillarsOfIce, Puzzles.brotherhoodOfTheFireFistHorsePrince,
   Puzzles.ghostrickVanish, Puzzles.toyVendor, Puzzles.salamangreatVioletChimera,
   Puzzles.ninjitsuArtOfTransformation,
   Puzzles.dangerMothman, Puzzles.morphtronicBoomboxen, Puzzles.inzektorHopper,
   Puzzles.parasiteParacide, Puzzles.sPYRALSuperAgent, Puzzles.necrovalley, Puzzles.megalithUnformed,
   Puzzles.swordsoulOfMoYe, Puzzles.libromancerFireburst,
   Puzzles.yDragonHead, Puzzles.zMetalTank, Puzzles.wWingCatapult, Puzzles.neoSpacianAquaDolphin,
   Puzzles.uriaLordOfSearingFlames, Puzzles.hamonLordOfStrikingThunder, Puzzles.ravielLordOfPhantasms,
   Puzzles.gladiatorBeastLaquari, Puzzles.possessedPartnerships, Puzzles.voidApocalypse,
   Puzzles.spiralSpearStrike, Puzzles.dogmatikaEcclesiaTheVirtuous]

/-- 局面里不是真卡的卡的名字：残局里假想的卡（比如去掉了「1 回合 1 次」的游击风筝），ygopro 里没有它们。
「正规召唤过」（`Card.proper`）不算：比较程序把它放到 ygopro 里。场上的衍生物（`Monster.token`）也不算：
比较程序按名字在 ygopro 的卡片数据库里找它，找不到的话不比较 -/
def fakeCards (s : State) : List String :=
  let real := realCardList ++ standIns
  let fake (c : Card) := !real.contains c.reset
  -- A Gemini monster that has not been Normal Summoned again has its real record in `Monster.orig`; one that already
  -- has its effects cannot be set up in ygopro.
  let fakeMonster (m : Monster) := !m.token && ((m.spec.gemini && !m.asleep) ||
    !real.any fun c => c.name == m.name && c.kind == .monster (if m.asleep then m.orig else m.spec))
  let side (p : Player) :=
    ((p.hand ++ p.deck ++ p.grave ++ p.banished ++ p.extra ++ p.extraUp ++ p.spellTraps.map (·.card)).filter fake).map
      (·.name) ++
      (p.monsters.filter fakeMonster).map (·.name)
  side s.me ++ side s.opp

end YuGiOh.DiffTest
