import Hearthstone.RealCards

/-!
# 每张卡牌属于哪个职业（自动生成）

**这个文件由 `scripts/gen_card_class.py` 生成，请不要手动修改。**

职业取自 `data/hearthstone/cards.json`。组牌时只能用自己职业的牌和中立牌（`HeroClass.pool`）。
双职业牌在两个职业里都有。
-/

namespace Hearthstone

open RealCards

/-- 职业 -/
inductive HeroClass where
  /-- 死亡骑士 -/
  | deathKnight
  /-- 恶魔猎手 -/
  | demonHunter
  /-- 德鲁伊 -/
  | druid
  /-- 猎人 -/
  | hunter
  /-- 法师 -/
  | mage
  /-- 圣骑士 -/
  | paladin
  /-- 牧师 -/
  | priest
  /-- 潜行者 -/
  | rogue
  /-- 萨满祭司 -/
  | shaman
  /-- 术士 -/
  | warlock
  /-- 战士 -/
  | warrior
  deriving Repr, DecidableEq

namespace HeroClass

/-- 全部职业 -/
def all : List HeroClass :=
  [.deathKnight, .demonHunter, .druid, .hunter, .mage, .paladin, .priest, .rogue, .shaman, .warlock,
   .warrior]

/-- 中立牌 -/
def neutral : List Card :=
  [abomination, abomination_vanilla, abusiveSergeant, abusiveSergeant_vanilla, acherusVeteran, acolyteOfPain,
   acolyteOfPain_vanilla, amaniWarBear, amgamRager, amplifiedElekk, ancientOfBlossoms, ancientTotem,
   annoyOTron, antiqueHealbot, arcaneDevourer, arcaneNullifierX21, arcaneServant, archmage,
   arenaTreasureChest, argentCommander, argentHorserider, argentSquire, azureDrake, azureDrake_vanilla,
   backroomBouncer, backstreetLeper, beamingSidekick, bigGameHunter, bigOlWhelp, bilefinTidehunter,
   bittertideHydra, blazingBattlemage, bloatray, bloodfenRaptor, bloodiedKnight, bloodmageThalnos,
   bloodmageThalnos_vanilla, bloodsailRecruiter, bloodworm, blowgillSniper, bluegillWarrior, bogCreeper,
   boneWraith, bonechewerBrawler, bonechewerVanguard, bootyBayBodyguard, boulderfistOgre, bullDozer,
   burlyShovelfist, burningBladeAcolyte, cactusRager, cairneBloodhoof, cairneBloodhoof_vanilla, candletaker,
   capturedJormungar, cauldronElemental, chillwindYeti, cityArchitect, cloakscaleChemist, clockworkKnight,
   colossusOfTheMoon, coreHound, coreHound_vanilla, corruptedHealbot, critterCaretaker, crystallineGolem,
   crystallizer, cultMaster, cultMaster_vanilla, dalaranCrusader, dalaranMage, darkIronDwarf,
   darkscaleHealer, darkscaleHealer_vanilla, darkspearBerserker, deadscaleKnight, deathsHeadCultist,
   deathspeaker, derangedDoctor, deskImp, devilsaurEgg, direMole, direWolfAlpha, divineRager,
   dragonlingMechanic, dragonmawSkyStalker, dragonslayer, dreamRager, duskboar, eMPOperative, earthenDrake,
   earthenRingFarseer, eccentricScribe, eggnapper, eldritchHorror, elvenArcher, emeraldReaver,
   emeraldSkytalon, emperorCobra, evasiveChimaera, evasiveDrakonid, evasiveFeywing, evasiveWyrm, evilHeckler,
   explosiveSheep, facelessBehemoth, faerieDragon, faithfulLumi, fallenSunCleric, fantasticFirebird,
   felsoulInquisitor, fenCreeper, firePlumePhoenix, flesheatingGhoul, flesheatingGhoul_vanilla,
   flyingMachine, forceTankMax, formerChamp, friendlyBartender, frigidSnobold, frostElemental,
   frostElemental_vanilla, frostwolfGrunt, fungalEnchanter, furiousEttin, gadgetzanAuctioneer,
   gadgetzanAuctioneer_vanilla, gadgetzanSocialite, giantMastodon, giantWasp, gilblinStalker,
   gnomereganInfantry, gnomishInventor, goblinBomb, goldPanner, goldenScarab, goldshireFootman,
   grimNecromancer, grimscaleOracle, grookFuMaster, grotesqueDragonhawk, gurubashiBerserker,
   gurubashiBerserker_vanilla, gyrocopter, harvestGolem, hauntedCreeper, hecklefangHyena, hemetNesingwary,
   henchClanHogsteed, henchClanSneak, hippogryph, hiredGun, hogger, hoggerDoomOfElwynn, iceRager,
   infectedPeasant, infestedTauren, ironbeakOwl, ironbeakOwl_vanilla, ironforgeRifleman, ironfurGrizzly,
   jeweledScarab, junglePanther, khartutDefender, knifeVendor, koboldGeomancer, koboldSandtrooper,
   lanceCarrier, leeroyJenkins, leeroyJenkins_vanilla, leperGnome, lifedrinker, lightwarden,
   lightwarden_vanilla, livingMonument, lootHoarder, lordOfTheArena, lostSpirit, lostTallstrider, maexxna,
   magmaRager, magmaRager_vanilla, manaAddict, manaReservoir, mechanicalWhelp, mecharoo, microtechController,
   miniMage, mistressOfMixtures, moargForgefiend, mogushanWarden, moroes, moshoggEnforcer, muckHunter,
   murlocRaider, murlocTidehunter, murlocTinyfin, murlocWarleader, murmy, navalMine, nerubianEgg,
   nightHowler, nightblade, northSeaKraken, noviceEngineer, oasisSnapjaw, oc91Chariot, octosari, ogreMagi,
   orneryTortoise, pitCrocolisk, pitFighter, platedBeetle, pollutedHoarder, pompousThespian, potionVendor,
   priestessOfElune, primordialWyrm, psychOTron, puddlestomper, pufferfist, raidLeader, raidLeader_vanilla,
   rainbowGlowscale, ravenholdtAssassin, razorfenHunter, recklessRocketeer, redManaWyrm, redgillRazorjaw,
   refreshmentVendor, riverCrocolisk, rockRager, rockpoolHunter, rottenApplebaum, rumbletuskShaker, runicEgg,
   rustyRecycler, sabretoothStalker, safeguard, saltyDog, sandmaw, saroniteTaskmaster, satedThreshadon,
   scarabEgg, scarabKeychain, scarletCrusader, scorchingObserver, scorpOMatic, scrapyardColossus,
   senjinShieldmasta, serpentEgg, serpentWard, sewerCrawler, sewerImp, shatteredSunCleric, shieldbearer,
   shieldbearer_vanilla, showstopper, shroomBrewer, silentKnight, silverHandKnight, silverbackPatriarch,
   silvermoonGuardian, sinstoneTotem, sleepyDragon, snowflipperPenguin, soggothTheSlitherer, spawnOfNzoth,
   spectralKnight, spellbreaker, spiderTank, springRocket, squirmingTentacle, steelRager, stegodon,
   stewardOfScrolls, stoneDrake, stonehillDefender, stoneskinBasilisk, stonetuskBoar, stormpikeCommando,
   stormwatcher, stormwindKnight, stranglethornTiger, stubbornGastropod, sunwalker, swampLeech,
   taintedZealot, targetDummy, tentacleOfNzoth, terrorguardEscapee, theBeast, theBeast_vanilla,
   thrallmarFarseer, tombSpider, tournamentAttendee, travelingHealer, treasureGuard, troggExile,
   troggGloomeater, tunnelBlaster, twilightSummoner, twistedWorgen, ultragigasaur, ultrasaur,
   unpoweredSteambot, unstableGhoul, upgradeableFramebot, venomancer, venomousScorpid, viciousScalehide,
   vilefiend, violetTeacher, violetWarden, violetWurm, voodooDoctor, warGolem, wastelandAssassin,
   wastelandScorpid, waxElemental, whelpOfTheBronze, whelpOfTheInfinite, wildPyromancer,
   wildPyromancer_vanilla, windfuryHarpy, wisp, wisp_vanilla, wolfrider, worgenGreaser, worgenInfiltrator,
   wrappedGolem, wretchedTiller, youngDragonhawk, zombieChow]

/-- 死亡骑士的职业牌 -/
def deathKnightCards : List Card :=
  [coolGhoul, corruptedAshbringer, graftedKnight, icyTouch, remorselessWinter, staffOfTheEndbringer]

/-- 恶魔猎手的职业牌 -/
def demonHunterCards : List Card :=
  [aldrachiWarblades, allTerrainVoidhound, ashtongueBattlelord, battlefiend, battlewornVanguard, chaosNova,
   chaosStrike, felrattler, flagRunner, innerDemon, netherwalker, relentlessPursuit, shadowhoofSlayer,
   shamblingChow, umberwing]

/-- 德鲁伊的职业牌 -/
def druidCards : List Card :=
  [ancientOfLore, ancientOfLore_vanilla, ancientOfWar, anodizedRoboCub, attorneyAtMaw, barkskin, beetlemancy,
   bite, boomkin, claw, cryptLord, crystalPower, druidOfTheClaw, druidOfTheClaw_vanilla, druidOfTheFlame,
   druidOfTheReef, druidOfTheSaber, druidOfTheScythe, druidOfTheSwarm, emeraldExplorer, enchantedRaven,
   evergreenStag, feralRage, fizzyElemental, gnash, healingTouch, innervate, innervate_vanilla,
   ironbarkProtector, keeperOfTheGrove, livingRoots, markOfTheLotus, moonfire, overflow, parkPanther, pounce,
   powerOfTheWild, pridesFury, shellshifter, sowTheSoil, spiderRider, starfall, starfire, thickhideKodo,
   twilightRunner, tyrantus, virmenSensei, wingedGuardian, wispsOfTheOldGods, wrath]

/-- 猎人的职业牌 -/
def hunterCards : List Card :=
  [arcaneShot, bearshark, bloatedPython, candleshot, carrionGrub, dreadscale, explodingBloatbat,
   explosiveTrap, flankingStrike, gladiatorsLongbow, infestedWolf, kindlyGrandmother, kingKrush, markedShot,
   motionDenied, onTheHunt, primordialExplorer, reinforcementRallier, rodentNest, savannahHighmane,
   savannahHighmane_vanilla, snakeTrap, snipe, snipe_vanilla, stitchedTracker, timberWolf,
   timberWolf_vanilla, tracking, venomstrikeBow, vilebroodSkitterer]

/-- 法师的职业牌 -/
def mageCards : List Card :=
  [anomalus, arcaneExplosion, arcaneIntellect, arcaneMissiles, blizzard, cinderstorm, counterspell,
   etherealConjurer, fireball, flameLance, flamestrike, flamestrike_vanilla, frostNova, frostbolt,
   iceBarrier, iceBlock, labPartner, manaWyrm, maskOfCthun, pyroblast, runedOrb, sorcerersApprentice,
   sorcerersApprentice_vanilla, spectralTrainee, twilightFlamecaller, vaporize, volcanicPotion]

/-- 圣骑士的职业牌 -/
def paladinCards : List Card :=
  [amberWatcher, ancestralGuardian, avengingWrath, benevolentDjinn, blessingOfKings, blessingOfMight,
   bloodclaw, brazenZealot, bronzeExplorer, chillbladeChampion, consecration, consecration_vanilla,
   coolGhoul, divineStrength, flashOfLight, forQuelthalas, ghostlyCharger, guardianOfKings,
   guardianOfKings_vanilla, hammerOfTheNaaru, hammerOfWrath, hammerOfWrath_vanilla, handOfAdal, hiddenWisdom,
   holyLight, holyLight_vanilla, judiciousJunior, layOnHands, layOnHands_vanilla, lightsJustice, mechanoEgg,
   neverSurrender, nobleSacrifice, nobleSacrifice_vanilla, righteousProtector, sanguineSoldier,
   scalebreakerBulwark, shieldedMinibot, shotbot, wickerflameBurnbristle]

/-- 牧师的职业牌 -/
def priestCards : List Card :=
  [acolyteOfAgony, acupuncture, circleOfHealing, darkshireAlchemist, desperatePrayer, divineHymn, flashHeal,
   focusedWill, frazzledFreshman, henchClanShadequill, hiddenGem, holyFire, holyNova, holyNova_vanilla,
   holyRipple, holySmite, holySmite_vanilla, kabalSongstealer, kabalTalonpriest, kulTiranChaplain,
   lightshowerElemental, massDispel, mindBlast, moonwell, northshireCleric, powerInfusion, powerWordShield,
   powerWordTentacles, priestOfTheFeast, purify, purifyingPower, radiance, radiantElemental, regenerate,
   renew, sandDrudge, servantOfZuramat, shadowVisions, shadowWordDeath, shadowWordDeath_vanilla,
   shadowWordPain, shadowbomber, shadowedSpirit, shieldOfAskara, silence, templeEnforcer,
   templeEnforcer_vanilla, thriveInTheShadows]

/-- 潜行者的职业牌 -/
def rogueCards : List Card :=
  [assassinate, assassinate_vanilla, assassinsBlade, assassinsBlade_vanilla, backstab, bladedCultist,
   coldBlood, coldtoothYeti, counterfeitCoin, crazedChemist, defiasRingleader, dirtyTricks, eviscerate,
   fanOfKnives, fanOfKnives_vanilla, filletfighter, ghostlyStrike, hiddenGem, hookedScimitar,
   patientAssassin, perditionsBlade, pitSnake, shadeOfTheEndTime, shadoPanRider, shadowRager, shadowblade,
   shiv, si7Agent, si7Agent_vanilla, sinisterStrike, skyvateer, sprint, sprint_vanilla, spymistress,
   tripleSevens, undercityValiant, vilespineSlayer, walkThePlank]

/-- 萨满祭司的职业牌 -/
def shamanCards : List Card :=
  [airElemental, alakirTheWindlord, alakirTheWindlord_vanilla, amphibiousElixir, ancestralKnowledge,
   avatarOfDestruction, beakeredLightning, bloodlust, brassElemental, callInTheFinishers, crushingHand,
   doomhammer, drakkariDefender, dustDevil, dustDevil_vanilla, earthElemental, earthElemental_vanilla,
   earthRevenant, earthShock, feralSpirit, feralSpirit_vanilla, fireElemental, fireElemental_vanilla,
   flametongueTotem, flamewreathedFaceless, frostShock, giantTumbleweed, hotSpringGuardian,
   jinyuWaterspeaker, lavaBurst, lightningBolt, lightningStorm, manaTideTotem, mistrunner, noviceZapper,
   popUpBook, primalfinTotem, rainOfToads, rocketHopper, sandstormElemental, shadeOfTheEndTime, staticShock,
   stormcrack, stormforgedAxe, stormsWrath, stormstrike, totemGolem, vitalityTotem, walkingFountain,
   whirlingZapOMatic]

/-- 术士的职业牌 -/
def warlockCards : List Card :=
  [backfire, bloodTrollSapper, bloodboundImp, darkPact, darkPeddler, darkshireCouncilman, demonfuse,
   despicableDreadlord, drainLife, fearsomeDoomguard, felfirePotion, fiendishCircle, flameImp, grimRally,
   grimoireOfSacrifice, hellfire, hellfire_vanilla, impGangBoss, koboldLibrarian, midwayManiac,
   nefersetThrasher, partyFiend, pitLord, possessedVillager, queenOfPain, rainOfFire, sacrificialPact,
   sacrificialPact_vanilla, shadowBolt, siegebreaker, siphonSoul, siphonSoul_vanilla, twistingNether,
   unlicensedApothecary, voidwalker, vulgarHomunculus]

/-- 战士的职业牌 -/
def warriorCards : List Card :=
  [arcaniteReaper, armorsmith, axeFlinger, bash, bloodRazor, cargoGuard, corneredSentry, deathsBite,
   devastate, eterniumRover, execute, fierceMonkey, fieryWarAxe, frightenedFlunky, frothingBerserker,
   heroicStrike, ironHide, korkronElite, obsidianDestroyer, ominousNightmares, publicDefender, rabidWorgen,
   rampage, restlessMummy, riskySkipper, screwjankClunker, searingFissure, shieldBlock, shieldBlock_vanilla,
   shieldmaiden, silverfuryStalwart, stormwindFreebooter, swordAndBoard, tidalRevenant, warsongOutrider,
   whirlwind]

/-- 职业牌 -/
def cards : HeroClass → List Card
  | .deathKnight => deathKnightCards
  | .demonHunter => demonHunterCards
  | .druid => druidCards
  | .hunter => hunterCards
  | .mage => mageCards
  | .paladin => paladinCards
  | .priest => priestCards
  | .rogue => rogueCards
  | .shaman => shamanCards
  | .warlock => warlockCards
  | .warrior => warriorCards

/-- 这个职业组牌时能用的牌：职业牌和中立牌 -/
def pool (c : HeroClass) : List Card := c.cards ++ neutral

/-- 基本英雄技能。引擎表示不了的写 `none`：萨满（随机召唤一个图腾）、死亡骑士（召唤的食尸鬼有冲锋，回合结束时死亡）。 -/
def power : HeroClass → Option HeroPower
  | .demonHunter => some HeroPowers.demonClaws
  | .druid => some HeroPowers.shapeshift
  | .hunter => some HeroPowers.steadyShot
  | .mage => some HeroPowers.fireblast
  | .paladin => some HeroPowers.reinforce
  | .priest => some HeroPowers.lesserHeal
  | .rogue => some HeroPowers.daggerMastery
  | .warlock => some HeroPowers.lifeTap
  | .warrior => some HeroPowers.armorUp
  | _ => none

end HeroClass

end Hearthstone
