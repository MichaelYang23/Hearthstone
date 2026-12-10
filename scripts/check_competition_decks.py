"""Hearthstone AI Competition 的预组卡组里，有多少张牌这个项目的卡牌数据能表示。

卡组来自 arXiv:2410.19681 附录表 A.6 和 2020 年比赛网站上的一个参赛程序
（https://hearthstoneai.github.io/files/bots/PremadeDeckPlaying2020.zip）。
一张牌「能表示」是指它在 Hearthstone/RealCards.lean 里有定义。用法：python3 scripts/check_competition_decks.py
"""
import os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
import re, json, sys
real = open(ROOT + '/Hearthstone/RealCards.lean', encoding='utf-8').read()
have = {}
for m in re.finditer(r"/-- ([^\n·]+?) · ([^（\n]+)（[^\n]*\n.*?-/\s*\ndef (\w+) : (Card|HeroPower) :=", real, re.S):
    have.setdefault(m.group(2).strip(), []).append(m.group(3))
decks = {
 "Aggro Pirate Warrior": [(1,"Sir Finley Mrrgglton"),(2,"Fiery War Axe"),(2,"Heroic Strike"),(2,"N'Zoth's First Mate"),(2,"Upgrade!"),(2,"Bloodsail Cultist"),(2,"Frothing Berserker"),(2,"Kor'kron Elite"),(2,"Arcanite Reaper"),(1,"Patches the Pirate"),(2,"Small-Time Buccaneer"),(2,"Southsea Deckhand"),(2,"Bloodsail Raider"),(2,"Southsea Captain"),(2,"Dread Corsair"),(2,"Naga Corsair")],
 "Midrange Jade Shaman": [(2,"Tunnel Trogg"),(2,"Totem Golem"),(2,"Thing from Below"),(2,"Spirit Claws"),(2,"Maelstrom Portal"),(1,"Lightning Storm"),(1,"Lightning Bolt"),(2,"Jade Lightning"),(2,"Jade Claws"),(2,"Hex"),(2,"Flametongue Totem"),(1,"Al'Akir the Windlord"),(1,"Patches the Pirate"),(2,"Small-Time Buccaneer"),(1,"Bloodmage Thalnos"),(1,"Barnes"),(2,"Azure Drake"),(1,"Aya Blackpaw"),(1,"Ragnaros the Firelord")],
 "Reno Kazakus Mage": [(1,n) for n in ["Forbidden Flame","Arcane Blast","Babbling Book","Frostbolt","Arcane Intellect","Forgotten Torch","Ice Barrier","Ice Block","Manic Soulcaster","Volcanic Potion","Fireball","Polymorph","Water Elemental","Cabalist's Tome","Blizzard","Firelands Portal","Flamestrike","Acidic Swamp Ooze","Bloodmage Thalnos","Dirty Rat","Doomsayer","Brann Bronzebeard","Kabal Courier","Mind Control Tech","Kazakus","Refreshment Vendor","Azure Drake","Reno Jackson","Sylvanas Windrunner","Alexstrasza"]],
 "Midrange Buff Paladin": [(2,"Smuggler's Run"),(1,"Argent Lance"),(2,"Grimestreet Outfitter"),(2,"Aldor Peacekeeper"),(1,"Wickerflame Burnbristle"),(2,"Truesilver Champion"),(2,"Grimestreet Enforcer"),(1,"Tirion Fordring"),(1,"Sir Finley Mrrgglton"),(2,"Worgen Infiltrator"),(2,"Flame Juggler"),(2,"Acolyte of Pain"),(2,"Argent Horserider"),(2,"Sen'jin Shieldmasta"),(1,"Psych-o-Tron"),(2,"Second-Rate Bruiser"),(2,"Argent Commander"),(1,"Don Han'Cho")],
 "Miracle Pirate Rogue": [(2,"Backstab"),(1,"Counterfeit Coin"),(2,"Preparation"),(2,"Cold Blood"),(2,"Conceal"),(1,"Swashburglar"),(2,"Eviscerate"),(2,"Sap"),(1,"Edwin VanCleef"),(2,"Fan of Knives"),(2,"Tomb Pillager"),(1,"Patches the Pirate"),(2,"Small-Time Buccaneer"),(1,"Bloodmage Thalnos"),(2,"Questing Adventurer"),(2,"Azure Drake"),(1,"Leeroy Jenkins"),(2,"Gadgetzan Auctioneer")],
 "Zoo Discard Warlock": [(2,"Flame Imp"),(2,"Malchezaar's Imp"),(2,"Possessed Villager"),(2,"Soulfire"),(2,"Voidwalker"),(2,"Dark Peddler"),(2,"Darkshire Librarian"),(2,"Darkshire Councilman"),(2,"Imp Gang Boss"),(2,"Silverware Golem"),(2,"Doomguard"),(1,"Abusive Sergeant"),(1,"Crazed Alchemist"),(2,"Dire Wolf Alpha"),(2,"Knife Juggler"),(2,"Defender of Argus")],
}
for name, cards in decks.items():
    tot = sum(c for c,_ in cards); assert tot == 30, (name, tot)
    ok = sum(c for c,n in cards if n in have)
    miss = [f"{c}x {n}" for c,n in cards if n not in have]
    print(f"{name}: {ok}/30 representable; missing: {', '.join(miss)}")
