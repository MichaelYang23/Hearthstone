# AI for Hearthstone and Hearthstone-like CCGs (incl. Legends of Code and Magic) — research notes, current to 2026-12-07

Conventions for these notes: every Cited Findings line has a source I opened in full or in part (paper PDF/HTML, official slides, publisher page). "UNVERIFIED" marks anything I saw only in a search listing, a citation inside another paper, or not at all. Dates are publication or competition dates. 2026 arXiv items (Rubin; Ma & Wang) are preprints, not yet peer reviewed. Commercial bots (Silverfish, Hearthbuddy, etc.) break Blizzard's ToS. They are mentioned only where a paper used one as a baseline, and no method claim here comes from a bot. HSReplay was not accessed.

## Q1. Search-based game-playing agents: MCTS, determinization/PIMC, ISMCTS, CMAB (搜索类对战智能体)

### Takeaway
Classic Hearthstone play agents (2017–2020) are forward-search agents run on a simulator. They handle hidden information by **determinization**: sampling the opponent's hand and deck, plus the agent's own draw order. They handle randomness by sampling, by bucketing chance outcomes, or by recomputing states within information-set trees. The biggest reported gains come from **domain knowledge injected into search**: rollout heuristics or policies, learned value networks, chance-node bucketing, and action-ordering for the combinatorial within-turn action space. Evaluation is mostly self-play or baseline-bot matches of a few hundred games on 3–9 fixed decks. Confidence intervals are rare, and human evaluation is tiny.

### Cited Findings
- **Santos, Santos & Melo (2017), "Monte Carlo Tree Search Experiments in Hearthstone," Proc. IEEE CIG 2017, pp. 272–279.**
  - Citation metadata — [bibbase](https://bibbase.org/network/publication/santos-santos-melo-montecarlotreesearchexperimentsinhearthstone-2017); [Valkenberg 2019 thesis, references](https://project.dke.maastrichtuniversity.nl/games/files/msc/Valkenberg_Thesis.pdf)
  - The project page describes the method as MCTS modified with expert knowledge, using "a database of decks" to handle imperfect information, and a rollout heuristic encoding a game strategy, called the "main contribution." It links Metastone but does not say Metastone was the simulator — [project page](https://amlsantos.github.io/blog/mcts.html)
  - A later thesis characterises the work as "extensively applying heuristics to aid a standard MCTS algorithm" — [Valkenberg 2019](https://project.dke.maastrichtuniversity.nl/games/files/msc/Valkenberg_Thesis.pdf)
  - UNVERIFIED: the full text (facsmelo.github.io PDF returned 404), decks, number of games and win rates.
- **Zhang & Buro (2017), "Improving Hearthstone AI by Learning High-Level Rollout Policies and Bucketing Chance Node Events," IEEE CIG 2017, pp. 309–316, DOI 10.1109/CIG.2017.8080452 (Univ. of Alberta).**
  - Infrastructure: built on the evaluation function and simulator of the Silverfish bot, which is also the baseline opponent. (This is the paper's own report; Silverfish itself is a ToS-violating bot and is not a source here.) — [PDF](https://skatgame.net/mburo/ps/cig17-hsai.pdf)
  - Algorithm, DUCT (determinized UCT): sample worlds from the information set, aggregate the statistics of shared actions, play the most-visited move — [PDF](https://skatgame.net/mburo/ps/cig17-hsai.pdf)
  - Randomness, chance-node bucketing (CNB): drawn cards are grouped into mana-cost buckets per deck (e.g. [1][2][3][4,5][6..10]), and chance nodes are pre-sampled with N=2 when one card is drawn and N=1 when more are drawn — [PDF](https://skatgame.net/mburo/ps/cig17-hsai.pdf)
  - Evaluation vs Silverfish, mirror matches, 5 s/move, depth 5, 10 worlds, c=0.7.
    - DUCT-Sf won 60.1% combined (±2.0): Mech Mage 66.5 ±3.3, Handlock 54.0 ±3.5, Face Hunter 60.0 ±3.5.
    - Adding CNB raised this to 72.3% combined (±1.8): 76.0 / 71.5 / 69.5.
    - [PDF](https://skatgame.net/mburo/ps/cig17-hsai.pdf)
  - Learning: networks predict the set of cards to play this turn ("turn card set"). Training data: 27,000 open-hand games per mirror match, about 4M samples. Models: CNN+Merge (1.75M params) and DNN+Merge (~230K).
    - Accuracy at mana 1–2 / 3–4 / 5–7 / 7–10 was 91.9 / 74.9 / 76.6 / 79.3%, against a greedy baseline's 82.7–55.5%.
    - [PDF](https://skatgame.net/mburo/ps/cig17-hsai.pdf)
  - Without search, CNN+Greedy won 99.7% vs random, 71.3% vs Greedy, 54.6% vs 1-turn Silverfish and 18.8% vs 3-turn Silverfish — [PDF](https://skatgame.net/mburo/ps/cig17-hsai.pdf)
  - With search, DUCT+CNB+HLR (high-level rollout policy) vs DUCT+CNB: 500 games per mirror match at 10 s/move. Mech Mage 53.4%, Handlock 62.6%, Face Hunter 55.6%, combined 57.2% — [PDF](https://skatgame.net/mburo/ps/cig17-hsai.pdf)
  - Compute: one mirror match took about one day on one PC (i7-4710HQ, GTX 860M). Code release not stated — [PDF](https://skatgame.net/mburo/ps/cig17-hsai.pdf)
- **Świechowski, Tajmajer & Janusz (2018), "Improving Hearthstone AI by Combining MCTS and Supervised Learning Algorithms," IEEE CIG 2018, arXiv:1808.04794 (Silver Bullet Labs / Univ. of Warsaw / eSensei).**
  - Simulator: their own C++ simulator, about 10K games/s, 483 cards — [arXiv](https://arxiv.org/abs/1808.04794)
  - Hidden information: a hybrid of ISMCTS and PIMC. Information sets are used as transposition-table keys, with one determinization per iteration — [arXiv](https://arxiv.org/abs/1808.04794)
  - Randomness: chance ("nature") moves are removed from the tree. States are recomputed dynamically, so node statistics average over random outcomes — [arXiv](https://arxiv.org/abs/1808.04794)
  - Training: a value network trained iteratively on self-generated games (training data came from "cheater" determinizations), plus a board solver for attack phases — [arXiv](https://arxiv.org/abs/1808.04794)
  - Evaluation: 500 games per configuration vs plain MCTS at 0.5 s and 1.0 s/move — [arXiv](https://arxiv.org/abs/1808.04794)
    - Baseline plain-MCTS self-play shows a strong first-player bias: 73.5% / 26.5% at 0.5 s, and 70.6% / 29.4% at 1.0 s.
    - MCTS + value network + solver beat plain MCTS 78.4% and random 100%.
  - Human games (Table III):
    - Human first: regular players 7–7; Legend players won 12–9.
    - AI first: AI won 9–6 vs regular players and lost 3–15 vs Legend players.
    - [arXiv](https://arxiv.org/abs/1808.04794)
  - The paper planned a port to SabberStone (~200 games/s) for the 2018 competition — [arXiv](https://arxiv.org/abs/1808.04794)
- **Valkenberg (2019), MSc thesis, "Approaching Hearthstone as a Combinatorial Multi-Armed Bandit Problem," Maastricht University.**
  - Treats a whole turn as a combinatorial action. Compares Hierarchical Expansion (HE), Naïve MCTS (N-MCTS) and Linear Side Information (LSI), with determinization, ensemble determinization and MAST playouts — [thesis](https://project.dke.maastrichtuniversity.nl/games/files/msc/Valkenberg_Thesis.pdf)
  - Tuning results — [thesis](https://project.dke.maastrichtuniversity.nl/games/files/msc/Valkenberg_Thesis.pdf)
    - Playout length: 4-ply was best for HE and LSI, 2-ply for N-MCTS.
    - Ensemble determinization: an ensemble of 5 helped LSI and N-MCTS; HE did not gain from more than 1.
    - UCT C=0.2 was best for HE; Descending-Entropy dimension ordering was the best ordering.
  - All three beat a weak agent, but none beat the strong agent until the evaluation function was replaced. HE and N-MCTS then played "comparable to that of an agent that finished second at the Hearthstone AI Competition [CIG 2018]" — [thesis](https://project.dke.maastrichtuniversity.nl/games/files/msc/Valkenberg_Thesis.pdf)
  - Methodological note: detecting a 3% edge (53/100) at 95% confidence needs 1,064 games, about 59 h at a 10 s budget — [thesis](https://project.dke.maastrichtuniversity.nl/games/files/msc/Valkenberg_Thesis.pdf)
  - Code: github.com/antonvalkenberg/ThesisCodeHSCMAB — [thesis](https://project.dke.maastrichtuniversity.nl/games/files/msc/Valkenberg_Thesis.pdf)
- **García-Sánchez, Tonda, Fernández-Leiva & Cotta (2020), "Optimizing Hearthstone agents using an evolutionary algorithm," Knowledge-Based Systems 188:105032 (arXiv:2410.19681).**
  - Agent: a greedy one-step agent that scores each candidate action with a 21-weight evaluation function on SabberStone — [arXiv](https://arxiv.org/abs/2410.19681)
  - Optimisation: (μ+λ)-ES with μ=λ=10 and 100 generations, using **competitive coevolution** (fitness = wins against other population members). 3 decks, 20 games per deck combination, 10 runs, about 2 days per run on an i7-4770 — [arXiv](https://arxiv.org/abs/2410.19681)
  - Placed 2nd of 33 in the CIG 2018 premade track. Code: github.com/fergunet/SabberStone (core-extensions/SabberStoneCoreAi/src/Agent) — [arXiv](https://arxiv.org/abs/2410.19681)

### Inferences
- Up to 2020, Hearthstone search work almost always uses **PIMC/determinization rather than "pure" ISMCTS**. Świechowski et al. are a partial exception (IS-keyed transposition tables). The 2026 LOCM study by Rubin (Q7) reports that Long et al.'s PIMC-suitability measures favour PIMC in this genre. That is consistent with practitioners' choice, but has not been tested on Hearthstone itself.
- Two Hearthstone-specific complexities dominate method design:
  - the **within-turn combinatorial action sequence**, addressed by turn-level policies (Zhang & Buro), CMAB formulations (Valkenberg) and pruned BFS / dynamic lookahead (competition winners, Q2);
  - **card-triggered randomness**, addressed by CNB and by removing chance nodes.
- Evaluation strength is weak by modern standards. Typical studies use 3 decks, 100–500 games, no CIs, and opponents that are either self-variants or a ToS-violating bot. Valkenberg's 1,064-game calculation suggests many reported 2–5-point gaps are not significant.

### Gaps
- Santos et al. 2017 full text (decks, budgets, win rates): not verified; the PDF is 404.
- Choe & Kim (2019), "Enhancing Monte Carlo Tree Search for Playing Hearthstone," IEEE CoG 2019, DOI 10.1109/CIG.2019.8848034 (Korea Univ.): only a search listing was seen. Per the LOCM summary paper (Q2), it used ISMCTS + sparse sampling. Methods and numbers are otherwise UNVERIFIED.
- UNVERIFIED (not opened):
  - Dockhorn, Frick, Akkaya & Kruse, opponent-move prediction for MCTS (IPMU 2018)
  - da Silva & Góes "HearthBot" (IEEE ToG 10:170–181, 2018), cited in Haluška & Schmid 2024
  - Sakurai & Hasebe RHEA (ICAART 2023), cited in Haluška & Schmid 2024
  - Vieira et al., SBGames 2019/2020/2022 and Entertainment Computing 2022/2023, cited in Haluška & Schmid 2024
  - Taralla 2015 thesis
  - peter1591/hearthstone-ai (GitHub, cited by ByteDance 2023)
- No study found reporting Hearthstone search agents on the current (2024–2026) card pool. All academic engines (SabberStone, Metastone, Hearthbreaker) are frozen at 2015–2019 card sets.

## Q2. The Hearthstone AI Competition (Dockhorn & Mostaghim, SabberStone), 2018–2020: rules, tracks, winners

### Takeaway
The competition ran at IEEE CIG 2018, CoG 2019 and CoG 2020 on SabberStone (C#) with a partial-observation wrapper. It had two tracks, Premade Deck Playing and User Created Deck Playing, ranked by round-robin win rate.

Winners changed from MCTS/evolutionary/greedy agents (2018) to pruned BFS and MCTS-family agents (2019), then to "Dynamic Lookahead" agents (2020). The organisers reported that the deck-playing meta had "got stale" by 2020. No neural or RL agent won any year.

### Cited Findings
- **Framework, from Dockhorn & Mostaghim (2019), "Introducing the Hearthstone-AI Competition," arXiv:1906.04238 (OVGU Magdeburg).**
  - Agents inherit AbstractAgent and implement GetMove. They receive a POGame (partial observation): the visible board, their own remaining deck set, their hand and the opponent's hand count. The opponent's deck and hand are replaced by dummy cards — [arXiv](https://arxiv.org/abs/1906.04238)
  - "The agent is ensured 60s of computation time" per turn — [arXiv](https://arxiv.org/abs/1906.04238)
  - Conflicting figure: the 2023 LOCM summary describes "30 seconds per turn" and says SabberStone development stopped in 2019 with a claimed 98% of base cards implemented — [Kowalski & Miernik 2023](https://arxiv.org/abs/2305.11814)
- **Rules from the website (2020 edition).**
  - Up to 2 final submissions per track; ranking by average win rate; round robin if there are fewer than 32 entries.
  - Premade track: 6 known decks (Aggro Pirate Warrior, Midrange Jade Shaman, Reno Kazakus Mage, Midrange Buff Paladin, Miracle Pirate Rogue, Zoo Discard Warlock) plus 3 unknown decks, at least 100 games per matchup.
  - Organisers: Dockhorn (QMUL) and Mostaghim (OVGU). Not affiliated with Blizzard.
  - [hearthstoneai.github.io](https://hearthstoneai.github.io)
- **2018 (CIG 2018) premade track:** 33 submissions, 3 known decks plus 1 unknown, 90 games per agent pair (10 per deck combination) — [2018 slides](https://hearthstoneai.github.io/files/slides/2018-Results-Hearthstone-AI-Competition.pdf)
  1. Frick & Akkaya 76.0%
  2. EVA (García-Sánchez & Tonda) 74.2%
  3. Bornemann 72.5%
  4. Wulfmeyer 68.3%
  5. Prymak & Malysheva 68%
- **2018 user-created track:** 17 submissions, 100 games per matchup — [2018 slides](https://hearthstoneai.github.io/files/slides/2018-Results-Hearthstone-AI-Competition.pdf)
  1. Lars Wagner (Jade Druid) 95%
  2. Frick & Akkaya (Warlock) 88%
  3. Bornemann (Jade Shaman) 78%
  4. Wustrau (Jade Shaman) 75%
  5. Schröer (Jade Shaman) 68%
  - The slides list the winning approaches as MCTS, RHEA and EA/Greedy.
- **2019 (CoG 2019) premade track:** 16 submissions, mirror matches only, 6 decks (3 hidden: Midrange Buff Paladin, Zoo Discard Warlock, Miracle Pirate Rogue), round robin then single elimination, 300 games per pair — [2019 slides](https://hearthstoneai.github.io/files/slides/2019-Results-Hearthstone-AI-Competition.pdf)
  1. BotHeimbrodt (pruned BFS + heuristics) 57.66%
  2. AlvaroAgent (MCTS; de Marcos Alés, Fernández Leiva, García Sánchez) 55.22%
  3. BestChildAgent (pruned BFS) 50.00%
  4. Tyche Agent B (MCTS) 37.11%
- **2019 user-created track:** 15 submissions — [2019 slides](https://hearthstoneai.github.io/files/slides/2019-Results-Hearthstone-AI-Competition.pdf)
  1. MCGSAgent (Odd Paladin, "MCGS", Jean Seong Bjorn Choe) 79.57%
  2. JadeDruidBot (EA, Wagner) 77.92%
  3. TycheAgent (Jade Druid, MCTS) 76.35%
  4. GreedyEA (Midrange Jade Shaman) 64.14%
  - The LOCM summary says "the best agent of 2019 was based on Information Set MCTS" with sparse sampling, citing Choe & Kim. That matches this track's winner — [Kowalski & Miernik 2023](https://arxiv.org/abs/2305.11814)
- **2020 (CoG 2020) premade track:** 23 submissions (6 disqualified), 9 decks (new: Midrange Secret Hunter, Murloc Druid, RenoKazakus Dragon Priest), 81 games per pair, 2,592 games per agent — [2020 slides](https://hearthstoneai.github.io/files/slides/2020-Results-Hearthstone-AI-Competition.pdf)
  1. MyAgentSebastianMiller2 (Dynamic Lookahead, DL) 72.34%
  2. Team CopyCats (DL) 70.91%
  3. GretiveComp (DL) 68.71%
- **2020 user-created track:** 18 submissions, 1,700 games per agent. The slide header is mislabelled "Premade" — [2020 slides](https://hearthstoneai.github.io/files/slides/2020-Results-Hearthstone-AI-Competition.pdf)
  1. DrunkenAggroWarriorAgent (DL, Pirate Warrior) 65.47%
  2. LynamicDookaheadAgentV1 (DL, Midrange Shaman) 63.23%
  3. Tie at 59.76%: ThreeTypeDynLooker (Jade Shaman) and MAGEntLookahead (Reno Kazakus Mage)
- The 2020 slides call DL the "winner of last year" and say "The deck-playing tracks competition's meta got stale" — [2020 slides](https://hearthstoneai.github.io/files/slides/2020-Results-Hearthstone-AI-Competition.pdf)
- Summary view: the competition ran 2018–2020 with roughly 30–50 submissions a year. Winners used RHEA, MCTS, pruned BFS or Dynamic Lookahead, usually with a hand-made state evaluation function — [Kowalski & Miernik 2023](https://arxiv.org/abs/2305.11814)

### Inferences
- The per-turn budget (30–60 s) is generous compared with LOCM (Q7). This favoured deep heuristic search over learned policies. Competition win rates are relative to the field of that year and are not comparable across years.
- The user-created track was dominated by meta-strong archetypes (Jade, Odd Paladin, Pirate Warrior). Deck choice is a confound when reading user-track results as agent strength. LOCM 1.5 later removed the same problem by randomising card pools (Q7).

### Gaps
- No competition after 2020 was found on the site. No public 2021+ edition was located; mark as "apparently discontinued" (inferred, not stated).
- Error bars are not given in the slides. Per-matchup tables were not extracted.
- The 60 s (2019 paper) vs 30 s (2023 summary) per-turn limit may differ by year. Not resolved.

## Q3. Neural value/policy networks and deep RL for Hearthstone, from early work to 2026 (神经网络与深度强化学习)

### Takeaway
Learning progressed in three stages:
1. **Supervised nets inside search** (2017–2018): Zhang & Buro, Świechowski et al., and AAIA'17-style state-value models (Q5).
2. **Large-scale self-play RL** from Chinese industry labs (2022–2023). ByteDance (ByteRL) won LOCM (Q7), then scaled actor-learner PPO/V-trace to a reduced Hearthstone (Hearthbreaker, about 350 cards, 3 heroes). It beat a top-ranked Chinese streamer in a few Bo5 matches.
3. **Language-grounded generalisation to unseen cards** (CASIA): Cardsformer (ECAI 2023), then T5-encoded cards with DouZero-style Monte-Carlo RL (AAMAS 2025).

No published deep-RL agent plays the full, current constructed card pool.

### Cited Findings
- **Xiao, Zhang, Huang, Huang, Chen & Sun (ByteDance) (2023), "Mastering Strategy Card Game (Hearthstone) with Improved Techniques," IEEE CoG 2023, arXiv:2303.05197.**
  - Setting: environment modified from the open-source Hearthbreaker simulator. 3 heroes (Mage, Warrior, Hunter) and 350+ cards, roughly the April 2015 (Blackrock Mountain) pool — [arXiv](https://arxiv.org/abs/2303.05197)
  - Algorithm: the ByteRL end-to-end actor-learner framework (see Q7), with these ablated improvements — [arXiv](https://arxiv.org/abs/2303.05197)
    - balancing actors: +10.0% win rate
    - V-trace clipping changes plus a PPO loss: +15.1%
    - per-hero models: +6.5%
    - "cheat" observation (seeing the opponent's deck cards): +5.5%
  - Results: 73.6% vs the COG 2022 (LOCM-derived) champion baseline; the cheat version reached 80.2% — [arXiv](https://arxiv.org/abs/2303.05197)
  - Compute (b4 model): 24 V100 GPUs and 5,856 CPU cores — [arXiv](https://arxiv.org/abs/2303.05197)
  - Human test (December 2022): a streamer whose best rank was China top 10 (ranked about 60–70 at test time), Conquest Bo5 — [arXiv](https://arxiv.org/abs/2303.05197)
    - b4-23day won 3:0 and 3:0.
    - c5-16day won 3:1 and 3:2.
  - Limitations: tiny human sample, an old reduced card pool, and code release not stated — [arXiv](https://arxiv.org/abs/2303.05197)
- **Xia, Yang, Ruan, Xing & Xu (CASIA) (2023), "Cardsformer: Grounding Language to Learn a Generalizable Policy in Hearthstone," ECAI 2023, FAIA 372:2720–2727, DOI 10.3233/FAIA230581.**
  - A prediction model trained on offline trajectories learns how card descriptions (natural-language text) map to state transitions. A policy model then uses these representations to generalise to unseen cards — [IOS Press](https://ebooks.iospress.nl/doi/10.3233/FAIA230581)
  - Released the PyStone simulator and claims state-of-the-art performance — [IOS Press](https://ebooks.iospress.nl/doi/10.3233/FAIA230581)
  - A later paper states that Cardsformer outperforms the 2020 Hearthstone AI Competition winner — [Haluška & Schmid 2024](https://arxiv.org/abs/2404.16689)
- **Xia, Fang, Guo, Du & Xu (2025), "Integrating Large Language Models with Reinforcement Learning for Generalization in Strategic Card Games," AAMAS 2025 extended abstract, pp. 2795–2797 (UCAS/CASIA, Liverpool, KCL).**
  - Card encoder: T5-base fine-tuned on card data and on GPT-4 summaries of more than 5,000 decks — [PDF](https://aamas.csc.liv.ac.uk/Proceedings/aamas2025/pdfs/p2795.pdf)
  - RL: self-play Monte-Carlo Q-learning (DouZero-style) with a world-model auxiliary loss — [PDF](https://aamas.csc.liv.ac.uk/Proceedings/aamas2025/pdfs/p2795.pdf)
  - Test decks include up to 50% unseen cards. Win rates vs tree-search AI levels 0/1/2 — [PDF](https://aamas.csc.liv.ac.uk/Proceedings/aamas2025/pdfs/p2795.pdf)
    - this method: 96 / 76 / 68%
    - Cardsformer: 82 / 68 / 48%
    - GPT-4o: 60 / 24 / 12%
  - The number of games is not stated. Code: github.com/WannianXia/GeneralizableHS — [PDF](https://aamas.csc.liv.ac.uk/Proceedings/aamas2025/pdfs/p2795.pdf)
- Early network-in-search results (Zhang & Buro 2017; Świechowski et al. 2018) are listed under Q1 — [Zhang & Buro](https://skatgame.net/mburo/ps/cig17-hsai.pdf), [Świechowski et al.](https://arxiv.org/abs/1808.04794)
- An LSTM policy trained on MCTS data (Janusz et al. 2017) is listed under Q5 — [arXiv](https://arxiv.org/abs/1708.00730)

### Inferences
- **Compute asymmetry.** ByteDance-scale RL (thousands of CPU cores) is an order of magnitude beyond academic budgets. The academic alternatives that remain competitive are behaviour cloning plus fine-tuning (Haluška & Schmid) and cloning plus PIMC search (Rubin), both in LOCM (Q7).
- **Generalisation to new cards** is the Hearthstone-specific frontier, because the real game adds roughly 100–150 cards per expansion. Language grounding (Cardsformer, T5 encoders) is the only line that targets it directly. Its evaluations, however, are against fixed tree-search AIs in a custom simulator, not humans or the 2020 competition field under official rules.
- Chinese contributions are central in 2022–2025: ByteDance, NetEase and Inspirai (LOCM COG 2022), CASIA (Cardsformer), and NJU/Shanghai AI Lab (Battlegrounds, Q8). However, the publications are in English venues.

### Gaps
- The Cardsformer full-text numbers (opponents, games, win rates) were not extracted; only the abstract page was opened.
- No Chinese-language (CNKI) Hearthstone RL paper was found. A Chinese web search returned only general MCTS/RL material — treat as a search gap, not as an absence.
- Whether ByteDance released code or models: not stated in what I read.
- Grad (2017) CNN ensemble, Vu/Ruta/Cen (2017) and Doux et al. (2016) strategic-move NN: UNVERIFIED (seen only as citations).

## Q4. LLM-based Hearthstone agents and benchmarks (大语言模型)

### Takeaway
As of December 2026 there is **no dedicated, widely used LLM benchmark for constructed Hearthstone play** that I could verify. Evidence on LLMs comes from three places:
1. A baseline row in Xia et al. (AAMAS 2025): GPT-4o is far weaker than RL agents.
2. TavernBench in the Battlegrounds paper (Ma & Wang, Oct 2026): frontier LLMs score 52–63% of tasks and fail real-time play.
3. General card-game LLM studies without Hearthstone (Wang et al., NeurIPS 2025).

The most successful 2026 use of LLMs is as **research agents that build a conventional RL agent** ("build, don't play"), not as the playing policy.

### Cited Findings
- **Xia et al. (AAMAS 2025):** GPT-4o as a direct player won 60 / 24 / 12% vs tree-search levels 0 / 1 / 2. The RL agent with an LLM-derived card encoder won 96 / 76 / 68% — [PDF](https://aamas.csc.liv.ac.uk/Proceedings/aamas2025/pdfs/p2795.pdf)
- **Ma & Wang (2026), TavernBench** (Battlegrounds; 960 tasks, 368 scored) — [arXiv:2610.33845](https://arxiv.org/abs/2610.33845)
  - The trained 18M-parameter TavernAgent scored 91% on play tasks and 90% under real-time limits.
  - "GPT-6 Astra" scored 63% (0% real-time).
  - Claude Opus 5.5 scored 52%.
- **Wang et al. (2025), "Can Large Language Models Master Complex Card Games?," NeurIPS 2025, arXiv:2509.01328 (Tsinghua/Zhipu).**
  - Covers DouDizhu, Guandan, Riichi Mahjong, Uno, Gin Rummy and three Hold'em variants — no Hearthstone or CCG.
  - Shows that SFT on trajectories from strong game AIs can bring LLMs close to teacher strength.
  - [arXiv](https://arxiv.org/abs/2509.01328)

### Inferences
- With the current evidence, LLMs are useful in Hearthstone-like games as (a) **card-text encoders** for generalisation, and (b) **research or engineering agents**. Zero-shot LLM play is far below RL or search agents, partly because of real-time limits and the long multi-action turn.
- A Hearthstone LLM benchmark would need a simulator with a modern card pool. Existing open simulators are outdated (Q1 gaps), which is a probable reason none exists.

### Gaps
- AgentBench (Liu et al., ICLR 2024, arXiv:2308.03688) has a "Digital Card Game" environment. The abstract page opened does not describe it ([arXiv](https://arxiv.org/abs/2308.03688)). Whether it is Hearthstone-based is UNVERIFIED (my recollection is that it is a different game; not confirmed).
- UNVERIFIED (search listings only):
  - "TCG-Bench" (a two-player trading-card-game LLM benchmark, possibly EACL 2026 Findings; the PDF link returned 404)
  - CATArena (arXiv:2510.26852)
  - UrzaGPT (MTG drafting, arXiv:2508.08382)
  - "DeepBattler" (an LLM Battlegrounds advisor, mentioned in Ma & Wang)

## Q5. Hidden information, opponent modelling and win-rate prediction (隐藏信息、对手建模、胜率预测)

### Takeaway
- **Opponent-deck prediction is easy:** players follow archetypes. Bursztein's 2014 bigram model predicted upcoming opponent cards with high accuracy, and Blizzard called it "game breaking."
- **State-value and deck win-rate prediction** were posed as public data-mining challenges (AAIA'17: game-state win probability, AUC; AAIA'18: deck vs bot win rates, RMSE). Small, well-engineered ensembles won.
- The key lesson is **distribution shift.** Models trained on random-play states lost AUC on MCTS-play states, and the AAIA'18 leaderboard reshuffled on the final test.
- In play agents, hidden information is mostly handled by determinization with deck priors (Q1, Q7).

### Cited Findings
- **Bursztein (2016), "I am a legend: hacking Hearthstone using statistical learning methods," IEEE CIG 2016, DOI 10.1109/CIG.2016.7860416** (work first presented at DEF CON 22, 2014).
  - Data: 50,000 replays collected in May 2014 from game logs; 45K for training, 5K for testing — [paper PDF](https://elie.net/static/files/i-am-a-legend-hacking-hearthstone-using-statistical-learning-methods/i-am-a-legend-hacking-hearthstone-using-statistical-learning-methods-paper.pdf)
  - Method: machine-learned ranking over a bag of bigrams of opponent-played cards (an occurrence table). Trigrams performed worse — [paper PDF](https://elie.net/static/files/i-am-a-legend-hacking-hearthstone-using-statistical-learning-methods/i-am-a-legend-hacking-hearthstone-using-statistical-learning-methods-paper.pdf)
  - Output: top-10 future cards each turn. Accuracy peaks at 96.2% around turns 3–4 and falls to 47.5% on average by turn 10. The abstract claims "above 95%" — [paper PDF](https://elie.net/static/files/i-am-a-legend-hacking-hearthstone-using-statistical-learning-methods/i-am-a-legend-hacking-hearthstone-using-statistical-learning-methods-paper.pdf)
  - Blizzard called it "game breaking." Code and data were withheld at Blizzard's request — [paper PDF](https://elie.net/static/files/i-am-a-legend-hacking-hearthstone-using-statistical-learning-methods/i-am-a-legend-hacking-hearthstone-using-statistical-learning-methods-paper.pdf)
  - Świechowski et al. summarise it as predicting the opponent's next cards "in over 50% of cases" from 45,000 games — [arXiv:1808.04794](https://arxiv.org/abs/1808.04794)
- **Janusz, Tajmajer & Świechowski (2017), "Helping AI to Play Hearthstone: AAIA'17 Data Mining Challenge," FedCSIS 2017, pp. 121–125, arXiv:1708.00730.**
  - Ran March 23 – May 15, 2017 on Knowledge Pit — [arXiv](https://arxiv.org/abs/1708.00730)
  - Task: predict a game-state win probability, scored by AUC. Training: 3.25M states from about 65K random-agent games with 9 decks. Test: 750K states from more than 180K games with 27 decks — [arXiv](https://arxiv.org/abs/1708.00730)
  - Participation: 296 teams, 188 submitting, 4,067 submissions, 114 reports — [arXiv](https://arxiv.org/abs/1708.00730)
  - Top scores: 0.8019 (iwannabetheverybest, a CNN ensemble), 0.7992, 0.7990; baseline MLP 0.7846 — [arXiv](https://arxiv.org/abs/1708.00730)
  - Distribution shift: a network trained on random-play states fell from AUC ≈0.79 to ≈0.75 on MCTS-play states — [arXiv](https://arxiv.org/abs/1708.00730)
  - LSTM policy (K=10, 403-dim state, 91 actions) trained on MCTS data, 500 games each: 98.2% vs random, and 50.4% vs MCTS(1000) after retraining — [arXiv](https://arxiv.org/abs/1708.00730)
- **AAIA'18 challenge, as reported by Jakubik (2018), "A Neural Network Approach to Hearthstone Win Rate Prediction," FedCSIS 2018, pp. 185–188, DOI 10.15439/2018F365.**
  - Task: predict win rates of 200 test decks × 4 AI agents (800 targets) from 300,000 games among 400 training decks. Metric: RMSE — [PDF](https://annals-csis.org/proceedings/2018/drp/pdf/365.pdf)
  - Final top 5 — [PDF](https://annals-csis.org/proceedings/2018/drp/pdf/365.pdf)
    1. hieuvq 5.573
    2. amy 5.648
    3. jj (Jakubik) 5.668
    4. dymitrruta 5.696
    5. amorgun 5.847
  - The order of the leaderboard top 4 reversed on the final test (overfitting) — [PDF](https://annals-csis.org/proceedings/2018/drp/pdf/365.pdf)
  - Jakubik's method: a dual-task deck/card encoder using card attributes and bag-of-words card text (HearthstoneJSON), a maximum-likelihood win-rate network, and an ensemble of 4 nets — [PDF](https://annals-csis.org/proceedings/2018/drp/pdf/365.pdf)
- **Determinization with deck priors.**
  - Rubin (2026) samples opponent worlds from a NeteaseOPD-derived or uniform deck prior. Known decks raise the win rate to 60.4% (500 games) from about 51% — [arXiv:2609.06816](https://arxiv.org/abs/2609.06816)
  - ByteDance's "cheat" (seeing opponent deck cards) adds +5.5% — [arXiv:2303.05197](https://arxiv.org/abs/2303.05197)
  - Together these estimate the **value of hidden information** at roughly 5–10 points.

### Inferences
- Because decks are archetypal, **Bayesian deck inference** (a posterior over known archetypes given cards seen) is a natural plug-in for determinization samplers. The +5.5 and +9 point "cheat"/known-deck gains give an upper bound on what perfect inference could add.
- The AAIA results show win-probability models are **policy-dependent**. A value function should be trained on states from the policy that will use it, which is what Świechowski's iterative value training does.

### Gaps
- UNVERIFIED: the AAIA'18 winner's paper (Vu & Ruta, "Predicting win-rates of Hearthstone decks: Models and Features that Won AAIA'2018"; seen only in a listing; reportedly 2 logistic-regression models + 1 DL model).
- UNVERIFIED: Bursztein blog figures (66.3% / 44.1%) — the blog was not opened.
- No published explicit Bayesian/learned opponent-hand inference for Hearthstone was verified. "Information theory and player archetype choice in Hearthstone" (arXiv:2008.07663) was seen only in a listing.

## Q6. Deck building, metagame and card balance (组牌、环境与平衡)

### Takeaway
Deck building is usually framed as **black-box optimisation with simulation-based fitness**: an evolutionary algorithm (García-Sánchez et al., CIG 2016), MAP-Elites with sliding boundaries (Fontaine et al., GECCO 2019), or surrogate-assisted MAP-Elites (Zhang et al., GECCO 2022).

Balance is framed as **multi-objective search over card stat changes** to push pairwise deck win rates toward 50% (de Mesentier Silva et al., CoG 2019). The metagame is modelled as expected win rate under a deck-popularity distribution.

The universal limitation is **dependence on the playing agent** used for evaluation, which also dominates the compute cost.

### Cited Findings
- **Fontaine, Lee, Soros, de Mesentier Silva, Togelius & Hoover (2019), "Mapping Hearthstone Deck Spaces through MAP-Elites with Sliding Boundaries," GECCO 2019, pp. 161–169, arXiv:1904.10656.**
  - MESB uses behaviour descriptors average mana cost and mana-cost variance. Boundaries sit at percentile marks, remapped every 100 individuals; resolution grows from 2×2 to 20×20 — [arXiv](https://arxiv.org/abs/1904.10656)
  - Mutation: geometric k-card. Fitness: summed health difference over 200 games — [arXiv](https://arxiv.org/abs/1904.10656)
  - Setting: Basic + Classic sets; Hunter, Paladin and Warlock × aggro/control SabberStone heuristics; 10,000 evaluations per configuration on a 500-node CPU cluster — [arXiv](https://arxiv.org/abs/1904.10656)
  - Experiments: validation, elite adversaries, and nerf/buff balancing analysed with Apriori. Stated limitation: dependence on the SabberStone agent. Code: github.com/tehqin/EvoSabber — [arXiv](https://arxiv.org/abs/1904.10656)
- **Zhang, Fontaine, Hoover & Nikolaidis (2022), "Deep Surrogate Assisted MAP-Elites for Automated Hearthstone Deckbuilding," GECCO 2022, pp. 158–167, arXiv:2112.03534.**
  - Surrogate: an online-trained MLP on bag-of-cards input. Setting: Rogue, 180 cards. Measures: number of turns and hand size — [arXiv](https://arxiv.org/abs/2112.03534)
  - Evaluation: 200 games per evaluation vs 6 opponent decks. The player is a CMA-ME-trained neural network playing Miracle Rogue. 5 trials — [arXiv](https://arxiv.org/abs/2112.03534)
  - Results: DSA-ME QD-score 338.52 ±5.86 vs MAP-Elites 136.89 ±1.95; maximum win rate 98.4% vs 90.6%. Ancillary data did not help. Code: github.com/icaros-usc/EvoStone2 — [arXiv](https://arxiv.org/abs/2112.03534)
- **de Mesentier Silva, Canaan, Lee, Fontaine, Togelius & Hoover (2019), "Evolving the Hearthstone Meta," IEEE CoG 2019, arXiv:1907.01623.**
  - Representation: changes to card mana/attack/health in [−3, 3], a 180-gene chromosome for 3 decks — [arXiv](https://arxiv.org/abs/1907.01623)
  - GA with fitness = normalised distance of pairwise win rates from 50% (300 games per evaluation): best fitness 0.0062, but a change magnitude of 403 — [arXiv](https://arxiv.org/abs/1907.01623)
  - NSGA-II trades the two off, e.g. (0.008, 154) — [arXiv](https://arxiv.org/abs/1907.01623)
  - A 12-deck pairwise table from 10,000 games per pair. Metagame win rate is defined as W_i = Σ_j W_ij·P(j) — [arXiv](https://arxiv.org/abs/1907.01623)
  - Heuristics "win rate when drawn/played" correlate loosely with nerf impact; no significance claim — [arXiv](https://arxiv.org/abs/1907.01623)
- **García-Sánchez et al. — earlier deckbuilding work, described second-hand in their 2020 KBS paper.**
  - "Evolutionary deckbuilding in Hearthstone" (CIG 2016): Metastone, decks for 9 classes, fitness = wins vs a deck set with the default AI; the evolved decks beat human-made decks.
  - "Automated playtesting in CCGs using EAs" (KBS 153:133–146, 2018).
  - [arXiv:2410.19681](https://arxiv.org/abs/2410.19681)
  - Świechowski et al. note that this deckbuilding "strongly depends on the performance of the AI bots used for the evaluation" — [arXiv:1808.04794](https://arxiv.org/abs/1808.04794)
- **Joint deck + play optimisation (LOCM).** ByteRL trains construction and battle end-to-end in one network (Q7) — [arXiv:2303.04096](https://arxiv.org/abs/2303.04096)

### Inferences
- The field has moved from **deck optimisation for a fixed agent** (2016–2022) to **joint deck-and-policy learning** (ByteRL 2023). In Hearthstone proper, deck optimisation still uses fixed heuristic agents, so "best deck" claims are agent-relative.
- The metagame formula W_i = Σ_j W_ij·P(j) makes **Nash/replicator analysis over a matchup matrix** straightforward. Yet none of the verified Hearthstone papers computes a Nash equilibrium over decks; this is a gap a review can point out.

### Gaps
- UNVERIFIED:
  - Bhatt et al., "Exploring the Hearthstone deck space" (FDG 2018, cited second-hand)
  - Hoover et al., "The Many AI Challenges of Hearthstone" (KI 34:33–43, 2020; arXiv:1907.06562; listing only)
  - Q-DeckRec
  - Yang, Yeh & Chiang (SSCI 2021, GA deckbuilding for LOCM; cited in Haluška & Schmid 2024)
- No verified paper computes Nash equilibria or exploitability over Hearthstone deck matchup matrices.
- Complexity results are UNVERIFIED (listing only): "Perfect Information Hearthstone is PSPACE-hard" (arXiv:2305.12731) and "Boomsday Lab puzzles NP-hard" (arXiv:2010.08862).

## Q7. Legends of Code and Magic (LOCM): competitions, winning agents, RL for draft and battle, transfer to Hearthstone

### Takeaway
LOCM (Kowalski & Miernik, Univ. Wrocław) is a deliberately simplified, Hearthstone-like research CCG.
- **Versions:** v1.0 has a 30-turn arena draft; v1.2 has two lanes; v1.5 generates 120 random cards per match for deck construction.
- **Competitions:** CodinGame 2018, then CEC/COG 2019–2022.
- **Winners:** minimax and heuristic search (Coac, 2019–2020), MCTS with opponent-hand prediction (Chad, 2020), flat simulation (2021). From COG 2022, RL took over: ByteRL won (end-to-end construct+battle network, OSFP self-play), ahead of NetEase and Inspirai PPO agents.
- **After ByteRL:** academic work (2024–2026) focuses on exploiting and beating ByteRL cheaply, by behaviour cloning + PPO (Haluška & Schmid, AAMAS-ALA 2024) and by cloning + PIMC search (Rubin, arXiv Sept 2026; 51.35% [50.37, 52.33] over 10,000 pre-registered games).
- **Transfer:** ByteDance reused the ByteRL framework for Hearthstone (Q3).

### Cited Findings
- **Kowalski & Miernik (2023), "Summarizing Strategy Card Game AI Competition," IEEE CoG 2023, arXiv:2305.11814.**
  - Version history — [arXiv](https://arxiv.org/abs/2305.11814)
    - v1.0: 30-turn draft picking 1 of 3 cards (shared options), runes, single board.
    - v1.2: two lanes of 3.
    - v1.5: 120 random cards per match, build up to 30 (max 2 copies); Area ability; runes removed.
  - Competitions: CodinGame 2018 Sprint (742 participants) and Marathon (2,174 submissions), then CEC 2019, COG 2019, CEC 2020, COG 2020, COG 2021 (v1.2) and COG 2022 (v1.5); 22 unique agents in total — [arXiv](https://arxiv.org/abs/2305.11814)
  - Winners — [arXiv](https://arxiv.org/abs/2305.11814)
    - CEC19: Coac 94.22% (depth-3 minimax with alpha-beta, fixed card order in the draft)
    - COG19: Coac 89.88% (ProphetCoac 87.84%)
    - CEC20: Coac 86.07% (Chad 79.10%, ReinforcedGreediness 60.20%)
    - COG20: Chad 79.99% (Rust; harmony-search card weights; MCTS with opponent-hand prediction)
    - COG21: DrainPowerAggressive 78.72% (flat simulation)
    - COG22: ByteRL 84.41%, NeteaseOPD 75.00% (two PPO networks), Inspirai 67.57% (PPO battle network with attention heads)
  - Protocol: 10 games per sampled deck with the same seed, sides mirrored; 256 MB memory cap; standard battle-turn time doubled relative to CodinGame — [arXiv](https://arxiv.org/abs/2305.11814)
  - Lesson: hard-coded drafts dominated v1.0/1.2, which motivated v1.5. The same thing happened with offline-prepared decks in the Hearthstone AI Competition — [arXiv](https://arxiv.org/abs/2305.11814)
  - Status: the competition is closed; the online leaderboard remains; code at github.com/acatai/Strategy-Card-Game-AI-Competition — [arXiv](https://arxiv.org/abs/2305.11814)
- **Xi, Zhang, Xiao, Huang, Deng, Liang, Chen & Sun (ByteDance) (2023), "Mastering Strategy Card Game (Legends of Code and Magic) via End-to-End Policy and Optimistic Smooth Fictitious Play," arXiv:2303.04096.**
  - Architecture: one network covers the construct (CB) and battle (BT) stages, with shared card embeddings, an LSTM and a single value head. Reward ±1; trained with V-trace + UPGO. Observation and action design borrowed from gym-locm — [arXiv](https://arxiv.org/abs/2303.04096)
  - OSFP adds an optimistic term for last-iterate convergence. Opponent sampling uses p=0.6 self-play; a snapshot joins the history once it wins more than 70% — [arXiv](https://arxiv.org/abs/2303.04096)
  - Results: won both COG 2022 tracks (v1.5 84.41%; bonus v1.2 94.56%). Head-to-head over 2,500 games: 0.63 vs NeteaseOPD and 0.709 vs Inspirai — [arXiv](https://arxiv.org/abs/2303.04096)
  - Compute: 1 unit = 1 V100 + 600 CPU cores — [arXiv](https://arxiv.org/abs/2303.04096)
    - v1.5 model: 24 units for about 72 h, at roughly 500K fps.
    - v1.2 model: 1 unit for 3 days, then 8 units for 6 days.
  - Ablations — [arXiv](https://arxiv.org/abs/2303.04096)
    - E2E vs alternating training: 81% vs DrainPower (v1.2) and 65.5% vs Evo-AT (v1.5).
    - ISMCTS, even with the true world state, did not help at equal wall-clock time.
- **Haluška & Schmid (2024), "Learning to Beat ByteRL: Exploitability of Collectible Card Game Agents," ALA workshop @ AAMAS 2024, arXiv:2404.16689 (Charles University / EquiLibre).**
  - Scope: battle phase only; ByteRL drafts the decks — [arXiv](https://arxiv.org/abs/2404.16689)
  - Behaviour cloning on 125K ByteRL self-play matches (about 3.5M state-action pairs): the best clone won 42.4% vs ByteRL over 1,000 games — [arXiv](https://arxiv.org/abs/2404.16689)
  - PPO fine-tuning (RLlib, 5 seeds, 95% CIs) as a best response to ByteRL. Win rate by training deck-pool size — [arXiv](https://arxiv.org/abs/2404.16689)
    - 32 decks 0.904; 64 0.822; 128 0.803; 256 0.801; 512 0.734; 1024 0.542
    - without BC pretraining: from 0.812 down to 0.418
  - Conclusion: ByteRL is highly exploitable on narrow deck distributions, and the exploit weakens as the deck distribution widens — [arXiv](https://arxiv.org/abs/2404.16689)
- **Rubin (2026), "Unsound Search with Policy and Value Networks in Legends of Code and Magic," arXiv:2609.06816, Sept 2026 (Georgia Tech; preprint).**
  - Engine: a Rust LOCM engine, 443× faster than gym-locm — [arXiv](https://arxiv.org/abs/2609.06816)
  - Networks: feed-forward policy/value networks from behaviour cloning of NeteaseOPD self-play (126K games) — [arXiv](https://arxiv.org/abs/2609.06816)
  - Search: PIMC with beam search over the agent's own turn plans (beam 24). It samples W worlds (up to 384) from a deck prior, rolls out one opponent reply, scores with the value head, and keeps within a 185 ms budget — [arXiv](https://arxiv.org/abs/2609.06816)
  - Results under the official referee — [arXiv](https://arxiv.org/abs/2609.06816)
    - 10,000 pre-registered games vs ByteRL: 51.35% [50.37, 52.33] (Wilson 95%).
    - With the opponent's deck known: 60.4% (500 games).
    - Without search: 26.8%, so search adds 24.6 points.
    - Worlds saturate near W=32.
  - Long et al.'s measures (leaf correlation, bias, disambiguation) favour PIMC in LOCM — [arXiv](https://arxiv.org/abs/2609.06816)
  - Exploitability: a PPO exploiter reached 90.1% (converged; 97.0% peak) vs ByteRL, but 61.9% vs the W=16 search agent and 69.3% vs W=64 (one exploit run per defense) — [arXiv](https://arxiv.org/abs/2609.06816)
  - Limitations: about 0.9 GB of memory against the 256 MB competition cap, a GPU, and battle phase only — [arXiv](https://arxiv.org/abs/2609.06816)

### Inferences
- **What transfers to Hearthstone:**
  - joint construct+battle learning, demonstrated by ByteDance's direct reuse of the ByteRL framework (Q3);
  - PIMC/determinization over a learned policy/value, whose suitability measures Rubin shows favourable in this genre;
  - exploitability as an evaluation metric, beyond average win rate.
- **What may not transfer:** LOCM has no card-text-driven random effects, a small card-mechanic vocabulary and strict millisecond budgets. Hearthstone's long multi-action turns and discover/random effects make PIMC worlds costlier and add chance nodes. CNB-style bucketing (Q1) would be needed.
- Evaluation practice in LOCM since 2024 (pre-registered 10K games, Wilson CIs, exploiters) is **more rigorous than any Hearthstone study**. A Chinese review could recommend it as the standard.

### Gaps
- Not opened, so UNVERIFIED:
  - Miernik & Kowalski, "Evolving Evaluation Functions for Collectible Card Game AI" (ICAART 2022, arXiv:2105.01115)
  - Kowalski & Miernik CEC 2020 active-genes paper (arXiv:2001.01326)
  - Vieira et al. gym-locm and RL draft papers (cited in Haluška & Schmid)
  - Cao et al. AIAI 2025 (LOCM bots)
- Draft-phase-specific RL results (Vieira et al.) were not verified in their own papers.

## Q8. Hearthstone Battlegrounds AI (酒馆战棋)

### Takeaway
Before 2026, Battlegrounds AI was limited to combat simulators (Firestone, Bob's Buddy), a hero-less simulator and a small MCTS assistant on a simplified simulator (Zolboot et al., 2022).

Ma & Wang (Oct 2026, preprint) report the first strong full-game agent, using an unusual method. LLM "research agents" ran about 10,000 experiments in 20 days. They built a fast Rust engine with all 978 game objects of patch 36.6.3 and trained an 18M-parameter entity-transformer with PPO against reality-calibrated opponent libraries. On the live ladder, with a human executing its moves, it placed 1.60 on average over its last 20 games (80% firsts).

### Cited Findings
- **Ma & Wang (2026), "Build, Don't Play: Self-Improving LLM Research Agents Develop a Hearthstone Battlegrounds AI That Rivals Top Players," arXiv:2610.33845, 24 Oct 2026 (Nanjing Univ. / Shanghai AI Lab; preprint).**
  - Pipeline (AutoTavern): 6 LLM research agents with 5 verification gates; about 10,000 experiments in 20 days; 418 human messages — [arXiv](https://arxiv.org/abs/2610.33845)
  - Engine (TavernGym): Rust, all 978 objects of patch 36.6.3, 190–280 eight-player games/s per core, 245 masked actions — [arXiv](https://arxiv.org/abs/2610.33845)
  - Agent (TavernAgent): an 18M-parameter entity transformer (d=384, 8 layers) — [arXiv](https://arxiv.org/abs/2610.33845)
    - trained with PPO against reality-calibrated opponent libraries (not self-play), with a KL anchor; 23 versions
    - first-place rate on the internal exam rose from 1.9% to 41.5% (24,576 games per point; 8-player lobbies)
  - Live ladder — [arXiv](https://arxiv.org/abs/2610.33845)
    - 392 games on the authors' own account, a human pressing the keys the AI named.
    - Rating rose from 6,000 to about 15,000.
    - Last 20 games: average placement 1.60 with 80% firsts, vs 2.34 and 59% for top-10 humans (comparison as reported).
  - Ethics and ToS: the paper says games were human-executed through official plug-in hotkeys. Live-ladder use may still raise ToS questions; this note is my flag, not the paper's — [arXiv](https://arxiv.org/abs/2610.33845)
  - Leakage lesson: a search over copied game states leaked RNG state. An apparent +23.6-point gain shrank to −0.65 ±1.14 once fixed — [arXiv](https://arxiv.org/abs/2610.33845)
  - Prior Battlegrounds work it lists — [arXiv](https://arxiv.org/abs/2610.33845)
    - Zolboot et al. 2022 (CATA, EPiC vol. 82, pp. 131–140; MCTS assistant on a simplified simulator)
    - BGSimulator (no heroes)
    - Firestone and Bob's Buddy (combat only)
    - DeepBattler (an LLM advisor)
  - Release: TavernGym and TavernBench are promised at github.com/MCG-NJU/AutoTavern (stated as future release) — [arXiv](https://arxiv.org/abs/2610.33845)

### Inferences
- Battlegrounds is a multi-player (8), economy-plus-auto-battle game. Its search difficulty is in the recruitment phase, and combat is cheap to simulate exactly. This makes it more amenable to RL with fast engines than constructed Hearthstone.
- The RNG-leak finding is a general warning for Hearthstone search research: any "copy the game state and search" method must re-seed hidden RNG. The same issue applies to determinized MCTS on SabberStone-style engines, though this is not tested in the cited works.
- The human-in-the-loop ladder protocol (n=392; headline on the last 20 games) is weak evidence of "rivalling top players." Placement has high variance, and the last-20 window is selective.

### Gaps
- Zolboot et al. 2022 was not opened (cited via Ma & Wang). No other peer-reviewed Battlegrounds agent was verified.
- Independent replication of Ma & Wang, and the release status of AutoTavern, are unknown as of 2026-12-07.
