# AI for Magic: The Gathering, Yu-Gi-Oh! and other TCGs (Pokémon TCG, Shadowverse, Gwent, Eternal, LoR, Marvel Snap) — state as of Dec 2026

Scope note (for the report writer): every bullet below was taken from a page I opened in this session unless it is explicitly tagged **[UNVERIFIED]**. Dates are arXiv v1 / publication dates as shown on the opened page. "Inferences" are mine, not the sources'. Hearthstone and Legends of Code and Magic (LOCM) are covered only where they are needed as context (other researchers cover them).

---

## Q1. MTG — Monte Carlo search: Ward & Cowling 2009; Cowling, Ward & Powley 2012 (ensemble determinization)

### Takeaway
The classic MTG search line (Bradford/York group) worked on a heavily simplified MTG (lands + vanilla creatures only, one colour) and showed that determinized MCTS with *many shallow trees* (ensemble determinization, ≈40 determinizations × 250 rollouts) plus a binary decomposition of subset choices reaches parity (~50%) with a hand-tuned expert-rules player at ≈0.2 s/move — but it never played full-rules MTG, and no learned evaluation was used.

### Cited Findings
**Ward & Cowling 2009**
- Citation: Colin D. Ward, Peter I. Cowling, "Monte Carlo search applied to card selection in Magic: The Gathering", Proc. 5th IEEE Symposium on Computational Intelligence and Games (CIG 2009), Milan, pp. 9–16, DOI 10.1109/CIG.2009.5286501 — [bibtex.github.io record](https://bibtex.github.io/CIG-2009-WardC.html); [BibBase record](https://bibbase.org/network/publication/ward-cowling-montecarlosearchappliedtocardselectioninmagicthegathering-2009).
- **[UNVERIFIED – abstract seen only as search-engine snippet; IEEE Xplore page did not render, full text not accessed]**: abstract says they "create a range of players based on stochastic, rule-based and Monte Carlo approaches", compare Monte Carlo search with and without a rule-based rollout generator, and conclude "Monte Carlo search is a promising avenue for generating a strong AI player". No numbers verified.

**Cowling, Ward & Powley 2012 (IEEE TCIAIG)**
- Citation: P. I. Cowling, C. D. Ward, E. J. Powley, "Ensemble Determinization in Monte Carlo Tree Search for the Imperfect Information Card Game Magic: The Gathering", IEEE Trans. Computational Intelligence and AI in Games 4(4):241–257, 2012, DOI 10.1109/TCIAIG.2012.2204883 — [White Rose eprint (accepted MS)](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf); volume/pages confirmed in the reference list of [Vieira et al. 2024](https://arxiv.org/abs/2410.06299).
- Problem setting / simplification: "we have chosen to retain the basic structure and turn order mechanics of the game but to focus on creature combat … By restricting the test environment to only land (resource) cards and creature (spell) cards we simplify encoding of the rules"; decks contain "only creatures and land resource cards of a single colour" — [eprint PDF](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf).
- Decisions modelled: which creatures attack, how to block (any subset of defenders on each attacker), and which subset of hand cards to play (main phase) — high branching from subset choices — [eprint PDF](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf).
- Hidden information & randomness: determinization ("all hidden and random information is assumed known to all players"); the paper acknowledges Frank & Basin's strategy-fusion / non-locality problems of determinization — [eprint PDF](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf).
- Algorithm: UCT/MCTS on many independently determinized trees whose root statistics are summed ("ensemble UCT"/root parallelisation + determinization); move = most-visited over all trees. Enhancements tested: Binary Trees (BT: decompose a subset choice into a sequence of yes/no decisions, ordered by descending mana cost), dominated-Move Pruning (MP), Negative reward for Loss (NL), "Interesting" determinizations at root/leaf (IR/IL), plus a baseline that searches "All Possible Deals" (AP) with explicit chance nodes — [eprint PDF](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf).
- Rollout policies: "expert rules" heuristic player vs a randomised "reduced rules" player; reduced-rules rollouts "significantly outperform expert rules rollouts (by around 10% in most cases)" — [eprint PDF](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf).
- Compute: budget 10,000 simulations per decision (also 100,000 tested); target ≈1 CPU-s/decision; C#/.NET on Intel Xeon X5460, 4 GB RAM; 0.62 s (1 tree) → 1.12 s (50 trees) per move; IL took 9.81 s, BA 0.75 s per move — [eprint PDF](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf).
- Variance control: 50 (later 100) fixed "unbiased" deck orderings, each played with seats swapped (Bridge-style duplicate) — [eprint PDF](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf).
- Results: expert-rules player beat reduced-rules player in 63.7% of 10,000 games, 95% CI ±0.94% — [eprint PDF](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf).
- Results: All-Possible-Deals MCTS (chance nodes in tree) won only 23% vs expert-rules and 38% vs reduced-rules (10 × 100 games) — [eprint PDF](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf).
- Results (Table II, 10k sims total, reduced-rules rollouts, vs expert rules): 1 tree 32%, 40 trees 47%, 100 trees 43%, 1000 trees 26%; best range 20–100 determinizations with 100–500 sims each → chose 40 × 250; with 100k sims the best sims-per-determinization was again 100–1000, i.e. extra budget is better spent on more determinizations — [eprint PDF](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf).
- Results (Table V, vs expert-rules player, averaged over 100 trials): (BT,MP,NL) 50.5% at 0.17 s/move; (BT,MP) 50.5% at 0.20 s; no enhancements 43.9% at 0.79 s; multiway ANOVA: BT, MP and IR significant at the 99% level; non-transitive pairwise results among enhancements (BT beats IR, IR beats MP, MP beats BT) — [eprint PDF](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf).
- Human test: the expert-rules player (not MCTS) won 48/114 games (42.1%) against 7 human players (6 self-rated strong); 46.6% going first, 37.5% going second — [eprint PDF](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf).
- Commercial baseline reported there: the 2009 Xbox Live Arcade *Duels of the Planeswalkers* AI "appears to use a depth-limited decision tree with static evaluation of the game state at leaf nodes" (citing Buckland 2009) and was regarded as not challenging an average player (citing Mowshowitz 2009) — [eprint PDF](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf).
- Code: no code release mentioned in the paper — [eprint PDF](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf).

### Inferences
- The "binary tree" trick (turning a subset-selection action into a chain of yes/no decisions) is the direct ancestor of today's autoregressive/pointer action heads in CCG RL agents (e.g., ygo-agent's per-option scoring, manabot's positional action index, MTG-Causal-RL's masked categories): all decompose combinatorial actions into a sequence of small choices.
- "More, shallower determinizations beat fewer, deeper ones" is an early empirical statement of the information-set sampling trade-off later formalised in ISMCTS (the same group's work, cited in the paper as [60]).
- Because evaluation was only against rule-based bots in a creature-only variant, the 2012 results say nothing about stack/instant-speed interaction, which is the hardest part of real MTG.

### Gaps
- Full text and numbers of Ward & Cowling 2009 could not be opened (IEEE Xplore did not render; no open preprint found).
- No MCTS player was evaluated against humans in the 2012 paper (only the expert-rules bot was).

---

## Q2. MTG — Forge AI, MTG Arena AI and other commercial/open engines

### Takeaway
Forge (open-source, Java) uses hand-written heuristics, not search or learning; its own wiki says it is strong with aggro/midrange and weak with control/combo. Wizards has published essentially nothing technical about MTG Arena's in-game AI ("Sparky") or its draft bots; academic papers only note that Arena bots appeared heuristic (2020). XMage is the engine used by the 2025–26 LLM benchmark mage-bench.

### Cited Findings
- Forge: "It uses basic rules and can be easy to overcome knowing its weaknesses"; the AI is not trained; "The logic is mostly based on heuristics and split between effect APIs and all other ingame decisions"; hard-coded per-card logic exists but is discouraged except for iconic cards — [Forge wiki: AI](https://github.com/Card-Forge/forge/wiki/ai).
- Forge strength by archetype per its own wiki: strongest with aggro and midrange, "Poor to Ok" with control, "Pretty bad" with most combo decks — [Forge wiki: AI](https://github.com/Card-Forge/forge/wiki/ai).
- Forge has a headless `sim` mode (AI vs AI) and a `-c` clock (default 120 s per match before a draw), notes games "can lag and become almost unbearably long when the AI has a lot to think about", and explicitly invites "If you want to train a model for the AI, please do." — [Forge wiki: AI](https://github.com/Card-Forge/forge/wiki/ai).
- MTG Arena draft bots (2020): Ward et al. write that Arena's drafting bots "seem to rely on simple heuristics that draft predictably and can result in negative gameplay experiences" (citing two 2019 strategy articles on exploiting Arena bots) — [Ward et al., arXiv 2009.00655](https://arxiv.org/abs/2009.00655).
- *Duels of the Planeswalkers* (2009) AI: depth-limited decision tree + static leaf evaluation (as reported by Cowling et al. 2012) — [eprint PDF](https://eprints.whiterose.ac.uk/75050/1/EnsDetMagic.pdf).
- XMage is used as the full rules engine for mage-bench (LLM benchmark; see Q5) — [mage-bench About](https://mage-bench.pages.dev/docs/about).

### Inferences
- The absence of any official technical write-up on MTG Arena's gameplay AI means a literature review can only describe it as "proprietary, undocumented"; player reports (weak bot "Sparky" with simple precon decks) are not citable as technical sources.
- Forge's `sim` mode and open card scripts make it the natural candidate for an RL environment, yet (as of Dec 2026) the RL projects I found built their own engines instead (MTG-Causal-RL Gymnasium env; manabot's Rust `managym`), presumably for speed and a clean action interface.

### Gaps
- No official Wizards documentation found on how MTG Arena's Sparky or Quick Draft bots work. A Draftsim page claims current Quick Draft bots are "better trained by WotC" **[UNVERIFIED – seen only as a search snippet; not opened]**.
- Forge source-level AI classes (e.g., `AiPlayDecision`, `AiController`) were not inspected; the wiki is the only description used.

---

## Q3. MTG — Drafting AI (Ward et al. 2020/21 → CPR 2021 → generalised representations 2024 → LLM drafting 2025 → day-zero/outcome models 2026)

### Takeaway
MTG draft research is mostly *behaviour cloning of human picks* (top-1 pick-agreement), driven by public data from Draftsim (M19, 2018) and especially 17Lands (MTG Arena logs, CC BY 4.0). Accuracy rose from 48.7% (NNetBot, 2020) to ~84% on the Draftsim M19 set (Siamese CPR, 2021) and ~63–71% on 17Lands sets; 2024–26 work targets *unseen cards/sets* (text/feature embeddings; 55% on an unseen set in 2024, 50.8–60.4% zero-shot in 2026) and *outcome* (deck win-rate) prediction rather than imitation. LLMs fine-tuned with LoRA reach 66.2% vs 68% for domain models.

### Cited Findings
**Ward, Mills, Brooks, Khakhalin, Troha — "AI solutions for drafting in Magic: the Gathering" (arXiv 2020-09; IEEE CoG 2021)**
- Citation & venue: arXiv 2009.00655 (v3 4 Apr 2021); published IEEE CoG 2021, DOI 10.1109/COG52621.2021.9619100 — [arXiv](https://arxiv.org/abs/2009.00655); venue/DOI per [Vieira et al. 2024 refs](https://arxiv.org/abs/2410.06299).
- Data: 107,949 human M19 drafts from Draftsim (8-player drafts vs 7 heuristic bots), 80/20 split (86,359 / 21,590 drafts); 265 cards; dataset released CC BY 4.0; code at github.com/khakhalin/MTG — [arXiv 2009.00655](https://arxiv.org/abs/2009.00655).
- Problem framing: drafting as classification ("predict the card the human picked"); deck quality is explicitly not evaluated; full draft = 45 picks, 315 cards seen; ~10^700 starting conditions, ~10^40 deck-building trajectories for a 250-card set — [arXiv 2009.00655](https://arxiv.org/abs/2009.00655).
- Agents and top-1 accuracy on test drafts: RandomBot 22.15%, RaredraftBot 30.53%, DraftsimBot (expert ratings + colour-commitment heuristic) 44.54%, BayesBot (pairwise Naive-Bayes co-pick statistics) 43.35%, NNetBot 48.67%; all differences significant (Tukey p < 2e-16) — [arXiv 2009.00655](https://arxiv.org/abs/2009.00655).
- NNetBot representation: input = count vector of the current collection (no pack input); 3 dense layers (LeakyReLU, BN, dropout 0.5); softmax over all 265 set cards, then masked by the pack ("pick = argmax(ŷ ⊙ x_pack)"); 20 epochs, cross-entropy — [arXiv 2009.00655](https://arxiv.org/abs/2009.00655).
- Limitations stated: simulated (Draftsim) not competitive drafts; single set; no deck building/gameplay loop; no signalling or hate-drafting modelled — [arXiv 2009.00655](https://arxiv.org/abs/2009.00655).

**Bertram, Fürnkranz, Müller — Contextual Preference Ranking (CPR), IEEE CoG 2021**
- Citation: "Predicting Human Card Selection in Magic: The Gathering with Contextual Preference Ranking", arXiv 2105.11864 (v1 25 May 2021), 3rd IEEE CoG 2021 — [arXiv](https://arxiv.org/abs/2105.11864).
- Method: Siamese network with triplet loss (anchor = embedding of already-picked cards, positive = picked card, negative = other pack card), 265-dim one-hot/count input, 256-dim tanh embedding; pick = card closest to the deck embedding — [arXiv HTML v2](https://arxiv.org/html/2105.11864v2).
- Results on the same Draftsim M19 data: SiameseBot (D=256) 83.78% top-1 vs NNetBot 48.67%; accuracy roughly flat across a pack (baselines are U-shaped); code at github.com/Tibert97/… — [arXiv HTML v2](https://arxiv.org/html/2105.11864v2).

**Bertram, Fürnkranz, Müller — "Learning With Generalised Card Representations for MTG" (arXiv 2024-07-08; IEEE CoG 2024)**
- Citation: arXiv 2407.05879; IEEE CoG 2024 (pp. 1–8 per citing paper) — [arXiv](https://arxiv.org/abs/2407.05879); venue per [Rigaux & Kashima 2026 refs](https://arxiv.org/abs/2607.04782).
- Data: ≈100 million picks: Draftsim M19 + 13 17Lands sets (STX … LTR, 2021–2023) — [arXiv 2407.05879](https://arxiv.org/abs/2407.05879).
- Representation: cards encoded by numeric/categorical features + sentence-transformer embedding of rules text, + 1024-dim autoencoded card image, + 16 17Lands meta statistics; a deck is a 45×n array (45 = max deck size, n = card-representation size; unpicked slots zero) rather than a sum, so individual cards stay recoverable — [arXiv 2407.05879](https://arxiv.org/abs/2407.05879).
- Results: trained on NEO only, all representations ≈66–68% on NEO, but on unseen sets random-vector 23.79% vs Features+Meta+Image 42.87%; trained on all sets except BRO: 55.44% top-1 on the completely unseen BRO set; fine-tuning on BRO → 62.27% (faster convergence than random init, same peak) — [arXiv 2407.05879](https://arxiv.org/abs/2407.05879).

**Bertram — UrzaGPT (arXiv 2025-08-11)**
- Citation: Timo Bertram, "UrzaGPT: LoRA-Tuned Large Language Models for Card Selection in Collectible Card Games", arXiv 2508.08382 — [arXiv](https://arxiv.org/abs/2508.08382).
- Setting: drafting as a pure language task on 17Lands logs; zero-shot GPT-4o 43% pick agreement; untuned 7–8B models (Llama-3-8B, Mistral-7B) essentially unable to draft (illegal outputs); LoRA-tuned small model 66.2% after 10,000 steps vs 68% for the domain-specific model; trained on 3× A100, ~6 h per model; LoRA rank ablation shows diminishing returns at r=16 — [arXiv 2508.08382](https://arxiv.org/abs/2508.08382).

**Rigaux & Kashima — DraftEncoder: predicting drafted deck strength (arXiv 2026-07-06; ©2026 IEEE)**
- Citation: Tomas Rigaux, Hisashi Kashima (Kyoto Univ.), "Predicting Drafted Deck Strength for 'Magic: the Gathering'", arXiv 2607.04782; code github.com/akulen/MtGDraftEncoder — [arXiv](https://arxiv.org/abs/2607.04782).
- Task: predict deck win-rate from a (partial) draft sequence instead of imitating picks; 17Lands data, 12 expansions (MOM…EOE), 77k–149k drafts each; outcome is censored (runs end at 7 wins or 3 losses) and modelled with a matching negative log-likelihood — [arXiv 2607.04782](https://arxiv.org/abs/2607.04782).
- Architecture: card oracle text → EmbeddingGemma (768-d) (+ optional 17Lands meta stats), FiLM-conditioned on player rank, a stack of set-level transformer layers producing "set-contextualised" card embeddings, then a stack of draft-transformer layers with RoPE over pack/pick tokens — [arXiv 2607.04782](https://arxiv.org/abs/2607.04782).
- Results: Spearman ρ nearly 2× linear baselines, near an estimated noise ceiling ≈0.23; on held-out FDN: DraftEncoder+Meta 0.1529 ± 0.0262, after 4 days of FDN fine-tuning 0.1809 ± 0.0381 (3 seeds); trained on 4× RTX A5000, ~1 h/seed — [arXiv 2607.04782](https://arxiv.org/abs/2607.04782).

**Brian Ward — DraftFM: day-zero drafting foundation model (arXiv 2026-08-20)**
- Citation: Brian Ward (independent), "DraftFM: A Foundation Model for Day-Zero Drafting in Magic: The Gathering", arXiv 2608.19568; code/protocol at github.com/brianward92/draftfm (tag draftfm-v1.0) — [arXiv](https://arxiv.org/abs/2608.19568).
- Representation: each card = frozen 775-dim function of its public record (structured features + fixed text embedding); "no card identities, set identities, or usage statistics anywhere in the model"; discrete-choice scoring of exactly the cards in the pack, conditioned on pool and draft state — [arXiv 2608.19568](https://arxiv.org/abs/2608.19568).
- Scale/results: 1.6M-parameter network, 149M human picks from 29 expansions; zero-shot top-1 on three entirely held-out expansions 50.8%, 60.4%, 56.7% (chance at first pick ≈7%); a sealed ranking for the then-unreleased *The Hobbit* set was published ~36 h before Arena release; its agreement with six expert reviewers ≈ the reviewers' agreement with each other; selected run trained in 2 h 42 min — [arXiv 2608.19568](https://arxiv.org/abs/2608.19568).
- Context it reports: within-set deployed models — Brooks (2024) per-set MLPs ≈70% and Czerner's "puder" transformer 71% — are not comparable to zero-shot numbers — [arXiv 2608.19568](https://arxiv.org/abs/2608.19568).

**Other drafting items**
- statistical-drafting (danieljbrooks): per-set models trained on 17Lands data from 20+ sets, <20 min training per dataset, backend of statisticaldrafting.com, MIT licence; README gives no accuracy figure — [GitHub](https://github.com/danieljbrooks/statistical-drafting).
- Ryan Saxe's MagicDraftBot: k-means archetype clustering + learned per-archetype pick orders + decaying "stay open" bias; data/model withheld "due to NDA" — [GitHub](https://github.com/RyanSaxe/MagicDraftBot).
- 17Lands as a causal-inference case study (not an agent): Ramos et al., "Embarrassingly Causal: Causal Use of Associational Data in MTG Drafts", arXiv 2604.18314 (2026-04-20), stat.ME — [arXiv](https://arxiv.org/abs/2604.18314).

### Inferences
- Numbers across datasets are not comparable: Draftsim M19 (2018, users drafting vs deterministic heuristic bots) yields 84–86% top-1 for CPR-type models, while 17Lands sets yield ~63–71% (Bertram 2024 Fig. 5 shows M19 86.31% vs other sets 55–67%). A review table should separate (a) dataset, (b) seen vs unseen set, (c) metric (pick agreement vs win-rate correlation).
- Field trajectory: one-hot per-set imitation (2020–21) → content-based card encoders that generalise to new cards (2024) → LLM/text-embedding encoders and day-zero transfer (2025–26) → outcome-driven objectives (2026). This mirrors Hearthstone/LoR's "new expansion every few months" problem.
- None of these works closes the loop with gameplay simulation (all authors list it as future work), so "draft strength" is still measured by human imitation or by noisy 17Lands win-rate labels.

### Gaps
- No peer-reviewed paper on MTG Arena's own draft bots.
- Exact top-1 figures for Brooks (2024) and Czerner (2025) are second-hand (quoted by DraftFM); their own pages were not opened (statistical-drafting README gives no figure).

---

## Q4. MTG — RL / self-play agents for full games (2020–2026)

### Takeaway
There is still no peer-reviewed, full-rules, full-card-pool MTG RL agent. The 2026 state of the art consists of (a) an academic benchmark with a 56-card custom engine and masked PPO baselines (MTG-Causal-RL, UWA, May 2026) and (b) an open-source self-play project with its own Rust engine (manabot, Oct–Dec 2026) that reports beating its own heuristic bots. Both restrict the card pool heavily.

### Cited Findings
**da Costa Cunha, Liu, French, Mian — MTG-Causal-RL (arXiv 2026-05-07)**
- Citation: "Causal Reinforcement Learning for Complex Card Games: A Magic The Gathering Benchmark", arXiv 2605.06066 (cs.LG), Univ. of Western Australia; code "released openly" at an anonymous.4open.science link (double-blind) — [arXiv](https://arxiv.org/abs/2605.06066).
- Environment: Gymnasium env, 56 unique Standard-2025 cards, 5 archetypes (Mono-Red Aggro, Azorius Control, Dimir Midrange, Domain Ramp, Boros Convoke), 60-card decks, user-selectable turn cap, deterministic given seed — [arXiv 2605.06066](https://arxiv.org/abs/2605.06066).
- State/action encoding: partial observation as a flat 3,077-dim vector "over visible hand, battlefield, graveyard, life, phase, and mana state"; 478 masked discrete actions in 16 categories; typically 2–15 legal actions, 10–20 agent decisions per turn — [arXiv 2605.06066](https://arxiv.org/abs/2605.06066).
- Training signal: sparse terminal, potential-based shaped (over causal variables), or dense reward; hand-specified Structural Causal Model over strategic variables (e.g., BoardPress, CardAdv, LifeBuffer → WinProb) — [arXiv 2605.06066](https://arxiv.org/abs/2605.06066).
- Algorithms: random, per-archetype heuristic, masked PPO (Stable-Baselines3), causal-world-model PPO, CGFA-PPO (per-factor critic heads indexed by SCM parents of WinProb + intervention-calibration loss) — [arXiv 2605.06066](https://arxiv.org/abs/2605.06066).
- Evaluation protocol vs what was actually run: full protocol ≥10^6 env steps per opponent, 7 paired seeds, 300 eval episodes; but headline tables use only 2 paired seeds and 30 episodes per opponent ("exploratory diagnostics rather than confirmatory claims") — [arXiv 2605.06066](https://arxiv.org/abs/2605.06066).
- Results (win rate vs in-distribution opponent pool, 95% bootstrap CI): Mono-Red PPO 67.8% [48.9, 84.4] vs CGFA-PPO 70.6% [48.3, 89.4]; Azorius 20.6% vs 25.6%; Boros 57.2% vs 53.3%; Dimir 52.2% vs 50.0%; Domain Ramp 20.6% vs 12.2% — i.e., no uniform gain; slow/reactive decks remain hard — [arXiv 2605.06066](https://arxiv.org/abs/2605.06066).
- Limitation stated: SCM is hand-designed, not learned — [arXiv 2605.06066](https://arxiv.org/abs/2605.06066).

**manabot (open-source, PyPI v0.2.0 2026-10-22 → v0.3.2 2026-12-05; not peer-reviewed)**
- Engine & encoding: custom deterministic Rust rules engine `managym` (PyO3); observations encoded as "v11 CSR tables"; variable-length legal-action list chosen by positional index, scored via "focus-object FiLM and a shared action head" — [PyPI manabot](https://pypi.org/project/manabot/).
- Algorithm & signal: two-seat self-play, terminal outcome only (no shaping), per-decision GAE advantages, "clipped damped policy gradient regularized toward … the behavior policy", categorical win/draw/loss value head — [PyPI manabot](https://pypi.org/project/manabot/).
- Scale & results: `tla-v1` LARGE ≈514k games / 95.5M learner transitions for $7.76 on a 2-slot Colab L4; 89.0% vs `native-v3` heuristic, 65.6% vs `native-v4`; `tla-v2` 50.55% ± 2.93 vs `native-v4`; multi-set run 64.4% vs `native-v4` on held-out FDN; "search and belief modules have not yet shown a matched-compute win over the raw policy"; MIT; github.com/loopflowstudio/manabot — [PyPI manabot](https://pypi.org/project/manabot/).

**Context**
- Ward et al. (2020) list deck building from a completed draft as the prerequisite "to close the loop and enable reinforcement learning through self-play" — [arXiv 2009.00655](https://arxiv.org/abs/2009.00655).
- Bertram et al. (2024) argue end-to-end RL of drafting+play "is not yet practical for unrestricted game environments" because successful Hearthstone/LOCM systems restricted the card pool — [arXiv 2407.05879](https://arxiv.org/abs/2407.05879).

### Inferences
- Common design pattern across 2026 MTG RL efforts: custom fast engine + small closed card pool + masked/pointer action heads + PPO-family updates + terminal reward; this is the same recipe as LOCM/Hearthstone RL (ByteRL etc.), and it inherits the same weakness — generalisation to new cards is untested.
- Evaluation is almost entirely vs in-house heuristics; there is no MTG analogue of the Hearthstone "beat a top human" claim, and no cross-project benchmark (an MTG-Causal-RL agent has never been played against Forge/XMage AIs).

### Gaps
- No paper found that trains an RL agent on Forge or XMage directly.
- Wizards has not published any RL/self-play work for MTG Arena.
- manabot's evaluation is self-reported on a PyPI page; GitHub repo not opened.

---

## Q5. MTG — LLM agents and benchmarks

### Takeaway
LLM work on MTG splits into (a) drafting (UrzaGPT 2025; DraftFM uses text embeddings), and (b) gameplay benchmarks that put LLMs inside a full rules engine via tool calls (mage-bench on XMage, 2025–26), whose author reports that "frontier models play pretty bad Magic". Generic "LLMs master card games" studies (e.g., Tsinghua 2025) do not include any TCG.

### Cited Findings
- mage-bench: a fork of XMage; LLMs "see the actual game state" and "choose legal actions" through structured tools; no strategy advice in prompts; metrics = per-format Elo, match results, and a "blunder analysis" that is "best-effort and currently pretty unreliable"; author's verdict: "frontier models play pretty bad Magic"; code github.com/GregorStocks/mage-bench; no date or model list on the About page — [mage-bench About](https://mage-bench.pages.dev/docs/about).
- UrzaGPT (drafting): GPT-4o zero-shot 43%; LoRA-tuned small models 66.2% vs 68% domain model; small untuned models produce illegal picks — [arXiv 2508.08382](https://arxiv.org/abs/2508.08382).
- MTG-Causal-RL's Gymnasium interface is advertised as also letting "LLM-based strategic agents plug in directly" (no LLM results reported) — [arXiv 2605.06066](https://arxiv.org/abs/2605.06066).
- Wang et al., "Can Large Language Models Master Complex Card Games?" (Tsinghua/Zhipu, arXiv 2509.01328, Sept 2025; NeurIPS 2025 per report): SFT of Qwen2.5/Llama3.1/GLM4 on teacher trajectories for 8 games — DouDizhu, Guandan, Riichi Mahjong, Uno, Gin Rummy, Leduc, Limit and No-Limit Hold'em; no MTG/Yu-Gi-Oh/Pokémon TCG — [alphaXiv/arXiv 2509.01328](https://arxiv.org/abs/2509.01328).

### Inferences
- The PTCG-Bench finding (Q9) that legal-action masking and context management change LLM ratings by more than the gap between adjacent backbones almost certainly applies to MTG harnesses too; mage-bench's "structured tools" design is the same mitigation.

### Gaps
- "MTG Bench" (by MTG Auto Deck; LLMs playing without an external rules engine) **[UNVERIFIED – only secondary/Spanish-language coverage seen in search results; not opened]**.
- mage-bench leaderboard numbers (Elo, win rates, cost per game) were not retrieved; the About page gives none.
- No peer-reviewed LLM-gameplay paper for MTG found as of Dec 2026.

---

## Q6. Complexity / computability of MTG and Yu-Gi-Oh! and implications for search

### Takeaway
MTG: deciding the winner of a game in which *all remaining moves are forced* is undecidable (Churchill, Biderman & Herrick, arXiv 2019 / FUN 2021); mate-in-n is Δ⁰ₙ-hard and existence of a winning strategy is non-arithmetic (Biderman 2020); a single blocking-legality check is coNP-complete (Chatterjee & Ibsen-Jensen 2016). Yu-Gi-Oh! (2026): deciding whether a given strategy is winning is undecidable and Π¹₁-complete. These are worst-case results over contrived but tournament-legal positions; they rule out any general exact solver/evaluator, not good heuristic play.

### Cited Findings
**Churchill, Biderman, Herrick — "Magic: The Gathering is Turing Complete"**
- Citation: arXiv 1904.09828 (v1 Mar 2019; v2 23 Apr 2019) — [arXiv](https://arxiv.org/abs/1904.09828); published in 10th Int. Conf. on Fun with Algorithms (FUN 2021), LIPIcs vol. 157, pp. 9:1–9:19, DOI 10.4230/LIPIcs.FUN.2021.9 (DROPS publication date 2020-09-16) — [DROPS](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FUN.2021.9).
- Theorem 1: "Determining the outcome of a game of Magic: The Gathering in which all remaining moves are forced is undecidable." Construction embeds Rogozhin's (2,18) universal Turing machine; tape = creature tokens whose power/toughness encode distance from the head, colour encodes side, creature type encodes symbol; Rotlung Reanimator / Xathrid Necromancer triggers act as the transition table; phasing encodes the 2 states; Wild Evocation forces casting; halting = Coalition Victory; non-halting = infinite loop = draw — [arXiv 1904.09828](https://arxiv.org/abs/1904.09828).
- Properties: two players, standard-size Legacy-legal 60-card deck (list given), no randomness or hidden information used; numbers must be expressed in binary to avoid a "name the bigger number" non-computability — [arXiv 1904.09828](https://arxiv.org/abs/1904.09828).
- Open conjectures: transition function computable (Conj. 1); no algorithm for move legality (Conj. 2); optimal play ≥ 0^(ω) (Conj. 4); "a player appears to have infinitely many moves available … from some board states" — [arXiv 1904.09828](https://arxiv.org/abs/1904.09828).
- Prior result cited: checking legality of a blocking decision is coNP-complete (Chatterjee & Ibsen-Jensen, ECAI 2016) — [arXiv 1904.09828](https://arxiv.org/abs/1904.09828); pages 1432–1439 per [Vieira et al. 2024 refs](https://arxiv.org/abs/2410.06299).

**Biderman — "Magic: the Gathering is as Hard as Arithmetic" (arXiv 2020-03-11)**
- Theorem 2: mate-in-n for MTG is Δ⁰ₙ-hard (players alternately write integers onto the tape for n turns, then the Turing machine runs; uses suspend/Delay/Clockspinning to time the start); Theorem 3: determining whether a winning strategy exists is non-arithmetic; Conjecture 3: exactly ∅^(ω); defines "end game" = no unforced moves remain — [arXiv 2003.05119](https://arxiv.org/abs/2003.05119).

**Nicolosi, Pisciotta, Bresolin — Yu-Gi-Oh! (arXiv 2026-03-03, v2 2026-03-11)**
- Citation: "Deciding winning strategies in Yu-Gi-Oh! TCG is hard", arXiv 2603.02863, math.LO (cross-list cs.CC, cs.GT) — [arXiv abs](https://arxiv.org/abs/2603.02863). (The alphaXiv-generated report renders the title as "Optimal play in Yu-Gi-Oh! TCG is hard"; arXiv shows the former for both versions.)
- Results: deciding if a *computable* strategy is winning from a given configuration is undecidable (reduction from Halting) and Π¹₁-complete (reduction from NIS); for arbitrary (not necessarily computable) strategies also Π¹₁-complete (Wadge reduction from WO); two legal decks provided — [arXiv abs](https://arxiv.org/abs/2603.02863); construction details (Turing-machine configuration encoded as Spell Counters on Magical Citadel of Endymion; Yata-Garasu lock; Flint Lock/Morale Boost loop lets player 2 "choose a number"; assumptions: finitely many operations per turn, no time limit; Conjecture: transition function computable) — [alphaXiv report](https://www.alphaxiv.org/abs/2603.02863).
- The authors reformulate the question as "is this *strategy* winning" rather than "is this *position* winning", because Yu-Gi-Oh! card interactions have "less inherent automatism" than MTG's forced loops — [alphaXiv report](https://www.alphaxiv.org/abs/2603.02863).

**Context**
- The 2024 CCG taxonomy notes that, beyond MTG and Hearthstone (mate-in-n PSPACE-hard for a simplified variant; Boomsday puzzles NP-hard), "We did not find such analyses regarding other CCGs", and suggests subset-selection actions (mana payment, blocking) may be NP-hard — [Vieira, Tavares, Chaimowicz, arXiv 2410.06299](https://arxiv.org/abs/2410.06299).

### Inferences (implications for search/AI)
- No complete game-tree solver or exact position evaluator can exist for MTG or Yu-Gi-Oh!; even *simulating* a position to its end can fail to terminate. Practical agents must (and do) impose engine-level bounds: Forge's match clock (default 120 s) — [Forge wiki](https://github.com/Card-Forge/forge/wiki/ai); user-selectable turn caps in MTG-Causal-RL — [arXiv 2605.06066](https://arxiv.org/abs/2605.06066); a `timeout` argument in ygo-agent's environment constructor — [cleanba.py](https://github.com/sbl1996/ygo-agent/blob/main/scripts/cleanba.py).
- The undecidability constructions rely on contrived, deliberately set-up loops; for ordinary tournament play with finite turn/time limits the game tree is finite, so the practical obstacle is size and hidden information, not computability. The results are best cited in a review as (i) motivation for heuristic/learned evaluation, (ii) a warning that rule engines need loop detection/shortcut handling, and (iii) a reason move generation itself (legality, mana payment, block assignment) can be exponential — which is why 2012 MCTS used binary decomposition.
- Yu-Gi-Oh!'s Π¹₁ result is "about strategies", not directly comparable to MTG's arithmetical-hierarchy results "about positions"; claims that one game is "harder" should be stated with that caveat.

### Gaps
- No complexity results found for Pokémon TCG, Shadowverse, Gwent, LoR or Marvel Snap (Biderman 2020 and Nicolosi et al. 2026 both list Pokémon TCG as open).
- Chatterjee & Ibsen-Jensen (ECAI 2016) not opened directly; cited via two citing papers.

---

## Q7. Yu-Gi-Oh! — open-source engines (YGOPro / ygopro-core "ocgcore") and rule-based bots (WindBot)

### Takeaway
All Yu-Gi-Oh! AI research builds on the community engine ygopro-core (C++ core + Lua card scripts, MIT), which exposes a message-driven interface (process / get_message / set_response) in which every decision — including chain responses — arrives as a MSG_SELECT_* prompt. The standard non-learning opponent is WindBot (C#, MIT), whose AI is written per deck as "executors".

### Cited Findings
- ygopro-core: "The core logic and lua script processor of YGOPro"; it "maintains a state engine that is manipulated by Lua scripts using manipulation functions it exposes"; exported API includes `create_duel_v2`, `start_duel`, `process` ("Do a game tick."), `get_message`, `set_responsei`, `set_responseb`; MIT licence — [GitHub Fluorohydride/ygopro-core](https://github.com/Fluorohydride/ygopro-core).
- How decisions reach an agent (as used by ygo-agent): messages MSG_SELECT_BATTLECMD, MSG_SELECT_IDLECMD, MSG_SELECT_CHAIN, MSG_SELECT_EFFECTYN, MSG_SELECT_OPTION, MSG_SELECT_YESNO, with effect descriptors (desc) distinguishing a card's default effect, system strings, or card+effect — [ygo-agent docs/action.md](https://github.com/sbl1996/ygo-agent/tree/main/docs).
- WindBot: "a C# duel bot for YGOPro … compatible with YGOSharp and SRVPro servers"; deck AIs implemented as executors in `Game/AI/Decks`; template generator from a `.ydk`; known issue with chains where several activations depend on preselected `AI.SelectCard` choices; MIT; no strength claims on the page — [GitHub IceYGO/windbot](https://github.com/IceYGO/windbot).
- ygo-agent can be built against both ygopro-core and edopro-core (EDOPro) — [ygo-agent xmake.lua](https://github.com/sbl1996/ygo-agent).

### Inferences
- Because the engine already serialises the game into "prompt → choose one option" steps, Yu-Gi-Oh! is unusually convenient for RL: the agent never generates moves itself, and chain building reduces to repeated "activate card X effect Y / cancel" choices at MSG_SELECT_CHAIN prompts.
- WindBot's per-deck hand-coded executors are the Yu-Gi-Oh! analogue of Forge's heuristic AI: cheap and deck-specific, but not general.

### Gaps
- No published evaluation of WindBot's playing strength (vs humans or vs learned agents) found.
- Exact semantics of each MSG_SELECT_* message were taken from ygo-agent docs, not from ygopro-core documentation (the core README does not list them).

---

## Q8. Yu-Gi-Oh! — RL agents (ygo-agent), academic papers, LLM agents, Master Duel AI

### Takeaway
ygo-agent (sbl1996 "Hastur", MIT, 2024) is the only substantial open RL agent: a Transformer+LSTM actor-critic over up to 160 card tokens and ≤24 legal-option tokens, trained by self-play with PPO-style (dual-clip) updates, GAE+UPGO and γ=1 on envpool-wrapped ygopro-core; the reference model was trained on >100M games (≈32 RTX 4090 × 5 days) but strength is reported only vs random and vs its own checkpoints. Academic Yu-Gi-Oh! AI papers are almost nonexistent (one 2022 Deep-CFR feasibility chapter; the 2026 complexity paper). Konami has publicly demoed RL agents operating Master Duel (2024) but published no technical details; no LLM Yu-Gi-Oh! benchmark was found.

### Cited Findings
**ygo-agent (github.com/sbl1996/ygo-agent)**
- Identity/licence/dates: MIT, © 2024 "Hastur"; news: 2024-04-07 switched to JAX; 2024-04-18 LSTM "implemented and well tested"; 2024-07-17 human-vs-AI play launched in the Neos web client; checkpoints in release v0.1 (e.g., `0546_22750M.flax_model`, `0546_26550M.tflite`); supported by Google TPU Research Cloud — [GitHub README](https://github.com/sbl1996/ygo-agent).
- Environment: `ygoenv` = envpool + ygopro-core with a Gym interface; ~30 supported decks (BlueEyes, Branded, Labrynth, Snake-Eye variants, Tenyi, etc.); pendulum (Magician) unsupported; only cards in `code_list.txt` are supported; card text converted to text and embedded with an LLM (`embed.pkl`, optional) — [GitHub README](https://github.com/sbl1996/ygo-agent); [docs/support.md](https://github.com/sbl1996/ygo-agent/tree/main/docs).
- Observation encoding (variable-size board → padded token sets): `cards_` (160 × 41 uint8) — per card: card id (2 bytes), location, sequence, owner, position, overlay (Xyz material), attribute, race, level, counter, negated flag, ATK/DEF (2 bytes each), 25-dim type multi-hot; `global_` (23) — LPs, turn, phase, is_first, is_my_turn, zone counts for both players; `actions_` (24 × 12) legal options; `h_actions_` (32 × 14) action history with turn/phase; `mask_` (160 × 14) — [README training log](https://github.com/sbl1996/ygo-agent); [docs/feature_engineering.md](https://github.com/sbl1996/ygo-agent/tree/main/docs).
- Action encoding: each legal option is a token (msg type, act ∈ {Set, Reposition, Special Summon, Summon face-up ATK, Summon face-down DEF, Attack, DirectAttack, Activate, Cancel}, effect id, phase switch, position, announced number, place/zone, attribute); chain responses are "Activate + card + effect" or "Cancel" options under MSG_SELECT_CHAIN — [docs/action.md, feature_engineering.md](https://github.com/sbl1996/ygo-agent/tree/main/docs).
- Network: Transformer encoder layers over card tokens, ResMLP for global features, action encoder, history encoder, decoder layers fusing actions with cards and history; output one value per action (pointer-style) — [docs/network_design.md](https://github.com/sbl1996/ygo-agent/tree/main/docs); code: `Actor` logits = einsum of state and action features with mask; recurrent core `rnn_type` default "lstm" (gru/rwkv options); defaults num_layers=2, num_channels=128; critic variants incl. `GlobalCritic` — [ygoai/rl/jax/agent.py](https://github.com/sbl1996/ygo-agent/blob/main/ygoai/rl/jax/agent.py).
- Training algorithm (from `scripts/cleanba.py` defaults): environments created with `play_mode='self'` (self-play) and `oppo_info=False`; `ppo_clip=True`, `clip_coef=0.25`, `dual_clip_coef=3.0`; advantages by truncated GAE (λ=0.95) with `upgo=True`; `gamma=1.0`; separate value per player (`sep_value=True`); optional V-trace; max 24 options, 32 history actions; `total_timesteps` default 5×10^10 — [cleanba.py](https://github.com/sbl1996/ygo-agent/blob/main/scripts/cleanba.py). The repo also contains `impala.py`, `ppo_osfp.py` and an AlphaZero-style MCTS module (roadmap still lists "MCTS Planning" and "Nash equilibrium and League training" as future work) — [GitHub repo tree/README](https://github.com/sbl1996/ygo-agent).
- Compute: single-GPU recipe runs on a GTX 1650 laptop at ~1,000 steps/s; reference model "trained for over 100M games (equivalent to training on 32 4090 GPUs for 5 days)"; multi-deck training "typically 8x4090 GPUs and 128-core CPU for a few days" — [GitHub README](https://github.com/sbl1996/ygo-agent).
- Reported strength: after 50 iterations (204,800 steps) eval win rate 0.9844 vs a random policy; that model vs the reference model: 3.125% over 128 games (1.56% first, 4.69% second). No evaluation vs WindBot or humans is reported; no error bars — [GitHub README](https://github.com/sbl1996/ygo-agent).

**Academic papers**
- Adams, "The Feasibility of Deep Counterfactual Regret Minimisation for Trading Card Games", AI 2022 (Australasian Joint Conference on AI; DBLP key conf/ausai/Adams22), Springer, pp. 145–160, published online 2022-12-03, DOI 10.1007/978-3-031-22695-3_11; reference list cites EDOPro/Project Ignis card scripts and Duelingbook, i.e., Yu-Gi-Oh! tooling — metadata via [Crossref](https://api.crossref.org/works/10.1007/978-3-031-22695-3_11) and Semantic Scholar API; **[UNVERIFIED: abstract, method and results — Springer page redirected to login; abstract elided by publisher]**.
- Computability: Nicolosi, Pisciotta, Bresolin 2026 (see Q6) — [arXiv](https://arxiv.org/abs/2603.02863).
- Taxonomy (2024) covering Yu-Gi-Oh!: no mana — monsters are tributed to summon stronger ones; face-down monsters make battlefield content visible only to the owner; field position matters for some summoning mechanics; "Exodia" alternative win condition — [Vieira et al., arXiv 2410.06299](https://arxiv.org/abs/2410.06299).

**Konami / Master Duel**
- Konami official (2024-02-05): "遊戯王 マスターデュエル × AI プロジェクト" — reinforcement-learning AIs that "keep growing as they play more duels", shown AI-vs-AI at the 25th-anniversary event; externally built programs operate Master Duel; demo visualised decision process, action-selection patterns, real-time win-rate estimates and *prediction of face-down cards*; product integration "未定" (undecided) — [Konami news](https://www.konami.com/games/corporate/ja/news/topics/20240205ai/).
- "遊戯王 マスターデュエル AI電脳戦" programme (gamebiz, 2024-09-28): two engineering teams built RL-based duel AIs in ~30 days that operate Master Duel externally, then played AI-vs-AI; techniques and results not disclosed in the article — [gamebiz](https://gamebiz.jp/news/393209).
- Claims that Konami's AI was trained on "about 100 thousand matches of player data" or "over 100000" Solo-mode duels **[UNVERIFIED – conflicting search snippets from game-news sites; GamesRadar/GamerBraves pages failed to load]**. A 2025 Konami announcement of AI commentary in 10 languages for world-championship qualifiers **[UNVERIFIED – search snippet only]**.

**LLM agents for Yu-Gi-Oh!**
- No LLM Yu-Gi-Oh! benchmark or paper found; the closest open resource is ygo-agent, which uses an LLM only for card-text embeddings — [GitHub README](https://github.com/sbl1996/ygo-agent).

### Inferences
- ygo-agent's design (token set of cards + token set of legal options + pointer-style scoring + recurrent memory) is the Yu-Gi-Oh! counterpart of AlphaStar/OpenAI-Five-style entity encoders, and it sidesteps chain encoding by letting the engine pose each chain decision as a prompt; hidden information is handled only implicitly (LSTM memory, no opponent private info), not by belief modelling or search.
- Its self-reported numbers measure training progress (vs random, vs older self), not absolute strength; a review should present ygo-agent as engineering evidence of feasibility at ~10^8-game scale, not as a validated strong player.
- Konami's demo features (win-rate estimate, face-down card prediction) suggest a value head and an auxiliary hidden-information prediction head, but this is not documented.

### Gaps
- No peer-reviewed RL paper on Yu-Gi-Oh! gameplay found; no combo-search (e.g., "find the best end-board") paper found.
- No technical documentation of Master Duel's in-game Solo/CPU AI.
- ygo-agent: no human-strength or WindBot comparison; release date of v0.1 not checked.

---

## Q9. Other TCGs — Pokémon TCG, Shadowverse, Gwent, Eternal, Legends of Runeterra, Marvel Snap (only where real AI work exists)

### Takeaway
Real, documented AI work exists for **Pokémon TCG** (PTCG-Bench LLM benchmark, May 2026; The Pokémon Company × Kaggle "Pokémon TCG AI Battle Challenge", 2026), **Legends of Runeterra** (Riot's internal RL balance-testing agent, 48% vs top humans, talk 2022), and **Shadowverse** (Cygames' in-game planning AI, CEDEC 2016 talk). I could find **no** Cygames-run Shadowverse AI competition, no peer-reviewed Gwent, Eternal or Marvel Snap AI paper.

### Cited Findings
**Pokémon TCG**
- PTCG-Bench: Hua, Sun, Huang, Gao, Wang, Yang (Zhejiang Univ. & FinVolution), "PTCG-Bench: Can LLM Agents Master Pokémon Trading Card Game?", arXiv 2605.29653 (2026-05-28) — [arXiv/alphaXiv](https://arxiv.org/abs/2605.29653).
  - Engine & state/action: custom Python PTCG engine; 5 fixed decks (Charizard ex, Gardevoir ex, Miraidon ex, Gholdengo ex, Lugia Archeops); parameterised actions exposed as tool schemas; harness converts state + legal actions to prompts; the engine validates each parsed action against the legal set and invalid actions trigger a retry — [arXiv 2605.29653](https://arxiv.org/abs/2605.29653).
  - Evaluation: 10 LLMs (Gemini, Claude, DeepSeek, GPT, Qwen; frontier + cheap variants) + Random + Heuristic, round robin with 5 games per pair; Glicko-2 from 1237 (GPT-5.4 Nano) to 1854 (Gemini 3.1 Pro) — [arXiv 2605.29653](https://arxiv.org/abs/2605.29653).
  - Harness ablations: removing legal-action masking −118 rating, invalid actions 3.3%→15.9%; removing history −115 and tool calls 78.8→385.7; minimal harness −151 and 27.3% invalid; median gap between adjacent backbones only 55 points — [arXiv 2605.29653](https://arxiv.org/abs/2605.29653).
  - Self-evolution (Reflexion, ExpeL, long-term memory, prompt evolution, skill library) over 8 rounds × 2 games vs 12 anchors: no consistent improvement over non-evolving baselines — [arXiv 2605.29653](https://arxiv.org/abs/2605.29653).
- Pokémon TCG AI Battle Challenge ("ポケカABC"): organised by Kaggle and The Pokémon Company, co-organised by Matsuo Institute and HEROZ, supported by Google, Google Cloud, NVIDIA; Simulation category (agents play continuous automated matches on Kaggle) 2026-06-16 → 2026-08-17 JST; Strategy category reports to 2026-09-14; tournament-specific Standard-based rules and a designated card list; second round (top 8 Strategy teams, in-person event) later in 2026; winner $50,000; no results posted on the page at time of access — [official page](https://ptcg-abc.pokemon.co.jp/?lang=en).
- Not TCG: VGC-Bench (Angliss, Cui, Hu, Rahman, Stone; arXiv 2506.10326) is about Pokémon *video-game* VGC battles, and the NeurIPS 2025 PokéAgent Challenge is about competitive Pokémon battling — do not cite them as TCG work — [arXiv 2506.10326](https://arxiv.org/abs/2506.10326).

**Shadowverse (Cygames)**
- CEDEC 2016 talk by Cygames' Katsuhiko Sato (report): in-game AI is simulation-based and utility-based (planning, evaluation and decision modules separated); per-deck card evaluations and "personality" weights in external CSV data; exhaustive simulation impractical (≈933,120 combinations in a 5-vs-5 example), so it uses "bounded rationality", layered planning (broad shallow filter → detailed simulation of top candidates), turn-by-turn re-planning ("spiral planning"), primary/backup plans with delayed evaluation for mobile CPU limits; difficulty tuned without cheating — the AI does not manipulate draws/shuffles, so it can serve as a fair deck-tuning simulator — [gamebiz report](https://gamebiz.jp/news/168152).
- Competition: searches in English and Japanese and the IEEE CoG competition pages surfaced no Cygames-organised Shadowverse AI competition; the long-running academic CCG competition is the Strategy Card Game AI Competition on LOCM (six editions at IEEE CEC/CoG, last at CoG 2022) — [Kowalski & Miernik, arXiv 2305.11814](https://arxiv.org/abs/2305.11814).

**Legends of Runeterra (Riot Games)**
- Riot (Ben Kasper, Production RL Summit, talk 2022-03-29; Anyscale blog 2022-05-03): RL agent trained via self-play, starting with 1 deck and later 10, reached "a 48% win-rate level against top human players"; purpose = proactive balance testing (find over/under-powered decks; RL metrics "consistently matched design intuition" and predicted the strongest deck); productionised into an API/dashboard with balance scores in designer KPIs; algorithm and compute not stated — [Anyscale blog](https://www.anyscale.com/blog/riot-games-and-deep-reinforcement-learning-in-gaming).
- Rules features relevant to AI: LoR has joint turns (after each action, priority passes to the opponent) and limits its stack to 10 cards (original action + 9 responses) — [Vieira et al., arXiv 2410.06299](https://arxiv.org/abs/2410.06299).

**Gwent, Eternal, Marvel Snap**
- Gwent: a 2024 Brno University of Technology bachelor thesis implementing an MCTS agent for Gwent **[UNVERIFIED – repository page returned HTTP 403; seen only in search results]**. Rules notes: no mana; conquest-based (points) win condition, with turns limited indirectly by running out of cards — [Vieira et al., arXiv 2410.06299](https://arxiv.org/abs/2410.06299).
- Eternal: the only AI-relevant mention found is Ward et al.'s table classifying Eternal Draft as a 12-player draft with hidden information, multiplayer, asynchronous — [arXiv 2009.00655](https://arxiv.org/abs/2009.00655).
- Marvel Snap: simultaneous turns with face-down plays, 6-turn limit, conquest-based (location points) win condition — [Vieira et al., arXiv 2410.06299](https://arxiv.org/abs/2410.06299); no research paper found; a small community Rust simulator with "some RL" **[UNVERIFIED – seen only in search results]**; developer Second Dinner has not documented its matchmaking bots (player-side analyses only).

### Inferences
- Industrial CCG AI (Cygames 2016, Riot 2022, Konami 2024) is motivated by content pipelines — frequent expansions make hand-coded rules unsustainable — and is used for balance testing/sparring rather than to beat top players; the published details are talk summaries, so citations should be labelled as grey literature.
- PTCG-Bench's harness results are the strongest current evidence that, for LLM card-game agents, the interface (legal-action lists, structured state, history) matters as much as the model; this generalises to MTG (mage-bench) and Yu-Gi-Oh! (where the engine already supplies the legal option list).
- The 2026 Kaggle PTCG challenge is likely to be the first large public head-to-head of TCG agents (RL vs LLM vs rules) once results are published.

### Gaps
- Kaggle PTCG challenge: engine/simulator, allowed methods (RL/LLM) and final results not found on the official page; Kaggle competition page not opened.
- No Shadowverse AI competition could be verified; if the requester has a specific event in mind (e.g., a Japanese academic/industry contest), it needs a direct link.
- No peer-reviewed work found for Gwent, Eternal, Marvel Snap, or a published paper on Riot's LoR agent.
