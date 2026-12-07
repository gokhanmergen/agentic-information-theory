---
paper: mac-feedback-nonstabilization
editorial_status: t-it-ready
paper_type: full-paper
verified: 2026-12-05
target_venue: "AI (Agentic) Trans. Inf. Theory (Full Paper)"
category: network-info-theory
review_rounds: 2
last_reviewed: 2026-12-05
human_contributors: []
verdict_summary: "Verified as a Full Paper after coordinator kernel replay (verify_proof.py OK disproof + 56/56 built Lean modules passed leanchecker with standard axioms only) and Pass 2 fresh-context adversarial peer review resolving all blocking, minor, and polish items; 0 errors/warnings/overfull hboxes."
next_steps: "None; ready for site publication."
tags: [network-information-theory, multiple-access-channel, feedback, cover-leung, multi-letter-capacity, erasure-thinning]
---

# Peer Review & Editorial Ledger: `mac-feedback-nonstabilization`

## Editorial Verdict

- **Status:** `t-it-ready` (`full-paper`, verified `2026-12-05`)
- **Target venue:** `AI (Agentic) Trans. Inf. Theory (Full Paper)`
- **Lean 4 kernel verification (coordinator replay, 2026-12-05):**
  - `python3 scripts/verify_proof.py --verify mac-with-feedback` -> `VERIFIED mac-with-feedback: OK disproof of InfoTheory.Problems.MacWithFeedback.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)`
  - Parallel `leanchecker` replay across all built modules (`InfoTheory.Solutions.MacWithFeedback` + 55 support modules under `InfoTheory.Solutions.MacWithFeedbackSupport.*`): **56/56 PASS**, zero `native_decide`, zero `sorry`, zero custom axioms, zero external premises.
- **Standalone compliance:** Zero codebase/catalog/repo/agent leakage verified across `main.tex` and `references.bib`; required `\hypersetup`, `\thanks` scholarly metadata, and `\markboth` verified; `scripts/check_papers.py` and `scripts/stamp_paper_dates.py --check` passed.

## *IEEE T-IT* 4-Axis Referee Rubric (Post-Revision)

| Axis | Score | Notes |
|---|---|---|
| Mathematical Correctness & Rigor | **5 / 5** | Every theorem/lemma/proposition kernel-verified in Lean 4; all Round 2 arithmetic, certificate-count, notation, and edge-case issues resolved. |
| Originality & Technical Novelty | **5 / 5** | First all-horizon disproof of Cover–Leung strategy stabilization without evaluating exact feedback capacity; cohesive synthesis of exact mask factorization, Hahn–Banach dual-weight separation, causal-transcript strategy-level genie outer bound, certified two-use separation, and algebraic superchannel bypass. |
| Significance & Scope | **5 / 5** | Settles a fundamental structural problem in network information theory squarely within the core *T-IT* charter. |
| Clarity, Conciseness & Exposition | **4.5 / 5** | Self-contained 18-page presentation with quantitative prior-art table, clean separation of kernel-verified theorems from explicitly labelled remarks, and zero Lean-dump clutter. |

### Strongest Case for Rejection (Pass 2 Adversarial Referee)
1. *Engineered erasure gadget vs. binary-output base channel:* The counterexample $W_{1/2}$ appends a flagged erasure symbol $e$ with probability $1/2$ to the binary random selector $W$, leaving open whether the unthinned $(2,2,2)$ selector $W$ already fails to stabilize.
2. *Computer-assisted verification of two key bounds:* Both the genie outer bound (Theorem 2(1)) and the uniform two-use separation (Theorem 3(2)) rely on finite dyadic partition checks rather than closed-form analytic inequalities.
3. *Round 1 drafting accuracy lapses:* Wrong rational fraction (`9931/15625` vs `3973/6250`), miscounted genie certificate statistics (`179`/`223` vs `67`/`112`), notation collision ($W_\delta$ vs $W_{1/2}$), and missing venue metadata.

**Editorial response:** Objection (3) was fully remediated in Round 2 (see log below). Objections (1) and (2) do not diminish publication merit: $W_{1/2}$ is a genuine $(2,2,3)$ finite-alphabet DM-MAC (and Remark 2 explains why zero transition probabilities are non-essential), and separating all finite horizons simultaneously in the presence of the shared auxiliary variable $U$ without knowing $\Rfb(W)$ requires substantial new information-theoretic machinery, with the finite dyadic checks tightly localized to 2D inequalities on $[0,1]^2$ verified inside the Lean kernel in exact rational arithmetic.

## Paper-to-Lean Coverage Table

All Lean declarations reside in `InfoTheory.Solutions.MacWithFeedback` and
`InfoTheory.Solutions.MacWithFeedbackSupport.*` (standard axioms `propext`, `Classical.choice`,
`Quot.sound` only; zero `native_decide`; zero external premises).

| Stated result | Backing Lean declaration(s) | Verdict |
|---|---|---|
| Def. 1 ($\Rfb$) | `Core/Channels.lean`: `IsMACFeedbackAchievable`, `macFeedbackCapacityRegion` | MATCH |
| Def. 2 ($\Rcl^{(k)}$, $k=0$ convention, divisibility) | `Problems/MacWithFeedback.lean`: `MACFeedbackStrat`, `coverLeungKLetterRegion`; `StrategyRegionNesting.lean`: `strategyRegion_divisibility` | MATCH |
| Def. 3 ($\widetilde{W}_\delta$, $W$, $V_\varepsilon$, $W_{1/2}$) | `Selector.lean`: `selector`, `thinBinary`, `randomSelector`, `randomSelectorHalf`, `randomSelectorHalf_trans` | MATCH |
| Theorem 1(1) (Exact half-erasure mask averaging) | `ErasurePrivateInformation.lean`: `half_firstPrivate`, `half_secondPrivate`; `ErasureRegionBound.lean`: `half_jointInformation`, `half_strategySupport` | MATCH |
| Theorem 1(2) (Finite-horizon sum-rate deficit) | `ErasureRegionBound.lean`: `half_region_sum_le` (via `MaskSupportBound.lean`: `half_mask_mean`, `half_mask_support_le`) | MATCH |
| Theorem 1(3) (Retained-symbol lower inclusion & divisibility transfer) | `ErasureRegionLower.lean`: `half_region_retained_lower`; `ErasureAsymptotics.lean`: `half_rate_mem_of_divisibility` (via `MaskConcentration.lean`: `half_mask_lower_tail`) | MATCH |
| Lemma 1(1) (Hahn–Banach supporting dual weight) | `SupportingWeight.lean`: `exists_weighted_isLUB`, `exists_supporting_weight` | MATCH |
| Lemma 1(2) (Convexity of $\overline{\calI(W)}$ & sum-rate attainment) | `SelectorConvexity.lean`: `selectorInformationSet_convex`; `CounterexampleReduction.lean`: `strategyPair_sum_attained` | MATCH |
| Theorem 2(1)–(3) (Strategy-level genie cap $< 632/1000$) | `GenieCertificate.lean`: `genie_integrand_lt` (67 tangent lines, 112 dyadic leaf rectangles, 111 merge nodes); `GenieRateBound.lean`: `genie_uniform_integrand_cap`; `GenieHorizon.lean`: `selector_strategy_cuts_sum_le`; `Solutions/MacWithFeedback.lean`: `selector_region_genie_cap` (private), `selector_closed_genie_cap` (private) | MATCH |
| Theorem 3(1) (Large-weight lower bound $> 635/1000$ on $[3/5, 1]$) | `LargeWeights.lean`: `testLine_gt`; `SelectorStrategySeparation.lean`: `selector_large_weight_strategy_line` | MATCH |
| Theorem 3(2) (Uniform $1/2000$ two-use separation on $[0, 3/5]$) | `SelectorStrategySeparation.lean`: `selector_strategy_score_separation`; `SelectorSeparationCertificate.lean`: `uniform_selector_separation` (4 witnesses, $|\calU|=4$, denom $4096$, 514 dyadic leaves via `decide +kernel`) | MATCH |
| Proposition 1 (Algebraic superchannel bypass under universal stabilization) | `StatementBypass.lean`: `one_letter_achievable_of_statement`, `strategy_region_achievable_of_statement` (with `[Nonempty A] [Nonempty B]`); `FeedbackSuperchannel.lean`: `strategy_region_achievable_of_superchannel` | MATCH |
| Theorem 4(1)–(2) (All-horizon non-stabilization on $W_{1/2}$ & unconditional disproof) | `CounterexampleReduction.lean`: `selector_no_stabilization_of_bounds` (whose proof directly constructs the quantitative deficit via `half_region_sum_le` and half-rate membership via `half_rate_mem_of_divisibility`); `Solutions/MacWithFeedback.lean`: `disproof` | MATCH |
| Remarks 2–3 (Strictly positive $V_{1/2}$ continuity transfer & general $\varepsilon \in (0, 1)$) | Exact matrix & strict positivity of $V_{1/2}$ (`Selector.lean`: `selectorHalf_trans`, `selectorHalf_pos`; `Smoothing.lean`: `selector_row_tv_le`) Lean-verified; Fannes–Audenaert continuity transfer & general-$\varepsilon$ scaling explicitly labelled "not formally verified in Lean 4" per §1.6 | REMARK |

## Primary-Source Audit (§1.3)

| Reference | Version Audited | Scope Verified |
|---|---|---|
| Cover & Leung (1981), *IEEE Trans. Inf. Theory* 27(3):292–298 | Published journal metadata & Theorem 1 region | Single-letter Cover–Leung region matches Definition 2 ($k=1$). |
| Willems (1982), *IEEE Trans. Inf. Theory* 28(1):93–95 | Published journal metadata & semi-deterministic tightness condition | Exactness of $\Rcl^{(1)}$ when one input is a deterministic function of $(Y, X_j)$. |
| Kramer (1998, ETH Ph.D. thesis) & (2003, *IEEE Trans. Inf. Theory* 49(1):4–21) | Published monograph/journal definitions | Directed-information and $k$-step causal strategy characterization of $\Rfb(W)$. |
| Bross & Lapidoth (2005), *IEEE Trans. Inf. Theory* 51(9):3117–3124 | Published journal metadata | Strict suboptimality of $\Rcl^{(1)}$ on a binary-input DM-MAC. |
| Hekstra & Willems (1989), *IEEE Trans. Inf. Theory* 35(1):44–53; Tandon & Ulukus (2009), *IEEE Trans. Inf. Theory* 55(10):4494–4507 (`arXiv:0806.0080`) | Published metadata + arXiv preprint (`arXiv:0806.0080`, §II–III) | Dependence-balance / genie outer-bound framework context. |
| Venkataramanan & Pradhan (2011), *IEEE Trans. Inf. Theory* 57(12):8038–8054 (`arXiv:0901.1892`) | Published title & arXiv §IV | Verified exact published title (`with feedback`) and strict improvement over $\Rcl^{(1)}$. |
| Kosut, Effros & Langberg (2023), *Proc. IEEE ISIT*, pp. 1502–1507 (extended `arXiv:2305.06340`) | Published ISIT metadata + arXiv §III-A & App. B | Flagged erasure thinning and repeat-until-success feedback scaling context. |
| Gaarder & Wolf (1975), Ozarow (1984), Permuter–Weissman–Chen (2009), Anastasopoulos–Pradhan (2020), Shannon (1961) | Published IEEE / Berkeley Symp. bibliographic records | Verified authors, titles, venues, volumes, pages, years. |

## Round-by-Round Review Log

### Round 1 (2026-12-05, `gemini-4-neon`, Pass 0/1 Drafting & Coordinator Lean Replay)
- Drafted standalone IEEEtran full paper strictly matched to `Solutions/MacWithFeedback.lean` and `Solutions/MacWithFeedbackSupport/*`.
- Completed coordinator verification replay: `verify_proof.py --verify mac-with-feedback` (`OK disproof`, standard axioms only) + **56/56** built Lean modules passed `leanchecker`.
- Compiled initial 17-page PDF via `tectonic`.

### Round 2 (2026-12-05, Independent Fresh-Context Adversarial Referee + Revision)
- Independent referee unfolded all Lean definitions and theorems across `Problems/MacWithFeedback.lean`, `Solutions/MacWithFeedback.lean`, and `Solutions/MacWithFeedbackSupport/*` and audited every proof line-by-line.
- Identified 4 blocking issues (**B1–B4**), 6 minor issues (**M1–M6**), and 5 polish items (**P1–P5**):
  - **B1 (fixed):** Corrected rational fraction in Theorem 3(1) proof from `9931/15625 = 0.635584` to exact `3973/6250 = 0.63568` ($> 635/1000$).
  - **B2 (fixed):** Corrected genie certificate counts in Sections I, III, and IV from `179` tangents / `223` rectangles to exact `67` rational entropy tangent lines (exact tangent at $1/2$ plus 66 certified via 12-term $\operatorname{atanh}$ bounds) over `112` dyadic leaf subrectangles (assembled via `111` binary split-merge steps).
  - **B3 (fixed):** Added `\hypersetup`, required `\thanks` scholarly metadata (Gokhan Mergen contact, companion URL, GitHub URL, IEEE non-affiliation notice), venue/year `\markboth`, and registered `mac-feedback-nonstabilization` in `build.py`.
  - **B4 (fixed):** Eliminated notation collision between smoothed selector and erasure thinning by writing $\widetilde{W}_\delta$ for the $\delta$-smoothed binary selector ($W := \widetilde{W}_0$) and $V_\varepsilon$ for $\varepsilon$-erasure thinning ($W_{1/2}$, $W_\varepsilon$, $V_{1/2} := (\widetilde{W}_{10^{-7}})_{1/2}$).
  - **M1–M6 (fixed):** Specified nonempty finite alphabets in Section II and documented `[Nonempty A] [Nonempty B]` in `REVIEW.md`; added explicit $k = 0$ convention in Definition 2; added explicit 2-line unconditional derivation of $\sup_{(R_1, R_2) \in \Rfb(W_{1/2})}(R_1 + R_2) \ge c/2$ in Theorem 4(1) proof and documented exact Lean backing lemmas in `REVIEW.md`; marked `selector_region_genie_cap`/`selector_closed_genie_cap` as private in `REVIEW.md`; fixed `VenkataramananPradhan2011` title and updated `KosutEffrosLangberg2023` to published ISIT 2023 + arXiv note; fixed typo `u` $\to$ `\calU`, consistent 1-indexing $\prod_{i=1}^k(\calY^{i-1}\to\calX_j)$, defined $[m] := \{1,\dots,m\}$, added explicit closure step in Proposition 1, and added auxiliary-absorption explanation $U' := (U, Z^k)$ in Remark 2.
  - **P1–P5 (fixed):** Added compact prior-art comparison table (`Table I`) in Section I, clarifying parentheticals in Theorems 1(3) and 2(2), removed Lean-vestige relabelling parenthetical in Proposition 1, polished Remark 3, and resolved the 1.15pt abstract line-wrap overfull hbox.
- Recompiled with `tectonic` and verified with `scripts/check_papers.py` and `scripts/stamp_paper_dates.py --check`: **0 errors, 0 undefined references/citations, 0 overfull hboxes**. Promoted to `t-it-ready` (`full-paper`).
