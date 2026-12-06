---
paper: renewal-ctw-redundancy
editorial_status: t-it-ready
accepted: 2026-12-06
paper_type: full-paper
target_venue: "Full-Paper Preprint"
category: source-coding
review_rounds: 2
last_reviewed: 2026-12-06
human_contributors: []
verdict_summary: "Accepted Full-Paper Preprint after Round-2 fresh-context adversarial audit and targeted revision: all 10 numbered theorems, propositions, and lemmas match kernel-verified Lean 4 declarations (42/42 leanchecker replays passed, standard axioms only), all five bibliography/DOI/prior-art items and all prose/domain/proof fixes resolved, and manuscript compiles cleanly with 0 errors and 0 warnings."
next_steps: "Accepted."
tags: [universal-compression, renewal-processes, context-tree-weighting, minimax-redundancy, power-law-tail]
---

# Peer Review & Editorial Ledger: `renewal-ctw-redundancy`

## Editorial Verdict

- **Status:** `Accepted Full-Paper Preprint`
- **Preprint category:** `Full-Paper Preprint` — determines exact minimax expected redundancy $\Theta(n^{1/(1+\beta)})$ over aggregate power-tail stationary renewal classes via a single normalized, prefix-consistent, parameter-free dyadic Poisson–geometric tilt mixture; proves exact $\Theta(n^{1/(1+\beta)}\log_2 n)$ worst-case expected redundancy of Willems's exact unknown-past KT-CTW via a new uniform full-mixture forced-event inequality; and constructs a single fixed stationary ergodic renewal source exhibiting the separation.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, post-revision):**
  - **Correctness & Rigor:** `5/5` (all 10 numbered results 1-to-1 `MATCH` against kernel-verified Lean 4 proofs; all Round-2 blocking prose, domain, clipping, attainment, and bibliography fixes resolved)
  - **Originality & Technical Novelty:** `4/5`
  - **Significance & Scope:** `4/5`
  - **Clarity, Conciseness & Exposition:** `4/5`
- **Standalone compliance:** Zero repository/catalog leakage verified.
- **Coordinator Lean 4 Verification (2026-12-06):** `lake build InfoTheory.PaperProofs.RenewalCtwRedundancy`, built-in `run_cmd` standard-axiom guard (`propext`, `Classical.choice`, `Quot.sound` only), and individual `lake env leanchecker` replays on **42/42** modules (entrypoint + 41 support modules) all passed with 0 `sorry`.
- **Build check:** `python3 scripts/check_papers.py --compile renewal-ctw-redundancy` — 0 errors, 0 warnings, 0 overfull hboxes.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* referee raised three substantive objections in Round 2:
1. **Prior-art proximity on the minimax rate:** Once stationary renewal blocks are coupled to i.i.d. latent gaps, the minimax rate $\Theta(n^{1/(1+\beta)})$ sits close to large-alphabet Poissonization/tilting bounds (Xiao Yang & Barron 2014) and infinite-alphabet envelope compression (Boucheron–Garivier–Gassiat 2009; Acharya et al. 2014).
2. **Lacunary witnesses vs. smooth Zipf laws:** The KT-CTW lower bounds use two-point or doubly exponential gap supports with empty intermediate intervals, leaving the smooth Zipf KT-CTW rate open, and the fixed-source separation holds along a subsequence ($\limsup$).
3. **Order-of-magnitude rates and non-algorithmic $\Qmm$:** The theorems give $\Theta_{\beta,C}(\cdot)$ scaling rather than sharp leading constants, and $\Qmm$ does not include a fast online encoder.

**Why these objections are overcome:** (i) The aggregate survival constraint $\Prob(T > k) \le C k^{-\beta}$ strictly enlarges symbolwise envelope classes (where naive symbolwise application degrades the exponent to $1/\beta$), and achieving $O(n^{1/(1+\beta)})$ with one normalized, prefix-consistent, parameter-free law on stationary renewal blocks is nontrivial; (ii) Theorem 2's uniform full-mixture forced-event bound ($R_{S,n}$) genuinely breaks the core barrier separating pointwise/fixed-tree bounds from expected lower bounds against the full infinite CTW mixture; and (iii) Theorem 4 proves the $\log_2 n$ penalty is intrinsic even for a fixed stationary ergodic source. All limitations are stated candidly in Section VI.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration (`InfoTheory.PaperProofs.RenewalCtwRedundancy.*`) | Verdict |
|---|---|---|
| Lemma~\ref{lem:renewal-basics} (stationarity, ergodicity, latent gaps, clipping, equilibrium age/delay & terminal hits) | `forwardDelay_stationary`, `renewalProcess_stationary`, `renewalProcess_ergodic`, `renewalProcess_prefix`, `renewalBlock_eq_latentLaw`, `emitGaps_clip`, `ageDelay_age_mass`, `ageDelay_terminal_one`, `wordMass_zeros_one`, `renewal_terminalHits_expectation` | `MATCH` |
| Proposition~\ref{prop:dyadic-tilt} (horizon dyadic domination and tilt cost over $j=0,\dots,N+1$) | `horizonRenewalCode_domination`, `horizonTiltCost_le`, `poissonMass_le_exp_tilt`, `poissonMass_at_mean_ge` | `MATCH` |
| Theorem~\ref{thm:minimax} (minimax $\Theta(n^{1/(1+\beta)})$ + parameter-free $\Qmm$) | `Q_mm_normalized`, `Q_mm_init`, `minimax_renewal_upper`, `minimax_renewal_lower` | `MATCH` |
| Lemma~\ref{lem:ctw-comb} (comb-tree oracle bound for KT-CTW) | `ctw_redundancy_le_comb` | `MATCH` |
| Theorem~\ref{thm:ctw-event} (uniform full-mixture event bound + KL lower bound) | `ctw_gapEvent_bound`, `ctw_redundancy_ge_gapEvent`, `ctw_redundancy_gap_count` | `MATCH` |
| Theorem~\ref{thm:ctw-worst} (exact worst-case expected KT-CTW rate) | `ctw_worst_case_upper`, `ctw_worst_case_lower` | `MATCH` |
| Theorem~\ref{thm:fixed-separation} (fixed stationary ergodic separation) | `ctw_sparse_fixed_separation` | `MATCH` |
| Lemma~\ref{lem:dyadic-sum} (dyadic tilt cost summation) | `horizonTiltCost_le` | `MATCH` |
| Lemma~\ref{lem:kt-leaf} (leafwise KT domination) | `kt_ge_bernoulli` | `MATCH` |
| Lemma~\ref{lem:kt-pure} (pure-zero KT monotonicity, supermultiplicativity, $(b+1)^{-1/2}$) | `pureKT_antitone`, `pureKT_mul_le`, `pureKT_sq_le` | `MATCH` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL / source | Equations / theorems checked |
|---|---|---|---|
| Willems, Shtarkov & Tjalkens (1995) | Published journal author copy | `https://pure.tue.nl/ws/files/1383848/Metis122608.pdf` | Finite-depth known-past CTW construction |
| Willems (1998) | Published journal author copy | `https://pure.tue.nl/ws/portalfiles/portal/1600756/Metis122604.pdf` | Secs. II–III, eqs. (16)–(21), pp. 795–796 (unknown-past CTW recursion, arithmetic coding overhead) |
| Flajolet & Szpankowski (2002) | Published journal author copy (`doi:10.1109/TIT.2002.804115`) | `https://algo.inria.fr/flajolet/Publications/FlSz02.pdf` | Thm. 1 (unrestricted renewal minimax pointwise rate) |
| Garivier (2006) & PhD Thesis (2006) | Journal abstract (`doi:10.1109/TIT.2006.885484`) + Numdam author thesis | `https://www.numdam.org/item/BJHTUP11_2006__0708__P0_0.pdf#page=82` | Ch. 3, eqs. (3.8)–(3.11), Thms. 21–23 (journal PDF inaccessible behind paywall) |
| Csiszár & Shields (1996) | Journal abstract (`doi:10.1109/18.556596`) / restatements | `https://doi.org/10.1109/18.556596` | Unrestricted renewal expected minimax $\Theta(n^{1/2})$ (journal PDF inaccessible behind paywall) |
| Boucheron, Garivier & Gassiat (2009) | Published journal record (`doi:10.1109/TIT.2008.2009841`) | `https://doi.org/10.1109/TIT.2008.2009841` | Countably infinite-alphabet envelope-class coding |
| X. Yang & A. R. Barron (2014) | arXiv author copy (`arXiv:1401.3760`) | `https://www.stat.yale.edu/~arb4/publications_files/Poissonization.pdf` | Thm. 2 (Poissonized count tilting for large alphabets) |
| Acharya, Jafarpour, Orlitsky & Suresh (2014) | ISIT 2014 (`doi:10.1109/ISIT.2014.6875158`) & `arXiv:1405.7460` | `https://arxiv.org/abs/1405.7460` | Thm. 19 (envelope classes via Poisson sampling) |
| Shamir (2006) | Published journal record (`doi:10.1109/TIT.2006.883546`) | `https://doi.org/10.1109/TIT.2006.883546` | Unknown-alphabet / pattern average-case universal coding |

## Round-by-Round Review Log

### Round 1 (2026-12-06, `gemini-neon`)
- Drafted standalone Full-Paper Preprint aligned with `lean/InfoTheory/PaperProofs/RenewalCtwRedundancy.lean` and its 41 support modules; compiled cleanly with 0 errors and 0 warnings.

### Round 2 (2026-12-06, fresh-context adversarial referee)
- Independent fresh-context referee unfolded every Lean declaration and verified every bibliographic record, identifying 5 blocking items (`B1`–`B5`) and 6 minor polish items (`M1`–`M6`).
- **All blocking and minor items resolved in Round-2 revision:**
  1. **B1 (BibTeX/prior art):** Replaced misattributed `YangBarron98` with `YangBarron14` (Xiao Yang & Andrew R. Barron, `arXiv:1401.3760`); corrected `AcharyaJafarpourOrlitskySuresh14` to ISIT 2014 / `arXiv:1405.7460`; added `BoucheronGarivierGassiat09` (`doi:10.1109/TIT.2008.2009841`); corrected DOIs of `Garivier06` (`10.1109/TIT.2006.885484`) and `FlajoletSzpankowski02` (`10.1109/TIT.2002.804115`); fixed `Shamir06` characterization in Section I.
  2. **B2 (Theorem 2 Case 1 proof):** Removed false *"attained at $q=1/(L-h)$"* claim, replacing it with the exact maximum $\frac{1}{L-h}(1-\frac{1}{L-h})^{L-h-1} \le \frac{1}{L-h}$.
  3. **B3 (Definition 2 vs. Theorem 2):** Removed unused $h$ from Definition 2 and aligned its domain ($n \ge 1, L \ge 1, 0 \le s < L, m \ge 1$) with Theorem 2 and Lean's `gapEvent`.
  4. **B4 (Lemma 1(2) clipping):** Fixed clipping boundary to clip $D_0$ at $n$ and each $T_r$ at $n+1$ (matching `emitGaps_clip`) and unified 0-based indexing $\{0,\dots,n-1\}$.
  5. **B5 (Lean correspondence):** Aligned $H_{N,\beta,C}$ in Proposition 1 and Lemma 3 to $\sum_{j=0}^{N+1}$ (matching Lean's `Fin (N + 2)`); restated Lemma 1(3) cleanly around `ageDelay`, `wordMass_zeros_one`, and `renewal_terminalHits_expectation`; moved *"two-point"* from Theorem 3(2)'s statement into its proof to match `ctw_worst_case_lower`.
  6. **M1–M6:** Added depth-$n$ truncation justification for eq. (9), nats-to-bits conversion note, explicit compatibility definition and negative-covariance justification for $\mathrm{Var}(U) \le L$, periodic ergodicity remark, and corrected support-module count (41 support modules + 1 entrypoint = 42 modules).
- Re-stamped acceptance date (`December~6, 2026`), recompiled, and re-verified clean with `check_papers.py --compile renewal-ctw-redundancy` (0 errors, 0 warnings, 0 overfull hboxes). Promoted to **Accepted Full-Paper Preprint** (`t-it-ready`, `full-paper`).
