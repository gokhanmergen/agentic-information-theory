---
paper: bsc-undetected-zero-rate-sqrt
editorial_status: t-it-ready
accepted: 2026-12-06
paper_type: note
target_venue: "Note Preprint"
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-06
human_contributors: []
verdict_summary: "Accepted as Note Preprint after Pass-2 fresh-context adversarial referee audit and full coordinator Lean 4 kernel replay (9/9 modules, 107 public theorems, standard axioms only). Establishes the exact zero-rate square-root scaling c_p sqrt(R) <= J/2 - E_u(BSC_p, R) <= C_p sqrt(R) for all 0 < p < 1/2 via a self-contained exponential-weights finite Bernoulli Sudakov minoration; all four Pass-2 blocking items and all seven polish items resolved."
next_steps: "Ready for publication; future work may sharpen the leading constant and extend noise-side minoration to asymmetric DMCs."
tags: [bsc, undetected-error-exponent, erasure-decoding, zero-rate-asymptotics, sudakov-minoration, gilbert-varshamov]
---

# Peer Review & Editorial Ledger: `bsc-undetected-zero-rate-sqrt`

## Editorial Verdict

- **Status:** **Accepted as Note Preprint** (`t-it-ready`, `paper_type: note`, accepted `2026-12-06`).
- **Four-Axis *IEEE T-IT* Scores (Post-Pass-2 Revision):**
  - **Correctness & Rigor:** `5 / 5` — Every numbered theorem, lemma, definition, constant, and proof step matches the Lean 4 formalization 1-to-1; coordinator `lake build` and individual `lake env leanchecker` replays passed on all 9/9 modules (107 public theorems, standard axioms `propext`, `Classical.choice`, `Quot.sound` only); all Pass-2 blocking items resolved.
  - **Originality & Technical Novelty:** `4 / 5` — Shifts from code-distance packing to noise-side likelihood-ratio concentration to overcome the $\sqrt{R/\log(1/R)}$ LP/packing barrier; the finite exponential-weights Bernoulli Sudakov minoration (Theorem 2) is elementary, self-contained, and reusable.
  - **Significance & Scope:** `3 / 5` — Resolves the exact second-order zero-rate scaling of $\Eu(\BSC_p, R)$ on the canonical BSC with explicit constants, fitting the scope of an *IEEE T-IT* Note / Correspondence rather than a Full Paper (single symmetric binary channel, $R \to 0^+$ regime, non-matching constants).
  - **Clarity, Conciseness & Exposition:** `4 / 5` — Crisp, self-contained presentation with routine binary KL/Chernoff estimates placed cleanly in Appendix A and zero overfull hboxes.
- **Standalone compliance:** Zero repository/catalog leakage, 210-word single-paragraph abstract, complete IEEE-formatted bibliography with 0 uncited entries, plain date stamp, verbatim Alphabet Inc. employer disclaimer in `\section*{Acknowledgment}`.

## Coordinator Lean 4 Kernel Replay Verification

- **Build command:** `lake build InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt` (zero `sorry`, built-in `run_cmd` axiom guard verified **107** public theorems using only `[propext, Classical.choice, Quot.sound]`).
- **Kernel replays (`lake env leanchecker`):** **9 / 9 modules passed** individually:
  1. `InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt`
  2. `InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Achievability`
  3. `InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Channel`
  4. `InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Concentration`
  5. `InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Converse`
  6. `InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Noise`
  7. `InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Packing`
  8. `InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Sudakov`
  9. `InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Tests`

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Exact Lean module & declaration(s) | Verdict |
|---|---|---|
| Definition~\ref{def:eu} ($\Eu(\BSC_p, R)$, maximal total/undetected error, $M_n = \lceil 2^{nR} \rceil$) | `Problems.UndetectedErrorExponentDmc`: `totalMaxError`, `undetectedMaxError`, `IsUndetectedExponentAchievable`, `undetectedErrorExponent` + `Core.bsc` | `MATCH` |
| Eq.~\eqref{eq:llr-identity} (BSC log-likelihood identity on noise cube) | `Channel`: `logOdds`, `divergenceJ`, `bsc_log_likelihood`, `bsc_likelihood_lower` | `MATCH` |
| Theorem~\ref{thm:achievability} (GV pairwise-test achievability) | `Tests`: `gv_codebook`; `Achievability`: `bsc_finite_achievability`, `bsc_achievability` | `MATCH` |
| Theorem~\ref{thm:minoration} (finite exponential-weights Bernoulli mask minoration) | `Noise`: `bernoulli_integration_by_parts`; `Sudakov`: `bernoulli_mask_minoration` | `MATCH` |
| Lemma~\ref{lem:variance} (bounded-difference variance bound $\mathrm{Var} \le n$) | `Concentration`: `UnitDifferences`, `noiseVariance_le`, `noiseProb_le_of_unitDifferences`, `noiseScore_unitDifferences`; `Sudakov`: `maxScore_unitDifferences` | `MATCH` |
| Lemma~\ref{lem:packing} (Plotkin short-competitor extraction) | `Packing`: `sum_distance_le`, `shortCompetitors`, `many_short_competitors` | `MATCH` |
| Theorem~\ref{thm:converse} (finite-blocklength & asymptotic noise-side converse) | `Converse`: `converseGain`, `converseThreshold`, `bsc_finite_converse`; `BscUndetectedZeroRateSqrt`: `bsc_converse` | `MATCH` |
| Theorem~\ref{thm:main} (exact zero-rate $\Theta(\sqrt{R})$ scaling with explicit $c_p, C_p, R_0(p)$) | `BscUndetectedZeroRateSqrt`: `divergenceJ_eq_binaryKL`, `lowerCoefficient`, `upperCoefficient`, `bsc_undetected_zero_rate_sqrt` | `MATCH` |
| Lemma~\ref{lem:kl-aux} (binary entropy, Pinsker, change-of-measure, Chernoff bounds) | `Tests`: `binaryEntropy_gap`, `binaryKL_pinsker`, `binaryKL_change`, `binaryKL_complement`, `count_upper_tail` | `MATCH` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL / source | Equations / theorems checked |
|---|---|---|---|
| Telatar (1992) | MIT Ph.D. thesis scan | `https://hdl.handle.net/1721.1/13237` | Sec. 4.4.1, Thm. 4.4, pp. 54–59 (zero-rate limit $J/2$ & positive-rate achievability) |
| Forney (1968) | Published IEEE T-IT record | `https://doi.org/10.1109/TIT.1968.1054129` | Erasure/list decoding error-exponent framework |
| Csiszár & Körner (1981) | Published Academic Press textbook | ISBN `0-12-198450-8` (Ch. 2, §5, Thm. 5.11, Cor. 5.11B, p. 179, Prob. 14(b) p. 183) | Erasure-option coding theorems for DMCs |
| MRRW (1977) | Caltech repository copy | `https://authors.library.caltech.edu/records/3mas1-6h321` | Eqs. (1.4)–(1.5) (first LP bound $h_2(\frac{1}{2} - \sqrt{\delta(1-\delta)})$ near $\delta = 1/2$) |
| Kabatiansky & Levenshtein (1978); Cohn & Zhao (2014) | Math-Net.Ru / `arXiv:1212.5966` | `https://arxiv.org/pdf/1212.5966` | KL Eq. (7), Thm. 4; CZ Eq. (2.6) (spherical packing near right angles) |
| Moeini, Dalai & Guillén i Fàbregas (2026) | arXiv preprint (`arXiv:2610.15420`) | `https://arxiv.org/pdf/2610.15420` | Eq. (18) (positive-rate conditional-list converse & Telatar limit) |
| Talagrand (2021); Bednorz & Latała (2014) | Author book PDF / `arXiv:1305.4292` | `https://arxiv.org/pdf/1305.4292` | Talagrand Sec. 6.4; BL Thm. 2.7 (Bernoulli process minoration context) |

## Strongest Case for Rejection (Pass-2 Adversarial Referee)

> The central open problem in erasure-option decoding (Forney 1968; Csiszár–Körner 1981; Telatar 1992) is characterizing $\Eu(W, R)$ across positive rates $0 < R < C(W)$ for general DMCs. This manuscript addresses only a single symmetric binary channel ($\BSC_p$) and only the asymptotic neighborhood of zero rate ($R \to 0^+$). Half of the scaling (the $O(\sqrt{R})$ achievability bound) already follows from Telatar's 1992 positive-rate achievability formula; the converse could alternatively be derived from off-the-shelf Bernoulli/Rademacher Sudakov minoration (Talagrand 2021; Bednorz–Latała 2014) after Plotkin pruning and independent thinning (which also yields a sharper $\sqrt{p}$ prefactor as $p \to 0^+$ than $p(1-p)$); the explicit constants satisfy $C_p / c_p \gg 10^3$, leaving the exact leading constant undetermined; and the XOR translation symmetry and Plotkin step do not immediately generalize to asymmetric DMCs.

**Editorial response:** These limitations accurately bound the paper's scope and directly motivate publishing it as a **Note Preprint** (`paper_type: note`, Significance `3/5`) rather than a Full Paper. As a Note, it cleanly overcomes a genuine methodological barrier (breaking the $\sqrt{R/\log(1/R)}$ LP/packing distance-converse gap), establishes the exact zero-rate order on the canonical BSC, and contributes an elementary, self-contained, fully kernel-verified finite exponential-weights Bernoulli Sudakov minoration.

## Pass-2 Referee Audit & Revision Log (2026-12-06)

Fresh-context adversarial audit inspected `main.tex`, `references.bib`, `README.md`, `REVIEW.md`, the frozen problem statement, and all 9 Lean modules. All 4 blocking items and all 7 non-blocking polish items were resolved:
1. **[Blocking #1 — Fixed]** Corrected the algebraically erroneous MRRW1 formula in Section I (`h_2(1/2 - sqrt(1/4 - (1/2 - Delta)^2))` $\to$ `h_2(1/2 - sqrt(1/4 - Delta^2))`, noting $\delta(1-\delta) = 1/4 - \Delta^2$).
2. **[Blocking #2 — Fixed]** Replaced the misattributed `CsiszarKorner81` article entry in `references.bib` and `REVIEW.md` with the 1981 Academic Press textbook (*Information Theory: Coding Theorems for Discrete Memoryless Systems*).
3. **[Blocking #3 — Fixed]** Corrected the Lean declaration name for Lemma 1 in `REVIEW.md` from `variance_le_of_unitDifferences` to the actual `noiseVariance_le` (`Concentration.lean`), and added `Definition~\ref{def:eu}` and exact module names to the coverage map.
4. **[Blocking #4 — Fixed]** Reclassified track to **Note Preprint** (`paper_type: note`), logged the coordinator's 9/9 `leanchecker` replays, recompiled with 0 warnings/0 overfull hboxes, and registered in `build.py`.
5. **[Polish #1–#7 — Applied]** Updated Table 1 to `"Conditional-list (list-genie) converse"`, harmonized 1-indexed $Z_1$ in Lemma 1 and `[n] := \{1, \dots, n\}` in Section II, harmonized abstract divergence notation, noted $\sup \emptyset = 0$ in Definition 1 and strict positivity of the target exponent in Theorem 1, noted the $p(1-p)$ vs. $\sqrt{p}$ small-$p$ scaling in Open Problem 1, and refined BibTeX author formatting (`\.{I}. E. Telatar`, `G. D. {Forney, Jr.}`, `H. {Rumsey, Jr.}`).
