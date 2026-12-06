---
paper: holder-kl-log-free-risk
editorial_status: t-it-ready
accepted: 2026-12-06
paper_type: note
human_contributors: []
target_venue: "AI (Agentic) Trans. Inf. Theory (Note)"
category: statistical-info-theory
review_rounds: 2
last_reviewed: 2026-12-06
verdict_summary: "Accepted as a Note: resolves the logarithmic gap in forward KL minimax risk for seminorm-only Hölder densities without a density floor across all dimensions, smoothness orders, and radii, backed 100% by 22/22 kernel-replayed Lean 4 modules."
next_steps: "Accepted as a Note; all 22 backing Lean 4 modules are kernel-replayed and all Round 2 referee revisions are incorporated."
tags: [density-estimation, kl-divergence, minimax-risk, holder-class, metric-entropy, universal-prediction]
---

# Peer Review & Editorial Ledger: `holder-kl-log-free-risk`

## Editorial Verdict

- **Status:** `Accepted as a Note`
- **Target venue:** `AI (Agentic) Trans. Inf. Theory (Note)` — concise, sharp resolution of the $(\ln n)^{d/(\beta+d)}$ gap in nonparametric forward KL risk across all $(d, \beta, L)$ via one-sided additive normalization of proper uniform covers, together with a self-contained uniform entropy proof and a matching open-zero-cube lower bound. Appropriate as a **Note** rather than a Full Paper because the three ingredients (Kolmogorov–Tikhomirov sup-norm entropy, Bayes predictive averaging, and hypercube bump packing) have classical roots and their synthesis is tight and self-contained.
- **4-Axis Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `5/5` (all proofs and 22/22 Lean 4 modules independently kernel-replayed; B1–B2 and M1–M6 resolved)
  - **Originality & Technical Novelty:** `3/5` (sharp, clean synthesis resolving a published open log-gap plus seminorm-only uniform entropy and the normalization-radius caveat; squarely fits a Note)
  - **Significance & Scope:** `3/5` (resolves a clean gap in nonparametric forward KL density estimation across all $(d, \beta, L)$ with matching lower bounds and pointwise redundancy)
  - **Clarity, Conciseness & Exposition:** `4/5` (concise, self-contained, zero repository/catalog leakage, quantitative prior-art table)
- **Standalone compliance:** Verified (zero repository/catalog/Lean-internal identifiers in `main.tex`, abstract 205 words, all 7 BibTeX entries cited and verified).
- **Build check:** `python3 scripts/check_papers.py --compile holder-kl-log-free-risk` — `0 errors, 0 undefined refs/citations, 0 overfull hboxes`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Case against publication:** Each individual ingredient is classical—Kolmogorov–Tikhomirov (1959) sup-norm metric entropy of Hölder balls, Yang–Barron (1999, Thm. 2) Cesàro averaging of sequential Bayesian predictors over a KL cover, and Assouad/hypercube disjoint-bump lower bounds. Once one writes down the two-line additive shift $S_\delta g = (g + \delta)/(1 + \delta)$, converting a proper $L^\infty$ $\delta$-cover into a pointwise likelihood-domination cover of factor $1 + \delta$ is elementary. A strict editor could argue that this is a short textbook remark rather than a standalone research publication.
- **Why this does not warrant rejection as a Note (while ruling out Full Paper):** First, the $(\ln n)^{d/(\beta+d)}$ gap in Polyanskiy–Wu (2025, §32.4, eq. (32.57)) remained explicitly open in a major modern reference precisely because standard analyses route through Hellinger covers and Hellinger-to-KL comparison inequalities. Second, closing the problem rigorously for the *seminorm-only* normalized class $\mathcal{F}_{d,\beta,L}$ involves two genuine analytical points beyond a two-line shift: (a) deriving automatic $L^\infty$-boundedness and proper uniform entropy purely from unit-mass normalization plus the top-order seminorm, and (b) identifying the exact normalization-radius floor obstruction (Remark 1: why small $L$ enforces a uniform floor and the faster $n^{-2/3}$ rate, requiring an open-zero-cube slack hypothesis for the slower $n^{-\beta/(\beta+d)}$ lower bound) together with an extended-value pairing proof valid against estimators that may output zero. As a concise, completely machine-checked **Note**, the contribution clears the bar cleanly.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Coordinator independently ran `lake build InfoTheory.PaperProofs.HolderKlLogFreeRisk` (`Build completed successfully`, 6,271 jobs, trailing `run_cmd` standard-axiom guard passed) and individual `lake env leanchecker` on all **22/22** modules (`HolderKlLogFreeRisk` + 21 `HolderKlLogFreeRiskSupport/*` modules), all passing with standard axioms `[propext, Classical.choice, Quot.sound]` only.

| Stated result in `main.tex` | Backing Lean declaration(s) | Verdict |
|---|---|---|
| Theorem 1(1) (Minimax forward KL risk on $\mathcal{F}_{d,\beta,L}$) | `InfoTheory.PaperProofs.HolderKlLogFreeRisk.minimax_forwardKL_upper` (shares witness constant $C = K \cdot 2^{d/\beta} + 1/2$ with Theorem 1(2)) | `MATCH` |
| Theorem 1(2) (Pointwise block redundancy on $\mathcal{F}_{d,\beta,L}$) | `InfoTheory.PaperProofs.HolderKlLogFreeRisk.pointwise_redundancy_upper` | `MATCH` |
| Theorem 2 (Matching lower bound under open zero cube) | `InfoTheory.PaperProofs.HolderKlLogFreeRisk.minimax_forwardKL_lower` | `MATCH` |
| Lemma 1(1) (One-sided shifted cover domination) | `InfoTheory.PaperProofs.HolderKlLogFreeRisk.blockMixture_smooth_dominates` (+ `smoothCenter_density`, `smoothCenter_floor`) | `MATCH` |
| Lemma 1(2) (Cesàro predictor risk conversion) | `InfoTheory.PaperProofs.HolderKlLogFreeRisk.risk_le_of_block_domination` (+ `measurable_prefixAverage`, `prefixAverage_density`, `prefixAverage_bounds`) | `MATCH` |
| Proposition 1(1) (Cover-to-redundancy reduction) | `InfoTheory.PaperProofs.HolderKlLogFreeRisk.blockRedundancy_of_uniformEntropy` | `MATCH` |
| Proposition 1(2) (Cover-to-risk reduction) | `InfoTheory.PaperProofs.HolderKlLogFreeRisk.minimaxRisk_of_uniformEntropy` | `MATCH` |
| Proposition 2 (Uniform entropy & $L^\infty$ bound of $\mathcal{F}_{d,\beta,L}$) | `InfoTheory.PaperProofs.HolderKlLogFreeRisk.holderDensities_uniformEntropy` + `holderDensity_bounded_of_uniformEntropy` | `MATCH` |
| Proposition 3 (Disjoint-cell hypercube lower bound) | `InfoTheory.PaperProofs.HolderKlLogFreeRisk.minimaxRisk_ge_disjointCells` (+ `pair_klIntegrand_lower`) | `MATCH` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Polyanskiy & Wu (2025) | Publisher chapter listing + matching author-posted revision (Aug. 16, 2024) | `https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf` | Thm. 27.14 & (27.35), Thm. 32.1 & (32.7), §32.4 & (32.56)–(32.58) |
| Yang & Barron (1999) | Published journal text (*Ann. Statist.* **27**(5):1564–1599) | `https://people.eecs.berkeley.edu/~jordan/courses/210B-spring06/readings/yang-barron.pdf` | Thm. 2, (2)–(4), Cor. 1, §2.3–§2.4, Thm. 5, §3.1 |
| Birgé & Massart (1998) | Journal record + published restatements (published PDF inaccessible, author upload malformed text layer) | `https://www.jstor.org/stable/3318720`; `https://link.springer.com/article/10.1007/s42973-026-00243-x` (§4.4); `https://pmc.ncbi.nlm.nih.gov/articles/PMC4427574/` (App. C) | Lemma 5, (7.5)–(7.6), Thm. 3 |
| Birgé (1983) | Published metadata & standard citation (*Z. Wahrscheinlichkeitstheorie verw. Gebiete* **65**(2):181–237) | `https://doi.org/10.1007/BF00531607` | Classical bounded-below Hölder Hellinger/KL rate |
| Kolmogorov & Tikhomirov (1959) | Standard English translation metadata (*Amer. Math. Soc. Transl. Ser. 2*, vol. 17, pp. 277–364) | Classic metric entropy reference | $\varepsilon$-entropy of Hölder balls |
| Bilodeau, Foster, & Roy (2023) | Published journal / arXiv:2109.10461 (*Ann. Statist.* **51**(2):762–790) | `https://arxiv.org/abs/2109.10461` | Thms. 1–2, §3.4 Example 3 |
| Jia, Rakhlin, & Polyanskiy (2025) | COLT 2025 PMLR vol. 291, pp. 2958–3016 / arXiv:2503.17823 | `https://proceedings.mlr.press/v291/jia25a.html` | (3)–(4), Thm. 1, Thm. 6, §3.2 |

## Round-by-Round Review Log

### Round 1 (2026-12-06, `gemini-neon` — drafting & Lean alignment)
- Drafted standalone Note `paper/holder-kl-log-free-risk/main.tex` with every stated theorem, proposition, and lemma matched 1-to-1 against `InfoTheory.PaperProofs.HolderKlLogFreeRisk` (independently built and 22/22 `leanchecker`-replayed).
- Compiled cleanly with Tectonic (0 errors, 0 warnings, 0 overfull hboxes).

### Round 2 (2026-12-06, independent fresh-context referee)
- **Independent re-verification:** Unfolded all 9 stated results against `HolderKlLogFreeRisk.lean` and all 21 `HolderKlLogFreeRiskSupport/*.lean` modules (all 9 confirmed `MATCH`), verified all edge cases ($\ell = 0$, $\alpha = 1$, $n = 0$ vs. $n = 1$, $a = 0$ / $b = 0$ in $\phi$, $L_0 = 0$, boundary points, Remark 1's $f_0$), and audited bibliography and standalone compliance.
- **Blocking issues identified & resolved:**
  1. **B1 (Section I & Table 1 algebraic slip):** Fixed the Polyanskiy–Wu eq. (32.57) upper bound from $(n^{-1}\log n)^{\beta/(\beta+d)}$ to $n^{-\beta/(\beta+d)}(\ln n)^{d/(\beta+d)}$ so the stated upper bound and the $(\ln n)^{d/(\beta+d)}$ gap match algebraically for all $(\beta, d)$.
  2. **B2 (`JiaRakhlinPolyanskiy2025` citation):** Added `pages = {2958--3016}` and matched the published PMLR vol. 291 author order (`Z. Jia, A. Rakhlin, and Y. Polyanskiy`).
- **Minor & polish issues identified & resolved:**
  1. **M1:** Extended Definition 2 to $L \ge 0$ so Theorem 2's $0 \le L_0 < L$ is well-defined at $L_0 = 0$.
  2. **M2:** Split $\ell = 0$ vs. $\ell \ge 1$ in Proposition 2 Step 1, using the order-$(\ell-1)$ Lagrange remainder minus the $\ell$-th Taylor term and noting $\|\xi - p_i\|_\infty \le \|x - p_i\|_\infty$ and $1/\ell! \le 1$.
  3. **M3 & M4:** Specified the $\ell$-linear operator norm induced by $\|\cdot\|_\infty$ and $\|e_{u_q}\|_\infty = 1$ in Theorem 2's proof, stated the $C^\ell$ extension $g_b$ and vanishing of $D^\ell v_{i,b_i}$ outside $\overline{B}_\infty(z_{i,b_i}, h)$, renamed bumps $u_{i,b_i} \to v_{i,b_i}$ to avoid colliding with multi-index $u$, and distinguished $\{x : \varphi(x) \neq 0\} = B_\infty(0,1)$ from closed support $\supp(\varphi) = \overline{B}_\infty(0,1)$.
  4. **M5 & M6:** Added explicit `"for every n >= 0"` in Lemma 1(2), expanded the Lemma 1(2) Lean map in `REVIEW.md` with the `Predictor.lean` declarations, and standardized author initials across all 7 entries in `references.bib`.
  5. **P1–P4:** Unified `\ln` throughout `main.tex`, renamed segment parameter $\tau$ and cluster $\mathcal{C}_g$ in Proposition 2, clarified strict positivity of $Q_N$ after Theorem 1(2), and specified origin-centered closed balls in Proposition 2 Step 3.
- **Final disposition:** Accepted as a Note (`editorial_status: t-it-ready`, `paper_type: note`).
