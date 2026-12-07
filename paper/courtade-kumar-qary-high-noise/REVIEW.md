---
paper: courtade-kumar-qary-high-noise
editorial_status: t-it-ready
accepted: 2026-12-06
paper_type: note
target_venue: "Note Preprint"
category: entropy-inequalities
review_rounds: 2
last_reviewed: 2026-12-06
human_contributors: []
verdict_summary: "Accepted as Note Preprint after Pass-2 fresh-context adversarial referee audit and full coordinator Lean 4 kernel replay (12/12 modules, standard axioms only). Proves the quantitative inverse-alphabet high-noise q-ary Courtade--Kumar inequality and exact dictator equality characterization for all q >= 2, n >= 1 on 0 < rho <= 2^{-17}/q with explicit fiberwise degree->=2 and rare-fiber deficits; both Pass-2 blocking items (removed orphaned q^{-5} abstract claim and fixed Minkowski tensorization display in Lemma 2) and all five polish items resolved."
next_steps: "Ready for publication; future work may sharpen the numerical constant 2^{-17} and develop non-perturbative methods beyond the O(1/q) Bregman barrier."
tags: [courtade-kumar, q-ary-symmetric-channel, high-noise, hypercontractivity, noise-stability, fourier-analysis]
---

# Peer Review & Editorial Ledger: `courtade-kumar-qary-high-noise`

## Editorial Verdict

- **Status:** **Accepted as Note Preprint** (`t-it-ready`, `paper_type: note`, accepted `2026-12-06`).
- **Four-Axis *IEEE T-IT* Scores (Post-Pass-2 Revision):**
  - **Correctness & Rigor:** `5 / 5` — Every numbered theorem, proposition, lemma, constant, edge case ($q=2, n=1, p_z=0, p_z=1, \varepsilon=0$), and proof step matches Lean 4 1-to-1; coordinator `lake build` and individual `lake env leanchecker` replays passed on all 12/12 modules (standard axioms `propext`, `Classical.choice`, `Quot.sound` only); both Pass-2 blocking items resolved.
  - **Originality & Technical Novelty:** `4 / 5` — First dimension-independent high-noise optimality, exact equality, and explicit fiberwise quantitative deficit theorem for $q$-ary Courtade--Kumar across all $q \ge 2, n \ge 1$ at the natural inverse-alphabet scale $\rho = O(1/q)$, featuring a self-contained finite first-crossing fourth-moment residual bound (Lemma 1).
  - **Significance & Scope:** `3 / 5` — Clean special-regime perturbative resolution ($\rho \le 2^{-17}/q$) on a single symmetric channel model with an intrinsic $O(1/q)$ Bregman-expansion barrier, naturally fitting the scope of an *IEEE T-IT* Note / Correspondence rather than a Full Paper.
  - **Clarity, Conciseness & Exposition:** `4 / 5` — Crisp, self-contained presentation with routine scalar entropy/concavity estimates in Appendix A and zero overfull hboxes.
- **Standalone compliance:** Zero repository/catalog leakage, 213-word single-paragraph abstract, complete IEEE-formatted bibliography with 0 uncited entries, plain date stamp, verbatim Alphabet Inc. employer disclaimer in `\section*{Acknowledgment}`.

## Coordinator Lean 4 Kernel Replay Verification

- **Build command:** `lake build InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise` (zero `sorry`, built-in `run_cmd` axiom guard verified all 9 top-level theorems and their full transitive dependency graph using only `[propext, Classical.choice, Quot.sound]`).
- **Kernel replays (`lake env leanchecker`):** **12 / 12 modules passed** individually:
  1. `InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise`
  2. `InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Channel`
  3. `InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Comparator`
  4. `InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Cubic`
  5. `InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Deficit`
  6. `InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Entropy`
  7. `InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Equality`
  8. `InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Hypercontractivity`
  9. `InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.IndependentSums`
  10. `InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Projection`
  11. `InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.RareFiber`
  12. `InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Spectrum`

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Exact Lean module & declaration(s) | Verdict |
|---|---|---|
| Section~\ref{sec:prelim} (fiber-score identity, orthogonal spectrum, & projection benchmark) | `Core.Channels`: `qarySC`, `mutualInfoQSC`; `Channel`: `kernel`, `noise`, `qarySC_kernel`, `fiber`, `mutualInfoQSC_eq_fiber_scores`; `Projection`: `mutualInfoQSC_projection_nats`, `q_mul_G_eq_frozen_rhs`; `Spectrum`: `component`, `variance_split`, `noise_comparator_second_moments`, `residual_noise_second_moment_le` | `MATCH` |
| Lemma~\ref{lem:residual-cube} (finite first-crossing residual 3rd-moment bound $\E\|J\|^3 \le 20\varepsilon$) | `IndependentSums`: `coordSum`, `totalVariance`, `excess`, `excess_crossing`, `residual_third_moment` | `MATCH` |
| Lemma~\ref{lem:hypercontractive} ($(2 \to 4)$-hypercontractivity at $t_q = 1/(2q^{1/4})$ & indicator 2nd moment) | `Hypercontractivity`: `avg_pow4_bound`, `avg_mix_sq`, `noise_fourth_moment`; `RareFiber`: `smoothing`, `noise_fourth_moment_smoothing`, `smoothing_indicator_second_moment` | `MATCH` |
| Proposition~\ref{prop:cubic} (comparator cubic-moment bound $\E\|H\|^3 \le 125\rho^3\varepsilon$) | `Cubic`: `fourth_to_third`, `abs_sub_cube_le`, `comparator_cubic_moment` | `MATCH` |
| Proposition~\ref{prop:fiber-deficit} (large-fiber Bregman deficit $\ge \rho^2\varepsilon / (6p)$) | `Deficit`: `comparator`, `avg_comparator_phi`, `deficit_of_moments`; `CourtadeKumarQaryHighNoise`: `fiber_deficit_of_cubic`, `fiber_deficit` | `MATCH` |
| Proposition~\ref{prop:rare-fiber} (rare-fiber tangent gap $\ge \rho^2/80$, including $p = 0$) | `RareFiber`: `tangent_ge_small`, `small_fiber_gap` | `MATCH` |
| Theorem~\ref{thm:main} (quantitative inverse-alphabet deficit, inequality, & exact dictator equality) | `CourtadeKumarQaryHighNoise`: `fiberPenalty`, `mutualInfoQSC_deficit_of_cubic`, `mutualInfoQSC_high_noise_deficit`, `mutualInfoQSC_high_noise`, `frozen_inequality_high_noise`; `Equality`: `projection_of_zero_highEnergy`; `Projection`: `mutualInfoQSC_projection_nats`, `q_mul_G_eq_frozen_rhs` | `MATCH` |
| Lemma~\ref{lem:scalar} (scalar chi-square, cubic Bregman, slope gap, strict concavity, tangent bounds) | `Entropy`: `phi_le_chiSquare`, `phi_bregman_le`, `comparator_log_gap`, `phi_ge_quadratic`; `Comparator`: `G`, `tangent`, `G_lt_tangent`, `tangent_zero_ge`, `G_ge_quadratic` | `MATCH` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL / source | Equations / theorems checked |
|---|---|---|---|
| Courtade & Kumar (2014) | Published IEEE T-IT 60(8), pp. 4515--4525 | `https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf` | Conjectures 1--2, Sec. IV (confirmed binary-only statement) |
| Samorodnitsky (2016) | Author revision (`arXiv:1508.01464v4`) & `arXiv:1510.08656` | `https://doi.org/10.1109/TIT.2016.2584625` | High-noise binary Theorem 1.2 |
| Pichler, Piantanida & Matz (2018) | Published AAP 28(5), pp. 3094--3101 | `https://doi.org/10.1214/18-AAP1383` | Theorem 1 (binary two-function bound) |
| Barnes & \"Ozg\"ur (2020) | Author version (`arXiv:2004.01277`) & ISIT record | `https://doi.org/10.1109/ISIT44484.2020.9174063` | Theorems 1--2 |
| Yu (2024) | arXiv author text (`arXiv:2410.10147`) | `https://arxiv.org/html/2410.10147` | Balanced binary local/computer-assisted range |
| Abawonse, H\k{a}z\l{}a & O'Donnell (2025) | arXiv preprint (`arXiv:2508.06940v1`) | `https://arxiv.org/html/2508.06940v1` | Product-space $L^r$ ($r \ge 2$) noisy norm comparisons |
| Chen et al.; Ky--Tran; Mahdavifar--Beirami; Kramer--Sa\u{g}lam (2026) | arXiv preprints (`2609.24931v2`, `2609.24184`, `2609.31797`, `2609.26444`, `2611.05430`) | `https://arxiv.org/html/2609.24931v2` | Binary full resolution & binary-only methods |

## Strongest Case for Rejection (Pass-2 Adversarial Referee)

> The theorem proves dictator optimality only in a narrow, ultra-high-noise perturbative window $0 < \rho \le 2^{-17}/q \approx 7.6 \times 10^{-6}/q$. Because local cubic Bregman expansion around the two-valued comparator $Q = p + \rho(F - p)$ incurs a relative error of order $\rho / p = \Theta(q\rho)$ for typical fibers of mass $p \asymp 1/q$, the proof architecture has a hard structural ceiling at $\rho = O(1/q)$ and does not bridge to intermediate or low noise for $q \ge 3$. The individual building blocks (orthogonal decomposition, $(2 \to 4)$ hypercontractivity, Bregman expansion, concave tangent separation) are classical, the absolute prefactor $2^{-17}$ is unoptimized, and the binary slice $q = 2$ was already resolved across all $0 < \rho < 1$ in 2026.

**Editorial response:** These limitations accurately bound the scope of the result and motivate publishing it as an **Accepted Note Preprint** (`paper_type: note`, Significance `3/5`) rather than a Full Paper. As a Note, it delivers the first dimension-independent $O(1/q)$ high-noise optimality, exact equality characterization, and explicit fiberwise quantitative stability bound for the $q$-ary Courtade--Kumar problem across all $q \ge 2$ and $n \ge 1$—where the 2026 binary proofs genuinely break down—backed by a crisp finite first-crossing residual moment bound and full Lean 4 kernel verification.

## Pass-2 Referee Audit & Revision Log (2026-12-06)

Fresh-context adversarial audit unfolded the frozen problem statement, `Core.Channels`, and all 12 Lean modules alongside `main.tex` and `references.bib`. Both blocking items and all 5 polish items were resolved:
1. **[Blocking #1 — Fixed]** Removed the orphaned `$q^{-5}$` internal-attempt reference from the Abstract (line 49), replacing it with a clean standalone statement grounded in the paper's $O(1/q)$ inverse-alphabet scaling.
2. **[Blocking #2 — Fixed]** Fixed the Minkowski integral inequality wording in Lemma 2 (line 248) to state the exact family $\bigl\{x' \mapsto (T_{t_q}^{(n)} g)(x_1, x')^2\bigr\}_{x_1 \in [q]}$ with the displayed mixed-norm inequality matching `avg_mix_sq`.
3. **[Track & Polish #1–#5 — Applied]** Reclassified track to **Note Preprint** (`paper_type: note`); extended $G_\rho(p)$ domain in Eq. (4) to $p > 0$ matching Lemma 3(4); sharpened Section VI's $[4]^2$ remark to state convex-order failure at *every* interior noise level $0 < \rho < 1$; noted `125` as a convenient upper bound for Proposition 2 in Proposition 1; added `q_mul_G_eq_frozen_rhs` to Theorem 1's Lean map row.
