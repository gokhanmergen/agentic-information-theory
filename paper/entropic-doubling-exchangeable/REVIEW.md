---
paper: entropic-doubling-exchangeable
editorial_status: t-it-ready
verified: 2026-12-07
paper_type: note
human_contributors: []
target_venue: "Note Preprint"
category: entropy-inequalities
review_rounds: 2
last_reviewed: 2026-12-07
verdict_summary: "Verified Note Preprint (Round 2, 2026-12-07): all numbered results—subspace-lattice submodularity and GL(n,F_2) invariance of extremal minimizers, block/exchangeable four-subspace reduction, strict diagonal concavity of F(u,u) via Cauchy MVT, general latent-variable comparison m(X) <= C_Bern D(X) + (C_Bern+1/2)E, and sharp exchangeable asymptotic constant C_Bern with dependent Hamming-sphere attainment—are kernel-verified across 8 Lean 4 modules (2,074 lines, leanchecker verified); all 3 Round 2 blocking prose/rounding/notation items resolved; 4-axis scores 5/4/3/4."
next_steps: "Verified; coordinator Lean 4 build, standard-axiom guards, and leanchecker replays passed across all 8 modules (2026-12-07). Open directions: small-doubling exchangeable regime D(P_n)=O(log n) and attaining-profile rigidity."
tags: [entropic-ruzsa-distance, pfr, entropic-doubling, submodularity, mrs-gerber-lemma, exchangeable, hamming-spheres]
---

# Peer Review & Editorial Ledger: `entropic-doubling-exchangeable`

## Editorial Verdict

- **Status:** `Verified Note Preprint` (`t-it-ready`, `paper_type: note`, verified 2026-12-07 after Pass 2 fresh-context adversarial referee review and resolution of all 3 blocking items)
- **Preprint category:** `Note Preprint` — delivers genuinely original, clean structural theorems (`Novelty = 4/5`, `Exposition = 4/5`, `Correctness = 5/5`), while `Significance = 3/5` reflects that the hardest small-doubling PFR regime $D(P_n)=O(\log n)$ and the universal constant remain open and that Theorems 1–2 and Theorems 3–4 are structurally adjacent rather than fused into a single proof of small-doubling PFR.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, post-revision):**
  - **Correctness & Rigor:** `5/5` (all numbered theorems and lemmas match kernel-verified Lean 4 proofs 1-to-1 across 8 modules; all 3 Round 2 prose/rounding/notation fixes applied)
  - **Originality & Technical Novelty:** `4/5` (subspace-lattice submodularity forcing exact $\mathrm{GL}(n,\mathbb{F}_2)$ invariance of extremal Ruzsa minimizers; general latent-variable comparison combining XOR total-correlation subadditivity, information-set extraction, Mrs. Gerber's Lemma, and Cauchy-MVT diagonal strict concavity)
  - **Significance & Scope:** `3/5` (sharp asymptotic resolution of exchangeable large-doubling laws $\log_2(n+1)=o(D(P_n))$ with dependent Hamming-sphere attainment and exact 4-subspace reduction; small-doubling $D=O(\log n)$ and universal $C_*$ remain open)
  - **Clarity, Conciseness & Exposition:** `4/5` (crisp 13-page IEEEtran Note with zero repository leakage and transparent formalization boundaries)

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict referee could object that: (1) Theorems 1–2 (submodularity, $\mathrm{GL}(n,\mathbb{F}_2)$ invariance, and the 4-subspace reduction) are structurally decoupled from Theorems 3–4 (which use only the elementary quotient identity Theorem 1(1)); (2) the core PFR constant barrier lives in the small-doubling regime $D(P_n)=O(\log n)$, whereas $\log_2(n+1)=o(D(P_n))$ places exchangeable laws in a conditionally near-product regime where recovering the one-bit constant $C_{\mathrm{Bern}}$ is structurally natural; and (3) individual building blocks ($S_n$-invariant subspaces of $\mathbb{F}_2^n$, quotient identity, type-class cardinality bound) are elementary.

**Why the manuscript clears the Verified Note Preprint bar:** Submodularity of $W\mapsto d[P;U_W]$ yielding exact $\mathrm{GL}(n,\mathbb{F}_2)$ symmetry of extremal minimizers answers a clean structural question beyond approximate orbit localization (Abbe et al. 2024); Theorem 3 holds for completely general finite latent representations without symmetry; and Theorem 4 proves the exact sharp asymptotic constant $C_{\mathrm{Bern}}$ with attainment by dependent Hamming spheres. Scores `5/4/3/4` fit **Verified Note Preprint** squarely.

## Paper-to-Lean Verification Map (§1.6)

All Lean declarations reside in `InfoTheory.PaperProofs.EntropicDoublingExchangeable` (and `EntropicDoublingExchangeableSupport/*`), verified by the coordinator with `lake build`, `lake env leanchecker` across all 8 modules, and per-module `run_cmd` standard-axiom guards (`propext`, `Classical.choice`, `Quot.sound` only).

| Stated result in `main.tex` | Backing Lean declaration(s) | Verdict |
|---|---|---|
| Theorem 1(1), quotient identity $d[P;U_W]=H(q_W X)+\frac{1}{2}\dim W-\frac{1}{2}H(X)$ | `subspaceCost_eq_ruzsaDist`, `nearestDistance_isLeast` | `MATCH` |
| Theorem 1(2), submodularity of $H(q_W X)$, $d[P;U_W]$, and dual projection entropy | `projectionEntropy_eq_evaluations`, `quotientEntropy_submodular`, `projectionEntropy_submodular`, `subspaceCost_submodular` | `MATCH` |
| Theorem 1(3), minimizer sublattice, unique least/greatest $W_{\min}\le W_{\max}$, $\mathrm{GL}(n,\mathbb{F}_2)$ invariance | `IsMinimizer.inf_sup`, `minimizers_extremal`, `subspaceCost_map`, `extremal_minimizers_invariant` | `MATCH` |
| Theorem 2(1), block-invariant interval inclusion $B_J\le W\le T_J$ & minimizer confinement | `blockLower_le_upper`, `blockInvariant_mem_interval`, `blockExchangeable_minimizer` | `MATCH` |
| Theorem 2(2), surjective block quotient $T_J/B_J \cong \mathbb{F}_2^b$ | `blockInterval_quotient` | `MATCH` |
| Theorem 2(3), exchangeable four-subspace reduction $\{\{0\}, R_n, P_n, \mathbb{F}_2^n\}$ | `exchangeable_minimizer` | `MATCH` |
| Lemma 1, symmetry/separate convexity of $F$, strict diagonal concavity of $F(u,u)$, $g(1/2)>0$, secant bound | `bitSumEntropy_comm`, `bitSumEntropy_convex_left`, `bitSumEntropy_strictConcave_diagonal`, `bernoulliGain_half_pos`, `bernoulliConstant_pos`, `bernoulliGain_secant` | `MATCH` |
| Theorem 3, general latent-variable bounds $|m-M_0|\le E/2$, $|D-D_0|\le E$, $M_0\le C_{\mathrm{Bern}} D_0$, $m\le C_{\mathrm{Bern}} D + (C_{\mathrm{Bern}}+1/2)E$ | `totalCorrelation_xorLaw_le`, `doubling_latent_bound`, `exists_informationSet`, `nearestDistance_latent_bound`, `latent_bounds_of_joint`, `marginalDistance_le_bernoulli`, `nearestDistance_le_bernoulli` | `MATCH` |
| Theorem 4(1), single Hamming sphere $\mathrm{TC}(U_{S_k})\le 2\log_2(n+1)$ and $(m,D)$ errors | `sphereLaw_exchangeable`, `entropy_sphereLaw`, `sphereLaw_coord_mass`, `sphereLaw_totalCorrelation_le`, `sphere_errors` | `MATCH` |
| Theorem 4(2), exchangeable mixture error $E\le 3\log_2(n+1)$ & non-asymptotic bound | `exchangeable_eq_mixture_spheres`, `sphereMixture_error_le`, `exchangeable_bernoulli_bound` | `MATCH` |
| Theorem 4(3), asymptotic upper bound $\limsup m(P_n)/D(P_n)\le C_{\mathrm{Bern}}$ | `exchangeable_asymptotic_upper` | `MATCH` |
| Theorem 4(4), sharpness via dependent Hamming spheres $k_n=\lfloor h^{-1}(1/2)n\rfloor$ | `sphere_asymptotic_sharp` | `MATCH` |
| Remark 1, numerical $C_{\mathrm{Bern}}\approx 1.1707587808 < 2$, binomial-mode refinement, $b$-block extension | None; explicitly labelled not formally verified in Lean 4 | `REMARK` |

## Primary-Source Literature Verification Log (§1.3)

| Reference | Version inspected | URL / DOI | Checked claims |
|---|---|---|---|
| Gowers, Green, Manners, & Tao (2025) | *Ann. Math.* 201(2):515–549 (arXiv:2311.05762) | `https://arxiv.org/abs/2311.05762` | Theorem 1.8: $d[X;U_H]+d[Y;U_H]\le 11 d[X;Y]$ (symmetric diagonal constant $5.5$) |
| Liao (2024) | arXiv:2404.09639 | `https://arxiv.org/abs/2404.09639` | Theorem 4: two-variable constant $10$ (symmetric constant $5$) |
| Song & Yue (2026) | arXiv:2608.30336v2 (unrefereed preprint) | `https://arxiv.org/abs/2608.30336` | Cor. 4.17: $1257363397/400000000 < 3.14341$ (outward-rounded up; marked unrefereed) |
| Wyner & Ziv (1973) | *IEEE Trans. Inf. Theory* IT-19(6):769–772 | Classic journal source | Mrs. Gerber's Lemma (convexity of $u\mapsto h(h^{-1}(u)\star p)$) |
| Jog & Anantharam (2014) | *IEEE Trans. Inf. Theory* 60(7):3773–3786 (arXiv:1207.6355) | `https://doi.org/10.1109/TIT.2014.2317692` | Binary EPI on groups of order $2^n$ |
| Madiman & Kontoyiannis (2018) | *IEEE Trans. Inf. Theory* 64(1):77–92 | `https://doi.org/10.1109/TIT.2016.2620470` | Entropy sumset bounds and Ruzsa divergence |
| Abbe, Sandon, Shashkov, & Viazovska (2024) | arXiv:2411.13493v2 | `https://arxiv.org/abs/2411.13493` | Orbit-localization for approximately symmetric subspaces in Reed–Muller setting |
| Tao (2010), Cover & Thomas (2006) | *Combin. Probab. Comput.* 19(4):603–639; 2nd ed. Wiley | Standard primary sources | Entropic Ruzsa distance; binary type-class cardinality lower bound (Thm. 11.1.3) |

## Round-by-Round Review Log

### Round 1 (2026-12-07, drafting pass)
- Drafted standalone `main.tex`, `references.bib`, and `README.md` directly from the 8 kernel-verified Lean 4 modules in `EntropicDoublingExchangeable*`.

### Round 2 (2026-12-07, independent fresh-context adversarial referee)
- **Pre-fix scores:** Correctness `4/5`, Novelty `4/5`, Significance `3/5`, Exposition `4/5`.
- **Blocking items identified and resolved:**
  1. Corrected outward rounding of Song–Yue (2026) upper bound from `3.1434` to `3.14341` (and exact fraction `1257363397/400000000`) on line 73 and Table I.
  2. Fixed conditional-entropy double-expectation notation ($s_i = H(X_i\mid T) = \mathbb{E}_T[H((K_T)_i)]$, $D_0 = \sum_i H(X_i+X_i'\mid T,T') - \sum_i s_i$) and inserted the missing `"independent"` hypothesis in Theorem 3 Step 4.
  3. Repaired Theorem 2(1)'s permutation step (`distinct indices i, j`, applying permutation to vector $e_{i_0}+e_{j_0}$ rather than conjugating, noting $e_i+e_i=0$).
- **Non-blocking polish applied:** Renamed extremal minimizers $L,G \to W_{\min},W_{\max}$ (eliminating reuse of $L$), defined $\pi_W$ explicitly in Theorem 1(1), changed `"four-element set"` to `"set"` in Theorem 2(3), changed `$(0,1)$` to `$[0,1)$` in Lemma 1(2), moved `$n\ge 1$` inside Theorem 4(1)–(2), harmonized theorem-counting prose, added explicit `Remark~\ref{rem:extensions}` pointers next to decimal `C_Bern`, and populated exact URLs in `REVIEW.md`.
- **Post-revision disposition:** **Verified Note Preprint** (`t-it-ready`, `paper_type: note`, scores `5/4/3/4`).
