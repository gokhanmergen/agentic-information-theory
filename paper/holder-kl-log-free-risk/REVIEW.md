---
paper: holder-kl-log-free-risk
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: statistical-info-theory
review_rounds: 3
last_reviewed: 2026-12-07
verdict_summary: "Upgraded from a verified Note to a Full-Paper candidate: log-free O(n^(-beta/(beta+d))) in all dimensions, plus an exact one-dimensional critical Holder radius L0(beta)=Gamma(beta+2)/Gamma(alpha+1) with Theta rates on both sides for beta<=2 (slow side for all beta); every numbered result is mapped to a kernel-checked Lean declaration, but no fresh-context adversarial referee has yet reviewed the expanded manuscript."
next_steps: "Fresh-context adversarial referee pass on the expanded manuscript (line-by-line proofs, Lean map, novelty vs. Han-Jiao-Weissman-Wu and Ray-Schmidt-Hieber, Full Paper vs. Note decision); coordinator re-run of lake build and leanchecker on the HolderKlRadius*, HolderKlFastRate* and HolderKlLogFreeRisk* modules before any status change."
tags: [density-estimation, kl-divergence, minimax-risk, holder-class, critical-radius, metric-entropy, universal-prediction]
---

# Peer Review & Editorial Ledger: `holder-kl-log-free-risk`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`). The earlier verified Note (Rounds 1–2, 2026-12-06) has been expanded into a Full-Paper candidate. The expansion awaits a fresh-context adversarial referee, and this drafting agent does not self-accept.
- **Preprint category requested:** `Full-Paper Preprint`. Contribution-depth justification:
  - The paper now has two cohesive advances: the log-free upper bound in all dimensions, and an exact radius phase transition in one dimension. The second comes with matching Θ rates on both sides for β ≤ 2, the critical radius included, and with the slow side for every β > 0.
  - Each advance uses its own reusable ingredients: one-sided additive normalization; the sharp Taylor–mass inequality; the envelope-adapted dyadic cover with an expected-redundancy and chi-square bound; and an affinity hypercube bound for extended-valued KL.
  - The referee should test whether this depth suffices; see the Strongest Case for Rejection below.
- **Self-scores (drafting agent; to be replaced by the referee's):**
  - **Correctness & Rigor:** `5/5` pending referee. Every numbered result maps to a kernel-checked Lean declaration (map below). Proof texts were re-derived during drafting, and several constants were rechecked (boundary-layer slope, middle-region threshold s/(4s+1), affinity arithmetic, dyadic bookkeeping).
  - **Originality & Technical Novelty:** `4/5`. No source gives the constant L0(β), the KL dichotomy, or the critical-radius rate. Removing the log in (32.57) is new relative to Polyanskiy–Wu, who state that the gap is open. The individual tools (Taylor remainder, Kolmogorov–Tikhomirov entropy, predictive mixtures, Assouad-type bounds) are classical.
  - **Significance & Scope:** `4/5`, borderline. It settles an explicitly stated open gap in a major reference. It also shows that the radius-one class used there has the fast rate in dimension one for β ≤ 2. But the complete picture is one-dimensional, with β ≤ 2 for the fast side; β > 2 and d ≥ 2 are open.
  - **Clarity, Conciseness & Exposition:** `4/5`. The paper has a roadmap and a quantitative positioning subsection with a table; routine bookkeeping is in Appendices A–D; there is no repository leakage. The abstract has 246 words, close to the 250 limit.
- **Standalone compliance:** checked by grep. No `InfoTheory`, catalog, attempts, `REVIEW`, `leanchecker` or repository wording appears in `main.tex`. There is one formal-verification remark (Remark 2), and Remarks 3–4 and Conjecture 1 are explicitly labelled as not formally verified.
- **Build check:** `python3 scripts/check_papers.py --compile holder-kl-log-free-risk` (see Round 3).

## Strongest Case for Rejection (Mandatory Adversarial Check)

1. **Narrowness of the new part.**
   - The new threshold theory is one-dimensional, and the two-sided fast rate covers only β ≤ 2. For β > 2 below L0 the paper proves only that the rate lies between the two exponents. A strict AE could call this a careful 1-D case study, not a general theory.
   - *Response:* d = 1 and β ≤ 2 are exactly the range where nonnegative C^β functions have automatic root regularity (Glaeser; Ray–Schmidt-Hieber, Thm. 4). Beyond it, flatness must be imposed, and interior zeros can move (explicit example in Sec. VIII). The restriction therefore reflects a known structural barrier. It is not an artifact of the method.
2. **Classical ingredients.**
   - Taylor remainders, Kolmogorov–Tikhomirov entropy, Yang–Barron predictive mixtures and Assouad/affinity lower bounds are all standard. The fast lower bound (Theorem 3) is classical in content; only its extended-value KL form, with no floor, is new.
   - *Response:* the paper claims novelty for the exact constant L0(β), for the fact that the dividing notion is a fully degenerate zero rather than a floor, for the critical-radius fast rate, and for the log-free bound. It does not claim novelty for the lower bound of Theorem 3. Positioning Sec. I-B says this explicitly.
3. **Prior qualitative knowledge.**
   - Han–Jiao–Weissman–Wu (Ann. Statist. 2020, footnote 4) and Jiao–Gao–Han (NeurIPS 2018, Remark 1) already note that small radius forces a floor.
   - *Response:* their constant is a non-explicit embedding constant, there is no estimation rate, and their point is a floor. For 1 < β ≤ 2 no floor exists at any radius (2x lies in every class), yet the fast rate holds up to L0.
4. **Model dependence.**
   - The threshold depends on the seminorm-only class on [0,1]: no sup-norm bound, one-sided derivatives at the boundary. Classes with a full Hölder norm have different thresholds.
   - *Response:* this is the class of Polyanskiy–Wu Thm. 27.14 / §32.4 with general radius, so it is the natural one for the open problem attacked.
5. **Verdict of this self-check.** None of these objections is fatal for correctness. Objections 1–2 are the real risk for a Full Paper rating; a Note rating (Novelty/Significance 3) is a plausible referee outcome.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Prefixes: `LFR` = `InfoTheory.PaperProofs.HolderKlLogFreeRisk`, `RT` = `InfoTheory.PaperProofs.HolderKlRadiusThreshold`, `FR` = `InfoTheory.PaperProofs.HolderKlFastRate`. Coordinator reported (2026-12-07) independently re-running `lake build` and `lake env leanchecker` with exit 0 on the new modules. All modules end in `run_cmd` standard-axiom guards.

| Stated result in `main.tex` | Backing Lean declaration(s) | Verdict |
|---|---|---|
| Theorem 1(1) log-free upper bound | `LFR.minimax_forwardKL_upper` | `MATCH` |
| Theorem 1(2) pointwise redundancy | `LFR.pointwise_redundancy_upper` | `MATCH` |
| Theorem 2 slow lower bound, open zero cube, 0 ≤ L′ < L | `LFR.minimax_forwardKL_lower` | `MATCH` |
| Theorem 3 fast lower bound, all d, β > 0, L > 0 | `FR.minimax_forwardKL_fast_lower_dim` (via `FR.holderRisk_lower_fast`, `FR.exists_perturbationFamily`) | `MATCH` |
| Theorem 4(1) L0 = Γ(β+2)/Γ(α+1); special values | `RT.criticalRadius_eq_gamma`, `RT.criticalRadius_of_le_one`, `RT.criticalRadius_of_le_two` (definition `RT.criticalRadius` = (β+1)·∏(α+k)) | `MATCH` |
| Theorem 4(2) no open zero; null zero set (L ≤ L0) | `RT.no_open_zero_of_le_criticalRadius`, `RT.zeroSet_null_of_le_criticalRadius` | `MATCH` |
| Theorem 4(3) extremal family g_a | `RT.extremalDensity_mem`, `RT.extremalDensity_eq_zero` | `MATCH` |
| Theorem 4(4) open-zero hypothesis ⇔ L > L0 | `RT.exists_open_zero_iff` | `MATCH` |
| Theorem 5 slow Θ for L > L0, all β > 0 | `RT.minimax_forwardKL_slow_rate_one_dim` | `MATCH` |
| Theorem 6 fast upper bound, 0 < β ≤ 2, L ≤ L0 | `FR.minimax_forwardKL_fast_rate_upto_two` (cases `FR.minimax_forwardKL_fast_rate_le_one`, `FR.minimax_forwardKL_fast_rate_le_two`) | `MATCH` |
| Theorem 7 envelope-adapted dyadic cover | `FR.minimaxRisk_dyadic` (Lean allows any real γ; paper states γ ≥ 0) | `WEAKER` (paper weaker than Lean; acceptable) |
| Corollary 1 two-sided dichotomy, 0 < L ≤ L0 and L > L0 | `FR.minimax_forwardKL_theta_dichotomy_le_two` | `MATCH` |
| Lemma 1 one-sided domination; Cesàro risk | `LFR.blockMixture_smooth_dominates`; `LFR.risk_le_of_block_domination` (+ `prefixAverage_density`, `prefixAverage_bounds`) | `MATCH` |
| Lemma 2(1) expected redundancy | `FR.forwardRisk_le_log_card_add_kl` | `MATCH` |
| Lemma 2(2) chi-square bound | `FR.kl_normalized_le_chiSq` | `MATCH` |
| Lemma 3 flat Taylor bound | `RT.flat_taylor_bound` | `MATCH` |
| Lemma 4(1) order-0 mass inequality | `RT.mass_order_zero` | `MATCH` |
| Lemma 4(2) order-1 Taylor and mass inequality | `RT.taylor_order_one`, `RT.mass_order_one` | `MATCH` |
| Lemma 5 cell entropy, 0 < β ≤ 2 | `FR.cellEntropy_order_zero` (β ≤ 1), `FR.cellEntropy_order_one` (1 < β ≤ 2; exponent 1/(α+1) = 1/β) | `MATCH` |
| Proposition 1 cover-to-redundancy / risk | `LFR.blockRedundancy_of_uniformEntropy`, `LFR.minimaxRisk_of_uniformEntropy` | `MATCH` |
| Proposition 2 uniform entropy and sup bound | `LFR.holderDensities_uniformEntropy`, `LFR.holderDensity_bounded_of_uniformEntropy` | `MATCH` |
| Proposition 3 glued cell covers | `FR.minimaxRisk_of_cellCovers` | `MATCH` |
| Proposition 4 disjoint-cell hypercube bound | `LFR.minimaxRisk_ge_disjointCells` | `MATCH` |
| Proposition 5 affinity hypercube bound (Δ ≥ 0, η ≤ 1) | `FR.minimaxRisk_ge_affinityCells` (structure `FR.AffinityCellFamily`; + `FR.pair_klIntegrand_sqrt`, `FR.integral_min_likelihood_ge`) | `MATCH` |
| Proposition 6 mass inequality at a flat point; strict in interior | `RT.criticalRadius_le_of_flat`, `RT.criticalRadius_lt_of_flat_interior` | `MATCH` |
| Proposition 7(1)–(4) lower envelopes | `RT.envelope_of_le_one` (constant 1−2^−β), `RT.floor_of_lt_le_one`, `RT.envelope_critical_le_two`, `RT.envelope_subcritical_le_two` | `MATCH` |
| Remark 2 (formal verification) | — | remark |
| Remark 3 uniqueness of extremals | not formalized; labelled in text | `NONE` (remark only) |
| Remark 4 d ≥ 2 sufficient radius L0/d and β ≤ 1 threshold (d+β)/d | not formalized; labelled in text | `NONE` (remark only) |
| Conjecture 1 (β > 2) | — | conjecture |

Notes for the referee:
- `holderClass d β L` = `holderDensities d (⌈β⌉₊−1) (β−ℓ) L`. Membership requires an everywhere-nonnegative measurable density with unit integral and a C^ℓ extension, whose ordered coordinate derivatives of order ℓ satisfy the α-Hölder bound in the sup norm on the cube. This is Definition 2.
- `minimaxForwardRisk` is the infimum over jointly measurable estimators that output densities. Each estimator is evaluated by its supremum over the class of the `ENNReal` forward-KL risk with the `klIntegrand` convention, which is φ in (1).
- The fast Θ needs `0 < L`. For β ≤ 1 and L = 0 the class is the uniform density alone; see Remark 1.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

Round 3 sources were read by a literature sub-agent on 2026-12-07 and cross-checked against the manuscript wording. Rounds 1–2 sources are retained.

| Reference | Version inspected | URL or local file | Items checked |
|---|---|---|---|
| Polyanskiy & Wu (2025) | Author-posted version dated Aug. 16, 2024; CUP 2025, ISBN 978-1-108-83290-8 | `https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf` | Thm. 27.14 (class F_β(L,A), here L = 1, A = 1); §32.4 (32.56)–(32.58); quote "resolving the logarithmic gap in (32.57) remains open"; the lower-bound construction needs near-zero densities; no small-radius caveat |
| Yang & Barron (1999) | Published text, *Ann. Statist.* 27(5) | `https://people.eecs.berkeley.edu/~jordan/courses/210B-spring06/readings/yang-barron.pdf` | Prop. 1; §2.3 (KL within a log of Hellinger when densities may vanish); §2.4 Thm. 5 (product classes hg/∫hg) |
| Han, Jiao, Weissman & Wu (2020) | arXiv:1711.02141v4 (Nov. 11, 2019); *Ann. Statist.* 48(6):3228–3250 | `https://arxiv.org/abs/1711.02141` | "Radius of the Lipschitz ball" paragraph and footnote 4: a non-explicit L1(s,p,d) forces f ≥ 1 − 2C·L |
| Jiao, Gao & Han (2018) | arXiv:1711.08824v3 (Sep. 12, 2018); NeurIPS 2018 | `https://arxiv.org/abs/1711.08824` | Remark 1 (quoted: a too-small Hölder ball contains only densities bounded away from zero); torus class; no constant, no KL estimation |
| Ray & Schmidt-Hieber (2017) | arXiv:1510.09054v3 (Mar. 16, 2017); *Ann. Mat. Pura Appl.* 196(6):2091–2103 | `https://arxiv.org/abs/1510.09054` | Intro (flatness necessary for β > 2); Thm. 1; Thm. 4 (flatness automatic for β ≤ 2) |
| Ray & Schmidt-Hieber (2019) | arXiv:1802.03425v2 (Nov. 6, 2018); *Ann. Inst. H. Poincaré Probab. Statist.* 55(4):2195–2208 | `https://arxiv.org/abs/1802.03425` | Eq. (2), the pointwise rate n^(−β/(β+1)) + (f(x)/n)^(β/(2β+1)) for β ≤ 2, up to logs; failure for β > 2; full Hölder-norm class, no KL risk |
| Patschkowski & Rohde (2016) | arXiv:1408.4057v3 (Jan. 22, 2016); *Ann. Statist.* 44(1):255–287 | `https://arxiv.org/abs/1408.4057` | Thm. 3.1 (weighted pointwise lower bound, 0 < β ≤ 2); Thm. 3.3 (adaptive upper bound with (log n)^(3/2)); pointwise loss only |
| Bilodeau, Foster & Roy (2023) | arXiv:2109.10461v4; *Ann. Statist.* 51(2) | `https://arxiv.org/abs/2109.10461` | Example 3 (conditional Hölder class, KL rate up to logs) |
| Jia, Rakhlin & Polyanskiy (2025) | COLT 2025, PMLR 291 | `https://proceedings.mlr.press/v291/jia25a.html` | As in Rounds 1–2 |
| Birgé & Massart (1998); Birgé (1983); Kolmogorov & Tikhomirov (1959) | As in Rounds 1–2 | As in Rounds 1–2 | As in Rounds 1–2 |
| Glaeser (1963) | Bibliographic record (Ann. Inst. Fourier 13(2), doi 10.5802/aif.146); content via Ray & Schmidt-Hieber (2017), Intro | `https://doi.org/10.5802/aif.146` | Square-root theorem (cited for context only). **Referee: please confirm the page range 203–210 against the Numdam record.** |

Searches for an explicit critical radius, for Γ(β+2), or for KL rates as a function of L found no overlap. Queries are recorded in the attempt file.

## Round-by-Round Review Log

### Round 3 (2026-12-07, `claude-opus-5-5` — drafting/expansion to Full-Paper candidate; NOT an independent referee pass)
- **Scope of changes.**
  - Retitled the paper.
  - Added Theorems 3–7, Corollary 1, Lemmas 2–5 and Propositions 3, 5, 6 and 7. All are new results backed by the `HolderKlRadiusThreshold`, `HolderKlRadiusEnvelope`, `HolderKlFastRate`, `HolderKlFastRateLeTwo` and `HolderKlFastRateTheta` modules and their support directories.
  - Moved routine proofs (entropy, zero-cube bumps, cell entropy, dyadic bookkeeping) to Appendices A–D.
  - Rewrote Section I with quantitative positioning (four questions and Table I).
  - Added Han–Jiao–Weissman–Wu, Jiao–Gao–Han, Ray–Schmidt-Hieber (2017, 2019), Patschkowski–Rohde and Glaeser to the bibliography.
- **Statement fidelity checks performed.**
  - The fast Θ carries `0 < L`, as in Lean.
  - Theorem 6 has no lower restriction on L, matching Lean.
  - Theorem 4(4) uses `0 ≤ L′ < L` and an open interval inside [0,1], matching `exists_open_zero_iff`.
  - Envelope (1) uses Lean's constant 1−2^−β, half the pen-and-paper constant.
  - Proposition 5 keeps Lean's Δ/4 pairing constant and its (2(1−η)^n−1)/3 factor.
  - Theorem 7 restricts to γ ≥ 0, which is weaker than Lean.
- **Corrections made relative to the pen-and-paper attempts.**
  - The moving-zero example for β > 2 is now normalized correctly: 3(x−x0)²/(x0³+(1−x0)³). The attempt's prefactor 12 integrates to 4.
  - The middle-region constant follows the Lean route, giving s/(4s+1).
- **Claims reworded for caution.**
  - The paper does not claim that Polyanskiy–Wu (32.57) is wrong. It states that, in dimension one and for β ≤ 2, the radius-one class has the fast rate, so their lower bound requires a radius larger than one in that range.
- **Build.** `tectonic -X compile main.tex` reports 0 errors, 0 undefined references and 0 overfull hboxes. The `check_papers`/`stamp_paper_dates` results are recorded in the attempt file and the commit.
- **Open items for the referee.**
  1. Full line-by-line audit of the new proofs (Secs. V–VII, Apps. C–D).
  2. Independent unfolding of the Lean statements for Theorems 3–7 and Propositions 5–7.
  3. Full Paper vs. Note decision.
  4. Confirm the Glaeser page range.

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
- **Final disposition:** Verified as a Note (`editorial_status: t-it-ready`, `paper_type: note`).
