---
paper: holder-kl-log-free-risk
editorial_status: t-it-ready
verified: 2026-12-07
paper_type: full-paper
human_contributors: []
target_venue: "Full-Paper Preprint"
category: statistical-info-theory
review_rounds: 4
last_reviewed: 2026-12-07
verdict_summary: "Accepted as a Verified Full-Paper Preprint after a fresh-context adversarial referee pass (Round 4): every proof step and every numbered result was re-checked against the kernel-verified Lean declarations, L0(beta)=Gamma(beta+2)/Gamma(alpha+1), the extremals, the critical-radius envelopes and the dyadic bookkeeping were confirmed numerically, and the paper delivers a log-free KL upper bound in all dimensions plus an exact one-dimensional radius dichotomy (Theta rates on both sides for beta<=2, slow side for all beta) that also shows the Polyanskiy-Wu (32.56)-(32.57) lower bounds fail for their radius-one class when d=1 and beta<=2; significance is borderline (4/5) because the fast side is limited to d=1 and beta<=2."
next_steps: "Coordinator: re-run lake build and lake env leanchecker on the HolderKlLogFreeRisk*, HolderKlRadius*, HolderKlCriticalEnvelope and HolderKlFastRate* modules (the Round 4 referee re-ran them with exit 0), then rebuild the site. Optional future work (non-blocking): exact rate for beta>2 at or below L0, the d>=2 threshold, and a formal corollary for the Hellinger risk."
tags: [density-estimation, kl-divergence, minimax-risk, holder-class, critical-radius, metric-entropy, universal-prediction]
---

# Peer Review & Editorial Ledger: `holder-kl-log-free-risk`

## Editorial Verdict

- **Status:** `Verified Full-Paper Preprint` (`t-it-ready`, `paper_type: full-paper`). This was decided by the Round 4 fresh-context adversarial referee. The drafting self-assessment of Round 3 is retained below the Round 4 entry for the record.
- **Preprint category:** `Full-Paper Preprint`. Contribution depth:
  - The paper makes three cohesive advances on one problem: the log-free upper bound in every dimension; an exact critical radius in one dimension, with the slow Θ rate for all β above it; and a matching fast Θ rate for β ≤ 2 at and below that radius, including the critical radius itself.
  - The fast side at the critical radius needs a new technical device, the envelope-adapted dyadic one-sided cover. A single uniform cover loses a logarithm there.
  - The results also show that the lower bounds stated in a standard textbook, Polyanskiy–Wu (32.56)–(32.57), fail for the radius-one class in that range.
- **4-Axis *IEEE T-IT* Referee Scores (Round 4, independent):**
  - **Correctness & Rigor:** `5/5`. All proofs were re-derived line by line, every numbered result matches a kernel-checked Lean declaration, and the build and leanchecker were re-run with exit 0.
  - **Originality & Technical Novelty:** `4/5`. The exact constant L0(β), the critical-radius fast rate and the envelope-adapted cover are new. The individual tools are classical.
  - **Significance & Scope:** `4/5`, borderline. It settles a gap stated as open in a major textbook and corrects that textbook's lower bound for its own class. The complete picture is limited to d = 1 and β ≤ 2.
  - **Clarity, Conciseness & Exposition:** `4/5`. The paper has a roadmap, a quantitative positioning subsection with a table, and routine mechanics in appendices. It is dense in places, but it is not a proof dump.
- **Standalone compliance:** zero codebase or catalog leakage, verified by grep. The abstract has 246 words, with no equations, citations or references.
- **Build check:** `python3 scripts/check_papers.py --compile holder-kl-log-free-risk` reports 0 errors and 0 warnings (45 manuscripts checked). The PDF is 19 pages.

## Strongest Case for Rejection (Mandatory Adversarial Check)

### Round 4 referee (independent)

1. **The new theory is a one-dimensional, β ≤ 2 case study, and the log-free upper bound uses classical tools.**
   - The log-free upper bound (Theorem 1) is a shifted proper cover plus a Cesàro predictive mixture, close in spirit to Yang–Barron mixtures and to one-sided "ratio covers". It was already accepted as a Note.
   - The exact threshold is an elementary Taylor-remainder and unit-mass computation.
   - The fast lower bound (Theorem 3) is classical in content.
   - What remains genuinely hard, the fast upper bound at the critical radius, is proved only for d = 1 and β ≤ 2.
   - On this view, a strict AE would call the paper a long Note.
2. **Why the objection is not fatal.**
   - The question is explicitly flagged as open in a major textbook (Polyanskiy–Wu, §32.4, "resolving the logarithmic gap in (32.57) remains open").
   - The paper answers it in a sharper form than asked. Under forward KL the rate is decided by the radius, through an explicit constant Γ(β+2)/Γ(α+1). Both sides are log-free, and the critical radius itself sits on the fast side.
   - Reaching the critical radius needs a technique that does not lose a logarithm against an envelope ∝ w^γ, the envelope-adapted dyadic cover. This is a real ingredient, not bookkeeping.
   - The results show that the textbook's stated lower bounds (32.56)–(32.57) fail for its own radius-one class when d = 1 and β ≤ 2. Its construction places densities of order ε on a sub-cube, which unit mass forbids at radius one. I verified this against the August 2024 author text, where F = F_β(1,1) has the seminorm-only Hölder condition and A = 1 is the cube side.
   - The β ≤ 2 restriction matches the known Glaeser/Ray–Schmidt-Hieber barrier, and the paper states it candidly, with a conjecture and an explicit obstruction.
3. **Residual risk.** Significance is the weakest axis (4/5, borderline). The decision would move to Note if the d ≥ 2 or β > 2 regimes were considered essential. I judge that the three cohesive advances, together with the textbook correction, meet the Full-Paper bar.

### Round 3 drafting self-check (retained)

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
| Glaeser (1963) | Bibliographic record (Ann. Inst. Fourier 13(2), doi 10.5802/aif.146); content via Ray & Schmidt-Hieber (2017), Intro | `https://doi.org/10.5802/aif.146` | Square-root theorem (cited for context only). **Round 4:** page range 203–210 confirmed via the Crossref record for doi 10.5802/aif.146 and the Polyanskiy–Wu bibliography entry [191]. |

Searches for an explicit critical radius, for Γ(β+2), or for KL rates as a function of L found no overlap. Queries are recorded in the attempt file.

## Round-by-Round Review Log

### Round 4 (2026-12-07, `claude-opus-5-5` — independent fresh-context adversarial referee)
- **Mathematical correctness (line by line).**
  - *Upper bounds.*
    - Lemma 1 (one-sided shift; the Cesàro/Jensen induction), Proposition 1 (δ = ½N^(−1/(1+a)) bookkeeping), Lemma 2 (expected redundancy; chi-square via ln Z ≤ Z−1) and Proposition 3: all re-derived.
    - In Proposition 3, r_i ≥ max(f, δ_k) on every cell containing x, and r_i ≤ f+2δ_k on the attaining cell.
  - *Lower bounds.*
    - Proposition 4: the a ln 2 pairing, and coincidence of the laws on the unseen-cell event.
    - Proposition 5: the pairing φ(a,q) ≥ (√a−√q)² via 2a(x−1−ln x); the overlap inequality ½(t−2)² ≥ 0; ∫min ≥ (2/3)(2(1−η)^n−1); the averaging gives mΔ(2(1−η)^n−1)/3.
    - Theorem 3: Δ = A²h^(2β+d)J/32 is conservative (the true value is /16); η = A²h^(2β+d)J dominates 1−∫√(f g); n η ≤ 1/8 for m = ⌈n^(1/(2β+d))⌉ and small A; the final constant is A²J/(128·8^(2β+d)).
    - Appendix B: the bump geometry is disjoint inside U_i, m^d p = k m^(−β) ≤ ½, and (1−p)^n ≥ ½.
  - *Threshold.*
    - Lemma 3, Proposition 6 (∫|x−x0|^β = m_{β+1}(x0)/(β+1); strictness needs L > 0, which follows from L0 > 0), and Theorem 4(1)–(4) were all re-derived.
    - Cantor–Bendixson: difference quotients along the perfect kernel make every point of P flat.
    - The g_a derivative constant β(β−1)⋯(β−ℓ+1) = ρ_ℓ(α).
  - *Envelopes (Proposition 7).*
    - (1)–(2): concavity of 1−m_{β+1}; Lean's 1−2^(−β) is half the pen-and-paper constant and is correctly printed.
    - (3): the boundary layer, from (A) and u ≤ 0 ⇒ f′ ≥ 4y−5y² > y on (0,¼]; the middle region, from |f′| ≤ f/s+½, 3/8 ≤ f(1+1/(4s))+1/8 ⇒ f ≥ s/(4s+1).
    - (4): c = ηx1/4 contradiction in both cases s = x and s = x1.
  - *Cell entropy (Appendix C).* The rescaled u lies in [1, 2L+1] (or [1, 2E+1]) and has seminorm L/Z ≤ L. The three δ/3 errors were checked, and so was |φ′| ≤ 2B+2E.
  - *Dyadic cover (Theorem 7, Appendix D).* No hidden logarithm.
    - The KL term is ∫H = O(δ0²) because 2s−γ > −1.
    - The entropy main term is δ0^(−1/β)/N = N^(−2β/(2β+1)) because s < β.
    - The O(log²N)/N remainder is absorbed by (1+ln N)² ≤ (2/ε+1)²N^ε, with ε = 1/(2β+1).
    - δ_K ≤ δ0/N because Ks ≥ ⌊log2 N⌋+1.
    - Parameter choices: (γ, s) = (1, β/2) for β ≤ 1 and (2, 1) for 1 < β ≤ 2.
  - *Other checks.*
    - β > 2 example: 3(x−x0)²/(x0³+(1−x0)³) integrates to 1, while prefactor 12 integrates to 4. It has zero seminorm for ℓ ≥ 2.
    - Remark 4: the multi-dimensional normalisation (β+1)/(d(1−a)^(β+1)) gives seminorm L0/(d(1−a)^(β+1)) for ℓ ≥ 1.
- **Independent numerics** (scratch script, not in the repository):
  - (β+1)∏(α+k) = Γ(β+2)/Γ(α+1) at 12 values of β, including β = 2.5, 3.7 and 5.5, with special values β+1, β(β+1) and (k+1)!.
  - Grid sup of the ℓ-th-derivative Hölder ratio of g_a equals L0/(1−a)^(β+1), and the mass is 1, for β ∈ {0.4, 1, 1.6, 2, 2.7, 3, 4.3} and a ∈ {0, 0.3}.
  - Critical-radius family θg_a+(1−θ)2x: f/w² stays at least 3, above the proof constant; f/w → 0, which confirms that the quadratic order is needed.
  - Dyadic sums divided by N^(1/(2β+1)) stay bounded up to N = 10^12.
- **Hölder convention.** Paper and Lean agree: ordered coordinate derivatives of order ℓ, the sup-norm ‖x−y‖∞^α, and derivatives within the closed cube. This is exactly the condition ‖D^(ℓ)f(x)−D^(ℓ)f(y)‖∞ ≤ L‖x−y‖∞^α of Polyanskiy–Wu, Thm. 27.14, with A the cube side and no sup-norm bound.
- **Lean gate.**
  - *Definitions unfolded.* `holderClass` / `IsHolderDensity` (`ContDiffOn ℝ ℓ g (cube d)`, `iteratedFDerivWithin` on `Pi.single` directions, the sup norm on `Fin d → ℝ`); `klIntegrand` = φ; `IsEstimator` (joint measurability, density output); `minimaxForwardRisk` (inf over estimators of the sup of `ENNReal` risk); `IsHolderProfile`; `criticalRadius` = (β+1)·`risingFrom α ℓ`.
  - *Statements compared against the paper's wording.*
    - `minimax_forwardKL_upper` / `_lower`: the paper's 0 ≤ L′ < L.
    - `minimax_forwardKL_fast_lower_dim`: L > 0.
    - Envelopes: the paper's (L ≤ L0), (L ≥ 0), (L ≤ L0) and (0 ≤ L < L0).
    - `minimax_forwardKL_fast_rate_upto_two`: no lower bound on L.
    - `minimax_forwardKL_theta_dichotomy_le_two`: 0 < L ≤ L0 and L > L0.
    - `minimaxRisk_dyadic`: any real γ, so the paper is weaker.
    - `exists_open_zero_iff`: any real L.
    - `cellEntropy_order_one`: exponent 1/(α+1) = 1/β.
    - The remaining map rows were spot-checked.
  - *Kernel checks.* `lake build` of all seven entry modules succeeded (6367 jobs, exit 0; only linter warnings). `lake env leanchecker` on the seven entry modules and on all 37 `HolderKl*Support/*` modules returned exit 0. All entry modules carry `run_cmd` standard-axiom guards. The overall map verdict is MATCH (Theorem 7 WEAKER). No overclaim was found.
- **Literature.**
  - Re-read Polyanskiy–Wu (author version, Aug. 16, 2024): Thm. 27.14 class definition; §32.4 F ≡ F_β(1,1); (32.55)–(32.58); the lower-bound construction "f_i(x) = ε + h_i(2x) on [0,½]^d … extend smoothly"; the "remains open" sentence; footnote 7 citing Glaeser.
  - Searched for later work on KL density estimation with vanishing densities or radius-dependent rates. No overlap was found. The closest items are Patschkowski–Rohde and Zhao–Lai (kNN KL estimators), and Compton–Lugosi–Mourtada–Qian–Zhivotovskiy, arXiv:2602.16142 (2026). The last proves ratio covers for finite mixtures, a related one-sided-domination idea, but treats no Hölder classes and no radius threshold.
  - Neither the constant Γ(β+2)/Γ(α+1) nor the radius dichotomy appears in the sources checked. Section I's positioning is fair and quantitative.
- **Fixes made by the referee** (recompiled; `check_papers` clean):
  1. Remark 1 claimed that the rate is decided by whether a density can be "fully degenerate". That is false as stated: (β+1)x^β is fully degenerate at the endpoint 0 when L = L0, yet the rate is fast. It now reads "fully degenerate at an interior point", matching the strict inequality of Proposition 6.
  2. In Section I, the paper now also notes that Polyanskiy–Wu's squared-Hellinger lower bound (32.56), from which (32.57) is derived, needs a radius larger than one in the same range, and why their construction fails. This is stated in prose, using their own "KL dominates squared Hellinger" step; no new numbered claim is made.
  3. "1 < β < 2" was changed to "1 < β ≤ 2" in the comment after Proposition 7, since the example also works at β = 2.
  4. `references.bib`: added pages 3156–3167 to Jiao–Gao–Han (NeurIPS 2018), taken from the NeurIPS proceedings metadata.
- **Required fixes before acceptance:** none outstanding.
- **Optional (non-blocking) suggestions:**
  - (a) Cite the 2026 ratio-cover paper as related one-sided-domination work.
  - (b) A Lean corollary for the Hellinger risk would let the textbook correction be stated as a numbered result.
  - (c) Remark 4 also implies that, for β ≤ 1, the radius-one class has a floor in every dimension, since 1 < (d+β)/d. This would extend the textbook remark to all d once formalized.
- **Disposition:** `t-it-ready`, `paper_type: full-paper`, verified 2026-12-07.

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
