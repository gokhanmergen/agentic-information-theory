# Strict Suboptimality of the Cuff–Su–El Gamal Single-Letter Outer Bound for Cascade Rate–Distortion with Side Information

**Plain-language summary:** In a three-node relay chain for lossy compression, a source is described to a middle node that also sees correlated side information, and the middle node must then pass a description on to a final node; a well-known single-letter formula of Cuff, Su, and El Gamal (2009) bounds the rates such a chain can achieve, and this paper asks whether that bound is actually attainable. It shows that it is not: the bound implicitly lets the reconstruction carry free randomness that real (deterministic) codes cannot exploit, and for finely quantized Gaussian sources this costs the second link an arbitrarily large amount of extra rate. The manuscript is unrefereed and AI-generated; an independent AI review (REVIEW.md) re-derived the four theorems and found no error, but notes that novelty is not established, that it refutes the repository's formal problem statement rather than a published conjecture, that the smallest-alphabet thresholds are only numerical, and that no Lean proof exists yet.

## Abstract

We prove that the Cuff–Su–El Gamal (2009) single-letter outer bound for three-node cascade lossy source coding with side information exclusively at the intermediate node (`R₁ ≥ I(X; U | Y)`, `R₂ ≥ I(X, Y; X̂)` with `U - X - Y` and `X - (U, Y) - X̂`) is **strictly loose** for finite-alphabet discrete memoryless sources and single-letter distortion measures, with an **unbounded** rate gap in `R₂` as alphabet size grows. This disproves the frozen formal problem statement `InfoTheory.Problems.CascadeRateDistortionSideInfo.Statement`.

## Main Theorems

- **Theorem 1 (Tensorization & Multi-Letter Operational Characterization):** Proves exact tensorization of `cascadeOuterBound` and an exact multi-letter deterministic characterization of `IsCascadeAchievable`, isolating *local randomness* (`H(X̂ | X, Y) > 0`) as the sole structural separation between the outer bound and operational achievability.
- **Theorem 2 (Continuous Quadratic-Gaussian Operational Converse):** Viewing `P(X^n | M₁ = m₁, Y^n = y)` as a Gaussian-damped exponential family in `θ = y / σ_N²`, the posterior-mean map `y ↦ T^n(m₁, y) = E[X^n | M₁ = m₁, Y^n = y]` is a global `C^∞` diffeomorphism onto an open subset of `ℝ^n` with Jacobian `σ_N⁻² Cov(X^n | M₁ = m₁, Y^n = y) ≻ 0`. Change of variables for differential entropy forces
  $$R_2 \ge \frac{1}{2}\log_2 \frac{v_0^2}{\sigma_N^2 (D_G - v_0)} \to +\infty \quad \text{as } R_1 \downarrow R_{\mathrm{WZ}}(D_G)$$
  (with `v₀ = σ_{X|Y}² 2^{-2 R₁}`, sharpened by `+ ½ log₂(1 + σ_N⁻² 2^{-2 R₁})` via Shannon's EPI), whereas the continuous Gaussian outer-bound witness attains finite `R₂* = ½ log₂[(1 - D_G) / (D_G (1 - D_G / σ_{X|Y}²))]`.
- **Theorem 3 (Finite-Alphabet Pullback & Unbounded-Gap Disproof):** Pulling back operational codes for a uniformly quantized Gaussian source on `K = 2M + 1` levels onto Theorem 2 proves an unbounded rate gap `½ log₂(1/Δ) - O(1) → +∞` as `Δ → 0`, and yields a purely analytical, zero-quadrature disproof at `Δ = 5×10⁻³, L = 9.0` (`K = 3601`) without EPI (gap `+0.15804` bits; `+0.44925` bits with EPI). Lloyd–Max numerical quadrature lowers the observed threshold to `K = 96` (with EPI) and `K = 200` (without EPI).
- **Theorem 4 (Binary Erasure Side Information):** At the Wyner–Ziv corner `R₁ = ε(1 - h₂(D/ε))` for `X ~ Bern(1/2)` and binary erasure side information `Y`, derives the exact identity `R₂^{CSE} - R₂^{outer} = I(E; X̂ | V) + ε I(U; X̂ | X, V, E = 1)` and proves a universal closed-form strictly positive gap separating the entire convexified Cuff–Su–El Gamal inner bound from `cascadeOuterBound`.

## Reproduction Instructions

### 1. Re-run all numerical verifications (Tables I–III)

From the repository root:

```bash
.venv/bin/python3 attempts/cascade-rate-distortion-side-info/code/verify_analytical_constants.py
.venv/bin/python3 attempts/cascade-rate-distortion-side-info/code/lloyd_max_counterexample.py
```

### 2. Compile the LaTeX manuscript

From `paper/cascade-rate-distortion/`:

```bash
/opt/homebrew/bin/tectonic main.tex
```

## Honest Editorial Assessment

- **Novelty verdict:** Strong candidate for *IEEE Transactions on Information Theory* (or arXiv `cs.IT` + ISIT/IT-Trans submission) after a direct human check of the extended arXiv PDF of Cuff–Su–El Gamal (`arXiv:0905.1883`). Prior solved quadratic-Gaussian cascade settings assume either stronger side information at Node 3 (Vasudevan–Tian–Diggavi, Allerton 2006, `X - Z - Y`) or side information at *both* Node 1 and Node 2 (Permuter–Weissman, IEEE TIT 2012; Chia–Permuter–Weissman, IEEE TIT 2012). For side information exclusively at Node 2 (Cuff–Su–El Gamal, ISIT 2009), neither the strict suboptimality (with unbounded gap) of `cascadeOuterBound` nor the exponential-family Jacobian diffeomorphism converse proving `R₂ → +∞` at the Wyner–Ziv corner appears in the surveyed 2006–2026 literature.
- **Mathematical rigor:** All four theorems have complete, self-contained proofs. Every measure-theoretic subtlety in Theorem 2 (`L¹` integrability of `ln det Σ`, `ln p_{T^n}`, `ln p_{T^n | X̂^n}`, dominated convergence for cumulant differentiation, global injectivity + IFT diffeomorphism, and isotropic Gaussian comparison in Step 5) and every edge case in Theorem 3 (`D_G(δ, 0) ≤ v₀` boundary, exact Markov preservation) has been audited and tightened. Theorem 4 was upgraded from extreme-scheme evaluation to a universal closed-form lower bound over the entire convexified Cuff–Su–El Gamal inner bound.
- **Remaining open problems & limitations:**
  1. Finding a computable single-letter characterization of the exact operational cascade rate–distortion region `R_op` remains open.
  2. Proving a direct discrete operational converse for the 3-symbol binary erasure source (Conjecture 1) remains open.
  3. Lean 4 formalization of `disproof : ¬ InfoTheory.Problems.CascadeRateDistortionSideInfo.Statement` is not yet written because multivariate change of variables for differential entropy and exponential-family Hessian differentiation are not yet in `InfoTheory.Bridge`; Theorem 3 Part 2 (which avoids EPI) serves as a direct blueprint.
