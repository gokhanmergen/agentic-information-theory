---
problem: cascade-rate-distortion-side-info
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This file is a formalization blueprint for `paper/cascade-rate-distortion/main.tex`. The target is
`theorem disproof : ¬ InfoTheory.Problems.CascadeRateDistortionSideInfo.Statement`. No Lean was
run. The blueprint extends `2026-11-28-claude-opus-5-5-lean-disproof-plan.md` and does not repeat
its finished parts.

**Route decision.**
- **Theorem 3 (finite-alphabet quantized-Gaussian counterexample) is the only route.**
- Theorem 4 (BEC) cannot refute `Statement` at all. It separates $\mathcal R_{\rm out}$ from the CSE
  *inner bound*, not from the operational region. The operational claim is the paper's own open
  Conjecture 1.
- No cheap finite counterexample is known. See Claim 5 of the 2026-11-28 plan: every
  Bridge-provable converse single-letterizes into `cascadeOuterBound`.

**What exists.** `attempts/cascade-rate-distortion-side-info/lean/` already proves
`not_statement_of_gaussian_converse_and_witness : H_G → H_W → ¬ Statement`. It is at
`Cascade/Eta.lean:175`, with standard axioms only. Two hypotheses remain:
- **H_G**, the Gaussian operational converse (paper Theorem 2, basic bound);
- **H_W**, the witness bounds (paper Theorem 3, items 1–4).

**Verdict: NO-GO for one focused session.**
- Estimated remaining size: 5,000–10,000 lines.
  - H_G is 3,500–7,000 lines even with the simplifications below.
  - H_W is 1,500–3,000 lines.
- **Hardest step:** the exponential-family Jacobian step of Theorem 2 (Step 4). It needs:
  - differentiation under the integral sign twice, so that ∇T = Σ;
  - global injectivity of the posterior-mean map;
  - a Jacobian change-of-variables inequality on ℝⁿ.

**New in this blueprint.**
- **(a)** Steps 4–5 of Theorem 2 collapse into **one Gibbs inequality in y-space** against a
  Jacobian-weighted Gaussian mixture. This removes:
  - the density of $T^n$;
  - $h(T^n)$ and $h(T^n\mid\hat X^n)$;
  - the posterior densities $r_c$;
  - the $L^1$ bookkeeping of the paper's Step 5.
- **(b)** Steps 1–2 become explicit-formula Gibbs inequalities, because the posterior density is
  explicit.
- **(c)** Every constant check uses existing patterns (`gap_numeric`, Reduction.lean:145).

**No mathematical error found** in Theorems 2–3; details in §6. The REVIEW.md weaknesses are about
novelty and literature only.

## 1. Paper theorems and what to formalize

| item | content | formalize? |
|---|---|---|
| Thm 1 | tensorization of $\mathcal R_{\rm out}$; multi-letter $\mathcal R_{\rm op}$ | NO (not needed for the disproof) |
| **Thm 2** | Gaussian cascade converse $R_2\ge\frac12\log_2\frac{v_0^2}{\sigma_N^2(D_G-v_0)}$; EPI sharpening | **YES, basic bound only** (= H_G). EPI is not needed: margin 0.158 bits ≫ 0 |
| **Thm 3** | quantized source, witness in $\mathcal R_{\rm out}$, operational gap at $K=3601$ | **YES** (glue done; H_W remains) |
| Thm 3 Part 1 | unbounded gap as $\Delta\to0$ | NO (not needed) |
| Table II | Lloyd quantizers | NO (floating point, labelled non-rigorous) |
| Thm 4 / Conj 1 | BEC inner–outer separation | NO: **cannot** give `¬ Statement` |

**Lean target.** Write `lean/InfoTheory/Solutions/CascadeRateDistortionSideInfo.lean` containing
`theorem disproof : ¬ Statement := not_statement_of_gaussian_converse_and_witness H_G H_W`, with
the attempt modules moved to `Solutions/CascadeRateDistortionSideInfoSupport/`.

## 2. Exact Lean objects (repo definitions)

The frozen objects in `Problems/CascadeRateDistortionSideInfo.lean`:
- `IsCascadeAchievable P d R₁ R₂ D` (:10) holds iff:
  - `0 ≤ R₁ ∧ 0 ≤ R₂`;
  - ∀ε>0 ∃N>0 ∀n≥N, with `M_i = max 1 ⌊2^{n(R_i+ε)}⌋`, there exist
    `enc₁ : (Fin n → X) → Fin M₁`, `enc₂ : Fin M₁ → (Fin n → Y) → Fin M₂` and
    `dec : Fin M₂ → Fin n → Xhat`;
  - such that `∑_{xy} ∏ P(xy i) · (1/n) ∑_i d (xy i).1 (dec … i) ≤ D + ε`.

  This matches paper Definition 1 exactly: expected per-letter distortion, all large n.
- `cascadeOuterBound P d D` (:28) is the set of `(R₁,R₂)` with:
  - `0 ≤ R₁, R₂`;
  - some `kU > 0` and `Q : ProbDist (X × Y × Fin kU × Xhat)`;
  - `Q.map (·.1, ·.2.1) = P`;
  - `I(U;Y|X) = 0`, encoded `condMutualInfo (Q.map (t.2.2.1, t.2.1, t.1)) = 0`;
  - `I(X;X̂|U,Y) = 0`;
  - `E d ≤ D`;
  - `R₁ ≥ I(X;U|Y)`;
  - `R₂ ≥ I(X,Y;X̂)`.

  This matches CSE Thm 4.1 and paper Definition 2.
- `Statement` (:44) quantifies over `Fin kX × Fin kY` sources and `Distortion (Fin kX) (Fin kXh)`.
  `Distortion` is at Core/SourceCoding.lean:20: `dist`, plus `nonneg`.
- Core: `condMutualInfo` (Core/Entropy.lean:127) and `mutualInfo` (:123) are in bits (`log2`),
  and so are rates. Consistent.
- **Mismatch check: none.** The witness `X̂` alphabet is the Δ-grid, which is `Fin 3601` as
  `Fin kXh`. The relay map is `paperG` (Reduction.lean:106). `U` is `Fin (2Mδ+1)`.

Attempt objects, already compiled:
- Glue.lean:
  - `witnessDist` (:154);
  - `mem_cascadeOuterBound_of_witness` (:256);
  - `CascadeCodeConverse` (:285);
  - `not_isCascadeAchievable_of_codeConverse` (:294);
  - `not_statement_of_facts` (:312).
- Pullback.lean:
  - `RealCascadeConverse μ Φ` (:113), stated with a lower Lebesgue integral in `ℝ≥0∞` over
    `Measure.pi (fun _ => μ)` and requiring measurable `f₁` and `f₂ m`;
  - `cascadeCodeConverse_of_real` (:133).
- Reduction.lean:
  - `gaussPairLaw` (:86), the law of `(X, X+N)`;
  - `gridQ` (:53), `quantSource` (:96), `paperW` (:100), `paperG` (:106);
  - `gaussPhi r₁ r₂ = v₀ + v₀² 2^{-2r₂}` with `v₀ = 2^{-2r₁}/2` (:112);
  - `gap_numeric` (:145).
- Eta.lean: `eta_bound` (:140) proves `H_η`.

**H_G, exactly:** `RealCascadeConverse gaussPairLaw gaussPhi`. This is paper (16) with
$\sigma_N=1$ and $\sigma^2_{X|Y}=\frac12$, rearranged to distortion form:
$D_G\ge v_0+v_0^2 2^{-2R_2}$.

## 3. The converse H_G, step by step, Lean-oriented

Fix `n > 0`, measurable codes `f₁ : ℝⁿ → Fin M₁` and `f₂ m : ℝⁿ → Fin M₂`, and `g : Fin M₂ → ℝⁿ`,
with `M₁ ≤ 2^{n r₁}` and `M₂ ≤ 2^{n r₂}`. Work in nats; σ_N = 1. Write:
- $A_m=f_1^{-1}(m)$;
- $\varphi_n$ for the standard Gaussian density on ℝⁿ;
- $E_m(y)=\int_{A_m}e^{y\cdot x-\|x\|^2}dx$.

The posterior of $X^n$ given $(M_1=m,Y^n=y)$ has the **explicit** density
$\pi_{m,y}(x)=\mathbf 1_{A_m}(x)e^{y\cdot x-\|x\|^2}/E_m(y)$.

Notation:
- $T(m,y)=\int x\,\pi_{m,y}$ is the posterior mean;
- $\Sigma(m,y)$ is the posterior covariance;
- $\hat x(m,y)=g(f_2(m,y))$;
- $\mathcal C=g(\mathrm{Fin}\,M_2)$, the codeword set, $|\mathcal C|\le M_2$.

The MSE is
$\mathrm{MSE}=\frac1n\sum_m\int\!\!\int \mathbf 1_{A_m}(x)\,\|x-\hat x(m,y)\|^2\,p(x,y)\,dx\,dy$
with $p(x,y)=\varphi_n(x)\varphi_n(y-x)$.

If $\mathrm{MSE}=\infty$ there is nothing to prove. That is why the lower-integral form of
`RealCascadeConverse` is convenient.

**S0 (setup and reduction to finitely many m).**
- Only $m$ with $\lambda(A_m)>0$ matter: the others carry zero mass.
- Then $E_m(y)\in(0,\infty)$ for all $y$. It is positive because $\lambda(A_m)>0$; it is finite by
  the Gaussian bound $e^{y\cdot x-\|x\|^2}\le e^{\|y\|^2/4}$.
- Express all expectations via `lintegral` against `withDensity` measures. This avoids
  integrability side conditions until the very end.
- Tools: Mathlib `MeasureTheory.Measure.pi`, `lintegral_prod`, `withDensity`.
- Bridge: `awgnNoise_eq_withDensity_gaussianPdf1D` (Bridge/GaussianConverse.lean:632) and
  `lintegral_awgnNoise_eq_volume` (:642) give the noise as a density on ℝⁿ.
- Effort: about 600 lines.

**S1+S2 (Gibbs form of "E log det Σ ≥ n log v₀").** Claim:
$\sum_m P(m)\,\mathbb E[\ln\det\Sigma(m,Y)\mid m]\ \ge\ n\ln\tfrac12-2\ln M_1$, that is,
$\ge n\ln v_0$ when $M_1\le 2^{nr_1}$.

Proof in two pointwise Gibbs inequalities. Both are KL ≥ 0 between explicit densities on ℝⁿ.
1. For fixed $(m,y)$, take Gibbs of $\pi_{m,y}$ against $\mathcal N(T,\Sigma)$. This gives
   $h(\pi_{m,y})\le\frac12\ln((2\pi e)^n\det\Sigma)$, the Gaussian max-entropy bound. It needs
   $\Sigma\succ0$: $\lambda(A_m)>0$, so $A_m$ is not contained in a hyperplane.
2. Average over $(M_1,Y)$. The identity $\pi_{m,y}(x)=p(x\mid y)/P(m\mid y)$ on $A_m$ gives
   $\mathbb E\,h(\pi_{M_1,Y})=h(X^n\mid Y^n)-H(M_1\mid Y^n)$. Here $h(X|Y)=\frac n2\ln(\pi e)$
   for $\sigma^2_{X|Y}=\frac12$. Also $H(M_1\mid Y)\le\ln M_1$: finite Gibbs pointwise in $y$,
   `Finset` sum, no measure theory.

Tools:
- Mathlib KL nonnegativity, `MeasureTheory.integral_llr_add_sub_measure_univ_nonneg`
  (InformationTheory/KullbackLeibler/Basic.lean:146);
- as a lighter alternative to Mathlib's KL, Gibbs pointwise via `Real.log_le_sub_one_of_pos`
  (Mathlib Analysis/SpecialFunctions/Log/Basic.lean:306): $\ln(q/p)\le q/p-1$, then integrate
  against $p$.

The multivariate Gaussian log-density is explicit. The Bridge only has the isotropic case,
`diffEntropy_isotropicGaussian` (Bridge/ContinuousIT.lean:430). For general Σ, write
$\ln\mathcal N(T,\Sigma)(x)=-\frac12(x-T)^\top\Sigma^{-1}(x-T)-\frac12\ln\det(2\pi\Sigma)$ and
use $\mathbb E[(X-T)^\top\Sigma^{-1}(X-T)]=n$ (trace identity, Mathlib `Matrix.trace_mul_comm`).

Effort: about 900 lines.

**S3 (Pythagoras + AM–GM).**
1. $\mathrm{MSE}=\frac1n\mathbb E\,\mathrm{tr}\Sigma+\frac1n\mathbb E\|T-\hat X\|^2$. The cross term
   vanishes pointwise in $(m,y)$, because $\hat x$ is constant in $x$ and
   $\int(x-T)\pi_{m,y}=0$. No conditional expectation is needed.
2. Then $\frac1n\mathrm{tr}\Sigma\ge(\det\Sigma)^{1/n}$, by AM–GM on eigenvalues:
   - `Real.geom_mean_le_arith_mean_weighted` (Mathlib Analysis/MeanInequalities.lean:128);
   - `Matrix.IsHermitian.det_eq_prod_eigenvalues` (Analysis/Matrix/Spectrum.lean:193);
   - `trace_eq_sum_eigenvalues` (:240);
   - `Matrix.PosDef.eigenvalues_pos` (Analysis/Matrix/PosDef.lean:84).
3. Then $\mathbb E(\det\Sigma)^{1/n}\ge\exp(\frac1n\mathbb E\ln\det\Sigma)\ge v_0$, by Jensen for
   `exp`: `ConvexOn.map_integral_le` (Analysis/Convex/Integral.lean:196).

Effort: about 500 lines.

**S4+S5, replaced by a single Gibbs inequality in y-space (new; avoids $h(T)$).** Fix $m$. Let
$\Phi_m(y)=T(m,y)$ and $s>0$. Define the subprobability density on ℝⁿ
$$q_m(y)=\frac1{|\mathcal C|}\sum_{c\in\mathcal C}\varphi_{c,s}(\Phi_m(y))\,\det D\Phi_m(y),\qquad \varphi_{c,s}=\mathcal N(c,sI_n).$$

(i) $\int q_m\le1$. This is the change of variables for the injective $C^1$ map $\Phi_m$:
$\int\varphi_{c,s}(\Phi_m(y))\,|\det D\Phi_m(y)|\,dy=\int_{\Phi_m(\mathbb R^n)}\varphi_{c,s}\le1$.
Use Mathlib `lintegral_image_eq_lintegral_abs_det_fderiv_mul`
(MeasureTheory/Function/Jacobian.lean:1184), with `s = univ`. It needs `HasFDerivWithinAt`
and `InjOn`.

(ii) Gibbs: $-\int p_{Y|m}\ln p_{Y|m}\le-\int p_{Y|m}\ln q_m$.

(iii) Pointwise, $q_m(y)\ge|\mathcal C|^{-1}\varphi_{\hat x(m,y),s}(\Phi_m(y))\det D\Phi_m(y)$ because
$\hat x(m,y)\in\mathcal C$. Hence
$-\ln q_m(y)\le\ln M_2+\frac n2\ln(2\pi s)+\frac{\|T-\hat x\|^2}{2s}-\ln\det D\Phi_m(y)$.

(iv) $D\Phi_m(y)=\Sigma(m,y)$ for σ_N = 1. This is the exponential-family identity, and it is the
**hard core**:
- $\psi_m(\theta)=\ln E_m(\theta)$ is $C^2$, with $\nabla\psi_m=T$ and $\nabla^2\psi_m=\Sigma$;
- differentiate under the integral with domination $|x|^k e^{R|x|-|x|^2}$:
  `hasFDerivAt_integral_of_dominated_of_fderiv_le` (Mathlib Analysis/Calculus/ParametricIntegral.lean:222), applied twice.

(v) Injectivity:
$(\Phi(y_1)-\Phi(y_2))\cdot(y_1-y_2)=\int_0^1 v^\top\Sigma v>0$, by the FTC along the segment
(`intervalIntegral.integral_eq_sub_of_hasDerivAt`). An alternative is strict convexity of
$\psi_m$, which gives strict monotonicity of the gradient.

(vi) $h(Y\mid m)\ge h(N^n)=\frac n2\ln(2\pi e)$. Here $p_{Y|m}=\mathbb E[\varphi_n(\cdot-X)\mid m]$
and $u\mapsto-u\ln u$ is concave. Apply Jensen pointwise in $y$, then integrate:
`ConcaveOn.le_map_integral` (Mathlib Analysis/Convex/Integral.lean:205).

Combine (ii)+(iii)+(vi), average over $m$, and set $s=\frac1n\mathbb E\|T-\hat X\|^2$:
$$\tfrac n2\ln(2\pi e)\le\ln M_2+\tfrac n2\ln(2\pi e s)-\mathbb E\ln\det\Sigma .$$
With S1+S2 this gives $s\ge v_0^2M_2^{-2/n}\ge v_0^2 2^{-2r_2}$. With S3:
$\mathrm{MSE}\ge v_0+v_0^22^{-2r_2}=$ `gaussPhi r₁ r₂`. ∎

This bypasses the paper's density of $T^n$, the $(u\ln u)_+$ argument, and Step 5's $r_c$
densities.

Effort:
- (i),(ii),(iii),(vi): about 800 lines;
- (iv),(v): 1,500–3,000 lines. This is the hardest part: multivariate parametric integrals,
  `fderiv` of a vector-valued parametric integral, symmetric PD Hessian.

**H_G total: about 3,500–7,000 lines.**

## 4. The witness H_W and numerics

H_W (Eta.lean:175, hypothesis 2) needs, for some `δ` and `Mδ`:
- distortion `≤ 0.2545`;
- `I(X;U|Y) ≤ 0.504`;
- `I(X,Y;X̂) ≤ 1.296`.

All three are on `witnessDist quantSource (paperW δ Mδ) (paperG δ Mδ)`. The paper's proof
(Theorem 3, items 2–4) uses mixed discrete–continuous quantities ($h(X_\Delta+W\mid Y_\Delta)$,
$I(X_\Delta,Y_\Delta;Z_{\rm hat})$) and the limit $\delta\to0$. The repo has neither.

**Recommended redesign (from the 2026-11-28 plan, made concrete).** Replace the continuous `W` by
a finite discretized Gaussian `W_Δ` on the Δ-grid, truncated at ±L. Then everything is a finite
`ProbDist`, and:
- **R₁:** $I(X;U\mid Y)\le H(U\mid Y)-H(U\mid X,Y)$ with $U=X+W_\Delta$ exactly on a lattice.
  Then $H(U\mid X,Y)=H(W_\Delta)$, a finite sum. Bound $H(U\mid Y)$ by the **discrete** max-entropy
  bound on a lattice: Gibbs against a discretized Gaussian with matched second moment. This is a
  finite KL ≥ 0, `klDivergence_nonneg` (Bridge/Mathlib.lean:225).
- **R₂:** similarly $I(X,Y;\hat X)\le H(\hat X)-H(\hat X\mid X,Y)$. Lower-bound
  $H(\hat X\mid X,Y)$ by $H$ of the discretized $W_\Delta/2$ after rounding. Rounding a lattice
  variable by a deterministic map may lose entropy. Pick `X̂ = (U + Y/2)/2` on a grid where this
  map is injective (a Δ/4-grid) to avoid rounding.
- **D:** Minkowski in $L^2$ of finite sums, as in the paper item 3.

Each item is a finite but huge sum: 3601² × |U| terms, so it cannot be evaluated by `decide`. The
proofs must be analytic: Gaussian-sum bounds (Poisson-summation-free), e.g.
$\sum_k e^{-k^2\Delta^2/2v}\Delta\le\sqrt{2\pi v}+\Delta$ by monotone comparison with the integral.

Constants then close with `gap_numeric`-style rational bounds (Reduction.lean:145):
`2^y ≥ 1 + y log 2` and `0.6931471803 < log 2 < 0.6931471808`.

Estimate: 1,500–3,000 lines.

**Numerics already certified:** `eta_bound` (H_η) and `gap_numeric`. The latter is the margin
`0.2545 + 10⁻⁴ < (gaussPhi(0.5041, 1.2961) − 201·10⁻⁵)/1.005`, about 6·10⁻⁴.

## 5. Size, hardest step, GO/NO-GO

| package | status | lines | hardest step |
|---|---|---|---|
| glue, pull-back, H_η, gap | **done** (attempt lean/, 997 lines) | — | — |
| H_G S0–S3 | todo | 2,000 | Σ ≻ 0 and the multivariate Gaussian Gibbs bound |
| H_G S4–S5 (y-space Gibbs) | todo | 2,300–3,800 | **∇T = Σ via parametric integrals + injectivity + `lintegral_image_eq_lintegral_abs_det_fderiv_mul`** |
| H_W (discretized redesign) | todo | 1,500–3,000 | lattice max-entropy and Gaussian-sum bounds |

**NO-GO for one focused session.** It is a multi-session project, about 5,000–10,000 lines.

Recommended order:
1. S3, which is pure inequalities.
2. S1+S2.
3. The y-space Gibbs skeleton (i)–(iii) and (vi), taking (iv) and (v) as hypotheses. Then
   `H_G` reduces to one clean analytic lemma, "posterior mean is an injective C¹ map with
   Jacobian Σ".
4. (iv) and (v).
5. H_W in parallel.

The fastest way to an honest partial artifact is a `Solutions`-ready file whose only hypotheses
are named, precisely stated analytic lemmas. The current `H_G` is much larger than a lemma.

## 6. Errors and gaps in the paper

- **No mathematical error found.** Re-derived:
  - Theorem 2 Steps 1–5;
  - the constant chain of Theorem 3 Part 2
    ($D_G^{\rm ub}=(0.504375+0.0025)^2\approx0.25692$; $v_0^{\rm lb}\approx0.24867$;
    $\frac12\log_2(0.24867^2/0.00825)\approx1.4534$);
  - Theorem 3's error identity
    $X_\Delta-\hat X=(\tfrac14X-\tfrac14N-\tfrac12W)+\tfrac12(X_\Delta-X)-\tfrac14(Y_\Delta-Y)+(Z_{\rm hat}-\hat X)$;
  - the $R_1$ bound $1+2\mathbb E(X_\Delta-\frac12Y_\Delta)^2$, which uses $W\perp(X_\Delta,Y_\Delta)$.
- **Scope caveat that bears on Lean.** Theorem 4 is only an *inner-vs-outer* separation. The paper
  says this correctly, but it means Section V contributes nothing to `¬ Statement`. A reader of
  the abstract or title might expect a second, finite, small-alphabet disproof. There is none:
  Conjecture 1 is open.
- **Known weaknesses (REVIEW.md, `major-update`).**
  - Novelty is conditional on four unread sources: Tandon–Mohajer–Poor ISIT 2011,
    Wang–Zaidi ISIT 2017, and the Cuff and Su theses.
  - The distortion-accumulation mechanism is prior art (Yang–Grover–Kar 2017).
  - Table II is floating point only.
  - None of these affects the Lean route.
- **Presentation suggestion (optional).** Step 5's $r_c$-density argument and Step 4's
  $L^1$ checks for $\ln p_{T^n}$ can be replaced by the single y-space Gibbs inequality of §3 S4+S5.
  That proof is shorter and needs no density for $T^n$.

## Verification

- Arithmetic of §6 re-checked by hand from the paper's printed η bounds.
- No Lean was run (another agent holds the Lean slot).
- The attempt modules were last built by their author (2026-11-28 plan, `build.sh`).

## References

- `paper/cascade-rate-distortion/main.tex` (Defs 1–2, Thms 2–4, Conj 1) and `REVIEW.md` (rounds 1–4).
- `attempts/cascade-rate-distortion-side-info/2026-11-28-claude-opus-5-5-lean-disproof-plan.md`
  and `lean/Cascade/{Glue,Pullback,Reduction,Eta}.lean`.
- `attempts/cascade-rate-distortion-side-info/2026-11-28-claude-opus-5-5-review-of-gemini-disproof.md`.
- P. Cuff, H.-I. Su, A. El Gamal, ISIT 2009 (arXiv:0905.1883), Thm 4.1 (= `cascadeOuterBound`).
