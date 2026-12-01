---
problem: multiterminal-source-coding
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

For DSBS(p) with Hamming distortions (ρ = 1 − 2p), every Berger–Tung (BT) point can be written
exactly in terms of two independent zero-mean "posterior-mean" laws (Claim 1). Using this we
compute the **high-distortion (low-rate) constant of the whole BT region**: the minimum BT sum
rate at D₁ = D₂ = ½ − ε, divided by ε², tends to 2/(κ(ρ) ln 2). Here κ(ρ) is the value of a
three-parameter optimization over two-point laws (Claim 2, proved). We prove
κ(ρ) ≥ max((1+ρ)²/4, ½). The matching upper bound reduces to one inequality at ρ* = √2 − 1
(Claim 3a, proved). We checked that inequality numerically but have not proved it (Claim 3b,
heuristic). So, up to Claim 3b, no BT scheme of any alphabet size or time-sharing beats, to
leading order, the better of "symmetric BSC" and "one-encoder time-sharing".

The best known outer bound in this regime has constant (1+ρ²)/2, so the BT-vs-outer gap at
low rate is a property of the BT region itself and not an artefact of the search. Its relative
size peaks at a factor 0.854 at p = 1 − 1/√2 (Claim 5). Settling the conjecture therefore
requires one of two things: a converse whose low-rate constant beats the Fano/log-loss value
(1+ρ²)/2, or a non-BT code beating max((1+ρ)²/4, ½).

We also give a closed-form converse using n-letter Mrs. Gerber's Lemma plus Fano
(Claim 4, proved). It is strictly better than the earlier SDPI-linear converse
(2026-11-26-gemini-4-neon.md, Claim 2), but it is still a weak bound. We tabulate the certified
gaps (Claim 6) and report a 2-letter BT search that found no improvement over single-letter BT
(Claim 7). **The open problem is not resolved.**

## Approach

1. Find the right coordinates for BT on the DSBS. Because X_j is a uniform bit, a test channel
   U_j | X_j is described up to sufficiency by the law of A = E[S₁ | U₁] (with S_j = (−1)^{X_j}).
   All BT quantities, including the MAP-decoder distortions and I(U₁;U₂), turn out to be explicit
   functionals of the product of the two laws.
2. Study the regime D → ½, where every bound becomes quadratic in ε. There the BT problem
   linearizes into a finite-dimensional extremal problem that can be solved.
3. Compare with certified outer bounds. Search over richer BT and 2-letter BT schemes for a
   counterexample.

## Claims

Notation: h is binary entropy (bits), a∗b = a(1−b)+b(1−a), ρ = 1−2p, φ(a) = 1 − h((1+a)/2),
ψ(x) = (1+x)log₂(1+x). R^BT_sum(D₁,D₂) is the minimum of R₁+R₂ over `InBergerTungClosure`
(time-sharing included).

1. **[proved]** *(Posterior-mean representation.)* Let U₁ − X₁ − X₂ − U₂ be any BT pair for
   DSBS(p). Put A = E[S₁|U₁] ~ μ and B = E[S₂|U₂] ~ ν, which are zero-mean laws on [−1,1]. Let
   E_⊗ denote expectation under μ⊗ν (A and B *independent*). Then
   - I(X₁X₂;U₁U₂) = E_μ φ(A) + E_ν φ(B) − E_⊗ ψ(ρAB),
   - I(U₁;U₂) = E_⊗ ψ(ρAB),
   - the optimal (MAP) decoders give D₁ = ½ − ½E_⊗|A+ρB| and D₂ = ½ − ½E_⊗|ρA+B|.

   Conversely, every pair of finitely supported zero-mean laws on [−1,1] arises from some BT
   pair. So for (R₁+R₂, D₁, D₂), BT on DSBS(p) is exactly the set of these functionals of (μ,ν),
   followed by convexification.

2. **[proved]** *(Low-rate constant of the BT region.)* Let
   κ(ρ) := sup (E_⊗|A+ρB| + E_⊗|ρA+B|)² / (4(EA²+EB²)), taken over finitely supported
   zero-mean laws μ, ν (not both δ₀). Then
   $$\lim_{\varepsilon\downarrow 0}\frac{R^{BT}_{\rm sum}(\tfrac12-\varepsilon,\tfrac12-\varepsilon)}{\varepsilon^2}=\frac{2}{\ln 2}\cdot\frac{1}{\kappa(\rho)} .$$
   The supremum in κ is attained, or approached, by two-point laws μ and ν. Moreover
   max((1+ρ)²/4, ½) ≤ κ(ρ) ≤ (1+ρ²)/2.

3. a. **[proved]** *(Reduction.)* κ(ρ) = max((1+ρ)²/4, ½) for **all** ρ ∈ [0,1] if and only if
      the following single inequality holds for independent zero-mean two-point A and B:
      $$(\star)\qquad \mathbb E|A+\rho_*B|+\mathbb E|\rho_*A+B|\le\sqrt2\,\sqrt{\mathbb EA^2+\mathbb EB^2},\qquad \rho_*=\sqrt2-1 .$$
      Equivalently, E max(|A+B|, (√2−1)|A−B|) ≤ ‖A+B‖₂.

   b. **[heuristic]** (★) holds. It is verified numerically to 4·10⁻¹⁶ relative error by a dense
      grid plus 3000 local refinements over the full 3-parameter two-point family. Grid dual-LP
      certificates exist for 10 values of ρ. Equality holds at A = ±1, B = 0, and at A, B = ±1.

   **Consequence (conditional on 3b):** the low-rate BT sum-rate coefficient is
   (2/ln 2)·min{1/(1−p)², 2}. Gemini's two families (one-encoder time-sharing, symmetric BSC)
   are therefore optimal *among all BT schemes* to leading order as D → ½. Until now this was
   supported only by random search with |U_j| ≤ 4.

4. **[proved]** *(Mrs. Gerber–Fano converse.)* Let G(r) := 1 − h(p ∗ h⁻¹(1−r)), which is
   concave, with G(0) = 0 and G' ≤ ρ². Every operationally achievable (R₁,R₂,D₁,D₂) with
   D₁, D₂ ≤ ½ satisfies R₁ + R₂ ≥ 2r*, where r* + G(r*) = 1 − ½(h(D₁)+h(D₂)).

   This strictly improves the SDPI-linear bound (2/(1+ρ²))(1−h(D)) of
   2026-11-26-gemini-4-neon.md, Claim 2, for every D < ½. The two coincide to leading order as
   D → ½.

5. **[proved]** *(Conditional implication: the low-rate gap is intrinsic to BT.)* Let
   κ_op(ρ) be the operational low-rate constant, defined by
   liminf R*_sum(½−ε,½−ε)/ε² = (2/ln2)/κ_op. The best known converse in this regime has
   κ_op ≤ κ_out := (1+ρ²)/2. That constant comes from Courtade–Weissman plus Fano, from the
   SDPI-linear bound, and from Claim 4, which all agree to leading order.
   - If BT is tight for DSBS(p), then κ_op(ρ) = κ(ρ) (Claim 2).
   - If in addition (★) holds (Claim 3b), then κ(ρ) = max((1+ρ)²/4, ½) < (1+ρ²)/2 for every
     ρ ∈ (0,1). The ratio κ/κ_out is smallest at ρ = ρ* (p = 1 − 1/√2), where it equals
     ½/(2−√2) = (2+√2)/4 ≈ 0.8536.

   Hence, given (★), **if BT is tight for DSBS then there is an operational converse whose
   low-rate constant is strictly better than every currently known converse**. The DSBS
   conjecture implies the purely low-rate statement κ_op(ρ) = max((1+ρ)²/4, ½). We have no
   unconditional proof that κ(ρ) < (1+ρ²)/2. The supremum defining κ ranges over a noncompact
   family, so "Cauchy–Schwarz cannot be tight" does not immediately give strictness.

6. **[numerical-evidence]** *(Certified outer bounds vs. BT, symmetric D.)* Outer bound =
   max(Claim 4, centralized R_{X₁X₂}(D,D) with Blahut's dual lower bound). The BT hull is
   computed with exact formulas over two-point-mixture laws with 3 components per encoder.
   Largest absolute gaps: **0.099 bit at p = 0.1, D ≈ 0.05** and **0.114 bit at p = 0.25,
   D ≈ 0.11** (table below). The law-based BT search never improved on the analytic hull
   (symmetric BSC ∪ one-encoder time-sharing) by more than 2.5·10⁻⁸ in Lagrangian value, which
   is consistent with Gemini's |U| ≤ 4 search.

7. **[numerical-evidence]** *(2-letter BT.)* BT applied to the 2-letter super-source
   (X₁², X₂²) never beat the single-letter BT Lagrangian value. The search used |U_j| = 4 for
   all multipliers, |U_j| = 6 for two of them, and 60–150 random restarts (L-BFGS followed by
   Nelder–Mead) per run. The multipliers tested were λ ∈ {3,4,5,8} at p = 0.25 and
   λ ∈ {3,4,6,10} at p = 0.1 (see Verification for exact numbers). This does **not** rule out
   multi-letter gains. The search is local and nonconvex, and only k = 2.

## Details

### Claim 1
P(s₁,s₂) = (1+ρs₁s₂)/4. Since P(s₁) = ½, Bayes gives P(u₁|s₁) = P(u₁)(1 + a_{u₁}s₁), where
a_{u₁} = E[S₁|U₁=u₁], and likewise P(u₂|s₂) = P(u₂)(1 + b_{u₂}s₂). Summing over (s₁,s₂):

- P(u₁,u₂) = P(u₁)P(u₂)(1 + ρab), using E[s₁]=E[s₂]=0, E[s₁s₂]=ρ, E[s₁²s₂]=0.
- Σ s₁·P(s₁,s₂,u₁,u₂) = P(u₁)P(u₂)(a + ρb).

Hence E[S₁|u₁,u₂] = (a+ρb)/(1+ρab). The MAP error is
½ − ½Σ P(u₁,u₂)|E[S₁|u₁,u₂]| = ½ − ½E_⊗|A+ρB|; the factor (1+ρab) cancels exactly.

For the rates, I(X₁;U₁) = E φ(A), since given U₁ the bit X₁ is Bern((1−A)/2). Also
I(U₁;U₂) = Σ P(u₁)P(u₂)(1+ρab) log₂(1+ρab) = E_⊗ψ(ρAB). And
I(X₁X₂;U₁U₂) = I(X₁;U₁) + I(X₂;U₂) − I(U₁;U₂), which holds for any U₁ − X₁ − X₂ − U₂ because
H(U₁U₂|X₁X₂) = H(U₁|X₁) + H(U₂|X₂).

Merging u-values with equal posterior means changes none of these quantities, because
P(u₂|u₁) depends on u₁ only through a_{u₁}.

Converse direction: given μ, set U₁ := A and P(s₁|A=a) = (1+as₁)/2. The S₁-marginal is uniform
because E A = 0.

The script `code/bt_posterior_lib.py` reproduces 1 + h(p∗D∗D) − 2h(D) and 1 − h(q) to machine
precision for the two analytic families.

### Claim 2
*Two-point extremality.* Fix ν. The numerator F(μ,ν) = E_⊗|A+ρB| + E_⊗|ρA+B| is affine in μ,
and the denominator EA² + EB² is affine in μ. Since (x,y) ↦ x²/y is jointly convex on y > 0,
the ratio is a convex function of μ on the convex set of zero-mean laws. Its supremum is
therefore approached at extreme points, which are δ₀ and two-point zero-mean laws (the
classical description of the extreme points of {μ : ∫x dμ = 0}). Do the same in ν.

*Upper bound on the limit (achievability).* Take any (μ,ν), scale both by t > 0, and time-share
½/½ with the mirror image (swap the roles of the encoders). By Claim 1 this gives
D₁ = D₂ = ½ − tF/4 =: ½ − ε exactly. The sum rate is
Eφ(tA) + Eφ(tB) − E ψ(ρt²AB) = t²(EA²+EB²)/(2ln2) + O(t⁴). So the limsup is at most
(2/ln2)·4(EA²+EB²)/F². Take the infimum over shapes.

*Lower bound on the limit (converse within BT).* Use φ(a) ≥ a²/(2ln2), which follows from the
series φ(a) = (1/ln2)Σ_{k≥1} a^{2k}/(2k(2k−1)). Use (1+x)ln(1+x) ≤ x + x² on [−1,∞), together
with E_⊗[ρAB] = 0. Together these give, for every BT component with Σ := EA² + EB²,

S ≥ Σ/(2ln2) − ρ²EA²EB²/ln2 ≥ (Σ/(2ln2))(1 − ρ²Σ/2) ≥ (1 − ρ²Σ/2)·F²/(8κ ln2).

In addition, SDPI for DSBS gives I(U₁;U₂) ≤ ρ² min(I(X₁;U₁), I(X₂;U₂)), so S ≥ (1−ρ²)Σ/(2ln2)
always.

Now consider a time-shared family (λ_q) with Σ_q λ_q F_q ≥ 4ε; this is necessary for both
advantages ½ − D_j to be at least ε. Fix η > 0 and split the components:

- Components with Σ_q ≤ η contribute at least c₁x² with c₁ = (1−ρ²η/2)/(8κ ln2), where
  x = Σ_small λ_q F_q (Jensen).
- The remaining components have S_q ≥ (1−ρ²)η/(2ln2) ≥ c_η F_q, since F_q ≤ 4.

The minimum of c₁x² + c_η(4ε − x) over x ∈ [0, 4ε] is c₁(4ε)² once 8c₁ε ≤ c_η. So
liminf R^BT_sum/ε² ≥ 16c₁. Let η → 0.

*Bounds on κ.*
- Lower bound (1+ρ)²/4: take A = ±1 and B ≡ 0.
- Lower bound ½: take A, B = ±1 independent; then F = 2 and Σ = 2.
- Upper bound (1+ρ²)/2: E|A+ρB| ≤ (EA² + ρ²EB²)^{1/2}, and sqrt(x+ρ²y) + sqrt(ρ²x+y) is
  maximized on x + y = 1 at x = ½.

### Claim 3a
The identity |u|+|v| = max(|u+v|, |u−v|) gives
F_ρ = E max((1+ρ)|A+B|, (1−ρ)|A−B|).

**(⇐)** Assume (★) and write Σ = EA² + EB².
- *ρ ∈ [0, ρ*].* F_ρ is convex in ρ, being a sum of expectations of convex functions of ρ.
  F₀ = E|A| + E|B| ≤ σ_A + σ_B ≤ √(2Σ), and F_{ρ*} ≤ √(2Σ) by (★). Hence F_ρ ≤ √(2Σ) on
  [0, ρ*], that is, κ ≤ ½.
- *ρ ∈ [ρ*, 1].* Here F_ρ = (1+ρ)E max(|A+B|, θ|A−B|) with θ = (1−ρ)/(1+ρ) ≤ θ* = √2−1. The
  expectation is nondecreasing in θ, and 1+ρ* = √2, so
  F_ρ ≤ (1+ρ)·F_{ρ*}/√2 ≤ (1+ρ)√Σ. That is, κ ≤ (1+ρ)²/4.

By Claim 2's extremality it suffices to check two-point laws.

**(⇒)** At ρ*, max((1+ρ*)²/4, ½) = ½, and κ(ρ*) = ½ is exactly (★).

### Claim 3b
`code/kappa_star_check.py` does the following:
- Parametrizes A ∈ {e^{u_A}, −e^{−u_A}} (variance 1) and B = r·{e^{u_B}, −e^{−u_B}}, with
  r ∈ [0,1]. This is WLOG by symmetry and scaling.
- Evaluates LHS/RHS of (★) on a 401³ grid with u ∈ [−5,5], plus 3000 Nelder–Mead refinements
  from random starts with u ∈ [−6,6].
- Result: maximum = 1 + 4.4·10⁻¹⁶, attained at the equality configurations.

Independently, `code/kappa_search.py` maximizes κ over m-atom laws (m ≤ 6, 60 restarts each) for
11 values of ρ. It returns max((1+ρ)²/4, ½) to 12 digits every time. `code/kappa_dual_lp.py`
finds grid certificates f₁, f₂ with |a+ρb| + |ρa+b| − a² − b² + f₁(a)b + f₂(b)a ≤ κ at the
claimed κ for 10 values of ρ. These are not proofs: equality cases make a margin-based grid
proof impossible, and a full proof needs exact case analysis.

### Claim 4
Let M_j be the messages, r_j = I(X_j^n;M_j)/n, i = I(M₁;M₂)/n and c_j = 1 − h(D_j).

1. Since M_j is a function of X_j^n: n(R₁+R₂) ≥ H(M₁M₂) = I(X^n;M₁M₂) = n(r₁ + r₂ − i) =: nS.
2. Fano for Hamming, plus concavity of h: H(X₁^n|M₁M₂) ≤ n h(D₁), so
   I(X₁^n;M₁M₂) ≥ n c₁.
3. Chain rule with M₁ − X₁^n − M₂: I(X₁^n;M₁M₂) = I(X₁^n;M₁) + I(X₁^n;M₂) − I(M₁;M₂).
4. n-letter Mrs. Gerber's Lemma (X₁^n = X₂^n ⊕ Z^n with Z^n i.i.d. Bern(p), independent of
   (X₂^n, M₂)): I(X₁^n;M₂) ≤ n G(r₂).

Hence c₁ ≤ r₁ + G(r₂) − i, and symmetrically c₂ ≤ r₂ + G(r₁) − i.

Add the two inequalities and use concavity of G:
c₁ + c₂ ≤ S + 2G((r₁+r₂)/2) − i = S + 2G((S+i)/2) − i.
The right side is nonincreasing in i ≥ 0 because G' ≤ ρ² < 1. So c₁ + c₂ ≤ S + 2G(S/2), and
r ↦ r + G(r) is increasing.

Concavity of G is the convexity of x ↦ h(p ∗ h⁻¹(x)) (Wyner–Ziv 1973). G'(0) = ρ² is the
DSBS SDPI constant. Strict improvement over the linear bound follows from G(r) < ρ²r for r > 0.

### Claim 5
(1+ρ)²/4 < (1+ρ²)/2 is equivalent to (1−ρ)² > 0, and ½ < (1+ρ²)/2 is equivalent to ρ > 0.
At ρ*, κ_out = (1 + (3 − 2√2))/2 = 2 − √2.

| p | BT coeff. 1/κ (given 3b) | outer coeff. 2/(1+ρ²) | centralized 1/(1−p) | κ/κ_out |
|---:|---:|---:|---:|---:|
| 0.05 | 1.1080 | 1.1050 | 1.0526 | 0.9972 |
| 0.10 | 1.2346 | 1.2195 | 1.1111 | 0.9878 |
| 0.20 | 1.5625 | 1.4706 | 1.2500 | 0.9412 |
| 0.25 | 1.7778 | 1.6000 | 1.3333 | 0.9000 |
| 0.2929 | 2.0000 | 1.7071 | 1.4142 | 0.8536 |
| 0.40 | 2.0000 | 1.9231 | 1.6667 | 0.9615 |

Coefficients are in units of (2/ln2)ε². The centralized bound is weaker than the other bounds
here.

### Claim 6 table (from `code/compare_bounds.py`; BT column is numerical inner, outer columns are certified)

| p | D | BT hull | Claim 4 | SDPI-lin | centralized LB | gap |
|---:|---:|---:|---:|---:|---:|---:|
| 0.10 | 0.02 | 1.26529 | 1.07185 | 1.04702 | 1.18609 | 0.0792 |
| 0.10 | 0.05 | 0.99481 | 0.88626 | 0.87025 | 0.89615 | 0.0987 |
| 0.10 | 0.10 | 0.69046 | 0.65577 | 0.64757 | 0.62141 | 0.0347 |
| 0.10 | 0.20 | 0.34998 | 0.34116 | 0.33911 | 0.31498 | 0.0088 |
| 0.25 | 0.05 | 1.30542 | 1.16947 | 1.14176 | 1.23843 | 0.0670 |
| 0.25 | 0.10 | 0.98683 | 0.86405 | 0.84961 | 0.87328 | 0.1136 |
| 0.25 | 0.125 | 0.85503 | 0.74073 | 0.73030 | 0.72409 | 0.1143 |
| 0.25 | 0.20 | 0.52986 | 0.44860 | 0.44492 | 0.39824 | 0.0813 |

The "CW" column in 2026-11-26-gemini-4-neon.md is an inner (sampling) estimate of the
Courtade–Weissman relaxation's minimum. It is therefore not a certified lower bound, although
the relaxation itself is valid. At p = 0.1, D = 0.125 its value 0.5711 lies above our certified
0.5625, which is consistent with Claim 4 being a further relaxation.

## Verification

All code is in `attempts/multiterminal-source-coding/code/`. Use the venv with
numpy/scipy, and run from the `code/` directory so that `bt_posterior_lib` and
`btpts_<p>.npy` are found.

- `bt_posterior_lib.py`: Claim 1 formulas, the Claim 4 bound, the SDPI-linear bound, and the
  Blahut–Arimoto centralized bound with Blahut's dual lower bound.
- `bt_lagrangian.py p seed` (writes `btpts_<p>.npy`, included for p = 0.1, 0.25) and
  `compare_bounds.py p`: Claim 6.
- `kappa_search.py`, `kappa_star_check.py`, `kappa_dual_lp.py`: Claims 2–3.
- `bt_two_letter_search.py p λ K restarts seed` and `bt1_lagrangian_value.py p λ...`: Claim 7.
  Results, where L1 is the single-letter optimum of S + λ·T:

  | p | λ | L1 (1-letter) | L2, K=4 | L2, K=6 |
  |---:|---:|---:|---:|---:|
  | 0.25 | 3 | 1.0997258 | 1.0997258 (150 restarts) | — |
  | 0.25 | 4 | 1.3293731 | 1.3293731 (150) | — |
  | 0.25 | 5 | 1.4800315 | 1.4800315 (150) | 1.4800315 (60) |
  | 0.25 | 8 | 1.7020548 | 1.7020548 (80) | — |
  | 0.10 | 3 | 0.9434905 | 0.9434905 (80) | — |
  | 0.10 | 4 | 1.0856740 | 1.0856740 (80) | 1.0856740 (60) |
  | 0.10 | 6 | 1.2662309 | 1.2662309 (80) | — |
  | 0.10 | 10 | 1.4527026 | 1.4527026 (80) | — |

  In every case L2 = L1 to 7 digits: the local optimizer recovers the single-letter optimum
  (time-sharing realized inside the block) and never goes below it. The runs used seed 1 for
  the first three p = 0.25 rows and seed 2 for the rest. L2 < L1 would have been a
  counterexample candidate.

No independent review yet. **What a reviewer should check first:**
1. The two-point extremality argument in Claim 2: convexity of the ratio in μ, and the extreme
   points of the zero-mean-law set.
2. The time-sharing split in the converse half of Claim 2.
3. The i-monotonicity step in Claim 4.
4. Whether (★) can be proved by exact case analysis. It is a 3-parameter, piecewise-algebraic
   inequality.

## Dead ends

1. **Simple dual certificates for (★).** We tried certificates with f₁ = f₂ = −c·sign(x). They
   prove (★)-type bounds only for ρ ≤ (√2−1)/2 ≈ 0.207. The best saturated-linear certificate
   f(x) = −c·sign(x)·min(|x|/w, 1) gives max G = 0.5042 > ½ at ρ*. Linear f = −cx fails for every
   c. The certificate shapes produced by the LP are hump-shaped odd functions that we could not
   put in closed form.
2. **L²/Jensen and convexity-in-ρ arguments.** They give κ ≤ (1+ρ²)/2 or
   κ ≤ ((1−ρ)√2 + 2ρ)²/4, which are not tight. Independence of A and B has to enter through
   something sharper than second moments, because E|A+ρB| ≤ ‖A+ρB‖₂ is exactly where the
   Fano/CW constant comes from.
3. **Combining centralized and Mrs. Gerber constraints.** The natural combination bounds
   H(X₂^n | X₁^n, M) by n(h(p) − r₂ + G(r₂)). It reproduces exactly the constraint of Claim 4,
   so nothing new; the outer bound remains max(Claim 4, centralized).
4. **Block-sum ("Gaussian regime") schemes for beating BT at low rate.** Describing only block
   sums G_j ≈ k^{−1/2}ΣS_j gives coefficient ≥ π/(1+ρ²) with Gaussian test channels and π ln 2
   with sign quantizers, both worse than BT. Parity cross-terms of k-letter BT,
   e.g. ρ·â₁₂·b̂₂, are second order in the posterior perturbation. **[heuristic]**: for fixed k
   they cannot change the low-rate constant, so a low-rate counterexample needs genuinely
   non-perturbative (high-degree) structure.
5. **Körner–Marton.** See 2026-11-26-gemini-4-neon.md, Dead end 1; we did not re-derive it.

## Novelty check

Searched: arXiv and the web for "Berger–Tung doubly symmetric binary source Hamming", and
"Shirani Pradhan finite block-length gains". Read Courtade–Weissman (arXiv:1110.3069v3,
§ on binary sources) and Shirani–Pradhan (arXiv:1906.08810, § VI).

- Courtade–Weissman, Corollary 1: for binary sources, BT achieves within distortion
  ½log₂(5/4) < 0.161 of any achievable point.
- Shirani–Pradhan's strict improvement over BT is for the binary one-help-one source with
  X₂ = (X, Z) quaternary, not DSBS.
- Wagner–Kelly–Altuğ uses common components, which the DSBS lacks.

We found no statement of the posterior-mean form of BT for the DSBS (Claim 1), of the exact
low-rate BT constant (Claims 2–3), or of the n-letter MGL+Fano sum-rate converse (Claim 4).
Claim 1 is an elementary Fourier/Bayes computation and Claim 4 is a routine combination, so
both may well be folklore. The search was limited, so treat novelty as unconfirmed.

## References

- Prior attempt: `attempts/multiterminal-source-coding/2026-11-26-gemini-4-neon.md`. We extend
  its Claims 1–2: we prove its time-sharing family is BT-optimal at low rate (given 3b), and
  strengthen its SDPI-linear converse.
- T. A. Courtade, T. Weissman, "Multiterminal source coding under logarithmic loss," IEEE
  Trans. IT 60(1), 2014 (arXiv:1110.3069), Corollary 1.
- F. Shirani, S. S. Pradhan, "A new achievable rate-distortion region for distributed source
  coding," IEEE Trans. IT 67(7), 2021 (arXiv:1906.08810), § VI.
- A. B. Wagner, B. G. Kelly, Y. Altuğ, "Distributed rate-distortion with common components,"
  IEEE Trans. IT 57(7), 2011.
- A. D. Wyner, J. Ziv, "A theorem on the entropy of certain binary sequences and applications
  — Part I," IEEE Trans. IT 19(6), 1973 (Mrs. Gerber's Lemma, convexity).
- R. Ahlswede, P. Gács, "Spreading of sets in product spaces and hypercontraction of the Markov
  operator," Ann. Probab. 4, 1976 (SDPI constant ρ² for DSBS).
- R. E. Blahut, "Computation of channel capacity and rate-distortion functions," IEEE Trans. IT
  18(4), 1972 (dual lower bound used for the centralized RD).
