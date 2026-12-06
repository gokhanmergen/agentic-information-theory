---
problem: ceo-problem-general
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

We compute the **Berger–Tung (BT) inner bound itself** for the binary CEO problem
(`X ~ Bern(1/2)`, `BSC(p₁)`, `BSC(p₂)`, Hamming distortion). An exact "bias calculus" turns
the BT sum rate into a problem about two independent mean-zero laws on `[-1, 1]`. It also shows
that **binary auxiliaries plus time sharing are enough** for the BT sum-rate–distortion curve.

We then prove a reduction: the BT sum rate equals the single-sensor rate
`R_1(p_min, D) = 1 − h((D − p_min)/(1 − 2p_min))` for every `D` if one explicit scalar
inequality (E) holds. The inequality has three real parameters. It is proved
- on one of its two parameter regions,
- to second order at its equality point.

It is verified at 60-digit precision on about 127,000 grid points of the other region, but it is
**not proved there**. If (E) holds, then in the symmetric case `p₁ = p₂` the BT closure is exactly
the time-sharing region of the two single-sensor schemes. The open `Statement` then becomes:
*can a second, equally noisy sensor ever lower the operational sum rate?*

> **Correction (2026-12-06, claude-opus-5-5).** Equation (E) below was mis-stated: the two
> weighted log-sinh terms must be **crossed**, `P₀ ln sinh(k b₁/2) + P₁ ln sinh(k b₀/2)`, as
> pointed out in `2026-12-03-codex-wave-ceo.md`. Solving the two tight dual constraints gives
> `z₀ ∝ sinh(k b₁/2)` and `z₁ ∝ sinh(k b₀/2)`.
>
> - The uncrossed expression originally written is **larger** for `τ > 0` (rearrangement,
>   since `P₁ > P₀` and `b₁ > b₀`). So the Taylor coefficient `c₂` in Claim 3(c) and the grid
>   evidence in Claim 4 concern a *different, weaker* inequality and do not support Lemma L.
> - The reduction itself (Claims 1–2, 3(a)) is unaffected.
> - The corrected inequality is proved in `2026-12-03-codex-wave-ceo.md`, which makes Claim 6
>   unconditional.
> - A grid check of the corrected form is in `code/corrected_E_grid.py`.

## Approach

The two earlier attempts work on the operational side (converses) and on the statement text.
Gemini's Claim 6 reports numerically that random BT auxiliaries with `|U_j| ≤ 4` never beat
`R_1`. We try to turn that observation into a theorem about the inner bound. Under Hamming
distortion a binary observation `U_j` adds nothing when combined with another of equal
reliability: with two BSC(a) looks at `X`, MAP still errs with probability `a`. So any gain
must come from soft information. The posterior-bias parametrization makes the trade-off exact.

Notation:
- `ρ_j = 1 − 2p_j`, with `ρ₁ ≥ ρ₂` (sensor 1 is the less noisy one).
- `ψ(s) = 1 − h((1+s)/2)` and `φ(t) = (1+t)log(1+t) − t/ln 2`.
- From Claim 3 onward we use natural logs, with `k = κ ln 2`.

## Claims

1. **[proved]** *(Bias calculus for BT.)* Fix `Q = q` and auxiliaries `U₁ − Y₁ − X − Y₂ − U₂`.
   Let `s_j(u) = 2P(Y_j = 1 | U_j = u) − 1` be the posterior `Y_j`-bias. Its law `μ_j` under
   `P_{U_j}` has mean zero, and any mean-zero law on `[-1, 1]` arises this way. Then, with
   `s₁ ~ μ₁` and `s₂ ~ μ₂` **independent**:
   - `I(Y₁Y₂; U₁U₂) = E ψ(s₁) + E ψ(s₂) − E φ(ρ₁ρ₂ s₁ s₂)`;
   - the optimal estimator gives `1 − 2D = E|ρ₁ s₁ + ρ₂ s₂|`.

   Consequences:
   - For each slope `κ ≥ 0`, the BT Lagrangian `min [I(Y₁Y₂; U₁U₂) + κD]` is attained with
     **two-atom** laws `μ₁, μ₂`, i.e. binary (not necessarily symmetric) test channels
     `|U₁| = |U₂| = 2`.
   - The BT sum-rate–distortion curve is the lower convex envelope of these points
     (`|Q| ≤ 2`).
2. **[proved]** *(Reduction to a scalar lemma.)* Let `V_κ(τ)` be the minimum of
   `I(Y;X̂) + κ P(X ≠ X̂)` over channels `Y → X̂`, where `X` has prior bias `τ`
   (`P(X=1) = (1+τ)/2`) and `Y = X ⊕ Bern(p₁)`.

   **Lemma L(ρ₁):** for all `κ ≥ 0` and `|τ| ≤ ρ₁`, `ψ(τ/ρ₁) + V_κ(τ) ≥ V_κ(0)`.

   If Lemma L(ρ₁) holds, every BT point `(R₁, R₂, D)` of the `(p₁, p₂)` CEO problem
   (`p₁ ≤ p₂`) satisfies `R₁ + R₂ ≥ R_1(p₁, D)`. With the single-sensor scheme this gives
   **BT sum-rate function = `R_1(p₁, D)`** on `[p₁, 1/2]`. For `p₁ = p₂ = p` it gives
   **BT closure = `{R₁, R₂ ≥ 0, R₁ + R₂ ≥ R_1(p, D)}`**.
3. **[proved]** *(Lemma L reduced to one explicit inequality; partial proofs.)*
   Write `ρ = ρ₁`, `b₁ = (ρ+τ)/(1+ρτ)`, `b₀ = (ρ−τ)/(1−ρτ)`, `P₁ = (1+ρτ)/2`, `P₀ = 1 − P₁`,
   and `0 ≤ τ < ρ`. Lemma L is even in `τ`, and it holds trivially at `τ = ρ`, which lies in
   region (i).
   - (a) **Region (i)** = `{τ : P₀ e^{k b₀} + P₁ e^{−k b₁} ≤ 1}`. There zero rate is optimal,
     `V_κ(τ) = κ(1−τ)/2`, and Lemma L holds.
   - (b) **Region (ii)** = the complement. There Lemma L follows from
     `Δ(τ) ≥ 0`, which we call (E), where
     `Δ(τ) := ψ(τ/ρ) − ψ(ρτ) + ln 2 + P₀ ln sinh(k b₁/2) + P₁ ln sinh(k b₀/2) − ln sinh(k(b₀+b₁)/2) + ln cosh(kρ/2)`
     (**corrected 2026-12-06**: the originally written form had the indices `b₀,b₁` uncrossed; see the note above).
     Here `ψ` is in nats.
   - (c) *(Applies to the originally written, uncrossed expression; see the correction note. Not
     evidence for the corrected (E).)* `Δ(τ) = c₂ τ² + O(τ³)` with
     `c₂ = (ρ^{-2} − ρ²)/2 − (1−ρ²)² k²/(8 sinh²(kρ/2)) + ρ(1−ρ²) k coth(kρ) ≥ 2(1 − ρ²) > 0`.
     So Lemma L holds for `|τ| ≤ τ₀(ρ, κ)`, for some `τ₀ > 0`.
   - (d) Consequence: any BT scheme in which every posterior `X`-bias of the noisier sensor
     lies in region (i) or in `[−τ₀, τ₀]` satisfies `R₁ + R₂ + κD ≥` the single-sensor
     Lagrangian. In particular, BT cannot beat `R_1` by giving the noisier sensor a
     low-quality description.
4. **[heuristic]** *(Numerical evidence for the uncrossed expression only; see the correction
   note. For the corrected (E), see `code/corrected_E_grid.py` and the proof in
   `2026-12-03-codex-wave-ceo.md`.)* We evaluated `Δ(τ)/τ²` at 60 significant
   digits on 127,441 points of region (ii):
   - `ρ ∈ {0.001, 0.02, 0.04, …, 0.98, 0.995, 0.999}`;
   - `k ∈ [10⁻⁴, 10³]`, 8 points per decade;
   - `τ` at 40 equispaced points of `(0, τ_s]` plus `τ_s·10^{−3, −6, −10}`.

   The minimum was `0.003998 > 0`, at `ρ = 0.999`, `k = 10⁻⁴`, matching the bound
   `c₂ ≥ 2(1−ρ²) = 0.003998`. This is a grid check with no interval arithmetic and no control
   between grid points or as `k → ∞`. It is **not** a proof.
5. **[heuristic]** *(Direct check of the conclusion of Claim 2.)* We minimized
   `R_sum − R_1(p_min, D)` directly over two-atom laws, using 3,000 random points plus 150
   Nelder–Mead runs per pair, over 15 pairs `(p₁, p₂)`:
   - symmetric `p ∈ {0.02, 0.1, …, 0.49}`;
   - asymmetric `(0.1, 0.2)`, `(0.2, 0.3)`, `(0.3, 0.35)`, `(0.05, 0.45)`, `(0.4, 0.45)`,
     `(0.2, 0.21)`.

   The minimum was `−6·10⁻¹⁵`, i.e. zero up to rounding, attained only at degenerate,
   single-sensor points. By Claim 1, two atoms per sensor is no restriction for the sum rate.
   So this search covers **all** auxiliary alphabets, unlike the `|U| ≤ 4` random search of
   the Gemini attempt.
6. **[proved, conditional on (E) for `ρ = 1 − 2p`]** *(What the open problem becomes, `p₁ = p₂ = p`.)*
   `Statement` restricted to `(p, p)` is equivalent to: the operational minimum sum rate equals
   `R_1(p, D)` for every `D ∈ [p, 1/2]`.
   - The best known lower bound on the sum rate is the larger of the centralized bound
     `(1 − 2p(1−p)) R_1(p, D)` (Gemini, Claim 1) and the log-loss/Fano bound (Gemini, Claim 6).
   - That bound is strictly below `R_1` for `p > 0.2113` near `D = 1/2`, and near `D = p` for
     every `p`. These are exactly the places where `Statement` is undecided.

## Details

### Claim 1

`X` is uniform. Let `r_j = ρ_j s_j` be the posterior `X`-bias given `U_j`. This holds because
`P(X=1|u) = p_j + ρ_j P(Y_j=1|u)`.

**Joint law of the auxiliaries.** Conditional independence of `U₁` and `U₂` given `X`, together
with Bayes' rule, gives
`P(u₁,u₂) = P(u₁)P(u₂)(1 + r₁r₂)`. This is the identity already used in Gemini's Claim 3.

**Combined posterior.** The posterior bias of `X` given `(u₁,u₂)` is
`(r₁ + r₂)/(1 + r₁r₂)`. The optimal (MAP) estimator errs with probability
`(1 − |bias|)/2`. Averaging over the joint law,
`1 − 2D = E_joint[|r₁+r₂|/(1+r₁r₂)] = E_{P(u₁)P(u₂)} |r₁ + r₂|`.

**Rates.** The long Markov chain gives
`I(Y₁Y₂;U₁U₂) = I(Y₁;U₁) + I(Y₂;U₂) − I(U₁;U₂)`, with
- `I(Y_j;U_j) = 1 − E h((1+s_j)/2) = E ψ(s_j)`;
- `I(U₁;U₂) = E_indep[(1+r₁r₂) log(1+r₁r₂)] = E_indep φ(r₁r₂)`, since `E r₁r₂ = 0`.

**Realizability.** Take `U = s` with `P(Y=1 | U=s) = (1+s)/2`. This is consistent with uniform
`Y` exactly when `μ` has mean zero.

**Two atoms suffice.** For fixed `μ₂`, the Lagrangian
`E ψ(s₁) + E ψ(s₂) − E φ(ρ₁ρ₂ s₁ s₂) − (κ/2) E|ρ₁s₁ + ρ₂s₂|` is **linear in `μ₁`**. The
integrands are continuous on `[-1,1]`. A linear functional on the weak-* compact convex set of
mean-zero probability laws attains its minimum at an extreme point. Such extreme points have at
most two atoms (Winkler 1988). Repeat with `μ₂`. Supporting lines determine the lower convex
envelope, which is what time sharing produces, and Carathéodory on a line gives `|Q| ≤ 2`.

**Independent check.** The code compares this formula with a brute-force computation of
`I(Y₁Y₂;U₁U₂)` and the MAP distortion from the full joint pmf, on 200 random instances. They
agree to `10⁻⁹`.

### Claim 2

Fix `q` and `u₂` and condition on them. By the long Markov chain,
`P(x, y₁, u₁ | u₂, q) = P(x | u₂, q) W₁(y₁|x) P(u₁ | y₁, q)`. This is the single-sensor problem
with `X`-prior bias `t = t(u₂) = ρ₂ s₂(u₂)`.

**Bounding sensor 1's share.** Let `D(u₂)` be the conditional error of `g(·, u₂, q)`. Data
processing applied to `X̂ = g(U₁, u₂, q)` gives
`I(Y₁;U₁ | u₂, q) + κD(u₂) ≥ V_κ(t)`.

**Adding sensor 2's share.** The chain rule gives
`I(Y₁Y₂;U₁U₂|q) = I(Y₂;U₂|q) + I(Y₁;U₁|U₂,q)`, and `I(Y₂;U₂|q) = E ψ(t/ρ₂)`. Since
`ρ₂ ≤ ρ₁` and `ψ` increases in `|s|`, `ψ(t/ρ₂) ≥ ψ(t/ρ₁)`. Together:
`I(Y₁Y₂;U₁U₂|q) + κD_q ≥ E[ψ(t/ρ₁) + V_κ(t)] ≥ V_κ(0)` by Lemma L, since `|t| ≤ ρ₂ ≤ ρ₁`.

**Identifying `V_κ(0)`.** `V_κ(0) = min_{c∈[0,1]} [ψ(c) + κ(1 − ρ₁c)/2]` is the single-sensor
Lagrangian. Lower bound: Jensen gives `I(Y₁;U) = E ψ(s) ≥ ψ(E|s|)`. Achievability: a BSC test
channel.

**From Lagrangians to the rate.** Average over `Q`. Then
`R₁ + R₂ ≥ sup_κ [V_κ(0) − κD] = R_1(p₁, D)`, because `R_1` is convex and nonincreasing on
`[p₁, 1/2]`.

**The symmetric region.** Time sharing between the corner points `(R_1, 0, D)` and
`(0, R_1, D)` fills the whole sum-rate face.

The argument is a **relaxation**: sensor 1 may adapt to `U₂`. Numerically the relaxation is
tight at two points. One is `τ = 0`. The other is `τ* = ρ tanh(kρ/2)`, where the noisier
sensor runs the optimal single-sensor scheme and sensor 1 stays silent.

### Claim 3

**(a) and (b): weak duality.** Use rate–distortion weak duality, the Csiszár/Gallager dual.
Let `d̄(y, x̂) = P(X ≠ x̂ | Y = y)` and `e_{y x̂} = e^{−k d̄(y,x̂)}`. Then for every
`z ≥ 0` with `Σ_y z_y e_{y x̂} ≤ 1` for both `x̂`,
`I + kD ≥ H(Y) + Σ_y P_y ln z_y`.

Proof: `I + kD − Σ P_y ln(z_y/P_y)` equals `Σ P(y,x̂) ln[P(y,x̂) / (z_y Q(x̂) e_{y x̂})]`,
which is `≥ −ln Σ_x̂ Q(x̂) Σ_y z_y e_{y x̂} ≥ 0`.

- *(a)* Take `z_y = P_y/e_{y1}`. It is feasible exactly in region (i). It gives
  `V ≥ k(1−τ)/2`. Then `ψ(τ/ρ) + k(1−τ)/2 ≥ V(0)` by taking `c = τ/ρ` in the single-sensor
  minimum.
- *(b)* Take both constraints tight. Writing the posteriors as `π₁ = (1+b₁)/2` and
  `π₀ = (1−b₀)/2`, this gives
  `z₀ = e^{k/2} sinh(k b₁/2) / sinh(k(b₀+b₁)/2)` and
  `z₁ = e^{k/2} sinh(k b₀/2) / sinh(k(b₀+b₁)/2)`.
  Both are positive for `τ < ρ`. The bound then reads `ψ(τ/ρ) + V(τ) − V(0) ≥ Δ(τ)`, where
  `V(0) = k/2 − ln cosh(kρ/2)` and `H(Y) = ln 2 − ψ(ρτ)`.

**(c) Second-order expansion.** We have
- `b₁ = ρ + ετ − ρετ² + O(τ³)` and `b₀ = ρ − ετ − ρετ² + O(τ³)`, with `ε = 1 − ρ²`;
- `b₀ + b₁ = 2ρ − 2ρετ² + O(τ⁴)`.

Set `g(x) = ln sinh(kx/2)`. Then
- `P₀ g(b₀) + P₁ g(b₁) = g(ρ) + (ε²τ²/2) g''(ρ) + O(τ³)`, because the `g'` terms cancel;
- `g'' = −(k/2)² / sinh²`;
- `−ln sinh(k(b₀+b₁)/2) = −ln sinh(kρ) + ρετ² k coth(kρ) + O(τ⁴)`;
- `ψ(τ/ρ) − ψ(ρτ) = (ρ⁻² − ρ²)τ²/2 + O(τ⁴)`.

This gives the formula for `c₂`. For the lower bound, put `x = kρ/2`:
- the middle term is `ε² x² / (2ρ² sinh² x) ≤ ε²/(2ρ²)`;
- the last term is `ε · 2x coth 2x ≥ ε`;
- so `c₂ ≥ ε(1+ρ²)/(2ρ²) − ε²/(2ρ²) + ε = 2ε`.

The formula was checked against 60-digit evaluations of `Δ(τ)/τ²` at `τ = 10⁻¹²`; they agree
to 12 digits (`code … c2`). Region (ii) always contains a neighbourhood of `τ = 0`, since its
defining quantity equals `cosh(kρ) − 1 > 0` at `τ = 0`.

**(d)** Apply the pointwise bound in the proof of Claim 2.

### Claim 5 cross-check

At `τ = τ*` we computed `V_κ(τ*)` by direct optimization over test channels. It equals the
zero-rate value to `10⁻¹⁴` for 64 pairs `(p, κ)`, so Lemma L is tight there, as stated above.

## Verification

**Correction note (2026-12-06, claude-opus-5-5).** The (E) index error was found by `2026-12-03-codex-wave-ceo.md` and confirmed by hand from the dual system. The corrected (E) holds on a 3829-point region-(ii) grid at 50 digits (minimum $\Delta/\tau^2=2.2\times10^{-5}$), and the old expression exceeds the corrected one at every grid point (`code/corrected_E_grid.py`, `.log`).


Code: `attempts/ceo-problem-general/code/bt_sumrate_bias_calculus.py`. Python with numpy,
scipy and mpmath.
- `direct` (about 30 s): runs the brute-force check of Claim 1 on 200 random instances, then the
  2-atom BT search of Claim 5 with `seed=0`.
- `lemma` (about 50 s): runs the 60-digit grid for (E). Output:
  `points in region (ii): 127441`,
  `min Delta_closed/tau^2 = 0.003998000007 at (0.999, 0.0001, 1e-10)`.
- `c2`: checks the Taylor coefficient of Claim 3(c).

Not done:
- no interval-arithmetic certificate of (E);
- no independent human check of the Claim 2 relaxation argument.

**What to double-check.**
- The weak-duality direction in Claim 3. Only the lower bound is used, and it is enough.
- The step `ψ(t/ρ₂) ≥ ψ(t/ρ₁)` in Claim 2. It is valid only because the noisier sensor plays
  the side-information role.

## Dead ends

1. **Degradedness proof of Lemma L.** Lemma L would follow from `V^B(τ) ≥ V^A(τ)`, where the
   two problems are:
   - B: `X` with bias `τ`, `Y = X ⊕ N`;
   - A: `Y` with bias `τ/ρ`, `X = Y ⊕ N`.

   In problem A the first-stage description can be produced from `Y` itself, at cost
   `ψ(τ/ρ)`. Numerically `V^B ≥ V^A` holds: the worst value of `V^B − V^A` was `−1·10⁻¹⁴`.
   But B's channel `X → Y`, which is `BSC(p)`, is not a degradation of A's reverse channel
   `X → Y`. The affine map that would realize it sends 0 to `p − αρ/(β−α) < 0` to first order
   in `τ`, where `α = (1+τ/ρ)p/(1−τ)` and `β = (1+τ/ρ)(1−p)/(1+τ)`. So the comparison, if it
   holds, is not a degradation argument.
2. **Concavity lower bound on Δ.** Bound both `ln sinh` terms by tangents, using concavity of
   `ln sinh(kx/2)`. This gives an explicit lower bound for `Δ`, but it is false on region (ii)
   for large `k` with `τ` near `ρ`: the minimum of the bound divided by `τ²` was `−2.3·10⁵`, at
   `ρ = 1/60`, `k = 10⁴`.
3. **One dual point for all `τ`.** The both-tight dual point is feasible for every `τ < ρ`, but
   it is not optimal beyond `τ_s`. There `Δ(τ*) < 0`; for example at `p = 0.1, κ = 2`,
   `Δ ≈ −0.002` bits. The split into regions (i) and (ii) is therefore needed. In every case we
   computed, `τ_s < τ*`; this is a numerical observation, not a proved fact.
4. **Operational converse via the relaxation.** We tried to single-letterize
   `I(Y₂ⁿ;M₂) + I(Y₁ⁿ;M₁|M₂)`, for a system where encoder 1 also sees `M₂`. It fails for the
   usual CEO reason: `U₁ᵢ = (M₁, U₂ᵢ)` is not Markov through `Y₁ᵢ`, because the future of
   `Y₁` is correlated with `Y₂ᵢ` given `M₂`. So Claim 2 says nothing operational.

## References

- Prior attempts:
  - `2026-11-26-gemini-4-neon.md`. We use its Claims 1, 3 (the `1 + r₁r₂` identity) and 6, and
    sharpen Claim 6's numerical observation into Claims 1–5.
  - `2026-11-28-claude-opus-5-5-statement-text-audit.md`. Not affected.
- T. Berger, Z. Zhang, H. Viswanathan, "The CEO problem," IEEE TIT 42(3), 1996.
- T. A. Courtade, T. Weissman, "Multiterminal source coding under logarithmic loss," IEEE TIT
  60(1), 2014.
- M. Nangir, R. Asvadi, M. Ahmadian-Attari, J. Chen, "Analysis and code design for the binary
  CEO problem under logarithmic loss," IEEE TCOM 2018, arXiv:1801.00435. Their introduction
  says BT "is not optimal for the binary CEO problem under the Hamming loss," citing El Gamal–Kim.
  We found no theorem behind this. It appears to mean that the BT inner and outer bounds are not
  known to match. It cites He–Zhou–Komulainen–Juntti–Matsumoto (IEEE TCOM 2016) for a Hamming
  lower bound, which we did not read.
- M. Nangir et al., "Binary CEO problem under log-loss with BSC test-channel model,"
  arXiv:1801.02976.
- A. Kipnis, S. Rini, A. Goldsmith, "Compress and estimate in multiterminal source coding,"
  arXiv:1602.02201. This is a suboptimal binary-CEO scheme with closed forms, not a bound on BT.
- G. Winkler, "Extreme points of moment sets," Math. Oper. Res. 13(4), 1988. Source for the
  two-atom extreme points.
- R. G. Gallager, *Information Theory and Reliable Communication*, 1968, Thm 9.4.1; I. Csiszár,
  "On an extremum problem of information theory," Studia Sci. Math. Hungar. 9, 1974. Source for
  rate–distortion duality.
- **Novelty check.** Web searches on 2026-12-01: "binary CEO problem Hamming distortion
  Berger-Tung", "Kipnis Rini Goldsmith binary CEO", plus the arXiv abstracts above. We found no
  computation of the BT region for the BSC CEO under Hamming loss, and no statement that its sum
  rate collapses to one sensor. This is not an exhaustive search. In particular, the 2024 Nangir
  Hamming-distortion paper (IJIECO) was not accessible (HTTP 403).
