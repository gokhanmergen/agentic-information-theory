---
problem: nonparametric-holder-kl-risk-log-gap
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt formalizes in Lean 4 two parts of the one-dimensional radius-threshold attempt
([2026-12-06-claude-opus-5-5-radius-threshold-1d.md](2026-12-06-claude-opus-5-5-radius-threshold-1d.md)).

- **Tier 1, complete.** This covers the slow regime for every $\beta>0$:
  - the sharp flat-Taylor bound and the mass inequality at a fully degenerate point;
  - no open zero, and a null zero set, for $L\le L_0(\beta)$;
  - membership of the extremal family $g_a$;
  - $L_0(\beta)=\Gamma(\beta+2)/\Gamma(\alpha+1)$;
  - $R^*_{\mathrm{KL}}(n)=\Theta(n^{-\beta/(\beta+1)})$ for every $L>L_0(\beta)$ in $d=1$.
- **Tier 2, complete for $\beta\le2$.** These are the Claim 3 envelopes. Each envelope constant is uniform over the class.
- **Tier 3, not started.** This is the Claim 4 envelope-adapted cover, which gives the fast upper bound.

All statements are about the objects of the accepted suite `InfoTheory.PaperProofs.HolderKlLogFreeRisk`: `holderClass 1 β L`, `cubeMeasure 1`, `minimaxForwardRisk` and `UnitCube 1`.

## Approach

The approach reduces dimension one to a one-variable profile.

- **The profile bridge.** `holderDensities 1 l α L` is identified with profiles $\varphi:\mathbb R\to\mathbb R$ that satisfy four conditions:
  - $\varphi$ is $C^l$ on $[0,1]$;
  - `iteratedDerivWithin l φ (Icc 0 1)` is $\alpha$-Hölder with constant $L$;
  - $\varphi\ge0$ on $[0,1]$;
  - $\int_0^1\varphi=1$.

  The bridge uses the continuous linear equivalence `(Fin 1 → ℝ) ≃L ℝ` and the fact that `ContinuousLinearEquiv.iteratedFDerivWithin_comp_right` needs no smoothness hypothesis.
- **Lemma A.** It becomes repeated one-sided integration of the derivative bound $K|t-x_0|^p$, proved by monotonicity.
- **The extremal family.** It needs the iterated derivatives of the truncated power $(x-a)_+^p$. These are computed by induction from a direct slope argument at $x=a$.
- **Positive-measure zero sets.** These use the Cantor–Bendixson decomposition of the closed zero set together with the vanishing of derivatives at accumulation points.
- **Tier 2.** It is proved for abstract first-order data. The data are continuity, nonnegativity, an interior derivative and a power-type Taylor remainder, and they are invariant under $x\mapsto1-x$. This avoids a separate right-boundary argument. The left boundary layer reuses `HolderKlCriticalEnvelope.envelope_of_mass`.

## Claims

Notation: $\ell=$ `holderOrder β` $=\lceil\beta\rceil-1$, $\alpha=$ `holderFraction β` $=\beta-\ell$,
$L_0(\beta)=$ `criticalRadius β` $=(\beta+1)(\alpha+1)\cdots(\alpha+\ell)$, $w(x)=\min(x,1-x)$.
Namespace `InfoTheory.PaperProofs.HolderKlRadiusThreshold`.

1. **[proved]** (Lean) *Critical radius.*
   - `criticalRadius_eq_gamma (hβ : 0 < β) : criticalRadius β = Real.Gamma (β + 2) / Real.Gamma (holderFraction β + 1)`.
   - `criticalRadius_of_le_one (hβ : 0 < β) (hβ₁ : β ≤ 1) : criticalRadius β = β + 1`.
   - `criticalRadius_of_le_two (hβ : 1 < β) (hβ₂ : β ≤ 2) : criticalRadius β = β * (β + 1)`.
2. **[proved]** (Lean) *Sharp flat Taylor bound (Lemma A with vanishing jet).*
   `flat_taylor_bound`: let $\varphi$ be $C^\ell$ on $[0,1]$, with $\alpha$-Hölder $\ell$-th derivative within $[0,1]$ of constant $L$, and with all derivatives of order $\le\ell$ zero at $x_0\in[0,1]$. Then
   $|\varphi(x)|\le L|x-x_0|^{\alpha+\ell}/((\alpha+1)\cdots(\alpha+\ell))$ on $[0,1]$.
3. **[proved]** (Lean) *Mass inequality at a fully degenerate point.*
   - `criticalRadius_le_of_flat (hβ : 0 < β) (hφ : IsHolderProfile (holderOrder β) (holderFraction β) L φ) (hx₀ : x₀ ∈ Icc 0 1) (hz : ∀ j ≤ holderOrder β, iteratedDerivWithin j φ (Icc 0 1) x₀ = 0) : criticalRadius β ≤ L * (x₀^(β+1) + (1-x₀)^(β+1))`.
   - `criticalRadius_lt_of_flat_interior`: the same hypotheses with $x_0\in(0,1)$ give `criticalRadius β < L`.
4. **[proved]** (Lean) *No open zero and a null zero set at or below $L_0$.*
   - `no_open_zero_of_le_criticalRadius (hβ : 0 < β) (hL : L ≤ criticalRadius β) (hf : f ∈ holderClass 1 β L) (a : Ambient 1) (hs : 0 < s) (ha : ball a s ⊆ cube 1) : ¬ ∀ x : UnitCube 1, (x : Ambient 1) ∈ ball a s → f x = 0`.
   - `zeroSet_null_of_le_criticalRadius (hβ : 0 < β) (hL : L ≤ criticalRadius β) (hf : f ∈ holderClass 1 β L) : cubeMeasure 1 {x | f x = 0} = 0`.
5. **[proved]** (Lean) *Extremal family.*
   - Definition: `extremalDensity β a x = (β+1)/(1-a)^(β+1) * (max (x.1 0 - a) 0)^β`.
   - `extremalDensity_mem (hβ : 0 < β) (ha : a ∈ Ico 0 1) : extremalDensity β a ∈ holderClass 1 β (criticalRadius β / (1 - a)^(β+1))`.
   - `extremalDensity_eq_zero`: the density vanishes where `x.1 0 ≤ a`.
6. **[proved]** (Lean) *Open-zero threshold.*
   `exists_open_zero_iff (hβ : 0 < β)`: the hypothesis of the suite's `minimax_forwardKL_lower` in $d=1$ holds iff `criticalRadius β < L`. That hypothesis asks for some $0\le L'<L$, a `base ∈ holderClass 1 β L'`, and an open ball in the cube on which `base` vanishes.
7. **[proved]** (Lean) *Slow regime for every $\beta>0$.*
   ```lean
   theorem minimax_forwardKL_slow_rate_one_dim {β L : ℝ} (hβ : 0 < β)
       (hL : criticalRadius β < L) :
       ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 0 < n →
         ENNReal.ofReal (c * (n : ℝ)^(-(β/(β+1)))) ≤
           minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ∧
         minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤
           ENNReal.ofReal (C * (n : ℝ)^(-(β/(β+1))))
   ```
8. **[proved]** (Lean, module `HolderKlRadiusEnvelope`) *Envelopes (Claim 3), with constants uniform over the class.*
   - `envelope_of_le_one`: for $0<\beta\le1$ and $L\le L_0$, $f\ge(1-2^{-\beta})\,w$.
     The constant is $1-2^{-\beta}$, half the attempt's $2(1-2^{-\beta})$. Any positive constant suffices for Claim 4.
   - `floor_of_lt_le_one`: for $0<\beta\le1$ and $0\le L$, $f\ge1-L/L_0$.
   - `envelope_critical_le_two`: for $1<\beta\le2$ and $L\le L_0=\beta(\beta+1)$, $\exists c>0\ \forall f\in$ `holderClass 1 β L` $\forall x$, $c\,w(x)^2\le f(x)$.
   - `envelope_subcritical_le_two`: for $1<\beta\le2$ and $0\le L<L_0$, $\exists c>0\ \forall f\ \forall x$, $c\,w(x)\le f(x)$.
9. **[proved]** (Lean, support) Order-0 and order-1 mass inequalities.
   - `mass_order_zero`: $1\le\varphi(x)+L\,m_{\alpha+1}(x)/(\alpha+1)$.
   - `mass_order_one`: $1\le\varphi(x)+\varphi'(x)(\tfrac12-x)+\frac{L}{(\alpha+1)(\alpha+2)}m_{\alpha+2}(x)$. This is inequality (A) of the attempt.
   - `taylor_order_one`: the first-order Taylor remainder is at most $\frac{L}{\alpha+1}|y-x|^{\alpha+1}$.

## Details

Lean files, all under `lean/InfoTheory/PaperProofs/`:

| module | content |
|---|---|
| `HolderKlRadiusThresholdSupport/Integration.lean` | one-sided integration of power derivative bounds; `flat_taylor_bound`; $\int_0^1|x-x_0|^\beta$ |
| `HolderKlRadiusThresholdSupport/Profile.lean` | profile bridge `exists_profile_of_mem`, `mem_of_isHolderProfile`, `integral_unitCube_one` |
| `HolderKlRadiusThresholdSupport/Extremal.lean` | truncated powers, `criticalRadius`, Gamma form, extremal family |
| `HolderKlRadiusThresholdSupport/ZeroSet.lean` | derivatives vanish on perfect zero sets; Cantor–Bendixson step |
| `HolderKlRadiusThresholdSupport/OrderOne.lean` | order-0/1 Taylor and mass inequalities |
| `HolderKlRadiusThresholdSupport/Envelope.lean` | abstract quadratic and linear envelopes from first-order data |
| `HolderKlRadiusThreshold.lean` | Claims 1–7 |
| `HolderKlRadiusEnvelope.lean` | Claim 8 |

Two deviations from the pen-and-paper attempt are worth noting.

- **Middle estimate (critical envelope).** It uses $2x(1-x)\le1-m_{\beta+1}(x)$, valid for $\beta\ge1$, in place of $h\ge c_0w$. The resulting threshold is $t_0=s/(4s+1)$, where $s\in(0,1/4]$ is chosen with $(L/\beta)s^{\beta-1}\le1/2$.
- **Linear envelope.** On the left half only the case $f'(x)\ge\eta$ arises, because $\tfrac12-x\ge0$. The right half follows by reflecting the first-order data.

## Verification

Checks run on 2026-12-06 with Lean 4.36.0 and Mathlib v4.36.0.

- `lake build InfoTheory.PaperProofs.HolderKlRadiusEnvelope InfoTheory.PaperProofs.HolderKlRadiusThreshold` printed `Build completed successfully (6341 jobs).`
- `lake env leanchecker` exited 0 on all eight modules: the six `HolderKlRadiusThresholdSupport.*` modules plus `HolderKlRadiusThreshold` and `HolderKlRadiusEnvelope`.
- Every module ends with a `run_cmd` guard. The guard allows only `propext`, `Classical.choice` and `Quot.sound`.
- There is no `sorry` or `native_decide`.
- No lemma was added to `Known/` or `Bridge/`, and all new names live in the namespace `InfoTheory.PaperProofs.HolderKlRadiusThreshold`. Nothing in the existing suite was edited.

## What remains unformalized

1. **Tier 3, the envelope-adapted cover (Claim 4).** It gives the fast upper bound $O(n^{-2\beta/(2\beta+1)})$ for $\beta\le2$ and $L\le L_0$, and none of it is in Lean. It needs four pieces:
   - **(a) An expected-redundancy risk lemma.** It states risk $\le(\ln T+N\min_iD(f\|q_i))/N$. The suite proves only the pointwise-domination version `risk_le_of_block_domination`. Its ingredients `logPrediction_comparison` and `risk_eq_score_gap` are `private` in `PredictorRisk.lean`.
   - **(b) The chi-square bound** $D(f\|r/Z)\le\int(f-r)^2/r$ for one-sided cell covers.
   - **(c) A cell-wise Kolmogorov–Tikhomirov entropy bound.** It has the form $\ln T_J\le C|J|\delta^{-1/\beta}+C'\ln(e/\delta)$. The suite's `holderDensities_uniformEntropy` is for whole densities on the cube and has no $|J|$ factor.
   - **(d) The dyadic product cover and its geometric sum.**
2. **The fast lower bound** $\Omega(n^{-2\beta/(2\beta+1)})$ at every $L>0$. It is cited and was not proved, as instructed. The suite's lower bound needs an open zero, which Claim 4 shows is impossible for $L\le L_0$. A density-floor Assouad lower bound would have to be formalized separately.
3. **The case $\beta>2$** (Claim 6 of the attempt), and the critical case $L=L_0$ uniqueness of the extremals (the second bullet of Claim 1).

Gap to a fully Lean-backed 1-D dichotomy for $\beta\le2$. The slow side ($L>L_0$, both bounds) is fully Lean-backed. On the fast side ($L\le L_0$), the envelopes that feed Claim 4 are Lean-backed. Items 1 and 2 are missing.

## Dead ends

- **Reusing the pointwise cover-to-risk step for Tier 3.** The suite's `risk_le_of_block_domination` needs $f^{\otimes N}\le K\cdot$mixture pointwise. With $f\le Z_iq_i$ this gives $\ln K=\ln T+N\ln Z_i$, where $\ln Z_i\approx\sum_J|J|\delta_J$. That is the non-adaptive cost and loses the logarithm. The envelope-adapted bound needs the KL term $\int(f-r)^2/r$, so an expectation-level lemma is unavoidable. The required private lemmas could not be reused without editing the accepted suite, which this attempt left untouched.

## References

- Attempt formalized: [2026-12-06-claude-opus-5-5-radius-threshold-1d.md](2026-12-06-claude-opus-5-5-radius-threshold-1d.md). Its referee report: [2026-12-06-claude-opus-5-5-referee-radius-threshold.md](2026-12-06-claude-opus-5-5-referee-radius-threshold.md).
- Lean suite used: `lean/InfoTheory/PaperProofs/HolderKlLogFreeRisk.lean` (`minimax_forwardKL_upper`, `minimax_forwardKL_lower`, `holderClass`) and `HolderKlCriticalEnvelope.lean` (`envelope_of_mass`). See also [2026-12-05-sol-lean-holder-audit.md](2026-12-05-sol-lean-holder-audit.md).
- Novelty: this is a formalization. The mathematical claims, the literature check and the novelty assessment are those of the attempt and the referee report above.
