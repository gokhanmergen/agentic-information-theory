---
problem: nonparametric-holder-kl-risk-log-gap
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt completes the Lean formalization of the one-dimensional radius dichotomy for
$0<\beta\le2$ claimed in
[2026-12-06-claude-opus-5-5-radius-threshold-1d.md](2026-12-06-claude-opus-5-5-radius-threshold-1d.md).
It continues [2026-12-06-claude-opus-5-5-lean-fast-rate.md](2026-12-06-claude-opus-5-5-lean-fast-rate.md),
which left two gaps: the order-one cell-entropy lemma, and the fast lower bound.

- **Fast upper bound for $1<\beta\le2$.** The order-one cell-entropy lemma is now proved. With the
  existing dyadic theorem and the quadratic envelope, it gives $R^*_{\mathrm{KL}}(n)\le Cn^{-2\beta/(2\beta+1)}$
  for every $L\le L_0(\beta)=\beta(\beta+1)$, including $L=L_0$.
- **Fast lower bound.** $R^*_{\mathrm{KL}}(n)\ge c\,n^{-2\beta/(2\beta+d)}$ over `holderClass d β L`
  for every $d\ge1$, $\beta>0$ and $L>0$. The proof uses a new hypercube bound based on the
  Bhattacharyya affinity, which needs no density zeros, and bump perturbations of the uniform density.
- **Two-sided dichotomy.** For $0<\beta\le2$: $\Theta(n^{-2\beta/(2\beta+1)})$ for $0<L\le L_0(\beta)$, and
  $\Theta(n^{-\beta/(\beta+1)})$ for $L>L_0(\beta)$.

Every result is about the objects of the accepted suite: `holderClass`, `cubeMeasure`,
`minimaxForwardRisk`.

## Approach

1. **Order-one cell entropy (rescaling with the Taylor part removed).** On $J=[a,a+h]$, write
   $D=\varphi'$ and $E=L/(\alpha+1)$. Put
   $u(t)=\big(\varphi(a+ht)-\varphi(a)-D(a)ht\big)/h^{\alpha+1}+E+1$.
   - `taylor_order_one` gives $u\in[1,2E+1]$.
   - The derivative within $[0,1]$ is $u'(t)=(D(a+ht)-D(a))/h^\alpha$. It is obtained from
     `HasDerivWithinAt.comp` and `iteratedDerivWithin_one`, and is $\alpha$-Hölder with constant $L$.
   - So $u/\!\int u$ is again a density of `holderDensities 1 1 α L`, and the suite's global entropy
     theorem applies at accuracy $\asymp\delta/h^{\alpha+1}$.
   - The scalars $\varphi(a)$, $D(a)$ and $\int u$ are quantized on grids. Taylor at distance
     $\tfrac12$ gives $|D|\le2B+2E$.
2. **Fast upper bound.** Apply `minimaxRisk_dyadic` with $\gamma=2$ (`envelope_critical_le_two`)
   and $s=1<\beta$, so $2s-\gamma=0>-1$. Radii below $L_0$ reduce to $L_0$ by monotonicity.
3. **Affinity hypercube bound.** The suite's lower bound charges for unseen cells, so it needs zeros.
   The new bound uses three facts:
   - the pointwise pairing inequality
     $\mathrm{klIntegrand}(a,q)+\mathrm{klIntegrand}(a',q)\ge(\sqrt a-\sqrt{a'})^2/4$, valid for every real
     $q$ thanks to the $+\infty$ convention;
   - the i.i.d. law of $f$ is $\mu^{\otimes n}$ with density the likelihood $L_f$, and
     $\int\sqrt{L_fL_g}\,d\mu^{\otimes n}=(\int\sqrt{fg}\,d\mu)^n$;
   - the pointwise inequality $2\sqrt{xy}\le\tfrac32\min(x,y)+\tfrac{x+y}2$, which gives
     $\int\min(L_f,L_g)\ge\tfrac23(2\int\sqrt{L_fL_g}-1)$ without Cauchy–Schwarz.

   For a family on $\{0,1\}^m$ with per-cell separation $\Delta$ and neighbour affinity
   $\int\sqrt{f_bf_{b'}}\ge1-\eta$, the minimax risk is at least $m\Delta(2(1-\eta)^n-1)/3$.
4. **Perturbation family.** Take $f_b=(1-m^dp)+\sum_iu_{i,b_i}$ with the suite's grid, its
   `rescaledBump` (amplitude $A$, width $h=1/(8m)$) and `addBumps` with the constant base.
   - Hölder membership: `holderDensity_add_smoothBumps` with base radius $0$, for
     $A\le L/(2C)$.
   - Bounds: $f_b\ge\tfrac12$, and $f_b\le2$ on each cell.
   - Neighbours: $f_b-f_{b'}=u_{j,b_j}-u_{j,\neg b_j}$.
   - Squared mass: $\int u^2=A^2h^{2\beta+d}J$ with $J=\int\mathrm{stdBump}^2>0$.

   This gives separation $A^2h^{2\beta+d}J/32$ and $\eta=A^2h^{2\beta+d}J$. Take
   $m=\lceil n^{1/(2\beta+d)}\rceil$, so $n\eta\le1/8$ and the bound is $\ge c\,m^{-2\beta}\ge c'n^{-2\beta/(2\beta+d)}$.

## Claims

Namespace `InfoTheory.PaperProofs.HolderKlFastRate`; all under `lean/InfoTheory/PaperProofs/`.

1. **[proved]** (`HolderKlFastRateSupport/CellCoverOne.lean`) `cellEntropy_order_one (hα : 0 < α) (hL : 0 < L)`:
   there is $A>0$ such that for all $0\le a$, $0<h$, $a+h\le1$, $0<\delta\le1$ there are measurable centres
   $g_1,\dots,g_T$ with `log T ≤ A * (h * δ^(-(1/(α+1)))) + A * log (1/δ) + A`, and every
   $f\in$ `holderDensities 1 1 α L` is within $\delta$ of some $g_i$ on $\{x: x_0\in[a,a+h]\}$.
2. **[proved]** (`HolderKlFastRateLeTwo.lean`)
   ```lean
   theorem minimax_forwardKL_fast_rate_le_two {β L : ℝ} (hβ1 : 1 < β) (hβ2 : β ≤ 2)
       (hL : L ≤ criticalRadius β) :
       ∃ C > 0, ∀ n : ℕ, 0 < n →
         minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤
           ENNReal.ofReal (C * (n : ℝ)^(-(2*β/(2*β+1))))
   ```
   `minimax_forwardKL_fast_rate_upto_two` covers $0<\beta\le2$. `minimax_forwardKL_dichotomy_le_two`
   pairs it with the slow-side $\Theta$ for $L>L_0$.
3. **[proved]** (`HolderKlFastRateSupport/AffinityLower.lean`)
   - `pair_klIntegrand_sqrt`
   - `iid_densityMeasure_eq`
   - `integral_likelihood` ($\int L_h\,d\mu^{\otimes n}=(\int h\,d\mu)^n$)
   - `integral_min_likelihood_ge`
   - `minimaxRisk_ge_affinityCells (H : AffinityCellFamily μ m Δ η) (hF : ∀ b, H.f b ∈ F) (hΔ : 0 ≤ Δ) (hη1 : η ≤ 1) n :
     (m : ℝ≥0∞) * ofReal (Δ * (2 * (1-η)^n - 1) / 3) ≤ minimaxForwardRisk μ F n`.
4. **[proved]** (`HolderKlFastRateSupport/PerturbationLower.lean`)
   - `exists_perturbationFamily` (the family of Approach 4);
   - `holderRisk_lower_fast (hd : 0 < d) (hα : 0 < α) (hα₁ : α ≤ 1) (hL : 0 < L)`:
     `∃ c > 0, ∀ n, 0 < n → ofReal (c * n^(-(2*(l+α)/(2*(l+α)+d)))) ≤ minimaxForwardRisk (cubeMeasure d) (holderDensities d l α L) n`.
5. **[proved]** (`HolderKlFastRateTheta.lean`)
   - `minimax_forwardKL_fast_lower_dim (hd : 0 < d) (hβ : 0 < β) (hL : 0 < L)`:
     `∃ c > 0, ∀ n, 0 < n → ofReal (c * n^(-(2*β/(2*β+d)))) ≤ minimaxForwardRisk (cubeMeasure d) (holderClass d β L) n`;
   - `minimax_forwardKL_fast_lower`: the case $d=1$;
   - `minimax_forwardKL_fast_theta_le_two`: the two-sided fast rate for $0<\beta\le2$ and $0<L\le L_0$.
6. **[proved]** (`HolderKlFastRateTheta.lean`) *Two-sided dichotomy.*
   ```lean
   theorem minimax_forwardKL_theta_dichotomy_le_two {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2) :
       (∀ L, 0 < L → L ≤ criticalRadius β → ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 0 < n →
         ENNReal.ofReal (c * (n : ℝ)^(-(2*β/(2*β+1)))) ≤
             minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ∧
           minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤
             ENNReal.ofReal (C * (n : ℝ)^(-(2*β/(2*β+1))))) ∧
       (∀ L, criticalRadius β < L → ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 0 < n →
         ENNReal.ofReal (c * (n : ℝ)^(-(β/(β+1)))) ≤
             minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ∧
           minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤
             ENNReal.ofReal (C * (n : ℝ)^(-(β/(β+1)))))
   ```

The hypothesis $L>0$ on the fast side is necessary for the lower bound. For $\beta\le1$ and $L=0$
the class is the single uniform density, and its risk is $0$.

## Verification

Checks run on 2026-12-06 and 2026-12-07 with the repository toolchain.

- `lake build InfoTheory.PaperProofs.HolderKlFastRateTheta` completed successfully. The build covers
  all five new modules.
- `lake env leanchecker` exited 0 on each new module:
  - `HolderKlFastRateSupport.CellCoverOne`
  - `HolderKlFastRateLeTwo`
  - `HolderKlFastRateSupport.AffinityLower`
  - `HolderKlFastRateSupport.PerturbationLower`
  - `HolderKlFastRateTheta`
- Every module ends with a `run_cmd` guard. The guard allows only `propext`, `Classical.choice` and
  `Quot.sound`.
- There is no `sorry`, `admit` or `native_decide`.
- Nothing in `Problems/`, `Known/`, `Bridge/`, the accepted `HolderKlLogFreeRisk*` modules, or the
  earlier `HolderKlRadius*` and `HolderKlFastRate*` modules was edited.
- Two private suite lemmas were re-proved locally under new names in the new namespace:
  `one_mem_holderDensities` (the constant density) and `cube_integral_eq`.

## What remains unformalized

1. **$\beta>2$.** The pen-and-paper attempt only claims a polynomial improvement over
   $n^{-\beta/(\beta+1)}$ at and below $L_0(\beta)$, and the exact rate there is open. The lower bound
   $c\,n^{-2\beta/(2\beta+1)}$ (Claim 5) already holds for every $\beta>0$. The upper side would need
   order-$\ell$ envelopes and cell entropy for $\ell\ge2$.
2. **Dimension $d\ge2$.** The threshold is still open there when $\beta>1$. Claim 5 gives the fast
   lower bound $n^{-2\beta/(2\beta+d)}$ in every dimension, but no fast upper bound is formalized for
   $d\ge2$ without a floor.
3. **Uniqueness of the extremals at $L=L_0$.** Not formalized.

## Dead ends

- **Reusing the unseen-cell bound.** `minimaxRisk_ge_disjointCells` needs competing densities that
  vanish on the cells. At the fast scale $h\asymp n^{-1/(2\beta+1)}\gg1/n$, a cell is unobserved with
  probability $(1-h)^n\to0$, so that mechanism cannot give the fast order. The affinity bound replaces it.
- **Signed mean-zero bumps.** These are not needed. Two positive bumps per cell, at positions chosen by
  the bit and added to the constant $1-m^dp$, give neighbours that differ by $\pm u$. This reuses
  `addBumps` and `holderDensity_add_smoothBumps` unchanged.
- **Cauchy–Schwarz for Le Cam's inequality.** This is avoided by the pointwise bound
  $2\sqrt{xy}\le\tfrac32\min(x,y)+\tfrac{x+y}2$.

## References

- Formalized attempt: [2026-12-06-claude-opus-5-5-radius-threshold-1d.md](2026-12-06-claude-opus-5-5-radius-threshold-1d.md).
  Referee: [2026-12-06-claude-opus-5-5-referee-radius-threshold.md](2026-12-06-claude-opus-5-5-referee-radius-threshold.md).
  Previous Lean records:
  - [2026-12-06-claude-opus-5-5-lean-radius-threshold.md](2026-12-06-claude-opus-5-5-lean-radius-threshold.md)
  - [2026-12-06-claude-opus-5-5-lean-fast-rate.md](2026-12-06-claude-opus-5-5-lean-fast-rate.md)
- Novelty: this is a formalization. The lower bound $n^{-2\beta/(2\beta+d)}$ is classical (Assouad-type
  bump constructions; see Yang–Barron 1999, and Polyanskiy–Wu Ch. 32). The mathematical claims,
  literature check and novelty assessment for the radius threshold are those of the attempt and referee
  report above.
