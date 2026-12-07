---
problem: nonparametric-holder-kl-risk-log-gap
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt formalizes in Lean 4 the fast-rate upper bound (Claim 4, "envelope-adapted cover")
of the one-dimensional radius-threshold attempt
([2026-12-06-claude-opus-5-5-radius-threshold-1d.md](2026-12-06-claude-opus-5-5-radius-threshold-1d.md)),
completely for $0<\beta\le1$, and reduces the case $1<\beta\le2$ to a single missing lemma.
It continues the Lean record
[2026-12-06-claude-opus-5-5-lean-radius-threshold.md](2026-12-06-claude-opus-5-5-lean-radius-threshold.md),
whose "Tier 3" this is.

- **Proved for $0<\beta\le1$ and every $L\le L_0(\beta)=\beta+1$, including $L=L_0$:**
  $R^*_{\mathrm{KL}}(n)\le C\,n^{-2\beta/(2\beta+1)}$ over `holderClass 1 β L`, with no logarithm.
  With the slow-side theorem of the previous record this gives the one-dimensional dichotomy for
  $\beta\le1$: upper bound $n^{-2\beta/(2\beta+1)}$ for $L\le L_0$, and $\Theta(n^{-\beta/(\beta+1)})$ for $L>L_0$.
- **Generic, order-independent machinery (proved):**
  - an expected-redundancy risk lemma (`risk ≤ log T/(n+1) + D(f‖q_i)`);
  - the chi-square bound $D(f\,\|\,r/\textstyle\int r)\le\int(f-r)^2/r$;
  - a glued cell-cover risk bound with cell-dependent accuracies;
  - the dyadic-cell theorem: an envelope $f\ge c\,w^\gamma$ plus cell-wise entropy
    $\log T_J\le A(|J|\delta^{-1/\beta}+\log(1/\delta)+1)$ gives the fast rate whenever
    $0<s<\beta$ and $2s-\gamma>-1$.
- **Not proved:** the cell-wise entropy bound for order $\ell=1$ (needed for $1<\beta\le2$),
  the fast lower bound, and anything for $\beta>2$.

All results are about the objects of the accepted suite: `holderClass 1 β L`, `cubeMeasure 1`,
`minimaxForwardRisk`, the same objects as `minimax_forwardKL_slow_rate_one_dim`.

## Approach

1. **Expected-redundancy lemma.** The suite's `risk_le_of_block_domination` needs pointwise
   domination $f^{\otimes N}\le K\cdot$mixture, which costs $\log K\approx N\sum_J|J|\delta_J$ and
   loses the logarithm. The new lemma works in expectation:
   $\mathbb E\log(\text{mixture})\ge\mathbb E\log q_i^{\otimes N}-\log T$, so the risk of the Cesàro
   predictor is at most $\log T/(n+1)+D(f\|q_i)$ for every $i$. The suite's private helpers
   (`logPrediction_comparison`, `risk_eq_score_gap`) were re-proved in the new module; the accepted
   suite was not edited.
2. **Chi-square.** Pointwise $a(\log a-\log b)\le(a-b)^2/b+a-b$, and $\log Z\le Z-1$.
3. **Gluing.** On finitely many measurable cells covering the space, take one cover centre per
   cell, clamp it to $\max(\delta_J,\min(g+\delta_J,M+\delta_J))$ so that
   $\max(f,\delta_J)\le r\le f+2\delta_J$, glue by a pointwise finite maximum over the cells
   containing the point, and normalize. If $4\delta_J^2\le H(x)\max(f(x),\delta_J)$ on each cell,
   then $D(f\|r/\int r)\le\int H$.
4. **Cell entropy by rescaling (order $0$).** On $J=[a,a+h]$ put $v=\varphi(a)$ and
   $u(t)=(\varphi(a+ht)-v)/h^\beta+L+1\in[1,2L+1]$. Then $u/\!\int u$ is again a density of
   `holderDensities 1 0 β L`. The suite's global uniform-entropy theorem
   (`holderDensities_uniformEntropy`) at accuracy $\asymp\delta/h^\beta$ then costs
   $\asymp h\,\delta^{-1/\beta}$. The scalars $v$ and $\int u$ are quantized on grids, which costs
   $O(\log(1/\delta))$. This replaces the Kolmogorov–Tikhomirov chaining of Lemma E in the
   pen-and-paper attempt.
5. **Dyadic cells.** Use the cells $[2^{-k-2},2^{-k-1}]$ for $k<K$, the end cell $[0,2^{-K-1}]$, and
   their mirror images. Set $\delta_k=\delta_0 2^{-ks}$ with $\delta_0=N^{-\beta/(2\beta+1)}$ and
   $K=\lceil1/s\rceil(\lfloor\log_2N\rfloor+1)$. The bound function is
   $H=4\cdot(4^s)^2c^{-1}\delta_0^2\,w^{2s-\gamma}+4\delta_K$. Its integral is $O(\delta_0^2)$ because
   $\int_0^1\min(x,1-x)^p\le2/(p+1)$ for $p>-1$. The entropy sum is a geometric series with ratio
   $2^{-(1-s/\beta)}$, plus $O(\log^2N)$, which is absorbed by $\log N\le N^\varepsilon/\varepsilon$.
6. **$\beta\le1$.** The envelope $f\ge(1-2^{-\beta})w$ (`envelope_of_le_one`) gives $\gamma=1$; take
   $s=\beta/2$, so that $2s-\gamma=\beta-1>-1$. Radii $L<L_0$ reduce to $L_0$ by monotonicity of
   the class.

## Claims

Namespace `InfoTheory.PaperProofs.HolderKlFastRate`. Notation: $N=n+1$, $w(x)=$`boundaryDist x`$=\min(x,1-x)$.

1. **[proved]** (Lean, `HolderKlFastRateSupport/ExpectedRisk.lean`) *Expected-redundancy bound.*
   ```lean
   theorem forwardRisk_le_log_card_add_kl {f : X → ℝ} (hf : IsDensity μ f)
       {B : ℝ} (hB : ∀ x, f x ≤ B) (hq : ∀ i, IsDensity μ (q i)) {l u : ℝ} (hl : 0 < l)
       (hqu : ∀ i x, l ≤ q i x ∧ q i x ≤ u) (n : ℕ) (i : ι) :
       forwardRisk μ n f (prefixAverage q n) ≤
         ENNReal.ofReal (Real.log (Fintype.card ι) / ((n : ℝ)+1) +
           ∫ x, f x * (Real.log (f x) - Real.log (q i x)) ∂μ)
   ```
2. **[proved]** (same module) *Chi-square bound.* `kl_normalized_le_chiSq`: for a density $f\le B$ and
   a measurable $r$ with $l\le r\le u$, $l>0$,
   `∫ f (log f - log (r / ∫ r)) ≤ ∫ (f - r)^2 / r`. `kl_le_chiSq` is the normalized special case.
3. **[proved]** (`FloorRate.lean`) `minimaxRisk_of_uniformEntropy_floor`: a uniformly bounded class
   with `UniformEntropy F a C` and a floor $\rho>0$ has
   `minimaxForwardRisk μ F n ≤ ofReal ((C 2^a + 1/(4ρ)) (n+1)^(-(2/(2+a))))`.
   `minimaxForwardRisk_mono` gives monotonicity of the minimax risk in the class.
4. **[proved]** (`ProductCover.lean`) *Glued cell covers.* `minimaxRisk_of_cellCovers`: given finitely
   many measurable cells `S k` covering `X`, accuracies `δ k > 0`, measurable centres
   `g k : Fin (T k) → X → ℝ` covering every `f ∈ F` on `S k` within `δ k`, and an integrable `H` with
   `4 δ_k² ≤ H x · max (f x) δ_k` on `S k`, then
   `minimaxForwardRisk μ F n ≤ ofReal ((∑ k, log (T k)) / (n+1) + ∫ H)`.
5. **[proved]** (`CellCover.lean`) *Cell entropy, order zero.* `cellEntropy_order_zero (hα : 0 < α) (hL : 0 < L)`:
   there is $A>0$ such that for all $0\le a$, $0<h$, $a+h\le1$, $0<\delta\le1$ there are measurable
   centres $g_1,\dots,g_T$ with
   `log T ≤ A * (h * δ^(-(1/α))) + A * log (1/δ) + A`, and every $f\in$ `holderDensities 1 0 α L` is
   within $\delta$ of some $g_i$ on $\{x: x_0\in[a,a+h]\}$.
6. **[proved]** (`BoundaryIntegral.lean`) `boundaryDist_rpow_integral (hp : -1 < p)`:
   $x\mapsto w(x)^p$ is integrable on the 1-D cube and $\int w^p\le2/(p+1)$.
7. **[proved]** (`DyadicCells.lean`, `DyadicRate.lean`) *Envelope-adapted dyadic cover.*
   ```lean
   theorem minimaxRisk_dyadic {F : Set (UnitCube 1 → ℝ)} {β M c γ s A : ℝ}
       (hβ : 0 < β) (hs : 0 < s) (hsβ : s < β) (hp : -1 < 2*s - γ) (hc : 0 < c) (hA : 0 < A)
       (hM : 0 ≤ M) (hd : ∀ f ∈ F, IsDensity (cubeMeasure 1) f) (hB : ∀ f ∈ F, ∀ x, f x ≤ M)
       (henv : ∀ f ∈ F, ∀ x, c * boundaryDist x ^ γ ≤ f x)
       (hCE : ∀ a h δ : ℝ, 0 ≤ a → 0 < h → a + h ≤ 1 → 0 < δ → δ ≤ 1 →
         ∃ T : ℕ, 0 < T ∧ ∃ g : Fin T → UnitCube 1 → ℝ, (∀ i, Measurable (g i)) ∧
           Real.log T ≤ A * (h * δ^(-(1/β))) + A * Real.log (1/δ) + A ∧
           ∀ f ∈ F, ∃ i, ∀ x : UnitCube 1, x.1 0 ∈ Icc a (a+h) → |f x - g i x| ≤ δ) :
       ∃ C > 0, ∀ n : ℕ, 0 < n →
         minimaxForwardRisk (cubeMeasure 1) F n ≤ ENNReal.ofReal (C * (n : ℝ)^(-(2*β/(2*β+1))))
   ```
8. **[proved]** (`HolderKlFastRate.lean`) *Fast rate below $L_0$ with a floor, $\beta\le1$.*
   `minimax_forwardKL_fast_rate_floor (hβ : 0 < β) (hβ1 : β ≤ 1) (hL0 : 0 ≤ L) (hL : L < criticalRadius β)`:
   `∃ C > 0, ∀ n, 0 < n → minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤ ofReal (C * n^(-(2*β/(2*β+1))))`.
   This uses only Claims 1–3 and the suite's global cover.
9. **[proved]** (`HolderKlFastRate.lean`) *Fast rate at and below $L_0$, $\beta\le1$.*
   ```lean
   theorem minimax_forwardKL_fast_rate_le_one {β L : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
       (hL : L ≤ criticalRadius β) :
       ∃ C > 0, ∀ n : ℕ, 0 < n →
         minimaxForwardRisk (cubeMeasure 1) (holderClass 1 β L) n ≤
           ENNReal.ofReal (C * (n : ℝ)^(-(2*β/(2*β+1))))
   ```
10. **[proved]** (`HolderKlFastRate.lean`) *Dichotomy for $\beta\le1$.* `minimax_forwardKL_dichotomy_le_one (hβ : 0 < β) (hβ1 : β ≤ 1)`
    is the conjunction of Claim 9 for every $L\le$ `criticalRadius β` and of
    `minimax_forwardKL_slow_rate_one_dim` for every $L>$ `criticalRadius β`.
11. **[sketch]** *Reduction of $1<\beta\le2$.* Claim 7 is order-independent. For $1<\beta\le2$ the
    envelopes `envelope_critical_le_two` ($\gamma=2$, take $s=1<\beta$, $2s-\gamma=0$) and
    `envelope_subcritical_le_two` ($\gamma=1$) satisfy its hypotheses. The only missing input is
    the order-one analogue of Claim 5 for `holderDensities 1 1 α L`. It follows by the same
    rescaling with the linear Taylor polynomial subtracted:
    $u(t)=(\varphi(a+ht)-\varphi(a)-\varphi'(a)ht)/h^\beta+K$, where $|u-K|\le L/(\alpha+1)$ by
    `taylor_order_one`, and $u'$ is $\alpha$-Hölder with constant $L$. It also needs a uniform bound
    $|\varphi'|\le2(M+L/(\alpha+1))$, from `taylor_order_one` at $y=x\pm\tfrac12$, to quantize
    $\varphi'(a)$. The step not yet formalized is computing `iteratedDerivWithin 1` of
    $t\mapsto\varphi(a+ht)$ on `Icc 0 1`.

## Details

New Lean files, all under `lean/InfoTheory/PaperProofs/`:

| module | content |
|---|---|
| `HolderKlFastRateSupport/ExpectedRisk.lean` | Claims 1–2; re-proved log-prediction comparison and score-gap identity |
| `HolderKlFastRateSupport/FloorRate.lean` | Claim 3 |
| `HolderKlFastRateSupport/ProductCover.lean` | Claim 4 (`clampCenter`, `cellBracket`) |
| `HolderKlFastRateSupport/CellCover.lean` | Claim 5 (`grid_cover`, `rescaleZero_profile`, `clampPoint`) |
| `HolderKlFastRateSupport/BoundaryIntegral.lean` | Claim 6 (`integrable_unitCube_one`) |
| `HolderKlFastRateSupport/DyadicCells.lean` | dyadic cells, `dyadic_cover`, `le_boundary_of_mem`, `logSq_le_rpow` |
| `HolderKlFastRateSupport/DyadicRate.lean` | Claim 7 |
| `HolderKlFastRate.lean` | Claims 8–10 |

Deviations from the pen-and-paper Claim 4:

- **Accuracy profile.** The pen-and-paper choice is $\delta_k=(\rho_k/N)^{\beta/(2\beta+1)}$. Here
  the profile is $\delta_k=\delta_0 2^{-ks}$, with the KL term bounded by one explicit integral
  $\int w^{2s-\gamma}$ rather than a per-cell sum. The end cell is handled with the bound
  $(r-f)^2/r\le4\delta_K$ and $\delta_K\le\delta_0/N$.
- **Cell entropy.** Rescaling to the suite's global entropy theorem replaces the
  Kolmogorov–Tikhomirov chaining. The additive $\log(1/\delta)$ term comes from the two scalar
  grids and costs $O(\log^2N)/N$ in total.
- **Proper covers not needed.** The glued centres are clamped, so cover centres need not lie in
  the class.

## Verification

Checks run on 2026-12-06 with Lean 4.36.0 and Mathlib v4.36.0.

- `lake build InfoTheory.PaperProofs.HolderKlFastRate` completed successfully.
- `lake env leanchecker` exited 0 on all eight new modules.
- Every module ends with a `run_cmd` guard. The guard allows only `propext`, `Classical.choice`
  and `Quot.sound`.
- There is no `sorry` or `native_decide`.
- Nothing in `Known/`, `Bridge/`, `Problems/` or the accepted `HolderKlLogFreeRisk*` and
  `HolderKlRadius*` modules was edited. All new names live in the new namespace
  `InfoTheory.PaperProofs.HolderKlFastRate`.

## What remains unformalized

1. **Fast upper bound for $1<\beta\le2$.** Only the order-one cell-entropy lemma is missing
   (Claim 11); the dyadic theorem, envelopes and risk machinery are in place.
2. **Fast lower bound** $\Omega(n^{-2\beta/(2\beta+1)})$ at every $L>0$. Until it is formalized,
   the fast side of the dichotomy is Lean-backed only as an upper bound. The suite's lower-bound
   machinery (`DisjointCellFamily`, `minimaxRisk_ge_disjointCells`) charges for mass the estimator
   places on unseen cells where competing densities vanish. That mechanism requires zeros, and it
   gives only the slow order. A bump-perturbation lower bound around a density bounded below needs
   an Assouad or Fano argument with a KL or Hellinger two-point bound, which the suite lacks. It
   was not attempted here.
3. **$\beta>2$** (Claims 6 and 8 of the pen-and-paper attempt) and the uniqueness of the extremals
   at $L=L_0$.

## Dead ends

- **Global entropy with an unspecified radius constant.** Rescaling a cell to $[0,1]$ turns the
  radius $L$ into $Lh^\beta$. The suite's `holderDensities_uniformEntropy` has an unspecified
  constant $C(L)$, so a smaller radius cannot be exploited directly. The fix is to rescale the
  amplitude as well, dividing by $h^\beta$ after recentring at $\varphi(a)$. The radius then stays
  $L$, and the factor $h$ appears through the accuracy $\delta/h^\beta$.
- **Only bounded $H$.** If $2s-\gamma\ge0$, then $H$ is bounded and no singular integral is
  needed. For $\beta\le1/2$ and $\gamma=1$ this is incompatible with $s<\beta$. So the singular
  integral $\int w^{p}$ with $-1<p<0$ is unavoidable, and it is proved in `BoundaryIntegral.lean`.

## References

- Formalized attempt: [2026-12-06-claude-opus-5-5-radius-threshold-1d.md](2026-12-06-claude-opus-5-5-radius-threshold-1d.md)
  (Claims 3–5). Referee: [2026-12-06-claude-opus-5-5-referee-radius-threshold.md](2026-12-06-claude-opus-5-5-referee-radius-threshold.md).
  Previous Lean record: [2026-12-06-claude-opus-5-5-lean-radius-threshold.md](2026-12-06-claude-opus-5-5-lean-radius-threshold.md).
- Lean suite used: `HolderKlLogFreeRisk.lean` (`holderClass`, `minimaxForwardRisk`,
  `holderDensities_uniformEntropy`, `prefixAverage`), `HolderKlRadiusThreshold.lean`
  (`minimax_forwardKL_slow_rate_one_dim`, profiles), and `HolderKlRadiusEnvelope.lean` (envelopes).
- Novelty: this is a formalization. The mathematical claims, the literature check and the novelty
  assessment are those of the attempt and referee report above. The rescaling route to cell
  entropy is a proof variant, not a new result.
