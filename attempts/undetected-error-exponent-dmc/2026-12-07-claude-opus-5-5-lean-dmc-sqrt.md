---
problem: undetected-error-exponent-dmc
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt formalizes in Lean 4 the general-DMC zero-rate theorem of
[2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md](2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md),
Claims 4–5, with no `sorry` and no cited analytic input. For every strictly positive DMC `W`
with two distinct rows there are constants `c, C, R₀ > 0` such that, for **every**
`R ∈ (0, R₀]`,

$$c\sqrt R\ \le\ \frac{F_W}{\ln 2}-E_u(W,R)\ \le\ C\sqrt R ,\qquad
F_W=\sup_P\sum_{x,x'}P(x)P(x')D(W_x\|W_{x'})\ \text{(nats)},$$

where `E_u` is the frozen operational exponent `undetectedErrorExponent`. The statement is
uniform on `(0, R₀]`; the informal Claim 5 was only a liminf. The converse does not use
Sudakov–Fernique. It uses the referee's exponential-weights minoration, generalized from
Bernoulli masks to bounded, centred, label-valued product noise. As a corollary
`E_u(W,R) → F_W/ln 2` as `R ↓ 0`; this recovers Telatar's zero-rate value and is not new. For
the BSC the general `F_W/ln 2` provably equals `divergenceJ p / 2`, the endpoint used by the
accepted BSC Note. The frozen computability statement is not addressed.

## Approach

I followed the requested order: (a) definitions with a BSC consistency check, (b)
achievability, (c) converse via exponential weights, (d) the zero-rate corollary.
- **(a)** The general `E_u` needs no new definition: the frozen `undetectedErrorExponent` is
  already defined for every finite DMC, and the BSC Note uses that same object at `bsc p`.
  The only new definition is `F_W` (`zeroRateValue`). `zeroRateValue_bsc_div_log` checks it
  against the Note's `divergenceJ`.
- **(b)** The attempt's random-coding argument is replaced by a deterministic weighted
  Gilbert–Varshamov greedy construction under `P^n`. Typical words have mean pairwise costs
  close to `F_P`. A Chernoff bound, proved from `|e^u−1−u| ≤ u²`, controls the excluded mass.
- **(c)** The minoration is a cavity/tilt argument. For each coordinate, the Gibbs weights with
  that coordinate inserted are a tilt of the "cavity" weights, which do not depend on it.
  The elementary inequality `(e^{la}−e^{lb})(a−b) ≥ l e^{−lA}(a−b)²` gives a gain of
  `l e^{−2lA} Var`. Averaging over the centred coordinate first turns the variance into a
  deterministic increment energy. So **no per-pair concentration or union bound is needed**;
  this is simpler than the referee's sketch, step 3. A reverse-Markov step replaces
  McDiarmid. The vanishing total error then leaves a positive fraction of good messages.

## Claims

All claims are `[proved]` in Lean, in `lean/InfoTheory/PaperProofs/UndetectedZeroRateDmcSqrt.lean`
and its support modules under
`lean/InfoTheory/PaperProofs/UndetectedZeroRateDmcSqrtSupport/`. Namespace:
`InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt`.

1. **[proved]** (Definition.)
   ```lean
   noncomputable def rowDiv (W : DMC X Y) (s t : X) : ℝ := ∑ y, W.trans s y * llr W s t y
     -- llr W s t y = Real.log (W.trans s y / W.trans t y)
   noncomputable def quadForm (W : DMC X Y) (P : X → ℝ) : ℝ :=
     ∑ x, ∑ x', P x * P x' * rowDiv W x x'
   noncomputable def zeroRateValue (W : DMC X Y) : ℝ :=
     sSup {F : ℝ | ∃ P : X → ℝ, IsProb P ∧ F = quadForm W P}
   ```
   Also proved: `zeroRateValue_pos` (two distinct rows give `0 < F_W`) and
   `quadForm_le_zeroRateValue`.

2. **[proved]** (BSC consistency, guards against definition drift.)
   ```lean
   theorem zeroRateValue_bsc_div_log {p : ℝ} (hp : 0 < p) (hh : p < 1 / 2) :
       zeroRateValue (bsc p hp.le (by linarith)) / Real.log 2 = divergenceJ p / 2
   ```
   `divergenceJ` is the BSC Note's definition (`BscUndetectedZeroRateSqrtSupport/Channel.lean`).

3. **[proved]** (Exponential-weights minoration for label-valued product noise.)
   ```lean
   theorem label_minoration (hq : IsLaw q) (g : I → Fin n → Y → ℝ) {A l t δ : ℝ}
       (hA : ∀ i k y, |g i k y| ≤ A) (hc : ∀ i k, ∑ y, q k y * g i k y = 0)
       (hl : 0 < l) (ht : 0 < t) (hδ : 0 ≤ δ)
       (hsep : ∀ i j, i ≠ j → δ * n ≤ ∑ k, ∑ y, q k y * (g i k y - g j k y) ^ 2)
       (hM : 2 * Real.exp (l * t) ≤ (Fintype.card I : ℝ)) :
       min (t / 2) (l * Real.exp (-(6 * l * A)) * δ * n / 8) ≤ pmean q (lmax g)
   ```
   Here `q` is a family of probability vectors, one per coordinate, and
   `lmax g y = maxᵢ ∑ₖ g i k (y k)`. It generalizes the Note's `bernoulli_mask_minoration`.

4. **[proved]** (Achievability.)
   ```lean
   theorem achievability [Nonempty X] [Nonempty Y] [DecidableEq Y] (W : DMC X Y)
       (hW : W.IsPositive) {B : ℝ} (hB : ∀ s t y, |llr W s t y| ≤ B) (hB1 : 1 ≤ B)
       {R : ℝ} (hR : 0 < R) (hρ : R * Real.log 2 ≤ 1 / 4) :
       zeroRateValue W - (1 + 24 * B) * Real.sqrt (R * Real.log 2) - R * Real.log 2 ≤
         Real.log 2 * undetectedErrorExponent W R
   ```

5. **[proved]** (Finite-blocklength converse, `finite_converse`, and asymptotic converse,
   `converse_param`.) For `κ, l, θ > 0` with `κ ≤ F_W/2`, `lθ ≤ R ln2/4`, `7κ ≤ c₁` and
   `c₁/(4B) ≤ 1/2`, where `c₁ = min(θ/2, l e^{−12lB} v F_W/16)` and `v > 0` is the channel
   constant of `exists_variance_constant`:
   `Real.log 2 * undetectedErrorExponent W R ≤ zeroRateValue W - κ / 2`.

6. **[proved]** (Main theorem.)
   ```lean
   theorem dmc_undetected_zero_rate_sqrt [DecidableEq Y] (W : DMC X Y) (hW : W.IsPositive)
       {a b : X} (hab : W.trans a ≠ W.trans b) :
       ∃ c > 0, ∃ C > 0, ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ →
         c * Real.sqrt R ≤ zeroRateValue W / Real.log 2 - undetectedErrorExponent W R ∧
         zeroRateValue W / Real.log 2 - undetectedErrorExponent W R ≤ C * Real.sqrt R
   ```
   The proof takes `C = (2+24B)/√ln2` and `c = min(1/4, vF_W/64)/(14√ln2)`, with
   `R₀ = min(1/2, 1/(12B), 14F_W)²/ln 2`. Here `B ≥ 1` bounds the single-letter log-likelihood
   ratios. These constants are explicit but crude.

7. **[proved]** (Zero-rate value; recovers Telatar 1992.)
   ```lean
   theorem undetectedErrorExponent_tendsto_zero_rate [DecidableEq Y] (W : DMC X Y)
       (hW : W.IsPositive) {a b : X} (hab : W.trans a ≠ W.trans b) :
       Tendsto (fun R => undetectedErrorExponent W R) (𝓝[>] 0)
         (𝓝 (zeroRateValue W / Real.log 2))
   ```

8. **[proved]** (BSC instance.) `bsc_instance`: for `0 < p < 1/2` there are `c, C, R₀ > 0`
   with `c√R ≤ divergenceJ p / 2 − E_u(bsc p, R) ≤ C√R` on `(0, R₀]`. This is the form of
   the Note's `bsc_undetected_zero_rate_sqrt`, obtained here as a corollary of Claim 6 via
   Claim 2.

## Details

**Modules** (all new, under `lean/InfoTheory/PaperProofs/`):

| module | content |
|---|---|
| `UndetectedZeroRateDmcSqrtSupport/Product.lean` | product laws `pmass/pmean/pprob` with coordinate-dependent marginals; `pmean_split` via `Fin.insertNth`; Chernoff `pprob_sum_ge_le_exp` |
| `UndetectedZeroRateDmcSqrtSupport/Minoration.lean` | `exp_sub_mul_sub_ge`, `tilt_gain`, `one_coord_gain`, `coord_gain`, `total_gain`, `label_minoration` |
| `UndetectedZeroRateDmcSqrtSupport/Channel.lean` | `llr`, `rowDiv`, `quadForm`, `zeroRateValue`, `zeroRateValue_pos`, `exists_llr_bound`, `exists_variance_constant`, `power_trans_llr` |
| `UndetectedZeroRateDmcSqrtSupport/Codes.lean` | frozen `totalMaxError`/`undetectedMaxError` ↔ `pprob`; change of measure `pprob_llr_ge_le`; averaging `sum_wrong_le`, `wrong_into_ge` |
| `UndetectedZeroRateDmcSqrtSupport/Achievability.lean` | `exists_codebook` (weighted GV), `exists_decoder`, `achievability` |
| `UndetectedZeroRateDmcSqrtSupport/Converse.lean` | `row_close`, `row_far`, `undet_ge_of_rows`, `finite_converse` |
| `UndetectedZeroRateDmcSqrt.lean` | `converse_param`, `dmc_undetected_zero_rate_sqrt`, `undetectedErrorExponent_tendsto_zero_rate`, `zeroRateValue_bsc_div_log`, `bsc_instance` |

The converse reuses `UndetectedZeroRateDmc.dmc_near_competitors` (the quadratic-form Plotkin
step) unchanged. No accepted BSC module is edited. The only Note module imported is
`BscUndetectedZeroRateSqrtSupport/Channel.lean`, for `divergenceJ` and `logOdds`.

**Minoration proof (Claim 3).** Fix coordinate `k`, and write `y = insertNth k c z`. The Gibbs
weight is `w_i = π_i e^{l g_ik(c)} / ∑ π_j e^{l g_jk(c)}`, where `π` is the cavity Gibbs law
built from `z` alone (`lgibbs_insertNth`). For every `c`,
`∑ w_i f_i − ∑ π_i f_i = Cov_π(e^{lf}, f)/Z ≥ l e^{−2lA} · ½∑∑π_iπ_j(f_i−f_j)²`
(`tilt_gain`). Averaging over `c ~ q_k` kills `∑π_i f_i` by centring. It turns `(f_i−f_j)²`
into the deterministic `incr q g k i j`. The bound `π_i ≥ e^{−2lA} w_i` then returns to the
actual weights at a cost `e^{−4lA}`. Summing over `k` and using separation gives
`E max V ≥ l e^{−6lA}(δn/2) E[∑_{i≠j}w_iw_j]`. The Note's Jensen/Markov step keeps
`max_i w_i ≤ 1/2` with probability `≥ 1/2` unless `E max V ≥ t/2`.

**Converse (Claims 5–6).** Under message `j`, the competitor score is
`V_i = ∑ₖ [D(x_jk‖x_ik) − ln W(y_k|x_jk)/W(y_k|x_ik)]`. It is centred, bounded by `2B`, and
`LLR_ji = μ_ji − V_i`.
- **Increment energy.** For `i,i'` it equals
  `∑ₖ E(c_k + ln W(Y|x_ik)/W(Y|x_i'k))² ≥ v·μ_{ii'}`, by `exists_variance_constant`. This
  constant lemma uses only that zero variance under a full-support law forces equal rows; no
  Gibbs inequality is needed.
- **Case split.** Use the cut `n(F−κ)`. Case (a) applies Chernoff to one close competitor.
  Case (b) uses `dmc_near_competitors`, then Claim 3 on the near-competitor set `N_j` with
  `δ = vF/2`, then reverse Markov using `max V ≤ 2Bn`. The result is a
  probability `p₀ = c₁/(4B)` that some competitor has `LLR ≤ n(F−κ/2)`.
- **Assembly.** With total error `≤ p₀/2`, change of measure and averaging give
  `P_u ≥ (p₀/8)e^{−n(F−κ/2)}`.
- **Parameters.** In the main theorem, `l = θ = √ρ/2` and `κ = c₁/7`, with
  `c₁ ≥ √ρ·min(1/4, vF/64)` once `6lA ≤ 1/2`.

**Achievability (Claim 4).**
- **Codebook.** Pick `P` with `F_P > F − √ρ`, so no compactness argument is needed. Set
  `t = 16B√ρ` and `η = 8B√ρ`. Greedily build a codebook inside the typical set, where both
  `∑ₖ f_out(c_k)` and `∑ₖ f_in(c_k)` are `≥ n(F_P − t/2)`. At each step the excluded
  `P^n`-mass is at most `2(M+1)e^{−4nρ} < 1`.
- **Decoder.** Accept `j` iff `LLR_ji ≥ μ_ji − ηn` for all `i ≠ j`. Uniqueness follows from
  `LLR_ij = −LLR_ji`.
- **Errors.** The total error is at most `M e^{−4nρ}`, by Chernoff. The undetected error is
  at most `M e^{−n(F_P−t−η)}`, by change of measure.

## Verification

- From `lean/`, `nice -n 10 lake build InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt`
  succeeded ("Build completed successfully"). Every module's trailing `run_cmd` guard passed,
  with allowlist `propext`, `Classical.choice`, `Quot.sound`. The guard counts are cumulative
  within the namespace: Product 35, Minoration 67, Channel 97, Codes 111, Achievability 132,
  Converse 151, main module 164 theorems.
- `nice -n 10 lake env leanchecker InfoTheory.PaperProofs.<M>` exited 0 for all 7 modules.
- `grep` finds no `sorry` and no `native_decide` in the new files.
- No `Known/` or `Bridge/` lemma was duplicated: all new names live in the
  `PaperProofs.UndetectedZeroRateDmcSqrt` namespace. Searches of `Known/` and `Bridge/` for a
  finite-product Chernoff bound, an exponential-weights minoration, and a DMC row-divergence
  quadratic form found none.
- Independent review: none yet. A fresh-context referee pass is needed before any manuscript
  uses these theorems.

## Dead ends

- **Hoeffding via Mathlib's measure-theoretic sub-Gaussian API.** I abandoned it for the
  elementary bound `E e^{sZ} ≤ 1 + s²A² ≤ e^{s²A²}` (valid for `sA ≤ 1`). That bound loses a
  factor 2 in the exponent and costs nothing at the `√R` scale.
- **Per-pair concentration plus union bound (referee sketch, step 3).** It is unnecessary:
  averaging over the inserted coordinate *before* replacing cavity weights by Gibbs weights
  makes the increment energy deterministic. The union bound, and its extra smallness
  condition on `ρ`, disappear.
- **Cyclic-shift symmetrization for a deterministic achievability code.** Repeating each
  symbol over all shifts in `ℤ_m` makes pairwise costs depend only on differences. But the
  denominator needed to approximate `P*` is `m ≍ ρ^{-1/2}`, so only `n` of the `nm` channel
  uses are independent, and the deficit degrades to order `ρ^{1/4}`. I replaced it with the
  typical-set weighted Gilbert–Varshamov argument.

## What remains unformalized

- The sharp BSC lower constant `L√(2p(1−p)ln2)` of the 2026-12-07 attempt, Claim 3. It needs
  Sudakov–Fernique, which is out of scope here. The Lean BSC instance (Claim 8) only gives some
  `c > 0`.
- Sharp constants in general: `c` and `C` in Claim 6 are crude.
- The frozen computability `Statement` is untouched.

## References

- [2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md](2026-12-07-claude-opus-5-5-dmc-sqrt-sharp-bsc.md)
  (the informal theorem, Claims 4–5) and its referee report
  [2026-12-07-claude-opus-5-5-referee-dmc-sqrt.md](2026-12-07-claude-opus-5-5-referee-dmc-sqrt.md)
  (the exponential-weights sketch).
- The accepted Note `paper/bsc-undetected-zero-rate-sqrt/` and
  `lean/InfoTheory/PaperProofs/BscUndetectedZeroRateSqrt*.lean` (Bernoulli minoration,
  definitions).
- `lean/InfoTheory/PaperProofs/UndetectedZeroRateDmc.lean` (`dmc_near_competitors`).
- İ. E. Telatar, Ph.D. thesis, MIT, 1992 (zero-rate value), as quoted in the earlier attempts.
