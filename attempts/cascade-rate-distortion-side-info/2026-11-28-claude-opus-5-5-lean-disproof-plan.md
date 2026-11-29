---
problem: cascade-rate-distortion-side-info
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

This file is a plan for a kernel-checked disproof of
`InfoTheory.Problems.CascadeRateDistortionSideInfo.Statement`, plus its first step. The disproof on
paper is gemini's quantized-Gaussian counterexample (`2026-11-26-gemini-4-neon.md`, Claims 2–3;
`paper/cascade-rate-distortion/`, Theorems 2–3), reviewed in
`2026-11-28-claude-opus-5-5-review-of-gemini-disproof.md`.

**Route chosen.** We keep gemini's counterexample: the uniform grid with `K = 3601` points. We
looked for a small finite counterexample with a converse provable from the existing Bridge lemmas
and found none (Claim 5). Every such converse is a single-letter or cut-set bound, and
`cascadeOuterBound` already implies those.

**Proved in Lean** (standard axioms only, in `attempts/cascade-rate-distortion-side-info/lean/`,
built by `build.sh`):

`not_statement_of_gaussian_facts : H_G → H_η → H_W → ¬ Statement`, and `eta_bound : H_η`, hence

`not_statement_of_gaussian_converse_and_witness : H_G → H_W → ¬ Statement`.

The hypotheses are explicit statements about concrete objects (`H_η` is now proved):

| | statement | source on paper |
|---|---|---|
| `H_G` | Gaussian operational converse: every real cascade code for `X ~ N(0,1)`, `Y = X + N(0,1)` with `M₁ ≤ 2^{n r₁}`, `M₂ ≤ 2^{n r₂}` has MSE `≥ v₀ + v₀² 2^{-2r₂}`, where `v₀ = 2^{-2r₁}/2` | gemini Claim 2 (non-EPI form) |
| `H_η` | `E[(X − Q_Δ X)²] ≤ 10⁻⁵` for `X ~ N(0,1)`, step `1/200`, range `[−9, 9]` — **proved** (`Cascade/Eta.lean`) | Claim 3, item 1 (`≈ 6.25·10⁻⁶`) |
| `H_W` | for some secondary grid `(δ, M_δ)`, the paper witness has distortion `≤ 0.2545`, `I(X;U|Y) ≤ 0.504`, `I(X,Y;X̂) ≤ 1.296` on the quantized source | Claim 3, items 2–5 (limits `0.25439`, `0.50383`, `1.29533`) |

All the glue is proved:

- outer-bound membership of every product-form witness;
- the pull-back of a real-valued converse to the quantized source;
- the transport of `H_η`, and `H_η` itself;
- the closing numerical inequality.

**Remaining hypotheses:** `H_G` (the Gaussian converse, the hard core) and `H_W` (the witness
bounds).

## Approach

1. We read the frozen statement, `cascadeOuterBound`, the certificate (`Known/Certificates/
   CascadeRateDistortionSideInfo.lean`) and the Bridge inventory:
   - `rateDistortion_operational_converse`;
   - `wynerZiv_converse` and `wynerZiv_operational_converse`;
   - the Berger–Tung converses;
   - Fano and data processing;
   - 1-D Gaussian max-entropy (`Bridge/Gaussian.lean`, `diffEntropy_le_gaussian`), product
     densities (`ContinuousIT.lean`), EPI material (`EntropyPower.lean`), and the
     meta-converse/feedback machinery in `GaussianConverse.lean`.
2. We looked for a cheap finite counterexample (Claim 5).
3. We split gemini's argument into a chain of statements (table in Claim 4) and formalized the top
   of the chain, leaving only the three hypotheses above.

## Claims

1. **[proved]** *(Finite glue; `Cascade/Glue.lean`, `not_statement_of_facts`.)* Fix a finite source
   `P` on `Fin kX × Fin kY`, a distortion `d`, a test channel `W : X → ProbDist (Fin kU)` and a relay
   map `g`. Let `Q(x,y,u,x̂) = P(x,y)·W(x)(u)·1[x̂ = g u y]` (`witnessDist`). Assume:
   - `∑ P·W·d(x, g u y) ≤ D`;
   - `I(X;U|Y) ≤ R₁` and `I(X,Y;X̂) ≤ R₂` under `Q`;
   - a code-level converse `CascadeCodeConverse P d Φ`: every blocklength-`n` cascade code with
     `M₁ ≤ 2^{n r₁}`, `M₂ ≤ 2^{n r₂}` has expected distortion `≥ Φ r₁ r₂`;
   - `D + ε < Φ(R₁+ε, R₂+ε)` for some `ε > 0`.

   Then `¬ Statement`. Proved along the way:
   - the factorization criterion `P(a,b,c) = F(a,c)G(b,c) ⇒ I(A;B|C) = 0`;
   - both Markov chains and the `(X,Y)`-marginal of every product-form witness, hence
     `(R₁,R₂) ∈ cascadeOuterBound P d D`;
   - the operational glue (`max 1 ⌊2^{n(R+ε)}⌋ ≤ 2^{n(R+ε)}`).
2. **[proved]** *(Pull-back; `Cascade/Pullback.lean`, `cascadeCodeConverse_of_real`.)* Let `μ` be any
   probability law on `ℝ × ℝ`, `qX, qY : ℝ → Fin K` measurable quantizers, and `c` a grid. Assume
   `RealCascadeConverse μ Φ`: every real cascade code with measurable encoders has MSE `≥ Φ r₁ r₂`.
   This is stated with a lower Lebesgue integral in `ℝ≥0∞`, so it needs no integrability conditions.
   Assume also `E[(X − c(qX X))²] ≤ η²`. Then the quantized source `quantLaw μ` with squared error
   satisfies `CascadeCodeConverse` with `Φ_t = (Φ − (1+1/t)η²)/(1+t)` for every `t > 0`.
   - The law of the quantized block is `P^{⊗n}` (`Measure.pi_pi`).
   - The pointwise inequality `(a+b)² ≤ (1+t)b² + (1+1/t)a²` replaces Minkowski. At
     `t = η/√D` it gives gemini's `(√D + η)²`.
3. **[proved]** *(Reduction; `Cascade/Reduction.lean`, `not_statement_of_gaussian_facts`.)* For the
   concrete objects, `H_G → H_η → H_W → ¬ Statement`. The concrete objects:
   - `gaussPairLaw`, the law of `(X, X+N)`;
   - `gridQ (1/200) 1800`, the nearest-point quantizer with clamping;
   - `quantSource`, the finite source;
   - `paperW δ M_δ` (`U = Q_δ(X_Δ + W)`, `W ~ N(0, 1/2)`) and `paperG δ M_δ`
     (`X̂ = Q_Δ(U/2 + Y/4)`);
   - `gaussPhi`.

   The closing inequality `gap_numeric` is
   `0.2545 + 10⁻⁴ < (gaussPhi(0.5041, 1.2961) − 201·10⁻⁵)/1.005`. It is proved from
   `2^y ≥ 1 + y log 2` and `0.6931471803 < log 2 < 0.6931471808`, with margin `≈ 6·10⁻⁴`. The
   constants are weaker than the paper's on purpose:
   - `H_η` allows `10⁻⁵`, against the paper's `6.25·10⁻⁶`;
   - `H_W` allows slack `10⁻⁴` in `D`, `1.7·10⁻⁴` in `R₁` and `6.7·10⁻⁴` in `R₂`.

   A proof of either hypothesis can therefore work at moderate precision, and `H_W` only needs some
   finite `δ`.
3a. **[proved]** *(`H_η`; `Cascade/Eta.lean`, `eta_bound`.)* `E[(X − cΔ(qΔ X))²] ≤ 10⁻⁵` for
   `X ~ N(0,1)`. The proof has two steps.
   - Pointwise (`sq_err_le`): `(x − cΔ(qΔ x))² ≤ 1/160000 + 81 e^{−81}(e^{9x} + e^{−9x})`. In range
     the error is at most half a step (`gridQ_cases`). Out of range it is at most `|x|`, and
     `x² ≤ 81 e^{9|x|−81}` for `|x| ≥ 9`.
   - Integrating with the Gaussian mgf (`mgf_fun_id_gaussianReal`) gives
     `1/160000 + 162 e^{−81/2} ≤ 10⁻⁵`.

   Hence `not_statement_of_gaussian_converse_and_witness : H_G → H_W → ¬ Statement`.
4. **[sketch]** *(The remaining chain, with difficulty and size estimates.)* Each row is a separate
   work package; the estimates are for an agent familiar with `Bridge/`.

   | package | content | what exists | difficulty | estimate |
   |---|---|---|---|---|
   | `H_η` | 1-D Gaussian integral | — | **done** (Claim 3a) | 190 lines |
   | `H_W`, distortion and `R₂` | gemini items 4–5: Minkowski on `X_Δ − X̂_Δ`, the variance identities `‖X/4 − N/4 − W/2‖ = 1/2`, and `I(X_Δ,Y_Δ;X̂_Δ) ≤ h(Z) − h(W/2)` via max-entropy. Plus the `δ → 0` limit (pmf convergence, because `Z` has a density) | Core MI is finite-only. There is no mixed discrete/continuous MI and no DPI into a continuous variable | moderate–hard | 1,500–3,000 lines |
   | `H_W`, `R₁` | `I(X_Δ;U_Δ|Y_Δ) ≤ I(X_Δ;X_Δ+W|Y_Δ) ≤ ½ log₂(1 + 2 E[(X_Δ − Y_Δ/2)²])`, then Minkowski | same gap: mixed MI, conditional max-entropy | moderate | shared with the row above |
   | `H_G` | gemini Claim 2, five steps: (1) `h(Xⁿ|Yⁿ) − h(Xⁿ|M₁,Yⁿ) = H(M₁|Yⁿ)`; (2) multivariate Gaussian max-entropy `h(Z) ≤ ½ log((2πe)ⁿ det Cov Z)`, conditionally, so `E log det Σ ≥ n log v₀`; (3) MSE orthogonality, AM–GM and Jensen; (4) the exponential family `A_{m₁}(θ)` (differentiation under the integral, `∇A = T`, `∇²A = Σ ≻ 0`, global injectivity of `y ↦ T(m₁,y)`) and change of variables for differential entropy, `h(T|M₁=m₁) = h(Y|M₁=m₁) + E log det Σ − n log σ²`; (5) `H(X̂) ≥ I(T;X̂) = h(T) − h(T|X̂)` with an n-dim Gaussian max-entropy bound | Mathlib: `integral_image_eq_integral_abs_det_fderiv_smul` (change of variables for injective differentiable maps), `hasFDerivAt_integral_of_dominated_of_fderiv_le`, `gaussianReal`/`multivariateGaussian`. Bridge: `Density d`, `diffEntropy`, 1-D max-entropy only, no conditional differential entropy, no mixed discrete/continuous entropies | **hard (the core)** | 5,000–10,000 lines |

   Recommended order (`H_η` is done): first `H_G` steps (3) and (5),
   which are pure inequalities given the right entropy notions; then the entropy infrastructure
   (conditional differential entropy given a finite variable, mixed `I(T; X̂)`); then step (4).
   `H_W` can be attacked in parallel. A redesign worth considering is to replace the continuous
   noise `W` by a discretized Gaussian on the `Δ`-grid. All witness quantities are then finite
   entropies, the `δ → 0` limit disappears, and only finite-vs-Gaussian moment bounds are needed.
   The analytic bounds of gemini items 2–5 would have to be redone for discrete noise.
5. **[heuristic]** *(No cheap small finite counterexample is in reach.)* What we checked:
   - *Cut-set converses cannot work.* `R₂ ≥ R_{X}(D)` (via `M₂ = f(Xⁿ,Yⁿ)`) is already implied by
     the outer bound; this is certified (`cascadeOuterBound_rd_le`). `R₁ ≥ R_{X|Y}(D)` is implied by
     `I(X;U|Y) ≥ I(X;X̂|Y)`. No counterexample can come from these.
   - *Outer-bound points whose `X̂` depends on `U` alone or on `Y` alone are achievable.*
     **[sketch]** If `X̂ = f(U)`: Node 1 bins an `X̂`-codebook at rate `I(X;X̂|Y) ≤ I(X;U|Y)`, and the
     relay decodes and forwards the codeword index at rate `I(X;X̂) ≤ I(X,Y;X̂)`. If `X̂ = f(Y, noise)`:
     the relay does remote rate-distortion coding at rate `I(Y;X̂)`.
   - In particular, `R₁ = 0` gives no gap. The double Markov chain makes `X − Y − X̂`, and the bound
     becomes the achievable remote rate-distortion function.
   - Hence a gap needs `X̂` to mix the auxiliary noise of `U` with `Y`. The converse must then show
     that `H(X̂ⁿ)` exceeds `I(X,Y;X̂)` in the single-letter bound, which is a genuinely
     multi-letter statement.
   - The only such converse known to us is gemini's exponential-family/Jacobian argument. It needs
     continuous `X` and `Y`. For the 3-symbol erasure source the analogous statement is gemini's
     open Conjecture 1 (Dead end 3 there). The doubly-symmetric binary source has no gap at the
     points where Wyner–Ziv coding is optimal with `X̂ = U` (gemini Dead end 2). Binary `X` with a
     large-`Y` log-loss variant fails for the reason given in gemini Dead end 4.

   We did not run a numerical search. Without a provable multi-letter converse, a search can only
   separate the CSE inner and outer bounds, which is not an operational gap. Smaller `K` (gemini's
   Lloyd–Max `K = 96` with EPI, `K = 200` without) would not make `H_G` any easier. Their numbers
   rest on quadrature, not on analytic bounds, so `H_η` and `H_W` would get harder.

## Details

**Statement of `H_G` in Lean.** Write `π = (law(X,Y))^{⊗n}` on `(ℝ×ℝ)ⁿ`. For all `n > 0`,
`M₁, M₂`, `r₁, r₂` with `M₁ ≤ 2^{n r₁}` and `M₂ ≤ 2^{n r₂}`, and all codes
`f₁ : ℝⁿ → Fin M₁` (measurable), `f₂ : Fin M₁ → ℝⁿ → Fin M₂` (each `f₂ m` measurable) and
`g : Fin M₂ → ℝⁿ`:

`ofReal(gaussPhi r₁ r₂) ≤ ∫⁻ ω, ofReal((1/n) ∑ᵢ ((ω i).1 − g(f₂(f₁ X(ω), Y(ω))) i)²) ∂π`

Here `gaussPhi r₁ r₂ = v₀ + v₀² 2^{-2r₂}`, `v₀ = 2^{-2r₁}/2`. This is gemini's
`R₂ ≥ ½ log₂(v₀²/(σ_N²(D_G − v₀)))` with `σ_N² = 1`, `σ²_{X|Y} = 1/2`, rearranged. Gemini's claim
also gives `D_G > v₀`, which makes the rearrangement legitimate. Measurability of the encoders is
required: a converse over non-measurable codes would be meaningless. The pull-back only feeds it
codes of the form `enc ∘ (quantizer)`, which are measurable.

**Why the numbers close.** Take `ε = 10⁻⁴`, `t = 1/200`, `η² = 10⁻⁵`.

| quantity | value |
|---|---|
| `2^{−1.0082}` | `≥ 0.497158` (true value `0.497166`) |
| `2^{−2.5922}` | `≥ 0.160333` (true value `0.16576`) |
| `gaussPhi` | `≥ 0.258486` |
| `(gaussPhi − 0.00201)/1.005` | `≥ 0.25520` |
| `D + ε` | `0.2546` |

The pulled-back finite converse at the paper witness's rates is therefore `≈ 0.2552`, while the
witness distortion is `≤ 0.2545`. The paper's own presentation of the same gap is in rate form:
`R₂ ≥ 1.45` operationally against `R₂ ≤ 1.2953` in the outer bound.

**Build.** `sh attempts/cascade-rate-distortion-side-info/lean/build.sh` compiles `Cascade.Glue`,
`Cascade.Pullback`, `Cascade.Reduction` and `Cascade.Eta` against the repository's lake cache, then
replays them with `leanchecker`. `#print axioms` reports `[propext, Classical.choice, Quot.sound]`
for:
- `not_statement_of_facts` and `cascadeCodeConverse_of_real`;
- `gap_numeric` and `not_statement_of_gaussian_facts`;
- `eta_bound` and `not_statement_of_gaussian_converse_and_witness`.

## Dead ends

1. **A small-alphabet counterexample with a Bridge-provable converse.** See Claim 5. The obstruction:
   every converse assembled from `rateDistortion_operational_converse`, `wynerZiv_converse`, Fano
   and chain rules single-letterizes, and the CSE outer bound is the natural single-letterization
   of this network. A separating converse must use that `X̂ⁿ` is a deterministic function of
   `(Xⁿ,Yⁿ)` in a way that does not single-letterize. We know of no discrete argument that does
   this.

## Verification

- `sh attempts/cascade-rate-distortion-side-info/lean/build.sh` compiles the modules and checks them
  with `leanchecker`.
- `python3 attempts/cascade-rate-distortion-side-info/code/verify_analytical_constants.py` (gemini,
  unmodified) reproduces the paper limits that `H_W` and `H_η` are calibrated against.

## References

- `attempts/cascade-rate-distortion-side-info/2026-11-26-gemini-4-neon.md` (Claims 1–3, Dead ends);
  `paper/cascade-rate-distortion/main.tex` (Theorems 2–3).
- `attempts/cascade-rate-distortion-side-info/2026-11-28-claude-opus-5-5-review-of-gemini-disproof.md`.
- Models followed: `lean/InfoTheory/Solutions/SdpiKlVsChisqEquality.lean`;
  `attempts/marton-inner-bound-tightness/lean/HLL/Reduction.lean`.
- P. Cuff, H.-I. Su, A. El Gamal, "Cascade multiterminal source coding," ISIT 2009,
  arXiv:0905.1883 (Thm 4.1 = `cascadeOuterBound`).
