import Cascade.Pullback
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reduction of the quantized-Gaussian disproof to three named facts

`not_statement_of_gaussian_facts` proves `H_G → H_η → H_W → ¬ Statement` for the concrete
counterexample of gemini Claim 3 (`paper/cascade-rate-distortion/`, Theorem 3):

* source: `X_G ~ N(0, 1)`, `N ~ N(0, 1)` independent, `Y_G = X_G + N` (`gaussPairLaw`);
* finite alphabet: the uniform grid `{(k - 1800)/200 : k = 0, …, 3600}` (step `Δ = 1/200`,
  range `L = 9`, `K = 3601` points), nearest-point quantizer `qΔ` with clamping (`gridQ`), the
  finite source `P = law(qΔ X_G, qΔ Y_G)` (`quantSource`) and squared error
  `d(a, b) = (c a - c b)²` on grid values;
* witness (paper Claim 3, `U_Δ = Q_δ(X_Δ + W)`, `X̂_Δ = Q_Δ(U_Δ/2 + Y_Δ/4)`, `W ~ N(0, 1/2)`):
  the test channel `paperW δ Mδ` and relay map `paperG δ Mδ` on a secondary grid of step `δ`
  with `2 Mδ + 1` points.

The three hypotheses:

* `H_G` — **the Gaussian operational converse** (gemini Claim 2 / paper Theorem 2, non-EPI form,
  `σ_N² = 1`): `RealCascadeConverse gaussPairLaw gaussPhi`, i.e. every real-valued cascade code
  with `M₁ ≤ 2^{n r₁}`, `M₂ ≤ 2^{n r₂}` has mean-squared error at least
  `v₀ + v₀² 2^{-2 r₂}` where `v₀ = 2^{-2 r₁}/2`. (Paper form:
  `r₂ ≥ ½ log₂ (v₀² / (D_G - v₀))`.)
* `H_η` — the one-dimensional quantization error `E[(X_G - qΔ(X_G))²] ≤ 10⁻⁵`
  (paper bound `Δ²/4 + E[X² 1{|X| > 9}] ≈ 6.25·10⁻⁶`).
* `H_W` — for some secondary grid `(δ, Mδ)` the paper witness has expected distortion
  `≤ 0.2545`, `I(X; U | Y) ≤ 0.504` and `I(X, Y; X̂) ≤ 1.296` (paper limits as `δ → 0`:
  `≤ 0.25439`, `≤ 0.50383` uniformly, `≤ 1.29533`).

All the glue is proved: outer-bound membership of the witness (`Cascade/Glue.lean`), the
pull-back of `H_G` to a finite code-level converse for `P` (`Cascade/Pullback.lean`, with
`t = 1/200`), the transport of `H_η` from the pair law to its first marginal, and the closing
numerical inequality `0.2545 + ε < (gaussPhi(0.504 + ε, 1.296 + ε) - 201·10⁻⁵)/(1 + 1/200)` at
`ε = 10⁻⁴` (`gap_numeric`, via `2^y = exp(y log 2) ≥ 1 + y log 2` and
`0.6931471803 < log 2 < 0.6931471808`).
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.CascadeDisproof

open InfoTheory InfoTheory.Problems.CascadeRateDistortionSideInfo

/-! ### Uniform grids and their quantizers -/

/-- Nearest-point quantizer onto the grid `{(k - M) h : k = 0, …, 2M}` (ties rounded up,
    out-of-range points clamped to the end points). -/
noncomputable def gridQ (h : ℝ) (M : ℕ) (x : ℝ) : Fin (2 * M + 1) :=
  ⟨min (2 * M) (Int.toNat (⌊x / h + 1 / 2⌋ + M)), by omega⟩

/-- The grid points `(k - M) h`. -/
noncomputable def gridPt (h : ℝ) (M : ℕ) (k : Fin (2 * M + 1)) : ℝ := ((k : ℝ) - M) * h

theorem measurable_gridQ (h : ℝ) (M : ℕ) : Measurable (gridQ h M) := by
  have hcomp : gridQ h M = (fun z : ℤ =>
      (⟨min (2 * M) (Int.toNat (z + M)), by omega⟩ : Fin (2 * M + 1))) ∘
      (fun x : ℝ => ⌊x / h + 1 / 2⌋) := rfl
  rw [hcomp]
  exact (measurable_of_countable _).comp
    (Int.measurable_floor.comp ((measurable_id.div_const h).add_const _))

/-- The law of `f(W)` for `W ~ ν`, as a finite distribution. -/
noncomputable def lawOf (ν : Measure ℝ) [IsProbabilityMeasure ν] {k : ℕ} (f : ℝ → Fin k)
    (hf : Measurable f) : ProbDist (Fin k) where
  pmf u := (ν (f ⁻¹' {u})).toReal
  nonneg _ := ENNReal.toReal_nonneg
  sum_one := by
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    rw [sum_measure_preimage_singleton Finset.univ
      (fun y _ => hf (measurableSet_singleton y))]
    simp

/-! ### The concrete counterexample -/

/-- Main grid: step `Δ = 1/200`, half-size `M = 1800` (range `[-9, 9]`, `K = 3601` points). -/
noncomputable abbrev qΔ : ℝ → Fin (2 * 1800 + 1) := gridQ (1 / 200) 1800

noncomputable abbrev cΔ : Fin (2 * 1800 + 1) → ℝ := gridPt (1 / 200) 1800

/-- Law of `(X_G, Y_G) = (X_G, X_G + N)` with `X_G, N ~ N(0, 1)` independent. -/
noncomputable def gaussPairLaw : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p => (p.1, p.1 + p.2))

theorem measurable_gaussPairMap : Measurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) :=
  measurable_fst.prodMk (measurable_fst.add measurable_snd)

instance : IsProbabilityMeasure gaussPairLaw := by
  unfold gaussPairLaw; infer_instance

/-- The finite source `P = law(qΔ X_G, qΔ Y_G)` on `Fin 3601 × Fin 3601`. -/
noncomputable def quantSource : ProbDist (Fin (2 * 1800 + 1) × Fin (2 * 1800 + 1)) :=
  quantLaw gaussPairLaw (measurable_gridQ (1 / 200) 1800) (measurable_gridQ (1 / 200) 1800)

/-- Paper test channel: `U = Q_δ(X_Δ + W)` given `X_Δ`, with `W ~ N(0, 1/2)`. -/
noncomputable def paperW (δ : ℝ) (Mδ : ℕ) (x : Fin (2 * 1800 + 1)) :
    ProbDist (Fin (2 * Mδ + 1)) :=
  lawOf (gaussianReal 0 (1 / 2)) (fun w => gridQ δ Mδ (cΔ x + w))
    ((measurable_gridQ δ Mδ).comp (measurable_const.add measurable_id))

/-- Paper relay map: `X̂ = Q_Δ(U/2 + Y/4)` on grid values. -/
noncomputable def paperG (δ : ℝ) (Mδ : ℕ) (u : Fin (2 * Mδ + 1)) (y : Fin (2 * 1800 + 1)) :
    Fin (2 * 1800 + 1) :=
  qΔ (gridPt δ Mδ u / 2 + cΔ y / 4)

/-- Lower bound of the quadratic-Gaussian converse (gemini Claim 2, non-EPI form, `σ_N² = 1`,
    `σ²_{X|Y} = 1/2`): `v₀ + v₀² 2^{-2 r₂}` with `v₀ = 2^{-2 r₁}/2`. -/
noncomputable def gaussPhi (r₁ r₂ : ℝ) : ℝ :=
  (1 / 2) * (2 : ℝ) ^ (-2 * r₁) + ((1 / 2) * (2 : ℝ) ^ (-2 * r₁)) ^ 2 * (2 : ℝ) ^ (-2 * r₂)

/-! ### Numerics -/

theorem two_rpow_ge_one_add (y : ℝ) : 1 + y * Real.log 2 ≤ (2 : ℝ) ^ y := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have := Real.add_one_le_exp (Real.log 2 * y)
  linarith [mul_comm y (Real.log 2)]

/-- `2^{-1.0082} ≥ (1 - 0.0082 · 0.6931471808)/2`. -/
theorem two_rpow_a_ge :
    (1 - 41 / 5000 * 0.6931471808) / 2 ≤ (2 : ℝ) ^ (-2 * ((504 / 1000 : ℝ) + 1 / 10000)) := by
  have hsplit : (-2 * ((504 / 1000 : ℝ) + 1 / 10000)) = -1 + (-(41 / 5000)) := by norm_num
  rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]
  have h := two_rpow_ge_one_add (-(41 / 5000))
  have hl := Real.log_two_lt_d9
  nlinarith

/-- `2^{-2.5922} ≥ (1 + 0.4078 · 0.6931471803)/8`. -/
theorem two_rpow_b_ge :
    (1 + 2039 / 5000 * 0.6931471803) / 8 ≤ (2 : ℝ) ^ (-2 * ((1296 / 1000 : ℝ) + 1 / 10000)) := by
  have hsplit : (-2 * ((1296 / 1000 : ℝ) + 1 / 10000)) = -3 + 2039 / 5000 := by norm_num
  rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have h3 : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h3]
  have h := two_rpow_ge_one_add (2039 / 5000)
  have hl := Real.log_two_gt_d9
  nlinarith

/-- **Closing numerical inequality** (`ε = 10⁻⁴`, `t = 1/200`, `η² = 10⁻⁵`). -/
theorem gap_numeric :
    (2545 / 10000 : ℝ) + 1 / 10000 <
      (gaussPhi ((504 / 1000 : ℝ) + 1 / 10000) ((1296 / 1000 : ℝ) + 1 / 10000) -
        (1 + 1 / (1 / 200)) * (1 / 100000)) / (1 + 1 / 200) := by
  have ha := two_rpow_a_ge
  have hb := two_rpow_b_ge
  set a := (2 : ℝ) ^ (-2 * ((504 / 1000 : ℝ) + 1 / 10000)) with ha_def
  set b := (2 : ℝ) ^ (-2 * ((1296 / 1000 : ℝ) + 1 / 10000)) with hb_def
  have hphi : gaussPhi ((504 / 1000 : ℝ) + 1 / 10000) ((1296 / 1000 : ℝ) + 1 / 10000) =
      (1 / 2) * a + ((1 / 2) * a) ^ 2 * b := rfl
  rw [hphi, lt_div_iff₀ (by norm_num)]
  have ha0 : (0 : ℝ) ≤ (1 - 41 / 5000 * 0.6931471808) / 2 := by norm_num
  have hb0 : (0 : ℝ) ≤ (1 + 2039 / 5000 * 0.6931471803) / 8 := by norm_num
  have hsq : ((1 / 2) * ((1 - 41 / 5000 * 0.6931471808) / 2)) ^ 2 ≤ ((1 / 2) * a) ^ 2 := by
    gcongr
  have hprod : ((1 / 2) * ((1 - 41 / 5000 * 0.6931471808) / 2)) ^ 2 *
      ((1 + 2039 / 5000 * 0.6931471803) / 8) ≤ ((1 / 2) * a) ^ 2 * b :=
    mul_le_mul hsq hb hb0 (sq_nonneg _)
  nlinarith

/-! ### The reduction -/

/-- `H_η` on the first marginal transfers to the pair law. -/
theorem lintegral_fst_gaussPairLaw {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p.1 ∂gaussPairLaw = ∫⁻ x, f x ∂(gaussianReal 0 1) := by
  unfold gaussPairLaw
  rw [lintegral_map (f := fun p : ℝ × ℝ => f p.1) (hf.comp measurable_fst) measurable_gaussPairMap]
  exact (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).lintegral_comp hf

/-- **Reduction of the quantized-Gaussian disproof.** The Gaussian operational converse `H_G`
    (gemini Claim 2), the one-dimensional quantization-error bound `H_η`, and the paper witness
    bounds `H_W` (gemini Claim 3) refute the frozen statement. -/
theorem not_statement_of_gaussian_facts
    (H_G : RealCascadeConverse gaussPairLaw gaussPhi)
    (H_η : ∫⁻ x, ENNReal.ofReal ((x - cΔ (qΔ x)) ^ 2) ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal (1 / 100000))
    (H_W : ∃ (δ : ℝ) (Mδ : ℕ),
      (∑ x, ∑ y, ∑ u, quantSource.pmf (x, y) * (paperW δ Mδ x).pmf u *
          (sqDist cΔ).dist x (paperG δ Mδ u y) ≤ 2545 / 10000) ∧
      condMutualInfo ((witnessDist quantSource (paperW δ Mδ) (paperG δ Mδ)).map
          (fun t => (t.1, t.2.2.1, t.2.1))) ≤ 504 / 1000 ∧
      mutualInfo ((witnessDist quantSource (paperW δ Mδ) (paperG δ Mδ)).map
          (fun t => ((t.1, t.2.1), t.2.2.2))) ≤ 1296 / 1000) :
    ¬ Statement := by
  obtain ⟨δ, Mδ, h_dist, h_R₁, h_R₂⟩ := H_W
  have hfm : Measurable fun x : ℝ => ENNReal.ofReal ((x - cΔ (qΔ x)) ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_id.sub ((measurable_of_finite cΔ).comp (measurable_gridQ _ _))).pow_const 2)
  have H_η' : ∫⁻ p, ENNReal.ofReal ((p.1 - cΔ (qΔ p.1)) ^ 2) ∂gaussPairLaw ≤
      ENNReal.ofReal (1 / 100000) := by
    rw [lintegral_fst_gaussPairLaw hfm]
    exact H_η
  have h_conv := cascadeCodeConverse_of_real gaussPairLaw (measurable_gridQ (1 / 200) 1800)
    (measurable_gridQ (1 / 200) 1800) cΔ H_G (η2 := 1 / 100000) (t := 1 / 200) (by norm_num)
    (by norm_num) H_η'
  exact not_statement_of_facts (by norm_num) (by norm_num) (by norm_num) quantSource (sqDist cΔ)
    (paperW δ Mδ) (paperG δ Mδ) _ h_dist h_R₁ h_R₂ h_conv (by norm_num : (0 : ℝ) < 1 / 10000)
    gap_numeric

end InfoTheory.CascadeDisproof

#print axioms InfoTheory.CascadeDisproof.not_statement_of_gaussian_facts
#print axioms InfoTheory.CascadeDisproof.gap_numeric
