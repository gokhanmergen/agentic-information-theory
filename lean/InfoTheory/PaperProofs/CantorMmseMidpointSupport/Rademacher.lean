import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Defs

/-!
# The Rademacher MMSE lower bound (paper Lemma 3, eq. `(rad-lb)`, lower-bound half)

For `R ~ Unif{±1}` and every `s ≥ 0`,
`mmse(R, s) ≥ e^{-s/2} / √(1 + s)`.

Proof (pointwise, integrability-free): for any estimator `g = f(y)`, after translating the two
Gaussian components to densities `φ(y ∓ √s)`,
`½[φ(y-√s)(1-g)² + φ(y+√s)(1+g)²] ≥ φ(y) e^{-s/2} sech(√s y) ≥ φ(y) e^{-s/2} e^{-s y²/2}`,
using `(P(1-g)² + Q(1+g)²)(P+Q) = (P(1-g) - Q(1+g))² + 4PQ` and `cosh x ≤ e^{x²/2}`; then the
Gaussian integral `∫ φ(y) e^{-s y²/2} dy = (1+s)^{-1/2}`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

/-- Integrating against `rademacher ⊗ 𝒩(0,1)`. -/
lemma lintegral_rademacher_prod {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂(rademacher.prod (gaussianReal 0 1)) =
      2⁻¹ * (∫⁻ z, F (1, z) ∂(gaussianReal 0 1) + ∫⁻ z, F (-1, z) ∂(gaussianReal 0 1)) := by
  rw [lintegral_prod F hF.aemeasurable, rademacher, lintegral_smul_measure,
    lintegral_add_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul]

/-- Translating the standard Gaussian: `∫⁻ G(a + z) d𝒩(0,1)(z) = ∫⁻ φ(y - a) G(y) dy`. -/
lemma lintegral_gaussian_translate {G : ℝ → ℝ≥0∞} (hG : Measurable G) (a : ℝ) :
    ∫⁻ z, G (a + z) ∂(gaussianReal 0 1) =
      ∫⁻ y, ENNReal.ofReal (gaussianPDFReal a 1 y) * G y := by
  rw [← lintegral_map hG (measurable_const_add a), gaussianReal_map_const_add, zero_add,
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hG]
  rfl

/-- **L1 + sech step**, pointwise: the two-point posterior-mean inequality combined with
`cosh x ≤ e^{x²/2}`. -/
lemma rademacher_pointwise (s y g : ℝ) (hs : 0 ≤ s) :
    (√(2 * π))⁻¹ * rexp (-s / 2) * rexp (-((1 + s) / 2) * y ^ 2) ≤
      2⁻¹ * (gaussianPDFReal (√s) 1 y * (1 - g) ^ 2 +
        gaussianPDFReal (-√s) 1 y * (-1 - g) ^ 2) := by
  set a := √s with ha
  have ha2 : a ^ 2 = s := Real.sq_sqrt hs
  set u := a * y with hu
  set C := (√(2 * π))⁻¹ * rexp (-y ^ 2 / 2 - s / 2) with hC
  have hC0 : 0 ≤ C := by positivity
  have e1 : gaussianPDFReal a 1 y = C * rexp u := by
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one]
    rw [hC, mul_assoc, ← Real.exp_add]
    congr 2
    rw [← ha2]; ring
  have e2 : gaussianPDFReal (-a) 1 y = C * rexp (-u) := by
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one]
    rw [hC, mul_assoc, ← Real.exp_add]
    congr 2
    rw [← ha2]; ring
  have e3 : (√(2 * π))⁻¹ * rexp (-s / 2) * rexp (-((1 + s) / 2) * y ^ 2) =
      C * rexp (-(u ^ 2 / 2)) := by
    rw [hC, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    rw [hu, mul_pow, ha2]; ring
  rw [e1, e2, e3]
  set P := rexp u
  set Q := rexp (-u)
  have hP : 0 < P := Real.exp_pos _
  have hQ : 0 < Q := Real.exp_pos _
  have hPQ : P * Q = 1 := by rw [← Real.exp_add]; simp
  have hcosh : P + Q ≤ 2 * rexp (u ^ 2 / 2) := by
    have := Real.cosh_le_exp_half_sq u
    rw [Real.cosh_eq] at this
    linarith
  have hE : rexp (-(u ^ 2 / 2)) * rexp (u ^ 2 / 2) = 1 := by rw [← Real.exp_add]; simp
  set T := 2⁻¹ * (P * (1 - g) ^ 2 + Q * (1 + g) ^ 2) with hT
  have hT0 : 0 ≤ T := by positivity
  have hid : T * (P + Q) = 2⁻¹ * ((P * (1 - g) - Q * (1 + g)) ^ 2) + 2 := by
    rw [hT]; linear_combination (2 : ℝ) * hPQ
  have hTP : 2 ≤ T * (P + Q) := by rw [hid]; nlinarith [sq_nonneg (P * (1 - g) - Q * (1 + g))]
  have hTge : 1 ≤ T * rexp (u ^ 2 / 2) := by nlinarith
  have hkey : rexp (-(u ^ 2 / 2)) ≤ T := by
    have h0 : 0 < rexp (u ^ 2 / 2) := Real.exp_pos _
    nlinarith [Real.exp_pos (-(u ^ 2 / 2))]
  have : 2⁻¹ * (C * P * (1 - g) ^ 2 + C * Q * (-1 - g) ^ 2) = C * T := by
    rw [hT]; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hkey hC0

/-- The Gaussian integral `∫ (2π)^{-1/2} e^{-s/2} e^{-(1+s)y²/2} dy = e^{-s/2} / √(1+s)`. -/
lemma integral_rademacher_bound (s : ℝ) (hs : 0 ≤ s) :
    ∫ y, (√(2 * π))⁻¹ * rexp (-s / 2) * rexp (-((1 + s) / 2) * y ^ 2) =
      rexp (-s / 2) / √(1 + s) := by
  rw [integral_const_mul, integral_gaussian]
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have : π / ((1 + s) / 2) = (2 * π) / (1 + s) := by field_simp
  rw [this, Real.sqrt_div (by positivity)]
  have h2 : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  field_simp

/-- **Lemma 3 (lower bound), paper eq. `(rad-lb)`**: for `R ~ Unif{±1}` and every `s ≥ 0`,
`mmse(R, s) ≥ e^{-s/2} / √(1 + s)`. -/
theorem mmse_rademacher_ge (s : ℝ) (hs : 0 ≤ s) :
    ENNReal.ofReal (rexp (-s / 2) / √(1 + s)) ≤ mmse rademacher s := by
  refine le_iInf₂ fun f hf => ?_
  have hF : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 - f (√s * p.1 + p.2)) ^ 2) := by
    fun_prop
  rw [lintegral_rademacher_prod hF]
  simp only [mul_one, mul_neg]
  have hG1 : Measurable fun y : ℝ => ENNReal.ofReal ((1 - f y) ^ 2) := by fun_prop
  have hG2 : Measurable fun y : ℝ => ENNReal.ofReal ((-1 - f y) ^ 2) := by fun_prop
  rw [lintegral_gaussian_translate hG1, lintegral_gaussian_translate hG2,
    ← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ (by simp)]
  rw [← integral_rademacher_bound s hs, ofReal_integral_eq_lintegral_ofReal]
  · refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_add (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))
        (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))]
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
    rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (rademacher_pointwise s y (f y) hs)
  · exact ((integrable_exp_neg_mul_sq (by linarith : (0 : ℝ) < (1 + s) / 2)).const_mul _)
  · exact Filter.Eventually.of_forall fun y => by positivity

end InfoTheory.PaperProofs.CantorMmseMidpoint
