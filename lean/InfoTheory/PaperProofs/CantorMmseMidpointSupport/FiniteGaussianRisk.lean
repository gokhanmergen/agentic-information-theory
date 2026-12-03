import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Rademacher
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Quadrature

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I]

/-- A finite input law presented by its atoms and their masses. Repeated atom
locations are allowed. -/
def finiteAtomicLaw (a p : I → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac (a i)

/-- Input weights including the normalization of the unit-variance
Gaussian likelihood. -/
def finiteGaussianWeights (p : I → ℝ) (i : I) : ℝ := p i * (√(2 * Real.pi))⁻¹

omit [Fintype I] [Nonempty I] in
theorem finiteGaussianWeights_pos (p : I → ℝ) (hp : ∀ i, 0 < p i) (i : I) :
    0 < finiteGaussianWeights p i := by
  unfold finiteGaussianWeights
  exact mul_pos (hp i) (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)))

omit [Fintype I] [Nonempty I] in
theorem gaussian_weight_eq_pdf (a p : I → ℝ) (s y : ℝ) (i : I) :
    finiteGaussianWeights p i * Real.exp (-(y - s * a i)^2 / 2) =
      p i * gaussianPDFReal (s*a i) 1 y := by
  simp only [finiteGaussianWeights, gaussianPDFReal, NNReal.coe_one, mul_one]
  ring

/-- Weighted squared error at an observation for an arbitrary estimator value. -/
def finiteGaussianRiskDensity (a w : I → ℝ) (s y v : ℝ) : ℝ :=
  ∑ i, w i * Real.exp (-(y - s*a i)^2/2) * (a i-v)^2

/-- The exact posterior completion of squares. -/
theorem finiteGaussianRiskDensity_eq (a w : I → ℝ) (hw : ∀ i, 0 < w i)
    (s y v : ℝ) :
    finiteGaussianRiskDensity a w s y v = finiteMMSEIntegrand a w s y +
      gaussianRawMoment a w s 0 y * (v - gaussianPosteriorMoment a w s 1 y)^2 := by
  let k := fun i => w i * Real.exp (-(y - s*a i)^2/2)
  have h (i : I) : k i * (a i-v)^2 =
      k i * a i^2 - (2*v) * (k i * a i) + v^2*k i := by ring
  unfold finiteGaussianRiskDensity
  change ∑ i, k i * (a i-v)^2 = _
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hfold : (∑ i, k i) = gaussianRawMoment a w s 0 y := by simp [gaussianRawMoment, k]
  have hfold₁ : (∑ i, k i * a i) = gaussianRawMoment a w s 1 y := by simp [gaussianRawMoment, k]
  have hfold₂ : (∑ i, k i * a i^2) = gaussianRawMoment a w s 2 y := rfl
  rw [hfold, hfold₁, hfold₂]
  unfold finiteMMSEIntegrand posteriorVariance gaussianPosteriorMoment
  field_simp [(gaussianRawMoment_zero_pos a w hw s y).ne']
  ring

/-- The integrand is dominated by the error density of every constant estimate. -/
theorem finiteMMSEIntegrand_le_riskDensity (a w : I → ℝ) (hw : ∀ i, 0 < w i)
    (s y v : ℝ) :
    finiteMMSEIntegrand a w s y ≤ finiteGaussianRiskDensity a w s y v := by
  rw [finiteGaussianRiskDensity_eq a w hw]
  exact le_add_of_nonneg_right
    (mul_nonneg (gaussianRawMoment_zero_pos a w hw s y).le (sq_nonneg _))

/-- The finite Gaussian posterior-variance integrand is integrable. -/
theorem finiteMMSEIntegrand_integrable (a p : I → ℝ) (hp : ∀ i, 0 < p i) (s : ℝ) :
    Integrable (finiteMMSEIntegrand a (finiteGaussianWeights p) s) := by
  let w := finiteGaussianWeights p
  have hw : ∀ i, 0 < w i := finiteGaussianWeights_pos p hp
  have hg : Integrable (fun y => ∑ i, (p i * gaussianPDFReal (s*a i) 1 y) * (a i)^2) := by
    apply integrable_finsetSum
    intro i _
    exact ((integrable_gaussianPDFReal _ _).const_mul (p i)).mul_const _
  refine hg.mono' (finiteMMSEIntegrand_smooth a w hw s).continuous.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (finiteMMSEIntegrand_nonneg a w hw s y)]
  calc
    _ ≤ finiteGaussianRiskDensity a w s y 0 := finiteMMSEIntegrand_le_riskDensity a w hw s y 0
    _ = _ := by simp only [finiteGaussianRiskDensity, sub_zero, w, gaussian_weight_eq_pdf]

omit [Nonempty I] in
/-- From the input and noise representation of risk to the observation-density integral. -/
theorem finiteGaussianRisk_lintegral (a p : I → ℝ) (hp : ∀ i, 0 < p i)
    (s : ℝ) (g : ℝ → ℝ) (hg : Measurable g) :
    (∫⁻ xy : ℝ × ℝ, ENNReal.ofReal ((xy.1 - g (s*xy.1 + xy.2))^2)
      ∂((finiteAtomicLaw a p).prod (gaussianReal 0 1))) =
      ∫⁻ y, ENNReal.ofReal (finiteGaussianRiskDensity a (finiteGaussianWeights p) s y (g y)) := by
  have hF : Measurable (fun xy : ℝ × ℝ => ENNReal.ofReal ((xy.1 - g (s*xy.1 + xy.2))^2)) := by
    fun_prop
  rw [lintegral_prod _ hF.aemeasurable, finiteAtomicLaw, lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hm (i : I) : Measurable (fun y : ℝ => ENNReal.ofReal (gaussianPDFReal (s*a i) 1 y) *
      ENNReal.ofReal ((a i - g y)^2)) := by
    exact (measurable_gaussianPDFReal _ _).ennreal_ofReal.mul (by fun_prop)
  have hterm (i : I) :
      ENNReal.ofReal (p i) * (∫⁻ z, ENNReal.ofReal ((a i - g (s*a i + z))^2) ∂gaussianReal 0 1) =
      ∫⁻ y, ENNReal.ofReal
        (finiteGaussianWeights p i * Real.exp (-(y - s*a i)^2/2) * (a i - g y)^2) := by
    rw [lintegral_gaussian_translate (G := fun y => ENNReal.ofReal ((a i - g y)^2))
      (by fun_prop) (s*a i), ← lintegral_const_mul _ (hm i)]
    apply lintegral_congr
    intro y
    rw [gaussian_weight_eq_pdf, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (hp i).le]
    congr 1
    ring
  simp_rw [hterm]
  rw [← lintegral_finsetSum]
  · apply lintegral_congr
    intro y
    rw [finiteGaussianRiskDensity, ENNReal.ofReal_sum_of_nonneg]
    intro i _
    exact mul_nonneg (mul_nonneg (finiteGaussianWeights_pos p hp i).le (Real.exp_pos _).le)
      (sq_nonneg _)
  · intro i _
    simp_rw [gaussian_weight_eq_pdf]
    exact measurable_const.mul (measurable_gaussianPDFReal _ _) |>.mul (by fun_prop) |>.ennreal_ofReal

/-- The actual infimum of squared error for a finite input equals the integral
of its Gaussian posterior-variance density at the physical SNR. -/
theorem mmse_finiteAtomicLaw_eq_integral (a p : I → ℝ) (hp : ∀ i, 0 < p i) (γ : ℝ) :
    mmse (finiteAtomicLaw a p) γ =
      ENNReal.ofReal (∫ y, finiteMMSEIntegrand a (finiteGaussianWeights p) (√γ) y) := by
  let w := finiteGaussianWeights p
  let s := √γ
  have hw : ∀ i, 0 < w i := finiteGaussianWeights_pos p hp
  have hnn : 0 ≤ᵐ[volume] finiteMMSEIntegrand a w s :=
    Filter.Eventually.of_forall (finiteMMSEIntegrand_nonneg a w hw s)
  rw [ofReal_integral_eq_lintegral_ofReal (finiteMMSEIntegrand_integrable a p hp s) hnn]
  apply le_antisymm
  · let g := gaussianPosteriorMoment a w s 1
    have hg : Measurable g := (continuous_iff_continuousAt.mpr fun y =>
      (gaussianPosteriorMoment_hasDerivAt a w hw s 1 y).continuousAt).measurable
    refine (mmse_le_lintegral _ _ hg).trans_eq ?_
    rw [finiteGaussianRisk_lintegral a p hp s g hg]
    apply lintegral_congr
    intro y
    rw [finiteGaussianRiskDensity_eq a w hw]
    simp [g, w]
  · refine le_iInf₂ fun g hg => ?_
    rw [finiteGaussianRisk_lintegral a p hp s g hg]
    exact lintegral_mono fun y =>
      ENNReal.ofReal_le_ofReal (finiteMMSEIntegrand_le_riskDensity a w hw s y (g y))

end

end InfoTheory.PaperProofs.CantorMmseMidpoint
