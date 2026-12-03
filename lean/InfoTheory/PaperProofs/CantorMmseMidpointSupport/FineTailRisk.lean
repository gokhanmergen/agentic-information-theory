import InfoTheory.PaperProofs.CantorMmseMidpointSupport.FiniteGaussianRisk
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Truncation
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I]

/-- The displacement error of the finite posterior mean under a fixed
independent shift. The constant uses the same variance ceiling as the paper. -/
theorem posterior_shift_error_sq_le (a w : I → ℝ) (hw : ∀ i, 0 < w i)
    (s V : ℝ) (hlo : ∀ y, 0 ≤ posteriorVariance (fun n => gaussianPosteriorMoment a w s n y))
    (hhi : ∀ y, posteriorVariance (fun n => gaussianPosteriorMoment a w s n y) ≤ V)
    (y u : ℝ) :
    (u - (gaussianPosteriorMoment a w s 1 (y+s*u) -
      gaussianPosteriorMoment a w s 1 y))^2 ≤ max 1 ((s^2*V-1)^2) * u^2 := by
  let g := gaussianPosteriorMoment a w s 1
  let F := fun t : ℝ => t - (g (y+s*t) - g y)
  let wvar := fun z => posteriorVariance (fun n => gaussianPosteriorMoment a w s n z)
  let C := max 1 (s^2*V-1)
  have hF (t : ℝ) : HasDerivAt F (1-s^2*wvar (y+s*t)) t := by
    have hy : HasDerivAt (fun t : ℝ => y+s*t) s t := by
      simpa using ((hasDerivAt_id t).const_mul s).const_add y
    have hg : HasDerivAt g (s*wvar (y+s*t)) (y+s*t) := by
      simpa [g, wvar, posteriorVariance, pow_two] using
        gaussianPosteriorMoment_hasDerivAt a w hw s 1 (y+s*t)
    convert (hasDerivAt_id t).sub ((hg.comp t hy).sub_const (g y)) using 1
    · rfl
    · ring
  have hb (t : ℝ) : ‖1-s^2*wvar (y+s*t)‖ ≤ C := by
    rw [Real.norm_eq_abs, abs_le]
    have h₁ : s^2*wvar (y+s*t) ≤ s^2*V := mul_le_mul_of_nonneg_left (hhi _) (sq_nonneg s)
    have h₂ : 0 ≤ s^2*wvar (y+s*t) := mul_nonneg (sq_nonneg s) (hlo _)
    constructor
    · linarith only [h₁, le_max_right 1 (s^2*V-1)]
    · linarith only [h₂, le_max_left 1 (s^2*V-1)]
  have hnorm : ‖F u-F 0‖ ≤ C*‖u-0‖ :=
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hF t).hasDerivWithinAt) (fun t _ => hb t) (mem_univ 0) (mem_univ u)
  have hzero : F 0 = 0 := by simp [F]
  rw [hzero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
  have hC : C^2 ≤ max 1 ((s^2*V-1)^2) := by
    by_cases h : s^2*V-1 ≤ 1
    · simp [C, max_eq_left h]
    · simp [C, max_eq_right (le_of_not_ge h)]
  change F u ^ 2 ≤ _
  calc
    _ ≤ (C*|u|)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (F u)) hnorm 2
    _ = C^2*u^2 := by rw [mul_pow, sq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (sq_nonneg u)

/-- For a fixed shift, the excess contribution to the conditional risk is
bounded pointwise by the output density times the squared shift. -/
theorem fine_tail_conditional_risk_le (a w : I → ℝ) (hw : ∀ i, 0 < w i)
    (s V : ℝ) (hlo : ∀ y, 0 ≤ posteriorVariance (fun n => gaussianPosteriorMoment a w s n y))
    (hhi : ∀ y, posteriorVariance (fun n => gaussianPosteriorMoment a w s n y) ≤ V)
    (y u : ℝ) :
    finiteGaussianRiskDensity a w s y (gaussianPosteriorMoment a w s 1 (y+s*u)-u) ≤
      finiteMMSEIntegrand a w s y + gaussianRawMoment a w s 0 y *
        (max 1 ((s^2*V-1)^2) * u^2) := by
  rw [finiteGaussianRiskDensity_eq a w hw]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (gaussianRawMoment_zero_pos a w hw s y).le
  rw [show (gaussianPosteriorMoment a w s 1 (y+s*u)-u -
      gaussianPosteriorMoment a w s 1 y)^2 =
      (u - (gaussianPosteriorMoment a w s 1 (y+s*u) -
      gaussianPosteriorMoment a w s 1 y))^2 by ring]
  exact posterior_shift_error_sq_le a w hw s V hlo hhi y u

omit [Nonempty I] in
/-- A normalized atomic input yields a normalized observation density. -/
theorem gaussianRawMoment_zero_integral (a p : I → ℝ) (s : ℝ)
    (hp₁ : ∑ i, p i = 1) :
    (∫ y, gaussianRawMoment a (finiteGaussianWeights p) s 0 y) = 1 := by
  have hf : (fun y => gaussianRawMoment a (finiteGaussianWeights p) s 0 y) =
      fun y => ∑ i, p i * gaussianPDFReal (s*a i) 1 y := by
    funext y
    simp only [gaussianRawMoment, pow_zero, mul_one, gaussian_weight_eq_pdf]
  rw [hf, integral_finsetSum]
  · simp_rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ one_ne_zero, mul_one]
    exact hp₁
  · intro i _
    exact (integrable_gaussianPDFReal _ _).const_mul _

omit [Nonempty I] in
private theorem finiteObservationDensity_integrable (a p : I → ℝ) (s : ℝ) :
    Integrable (gaussianRawMoment a (finiteGaussianWeights p) s 0) := by
  have hf : gaussianRawMoment a (finiteGaussianWeights p) s 0 =
      fun y => ∑ i, p i * gaussianPDFReal (s*a i) 1 y := by
    funext y
    simp only [gaussianRawMoment, pow_zero, mul_one, gaussian_weight_eq_pdf]
  rw [hf]
  exact integrable_finsetSum _ fun i _ => (integrable_gaussianPDFReal _ _).const_mul _

private theorem shifted_posterior_risk_le (a p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hp₁ : ∑ i, p i = 1) (γ V u : ℝ) (hγ : 0 ≤ γ)
    (hlo : ∀ y, 0 ≤ posteriorVariance
      (fun n => gaussianPosteriorMoment a (finiteGaussianWeights p) (√γ) n y))
    (hhi : ∀ y, posteriorVariance
      (fun n => gaussianPosteriorMoment a (finiteGaussianWeights p) (√γ) n y) ≤ V) :
    let g := gaussianPosteriorMoment a (finiteGaussianWeights p) (√γ) 1
    (∫⁻ xy : ℝ × ℝ,
      ENNReal.ofReal ((xy.1 - (g (√γ*xy.1+xy.2+√γ*u)-u))^2)
      ∂((finiteAtomicLaw a p).prod (gaussianReal 0 1))) ≤
      mmse (finiteAtomicLaw a p) γ + ENNReal.ofReal (max 1 ((γ*V-1)^2) * u^2) := by
  dsimp only
  let w := finiteGaussianWeights p
  let s := √γ
  let g := gaussianPosteriorMoment a w s 1
  let f := finiteMMSEIntegrand a w s
  let d := gaussianRawMoment a w s 0
  let C := max 1 ((γ*V-1)^2) * u^2
  have hw : ∀ i, 0 < w i := finiteGaussianWeights_pos p hp
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun y =>
    (gaussianPosteriorMoment_hasDerivAt a w hw s 1 y).continuousAt
  let g' := fun y => g (y+s*u)-u
  have hg' : Measurable g' := by
    dsimp [g']
    fun_prop
  have hfi : Integrable f := finiteMMSEIntegrand_integrable a p hp s
  have hdi : Integrable d := finiteObservationDensity_integrable a p s
  have hf (y : ℝ) : 0 ≤ f y := finiteMMSEIntegrand_nonneg a w hw s y
  have hd (y : ℝ) : 0 ≤ d y := (gaussianRawMoment_zero_pos a w hw s y).le
  have hC : 0 ≤ C := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (sq_nonneg u)
  change (∫⁻ xy : ℝ × ℝ, ENNReal.ofReal ((xy.1 - g' (s*xy.1+xy.2))^2)
    ∂((finiteAtomicLaw a p).prod (gaussianReal 0 1))) ≤ _ + ENNReal.ofReal C
  rw [finiteGaussianRisk_lintegral a p hp s g' hg']
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (f y + d y*C) := by
      apply lintegral_mono
      intro y
      apply ENNReal.ofReal_le_ofReal
      have h := fine_tail_conditional_risk_le a w hw s V hlo hhi y u
      change finiteGaussianRiskDensity a w s y (g' y) ≤ _
      simpa only [show s^2 = γ from Real.sq_sqrt hγ] using h
    _ = _ := by
      change (∫⁻ y, ENNReal.ofReal ((f + (fun x => d x*C)) y)) = _
      rw [← ofReal_integral_eq_lintegral_ofReal (hfi.add (hdi.mul_const C))
        (Filter.Eventually.of_forall fun y => add_nonneg (hf y) (mul_nonneg (hd y) hC))]
      change ENNReal.ofReal (∫ y, f y + d y*C) = _
      have hdint : (∫ y, d y) = 1 := gaussianRawMoment_zero_integral a p s hp₁
      rw [integral_add hfi (hdi.mul_const C), integral_mul_const, hdint, one_mul,
        ENNReal.ofReal_add (integral_nonneg hf) hC,
        mmse_finiteAtomicLaw_eq_integral a p hp γ]

/-- For a finite input and any independent additive residual, the Gaussian
MMSE increment is bounded by the second moment of the residual times the
paper's posterior-variance factor. -/
theorem mmse_finiteAtomicLaw_independentSum_le (a p : I → ℝ) (hp : ∀ i, 0 < p i)
    (hp₁ : ∑ i, p i = 1) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (γ V : ℝ) (hγ : 0 ≤ γ)
    (hlo : ∀ y, 0 ≤ posteriorVariance
      (fun n => gaussianPosteriorMoment a (finiteGaussianWeights p) (√γ) n y))
    (hhi : ∀ y, posteriorVariance
      (fun n => gaussianPosteriorMoment a (finiteGaussianWeights p) (√γ) n y) ≤ V) :
    mmse (independentSum ν (finiteAtomicLaw a p)) γ ≤
      mmse (finiteAtomicLaw a p) γ + ENNReal.ofReal (max 1 ((γ*V-1)^2)) *
        ∫⁻ u, ENNReal.ofReal (u^2) ∂ν := by
  let μ := finiteAtomicLaw a p
  let _ : IsProbabilityMeasure μ := ⟨by
    have h : (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ) = 1 := by
      dsimp only [μ, finiteAtomicLaw]
      rw [lintegral_finsetSum_measure]
      simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_one]
      exact (ENNReal.ofReal_sum_of_nonneg (fun i _ => (hp i).le)).symm.trans
        (by rw [hp₁, ENNReal.ofReal_one])
    simpa only [lintegral_const, one_mul] using h⟩
  let s := √γ
  let w := finiteGaussianWeights p
  let g := gaussianPosteriorMoment a w s 1
  let C := max 1 ((γ*V-1)^2)
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left 1 _)
  have hg : Measurable g := (continuous_iff_continuousAt.mpr fun y =>
    (gaussianPosteriorMoment_hasDerivAt a w (finiteGaussianWeights_pos p hp) s 1 y).continuousAt).measurable
  let F := fun xy : ℝ × ℝ => ENNReal.ofReal ((xy.1 - g (s*xy.1+xy.2))^2)
  have hF : Measurable F := by dsimp [F]; fun_prop
  let H := fun q : ℝ × (ℝ × ℝ) => F (q.1+q.2.1,q.2.2)
  have hH : Measurable H := by dsimp [H]; fun_prop
  have hsum : Measurable fun p : ℝ × ℝ => p.1+p.2 := by fun_prop
  have hprod : (independentSum ν μ).prod (gaussianReal 0 1) =
      ((ν.prod μ).prod (gaussianReal 0 1)).map
        (Prod.map (fun p : ℝ × ℝ => p.1+p.2) id) := by
    simpa only [independentSum, Measure.map_id] using
      Measure.map_prod_map (ν.prod μ) (gaussianReal 0 1) hsum
        (measurable_id : Measurable (@id ℝ))
  calc
    _ ≤ ∫⁻ xy, F xy ∂((independentSum ν μ).prod (gaussianReal 0 1)) :=
      mmse_le_lintegral _ _ hg
    _ = ∫⁻ q, H q ∂(ν.prod (μ.prod (gaussianReal 0 1))) := by
      rw [hprod, lintegral_map hF (by fun_prop), ← Measure.prodAssoc_prod,
        lintegral_map hH MeasurableEquiv.prodAssoc.measurable]
      rfl
    _ ≤ ∫⁻ u, mmse μ γ + ENNReal.ofReal (C * u^2) ∂ν := by
      rw [lintegral_prod _ hH.aemeasurable]
      apply lintegral_mono
      intro u
      calc
        _ = ∫⁻ xy : ℝ × ℝ, ENNReal.ofReal ((xy.1 - (g (s*xy.1+xy.2+s*u)-u))^2)
            ∂(μ.prod (gaussianReal 0 1)) := by
          apply lintegral_congr
          intro xy
          dsimp [H, F]
          rw [show s*(u+xy.1)+xy.2 = s*xy.1+xy.2+s*u by ring]
          congr 2
          ring
        _ ≤ _ := shifted_posterior_risk_le a p hp hp₁ γ V u hγ hlo hhi
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul hC]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ (by fun_prop)]

end

end InfoTheory.PaperProofs.CantorMmseMidpoint
