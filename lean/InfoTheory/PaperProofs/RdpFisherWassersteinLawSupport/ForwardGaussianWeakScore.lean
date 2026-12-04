import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianSourceScore
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The forward score is a weak score

Integration by parts against a compact test can be performed at each
source point. Uniform Gaussian derivative bounds justify interchanging
the source integral with the test integral.
-/

open MeasureTheory InformationTheory
open scoped ENNReal ContDiff

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

private theorem heatKernel_sub_comm (t : ℝ) (y x : Coordinates d) :
    heatKernel t (y-x) = heatKernel t (x-y) := by
  simp only [heatKernel_eq_exp, squaredError, Pi.sub_apply, Pi.zero_apply, sub_zero]
  have h (i : Fin d) : (y i - x i)^2 = (x i-y i)^2 := by ring
  simp only [h]

/-- The product of the forward score and the observation density is the
integral of the translated kernel derivative. -/
theorem forwardGaussianScore_mul_density (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    {t : ℝ} (ht : 0 < t) (y : Coordinates d) (i : Fin d) :
    forwardGaussianScore ξ t y i * forwardGaussianDensity ξ t y =
      ∫ x, -(y i - x i) / t * heatKernel t (y-x) ∂ξ := by
  have h := (forwardGaussianDensity_deriv_coordinate ξ ht y i).log
    (by simpa only [heatCoordinateShift_zero] using (forwardGaussianDensity_pos ξ ht y).ne')
  rw [forwardGaussianScore, h.deriv, heatCoordinateShift_zero,
    div_mul_cancel₀ _ (forwardGaussianDensity_pos ξ ht y).ne']

private theorem integrable_forwardGaussianWeakScore_test_product
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    {f : Coordinates d × Coordinates d → ℝ} {φ : Coordinates d → ℝ}
    (hf : Measurable f) (hφ : Integrable φ volume)
    {C : ℝ} (hC : ∀ p, ‖f p‖ ≤ C) :
    Integrable (fun p => f p * φ p.2) (ξ.prod volume) := by
  have hh : Integrable (fun p : Coordinates d × Coordinates d => φ p.2) (ξ.prod volume) :=
    (measurePreserving_snd (μ := ξ)).integrable_comp_of_integrable hφ
  exact hh.bdd_mul hf.aestronglyMeasurable (ae_of_all _ hC)

/-- The classical score of the Gaussian-convolved law satisfies the
compact-test weak score identity on its own law. -/
theorem forwardGaussian_hasWeakScore (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    {t : ℝ} (ht : 0 < t) : HasWeakScore (forwardGaussianLaw ξ t) (forwardGaussianScore ξ t) := by
  intro i φ hφ hc
  let e : Coordinates d := Pi.single i (1 : ℝ)
  let φ' (y : Coordinates d) := fderiv ℝ φ y e
  let K (p : Coordinates d × Coordinates d) := heatKernel t (p.2 - p.1)
  let K' (p : Coordinates d × Coordinates d) := -(p.2 i - p.1 i) / t * K p
  have hK : Continuous K := (heatKernel_continuous t).comp (continuous_snd.sub continuous_fst)
  have hK' : Continuous K' := (((continuous_apply i).comp continuous_snd).sub
    ((continuous_apply i).comp continuous_fst)).neg.div_const t |>.mul hK
  have hφ' : Continuous φ' := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφc' : HasCompactSupport φ' :=
    (hc.fderiv_apply (𝕜 := ℝ) (E := Coordinates d) e)
  have hi : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hc
  have hi' : Integrable φ' volume := hφ'.integrable_of_hasCompactSupport hφc'
  let B := (1 / Real.sqrt (2 * Real.pi * t)) ^ d
  let C := B * (1 + 2 * t) / t
  have hB (p : Coordinates d × Coordinates d) : ‖K p‖ ≤ B := by
    rw [Real.norm_of_nonneg (heatKernel_pos ht _).le]
    exact heatKernel_le_scale ht _
  have hC (p : Coordinates d × Coordinates d) : ‖K' p‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact heatKernel_deriv_bound ht (p.2-p.1) i
  have hleft := integrable_forwardGaussianWeakScore_test_product ξ hK'.measurable hi hC
  have hright := integrable_forwardGaussianWeakScore_test_product ξ hK.measurable hi' hB
  have hD : Measurable (fun y => ENNReal.ofReal (forwardGaussianDensity ξ t y)) :=
    ENNReal.measurable_ofReal.comp (forwardGaussianDensity_measurable ξ t)
  rw [forwardGaussianLaw_eq_density ξ ht, integral_withDensity_eq_integral_toReal_smul hD
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hD (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have el (y : Coordinates d) :
      (ENNReal.ofReal (forwardGaussianDensity ξ t y)).toReal •
        (forwardGaussianScore ξ t y i * φ y) = ∫ x, K' (x, y) * φ y ∂ξ := by
    rw [ENNReal.toReal_ofReal (forwardGaussianDensity_pos ξ ht y).le, smul_eq_mul,
      ← mul_assoc, mul_comm (forwardGaussianDensity ξ t y), forwardGaussianScore_mul_density ξ ht,
      ← integral_mul_const]
  have er (y : Coordinates d) : (ENNReal.ofReal (forwardGaussianDensity ξ t y)).toReal • φ' y =
      ∫ x, K (x, y) * φ' y ∂ξ := by
    rw [ENNReal.toReal_ofReal (forwardGaussianDensity_pos ξ ht y).le, smul_eq_mul,
      forwardGaussianDensity, ← integral_mul_const]
  change (∫ y, _) = -(∫ y, (ENNReal.ofReal (forwardGaussianDensity ξ t y)).toReal • φ' y)
  simp_rw [el, er, ← integral_prod_symm _ hleft, ← integral_prod_symm _ hright]
  rw [integral_prod _ hleft, integral_prod _ hright, ← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    let k (y : Coordinates d) := K (x,y)
    have hd : Differentiable ℝ k := ((heatKernel_contDiff t).comp
      (contDiff_id.sub contDiff_const)).differentiable (by simp)
    have hk' (y : Coordinates d) : fderiv ℝ k y e = K' (x,y) := by
      have he : k = fun z => heatKernel t (x-z) := funext fun _ => heatKernel_sub_comm t _ _
      rw [he, heatKernel_x_fderiv_coordinate ht x y i]
      change _ = -(y i - x i) / t * heatKernel t (y-x)
      rw [heatKernel_sub_comm t x y]
      ring
    have hL (y : Coordinates d) : φ y * fderiv ℝ k y e = K' (x,y) * φ y := by rw [hk', mul_comm]
    have hR (y : Coordinates d) : fderiv ℝ φ y e * k y = K (x,y) * φ' y := mul_comm _ _
    have h₁ : Integrable (fun y => φ y * fderiv ℝ k y e) volume := by
      simp_rw [hL]
      exact hi.bdd_mul (hK'.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun y => hC (x,y))
    have h₂ : Integrable (fun y => fderiv ℝ φ y e * k y) volume := by
      simp_rw [hR]
      exact hi'.bdd_mul (hK.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun y => hB (x,y))
    have h₃ : Integrable (fun y => φ y * k y) volume :=
      hi.mul_bdd (hd.continuous.aestronglyMeasurable) (ae_of_all _ fun y => hB (x,y))
    simpa only [hL, hR] using
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := e)
        h₂ h₁ h₃ (fun z _ => hφ.differentiable (by simp) z) (fun z _ => hd z)

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
