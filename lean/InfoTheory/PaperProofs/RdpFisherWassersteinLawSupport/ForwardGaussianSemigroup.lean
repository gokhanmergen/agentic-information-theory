import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianKernel
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Gaussian semigroup on the finite coordinate space

Characteristic functions of product laws give the multidimensional noise
semigroup directly from the one-coordinate Gaussian convolution theorem.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

/-- Convolution of the independent coordinate noises adds their variances. -/
theorem heatNoise_conv {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    heatNoise d s ∗ heatNoise d t = heatNoise d (s + t) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_conv]
  simp only [heatNoise, charFunDual_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← charFunDual_conv, gaussianReal_conv_gaussianReal, zero_add]
  have h : s.toNNReal + t.toNNReal = (s+t).toNNReal := by
    ext
    simp [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ ht, Real.coe_toNNReal _ (add_nonneg hs ht)]
  rw [h]

/-- The actual additive Gaussian observation is the measure convolution. -/
theorem forwardGaussianLaw_eq_conv (ξ : Measure (Fin d → ℝ)) (t : ℝ) :
    forwardGaussianLaw ξ t = ξ ∗ heatNoise d t := by
  unfold forwardGaussianLaw forwardGaussianJoint forwardGaussianInput Measure.conv
  rw [Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem forwardGaussianLaw_semigroup (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ]
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    forwardGaussianLaw (forwardGaussianLaw ξ s) t = forwardGaussianLaw ξ (s + t) := by
  simp only [forwardGaussianLaw_eq_conv, Measure.conv_assoc, heatNoise_conv hs ht]

/-- Fixed standard Gaussians realize all positive variances by scaling. -/
theorem heatNoise_eq_map_standard {t : ℝ} (ht : 0 < t) :
    heatNoise d t = (standardGaussianCoordinates d).map (fun z => Real.sqrt t • z) := by
  rw [standardGaussianCoordinates_eq_pi]
  have hm : ∀ i : Fin d, AEMeasurable (fun z : ℝ => Real.sqrt t * z) (gaussianReal 0 1) :=
    fun _ => (measurable_const.mul measurable_id).aemeasurable
  have he : (fun z : Fin d → ℝ => Real.sqrt t • z) =
      (fun z : Fin d → ℝ => fun i => Real.sqrt t * z i) := rfl
  rw [he, Measure.pi_map_pi (X := fun _ : Fin d => ℝ) (Y := fun _ : Fin d => ℝ) hm]
  unfold heatNoise
  congr 1
  funext i
  rw [gaussianReal_map_const_mul]
  simp only [mul_zero, mul_one]
  congr 1
  apply Subtype.ext
  simp [Real.sq_sqrt ht.le, Real.coe_toNNReal _ ht.le]

/-- The actual joint law is a pushforward of the source and a single
standard Gaussian, on a space independent of the variance. -/
theorem forwardGaussianJoint_eq_map_standard (ξ : Measure (Fin d → ℝ)) {t : ℝ} (ht : 0 < t) :
    forwardGaussianJoint ξ t = (ξ.prod (standardGaussianCoordinates d)).map
      (fun p => (p.1, p.1 + Real.sqrt t • p.2)) := by
  let γ := standardGaussianCoordinates d
  let g (z : Fin d → ℝ) := Real.sqrt t • z
  haveI : IsProbabilityMeasure γ := by
    rw [show γ = standardGaussianCoordinates d from rfl, standardGaussianCoordinates_eq_pi]
    infer_instance
  have hg : Measurable g := measurable_const.fun_smul measurable_id
  have hprod : ξ.prod (γ.map g) = (ξ.prod γ).map (Prod.map id g) := by
    simpa only [Measure.map_id] using Measure.map_prod_map ξ γ measurable_id hg
  let F (p : (Fin d → ℝ) × (Fin d → ℝ)) := (p.1, p.1 + p.2)
  have hF : Measurable F := by fun_prop
  change (ξ.prod (heatNoise d t)).map F = _
  rw [heatNoise_eq_map_standard ht, hprod, Measure.map_map hF (measurable_id.prodMap hg)]
  rfl

theorem forwardGaussianLaw_eq_map_standard (ξ : Measure (Fin d → ℝ)) {t : ℝ} (ht : 0 < t) :
    forwardGaussianLaw ξ t = (ξ.prod (standardGaussianCoordinates d)).map
      (fun p => p.1 + Real.sqrt t • p.2) := by
  rw [forwardGaussianLaw, forwardGaussianJoint_eq_map_standard ξ ht,
    Measure.map_map measurable_snd (by fun_prop)]
  rfl

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
