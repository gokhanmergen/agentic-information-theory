import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianCellInformation
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianMoments
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianResidualLaw

/-!
# The unconditioned posterior entropy and finite encoder partition

The Gaussian residual gives the exact conditional entropy before the
encoder's finite message is revealed. Each encoder cell is a measurable
restriction of the actual joint source and observation law.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unnormalized joint law of a cell is the restriction of the source law
to that cell in its source coordinate. -/
theorem cascade_gaussian_joint_restrict {n : ℕ} {A : Set (Block n)}
    (hA : MeasurableSet A) {v : ℝ} (hv : 0 < v) :
    gaussianCellJointLaw n A v = (gaussianCellJointLaw n univ v).restrict (Prod.fst ⁻¹' A) := by
  have hm : MeasurableSet ((Prod.fst : Block n × Block n → Block n) ⁻¹' A) :=
    measurable_fst hA
  rw [gaussianCellJointLaw_eq_density n hA hv, gaussianCellJointLaw_eq_density n MeasurableSet.univ hv,
    restrict_withDensity hm, ← withDensity_indicator hm]
  congr 1
  funext z
  by_cases hz : z.1 ∈ A <;>
    simp [gaussianCellJointDensity, hz]

/-- The logarithm of the conditional source density has finite expectation
under the actual joint Gaussian law. -/
theorem cascade_gaussian_conditional_log_integrable {n : ℕ} {v : ℝ} (hv : 0 < v) :
    Integrable (fun z : Block n × Block n => Real.log (cascadeGaussianConditionalPdf v z.2 z.1))
      (gaussianCellJointLaw n univ v) := by
  let u := v/(1+v)
  have hu : 0 < u := by dsimp [u]; positivity
  let F : Block n × Block n → Block n × Block n := fun z =>
    (z.1 - (1+v)⁻¹ • z.2,z.2)
  have hF : Measurable F := by
    have hs : Measurable (fun z : Block n × Block n => (1+v)⁻¹ • z.2) := by
      change Measurable ((1+v)⁻¹ • (Prod.snd : Block n × Block n → Block n))
      exact measurable_snd.const_smul _
    exact (measurable_fst.sub hs).prodMk measurable_snd
  have hf := integrable_gaussianBlock_log_density n hu
  have hp := (measurePreserving_fst (μ := gaussianBlock n u)
    (ν := gaussianBlock n (1+v))).integrable_comp_of_integrable hf
  have hLaw : (gaussianCellJointLaw n univ v).map F =
      (gaussianBlock n u).prod (gaussianBlock n (1+v)) := cascade_gaussian_residual_law n hv
  exact (hLaw.symm ▸ hp).comp_measurable hF

/-- The conditional entropy of the original source given the observation is
the Gaussian block entropy at variance v/(1+v). -/
theorem cascade_gaussian_conditional_entropy {n : ℕ} {v : ℝ} (hv : 0 < v) :
    -(∫ z : Block n × Block n, Real.log (cascadeGaussianConditionalPdf v z.2 z.1)
      ∂(gaussianCellJointLaw n univ v)) =
      (n : ℝ)/2 * Real.log (2 * Real.pi * Real.exp 1 * (v/(1+v))) := by
  let u := v/(1+v)
  have hu : 0 < u := by dsimp [u]; positivity
  let F : Block n × Block n → Block n × Block n := fun z =>
    (z.1 - (1+v)⁻¹ • z.2,z.2)
  have hF : Measurable F := by
    have hs : Measurable (fun z : Block n × Block n => (1+v)⁻¹ • z.2) := by
      change Measurable ((1+v)⁻¹ • (Prod.snd : Block n × Block n → Block n))
      exact measurable_snd.const_smul _
    exact (measurable_fst.sub hs).prodMk measurable_snd
  let f := fun x : Block n => Real.log (gaussianBlockDensity u x)
  have hf : Measurable f := (continuous_gaussianBlockDensity u).measurable.log
  change -(∫ z, (f ∘ Prod.fst) (F z) ∂(gaussianCellJointLaw n univ v)) = _
  rw [← integral_map hF.aemeasurable (hf.comp measurable_fst).aestronglyMeasurable,
    show (gaussianCellJointLaw n univ v).map F =
      (gaussianBlock n u).prod (gaussianBlock n (1+v)) from cascade_gaussian_residual_law n hv]
  change -(∫ z, f z.1 ∂((gaussianBlock n u).prod (gaussianBlock n (1+v)))) = _
  rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    map_fst_prod, measure_univ, one_smul]
  exact cascade_gaussianBlock_entropy n hu

/-- On any finite probability vector, the entropy in nats is between zero
and the logarithm of the size of its index set. -/
theorem cascade_finite_entropy_nats_bounds {M : Type*} [Fintype M] [Nonempty M]
    (p : M → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    0 ≤ ∑ i, -(p i * Real.log (p i)) ∧
      (∑ i, -(p i * Real.log (p i))) ≤ Real.log (Fintype.card M) := by
  let K : ℝ := Fintype.card M
  have hK : 0 < K := by
    change (0 : ℝ) < (Fintype.card M : ℝ)
    exact_mod_cast Fintype.card_pos (α := M)
  have hp₁ (i : M) : p i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  constructor
  · exact Finset.sum_nonneg fun i _ => neg_nonneg.2
      (mul_nonpos_of_nonneg_of_nonpos (hp i) (Real.log_nonpos (hp i) (hp₁ i)))
  · have hi (i : M) : -(p i * Real.log (p i)) ≤ p i * Real.log K + 1/K - p i := by
      by_cases h : p i = 0
      · simp [h, hK.le]
      have hp' := lt_of_le_of_ne (hp i) (Ne.symm h)
      have hlo := Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr hK) hp')
      rw [Real.log_div (one_div_ne_zero hK.ne') h, one_div, Real.log_inv] at hlo
      have hmul := mul_le_mul_of_nonneg_left hlo (hp i)
      have hr : p i * (K⁻¹ / p i - 1) = K⁻¹ - p i := by field_simp
      rw [hr] at hmul
      simp only [one_div]
      linarith
    have hb := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum, one_mul] at hb
    change (∑ i, -(p i * Real.log (p i))) ≤ Real.log K
    have he : K * (1/K) = 1 := by field_simp
    change (∑ i, -(p i * Real.log (p i))) ≤ Real.log K + K * (1/K) - 1 at hb
    rwa [he, add_sub_cancel_right] at hb

end InfoTheory.PaperProofs.CascadeRateDistortion
