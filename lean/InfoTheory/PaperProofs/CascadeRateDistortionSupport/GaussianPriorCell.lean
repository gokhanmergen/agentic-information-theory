import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianEncoderPartition
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianEncoderEntropy

/-!
# Gaussian source law given the finite first-hop message

Each conditional source law is the standard Gaussian restricted to the
encoder's Borel cell and renormalized. Revealing the message decreases
the source's average differential entropy exactly by its discrete entropy.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The Gaussian source law conditional on the first encoder's cell. -/
noncomputable def cascadeGaussianPriorCell {n : ℕ} (A : Set (Block n)) : Measure (Block n) :=
  (gaussianBlock n 1 A)⁻¹ • (gaussianBlock n 1).restrict A

/-- The Lebesgue density of the normalized Gaussian cell source. -/
noncomputable def cascadeGaussianPriorCellDensity {n : ℕ} (A : Set (Block n)) : Block n → ℝ :=
  A.indicator (fun x => gaussianBlockDensity 1 x / (gaussianBlock n 1 A).toReal)

theorem cascade_gaussian_prior_cell_probability {n : ℕ} {A : Set (Block n)}
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) :
    IsProbabilityMeasure (cascadeGaussianPriorCell A) := by
  have h := gaussianBlock_cell_pos n hA hAv
  constructor
  rw [cascadeGaussianPriorCell, Measure.smul_apply, smul_eq_mul, restrict_apply_univ,
    ENNReal.inv_mul_cancel h.ne' (measure_ne_top _ _)]

/-- The normalized Gaussian cell has the exact restricted Lebesgue density. -/
theorem cascade_gaussian_prior_cell_density {n : ℕ} {A : Set (Block n)}
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) :
    cascadeGaussianPriorCell A = volume.withDensity
      (fun x => ENNReal.ofReal (cascadeGaussianPriorCellDensity A x)) := by
  let μ := gaussianBlock n 1
  let c := μ A
  have hc := gaussianBlock_cell_pos n hA hAv
  have hcFinite := measure_ne_top μ A
  have hcR := ENNReal.toReal_pos hc.ne' hcFinite
  have hμ := gaussianBlock_eq_density n (by norm_num : (0 : ℝ) < 1)
  have hG : Measurable (fun x : Block n => ENNReal.ofReal (gaussianBlockDensity 1 x)) :=
    (continuous_gaussianBlockDensity 1).measurable.ennreal_ofReal
  change c⁻¹ • μ.restrict A = _
  rw [show μ = _ from hμ, restrict_withDensity hA, ← withDensity_smul _ hG]
  rw [← withDensity_indicator hA]
  congr 1
  funext x
  by_cases hx : x ∈ A
  · simp only [cascadeGaussianPriorCellDensity, indicator_of_mem hx, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_div_of_pos hcR, ENNReal.ofReal_toReal hcFinite, div_eq_mul_inv, mul_comm]
  · simp [cascadeGaussianPriorCellDensity, hx]

/-- A positive encoder cell retains a finite second moment and finite
differential entropy under the restricted source law. -/
theorem cascade_gaussian_prior_cell_integrability {n : ℕ} {A : Set (Block n)}
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) :
    Integrable (fun x => ‖x‖^2) (cascadeGaussianPriorCell A) ∧
    Integrable (fun x => Real.log (cascadeGaussianPriorCellDensity A x)) (cascadeGaussianPriorCell A) := by
  let μ := gaussianBlock n 1
  let c := μ A
  let P := cascadeGaussianPriorCell A
  have hc := gaussianBlock_cell_pos n hA hAv
  have hcf := measure_ne_top μ A
  have hcR : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hcf
  have hG₀ (x : Block n) : 0 < gaussianBlockDensity 1 x := by unfold gaussianBlockDensity; positivity
  have hMem : ∀ᵐ x ∂P, x ∈ A := by
    change ∀ᵐ x ∂(c⁻¹ • μ.restrict A), x ∈ A
    exact (smul_absolutelyContinuous (c := c⁻¹) (μ := μ.restrict A)).ae_le
      (ae_restrict_mem hA)
  have hPdf (x : Block n) (hx : x ∈ A) : Real.log (cascadeGaussianPriorCellDensity A x) =
      Real.log (gaussianBlockDensity 1 x) - Real.log c.toReal := by
    rw [cascadeGaussianPriorCellDensity, indicator_of_mem hx, Real.log_div (hG₀ x).ne' hcR.ne']
  letI : IsProbabilityMeasure P := cascade_gaussian_prior_cell_probability hA hAv
  have hInt : Integrable (fun x => Real.log (gaussianBlockDensity 1 x)) P := by
    change Integrable _ (c⁻¹ • μ.restrict A)
    rw [integrable_inv_smul_measure hc.ne' hcf]
    exact (integrable_gaussianBlock_log_density n zero_lt_one).restrict
  constructor
  · change Integrable _ (c⁻¹ • μ.restrict A)
    rw [integrable_inv_smul_measure hc.ne' hcf]
    exact (integrable_gaussianBlock_norm_sq n 1).restrict
  · exact (hInt.sub (integrable_const _)).congr (hMem.mono fun x hx => (hPdf x hx).symm)

/-- Under the normalized encoder cell, the observation is the sum of that
cell's source and independent original Gaussian noise. -/
theorem cascade_gaussian_cell_convolution {n : ℕ} (A : Set (Block n)) (v : ℝ) :
    ((cascadeGaussianPriorCell A).prod (gaussianBlock n v)).map (fun z => z.1 + z.2) =
      gaussianCellObservationLaw n A v := by
  unfold cascadeGaussianPriorCell gaussianCellObservationLaw gaussianCellJointLaw Measure.snd
  rw [prod_smul_left, Measure.map_smul _ (by fun_prop)]
  congr 1
  rw [Measure.map_map measurable_snd]
  · rfl
  · change Measurable (fun z : Block n × Block n => (z.1,z.1+z.2))
    fun_prop

/-- On a positive encoder cell the prior density entropy is the restricted
unconditional log-density integral plus the logarithm of the cell mass. -/
theorem cascade_gaussian_prior_cell_entropy {n : ℕ} {A : Set (Block n)}
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) :
    let μ := gaussianBlock n 1
    let c := μ A
    c.toReal * -(∫ x, Real.log (cascadeGaussianPriorCellDensity A x) ∂(cascadeGaussianPriorCell A)) =
      -(∫ x in A, Real.log (gaussianBlockDensity 1 x) ∂μ) + c.toReal * Real.log c.toReal := by
  intro μ c
  let P := cascadeGaussianPriorCell A
  have hc := gaussianBlock_cell_pos n hA hAv
  have hcf := measure_ne_top μ A
  have hcR : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hcf
  have hG₀ (x : Block n) : 0 < gaussianBlockDensity 1 x := by unfold gaussianBlockDensity; positivity
  letI : IsProbabilityMeasure P := cascade_gaussian_prior_cell_probability hA hAv
  have hMem : ∀ᵐ x ∂P, x ∈ A := by
    change ∀ᵐ x ∂(c⁻¹ • μ.restrict A), x ∈ A
    exact (smul_absolutelyContinuous (c := c⁻¹) (μ := μ.restrict A)).ae_le (ae_restrict_mem hA)
  have hAE : (fun x => Real.log (cascadeGaussianPriorCellDensity A x)) =ᵐ[P]
      (fun x => Real.log (gaussianBlockDensity 1 x) - Real.log c.toReal) := by
    filter_upwards [hMem] with x hx
    rw [cascadeGaussianPriorCellDensity, indicator_of_mem hx, Real.log_div (hG₀ x).ne' hcR.ne']
  have hLog : Integrable (fun x => Real.log (gaussianBlockDensity 1 x)) P := by
    change Integrable _ (c⁻¹ • μ.restrict A)
    rw [integrable_inv_smul_measure hc.ne' hcf]
    exact (integrable_gaussianBlock_log_density n zero_lt_one).restrict
  change c.toReal * -(∫ x, Real.log (cascadeGaussianPriorCellDensity A x) ∂P) = _
  rw [integral_congr_ae hAE, integral_sub hLog (integrable_const _), integral_const,
    probReal_univ, one_smul, show P = c⁻¹ • μ.restrict A by rfl, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul]
  field_simp [hcR.ne']
  ring

end InfoTheory.PaperProofs.CascadeRateDistortion
