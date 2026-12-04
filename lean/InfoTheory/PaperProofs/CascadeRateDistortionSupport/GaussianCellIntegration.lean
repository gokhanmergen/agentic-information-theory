import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianCellMoments

/-!
# Integrating through the Gaussian posterior

The full conditional integration formula is proved on each encoder cell
from its verified joint density. The side-information measure here has
mass equal to the prior probability of the cell.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

set_option maxHeartbeats 700000 in
/-- Fubini through the Gaussian observation and its normalized cell posterior. -/
theorem cascade_gaussian_cell_integral {n : ℕ} {A : Set (Block n)}
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) {v : ℝ} (hv : 0 < v)
    (f : Block n × Block n → ℝ) (hf : Integrable f (gaussianCellJointLaw n A v)) :
    Integrable (fun y => ∫ x, f (x,y) ∂(gaussianCellPosterior A v y))
      (gaussianCellJointLaw n A v).snd ∧
    (∫ z, f z ∂(gaussianCellJointLaw n A v)) =
      ∫ y, (∫ x, f (x,y) ∂(gaussianCellPosterior A v y)) ∂(gaussianCellJointLaw n A v).snd := by
  let d := gaussianCellObservationDensity A v
  let p := cascadeGaussianCellDensity A v
  let q := gaussianCellJointDensity A v
  let h := fun y => ∫ x, f (x,y) ∂(gaussianCellPosterior A v y)
  have hpos : 0 < (1+v⁻¹)/2 := by positivity
  have hZ : Continuous (gaussianCellPartition A ((1+v⁻¹)/2)) :=
    continuous_iff_continuousAt.2 fun θ => (hasFDerivAt_gaussianCellPartition A hpos θ).continuousAt
  have hd : Measurable d := by
    unfold d gaussianCellObservationDensity
    exact (((continuous_gaussianBlockDensity v).const_mul _).mul
      (hZ.comp (continuous_const_smul _))).measurable
  have hd₀ (y : Block n) : 0 ≤ d y := by
    have hZ' := gaussianCellPartition_pos A hpos hAv (v⁻¹ • y)
    unfold d gaussianCellObservationDensity gaussianBlockDensity
    positivity
  have hp (y : Block n) : Measurable (p y) := by
    unfold p cascadeGaussianCellDensity
    exact (show Measurable (cascadeGaussianCellTilt A v y) from by
      unfold cascadeGaussianCellTilt gaussianCellWeight
      fun_prop).indicator hA
  have hp₀ (y x : Block n) : 0 ≤ p y x := by
    have hZ' := gaussianCellPartition_pos A hpos hAv (v⁻¹ • y)
    by_cases hx : x ∈ A
    · rw [show p y x = cascadeGaussianCellTilt A v y x from indicator_of_mem hx _]
      exact div_nonneg (Real.exp_pos _).le hZ'.le
    · simp [p, cascadeGaussianCellDensity, hx]
  have hq : Measurable q := by
    unfold q gaussianCellJointDensity
    exact ((continuous_gaussianBlockDensity 1).measurable.indicator hA |>.comp measurable_fst).mul
      ((continuous_gaussianBlockDensity v).measurable.comp (measurable_snd.sub measurable_fst))
  have hFactor (z : Block n × Block n) : q z = d z.2 * p z.2 z.1 := by
    rcases z with ⟨x,y⟩
    exact gaussianCellJointDensity_factor A hv hAv x y
  have hq₀ (z : Block n × Block n) : 0 ≤ q z := by
    rw [hFactor]
    exact mul_nonneg (hd₀ _) (hp₀ _ _)
  have hJoint := gaussianCellJointLaw_eq_density n hA hv
  have hSnd := gaussianCellJointLaw_snd n hA hAv hv
  have hPost (y : Block n) := gaussianCellPosterior_eq_cellDensity hA v y
  have hf' : Integrable (fun z => q z * f z) (volume.prod volume) :=
    (cascade_integrable_density_mul (volume.prod volume) q hq hq₀).1 (hJoint ▸ hf)
  have hfib (y : Block n) : (∫ x, q (x,y) * f (x,y)) = d y * h y := by
    simp_rw [hFactor, mul_assoc, integral_const_mul]
    dsimp only [h]
    rw [hPost y, cascade_integral_density_mul volume (p y) (hp y) (hp₀ y)]
  constructor
  · rw [hSnd, cascade_integrable_density_mul volume d hd hd₀]
    exact hf'.integral_prod_right.congr (Filter.Eventually.of_forall hfib)
  · rw [hSnd, cascade_integral_density_mul volume d hd hd₀, hJoint,
      cascade_integral_density_mul (volume.prod volume) q hq hq₀, integral_prod_symm _ hf']
    exact integral_congr_ae (Filter.Eventually.of_forall hfib)

/-- Scaling the side-information marginal back to the prior cell mass. -/
theorem cascade_gaussian_observation_mass {n : ℕ} {A : Set (Block n)}
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) (v : ℝ) :
    (gaussianCellJointLaw n A v).snd = (gaussianBlock n 1 A) • gaussianCellObservationLaw n A v := by
  have hm := gaussianBlock_cell_pos n hA hAv
  rw [gaussianCellObservationLaw, smul_smul,
    ENNReal.mul_inv_cancel hm.ne' (measure_ne_top _ _), one_smul]

end InfoTheory.PaperProofs.CascadeRateDistortion
