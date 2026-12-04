import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianEntropyBounds

/-!
# The actual Gaussian observation and its independent residual

Completing the square in the joint Lebesgue density identifies the joint
law of the posterior residual and the observation as the product of the
two stated isotropic Gaussian laws.
-/

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

set_option maxHeartbeats 600000 in
private noncomputable def cascadeGaussianResidualEquiv {n : ℕ} (v : ℝ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ᵐ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := by
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => (1 + v)⁻¹ • y
  have hf : Measurable f := by
    change Measurable ((1 + v)⁻¹ • (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    exact measurable_id.const_smul (1 + v)⁻¹
  have hg : Measurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => f z.2) :=
    hf.comp measurable_snd
  exact { toFun := fun z => (z.1 - f z.2,z.2)
          invFun := fun z => (z.1 + f z.2,z.2)
          left_inv := fun z => by simp
          right_inv := fun z => by simp
          measurable_toFun := (measurable_fst.sub hg).prodMk measurable_snd
          measurable_invFun := (measurable_fst.add hg).prodMk measurable_snd }

/-- The Gaussian posterior residual is independent of the observation and
has the variance appearing in the manuscript's Gaussian converse. -/
theorem cascade_gaussian_residual_law (n : ℕ) {v : ℝ} (hv : 0 < v) :
    (gaussianCellJointLaw n Set.univ v).map (fun z => (z.1 - (1 + v)⁻¹ • z.2,z.2)) =
      (gaussianBlock n (v / (1 + v))).prod (gaussianBlock n (1 + v)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := cascadeGaussianResidualEquiv (n := n) v
  have hg : Measurable (fun y : E => (1 + v)⁻¹ • y) := by
    change Measurable ((1 + v)⁻¹ • (id : E → E))
    exact measurable_id.const_smul (1 + v)⁻¹
  have he : MeasurePreserving e ((volume : Measure E).prod volume) (volume.prod volume) := by
    change MeasurePreserving (fun z : E × E => (z.1 - (1 + v)⁻¹ • z.2,z.2)) _ _
    exact InfoTheory.Bridge.measurePreserving_shear_fst volume volume _ hg
  have hsum : 0 < 1 + v := by positivity
  have hvar : 0 < v / (1 + v) := div_pos hv hsum
  have hmeas : Measurable (fun (p : E × E) => ENNReal.ofReal
      (gaussianCellJointDensity Set.univ v p)) := by
    unfold gaussianCellJointDensity
    simp only [Set.indicator_univ]
    exact (((continuous_gaussianBlockDensity 1).measurable.comp measurable_fst).mul
      ((continuous_gaussianBlockDensity v).measurable.comp (measurable_snd.sub measurable_fst))).ennreal_ofReal
  change (gaussianCellJointLaw n Set.univ v).map e = _
  rw [gaussianCellJointLaw_eq_density n MeasurableSet.univ hv,
    InfoTheory.Bridge.map_withDensity_of_measurePreserving e he hmeas,
    gaussianBlock_eq_density n hvar, gaussianBlock_eq_density n hsum,
    prod_withDensity (continuous_gaussianBlockDensity _).measurable.ennreal_ofReal
      (continuous_gaussianBlockDensity _).measurable.ennreal_ofReal]
  congr 1
  funext z
  unfold gaussianCellJointDensity
  simp only [Set.indicator_univ]
  change ENNReal.ofReal (gaussianBlockDensity 1 (z.1 + (1 + v)⁻¹ • z.2) *
      gaussianBlockDensity v (z.2 - (z.1 + (1 + v)⁻¹ • z.2))) =
    ENNReal.ofReal (gaussianBlockDensity (v / (1 + v)) z.1) *
      ENNReal.ofReal (gaussianBlockDensity (1 + v) z.2)
  rw [cascade_gaussian_joint_density_factor hv, add_sub_cancel_right, mul_comm,
    ENNReal.ofReal_mul]
  unfold gaussianBlockDensity
  positivity

end InfoTheory.PaperProofs.CascadeRateDistortion
