import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianMoments
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianCellIntegration

/-!
# Conditional mean-square orthogonality on the encoder cells

The actual law retains the Gaussian source marginal restricted to the
first encoder's cell. On that cell the posterior centroid gives the exact
Pythagorean decomposition for any fixed reproduction point.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal RealInnerProductSpace

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The first marginal on an encoder cell is exactly the restricted source law. -/
theorem cascade_gaussian_cell_joint_fst {n : ℕ} (A : Set (Block n)) (v : ℝ) :
    (gaussianCellJointLaw n A v).fst = (gaussianBlock n 1).restrict A := by
  unfold Measure.fst gaussianCellJointLaw
  rw [Measure.map_map measurable_fst]
  · change (((gaussianBlock n 1).restrict A).prod (gaussianBlock n v)).map Prod.fst = _
    rw [map_fst_prod, measure_univ, one_smul]
  · change Measurable (fun z : Block n × Block n => (z.1,z.1+z.2))
    fun_prop

/-- The cell has finite source second moment, even without lower bounding its mass. -/
theorem cascade_gaussian_cell_joint_source_moment {n : ℕ} (A : Set (Block n)) (v : ℝ) :
    Integrable (fun z : Block n × Block n => ‖z.1‖ ^ 2) (gaussianCellJointLaw n A v) := by
  have h : Integrable (fun x => ‖x‖^2) (gaussianCellJointLaw n A v).fst := by
    rw [cascade_gaussian_cell_joint_fst]
    exact (integrable_gaussianBlock_norm_sq n 1).restrict
  exact h.comp_measurable measurable_fst

/-- The posterior mean and any fixed reconstruction give the exact
conditional Pythagorean squared-error identity. -/
theorem cascade_gaussian_cell_pythagorean {n : ℕ} (A : Set (Block n))
    {v : ℝ} (hv : 0 < v) (hA : volume A ≠ 0) (y c : Block n) :
    let T := gaussianObservationMean A v y
    let P := gaussianCellPosterior A v y
    (∫ x, ‖x-c‖^2 ∂P) = (∫ x, ‖x-T‖^2 ∂P) + ‖T-c‖^2 := by
  intro T P
  letI : IsProbabilityMeasure P := gaussianCellPosterior_isProbabilityMeasure A hv hA y
  have hVec : Integrable (fun x : Block n => x) P := by
    apply (integrable_norm_iff (measurable_id.aestronglyMeasurable (μ := P))).1
    change Integrable (fun x : Block n => ‖x‖) P
    simpa only [pow_one] using integrable_gaussianCellPosterior_norm_pow A hv hA y 1
  have hm : (∫ x, x ∂P) = T := gaussianCellPosterior_mean A hv hA y
  have hVecSub : Integrable (fun x : Block n => x - T) P := hVec.sub (integrable_const T)
  have hCenter : (∫ x, x - T ∂P) = 0 := by
    rw [integral_sub hVec (integrable_const T), integral_const, probReal_univ, one_smul, hm, sub_self]
  let k := innerSL ℝ (T-c)
  have hk : Integrable (fun x => k (x-T)) P := k.integrable_comp hVecSub
  have hki : (∫ x, k (x-T) ∂P) = 0 := by
    rw [k.integral_comp_comm hVecSub, hCenter, map_zero]
  have hPoint (x : Block n) :
      ‖x-c‖^2 = ‖x-T‖^2 + 2 * k (x-T) + ‖T-c‖^2 := by
    rw [show x-c = (x-T)+(T-c) by abel, norm_add_sq_real]
    dsimp [k]
    rw [real_inner_comm (x-T) (T-c)]
  have hEq : (∫ x, ‖x-c‖^2 ∂P) = ∫ x, ‖x-T‖^2 + 2 * k (x-T) + ‖T-c‖^2 ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall hPoint)
  rw [hEq]
  have hs : Integrable (fun x => ‖x-T‖^2) P :=
    integrable_gaussianCellPosterior_center_sq A hv hA y T
  have hk2 : Integrable (fun x => 2 * k (x-T)) P := hk.const_mul 2
  have ha := integral_add (hs.add hk2) (integrable_const (‖T-c‖^2) (μ := P))
  simp only [Pi.add_apply] at ha
  rw [ha, integral_add hs hk2, integral_const_mul, hki, mul_zero, add_zero, integral_const,
    probReal_univ, one_smul]

end InfoTheory.PaperProofs.CascadeRateDistortion
