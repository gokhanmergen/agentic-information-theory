import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianEntropyBounds

/-!
# Conditional density and finite-message entropy reduction on a cell

The unrestricted Gaussian conditional density, the cell mass at each
observation, and the normalized cell posterior have an exact pointwise
log-density relation. This is the identity integrated in the first hop
of the operational converse.
-/

open MeasureTheory MeasureTheory.Measure Set Function
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- The unrestricted conditional density of X at a fixed observation y. -/
noncomputable def cascadeGaussianConditionalPdf {n : ℕ} (v : ℝ)
    (y x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gaussianBlockDensity (v / (1 + v)) (x - (1 + v)⁻¹ • y)

/-- The normalized posterior density on the support of an encoder cell. -/
noncomputable def cascadeGaussianCellTilt {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (v : ℝ)
    (y x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gaussianCellWeight ((1+v⁻¹)/2) (v⁻¹ • y) x /
    gaussianCellPartition A ((1+v⁻¹)/2) (v⁻¹ • y)

/-- The ratio of the cell observation density to the full observation density. -/
noncomputable def cascadeGaussianCellProbability {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (v : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gaussianCellObservationDensity A v y / gaussianBlockDensity (1 + v) y

/-- The ratio is strictly positive at every observation when the cell has
positive volume. -/
theorem cascadeGaussianCellProbability_pos {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    {v : ℝ} (hv : 0 < v) (hA : volume A ≠ 0) (y : EuclideanSpace ℝ (Fin n)) :
    0 < cascadeGaussianCellProbability A v y := by
  have hZ := gaussianCellPartition_pos A (by positivity : 0 < (1+v⁻¹)/2) hA (v⁻¹ • y)
  unfold cascadeGaussianCellProbability gaussianCellObservationDensity gaussianBlockDensity
  positivity

/-- On the cell, restricting and renormalizing the Gaussian conditional
density divides it by the cell probability at the observation. -/
theorem cascadeGaussianCellTilt_eq_conditional_div {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) {v : ℝ} (hv : 0 < v) (hA : volume A ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ A) (y : EuclideanSpace ℝ (Fin n)) :
    cascadeGaussianCellTilt A v y x =
      cascadeGaussianConditionalPdf v y x / cascadeGaussianCellProbability A v y := by
  have hp := cascadeGaussianCellProbability_pos A hv hA y
  have hg : 0 < gaussianBlockDensity (1 + v) y := by
    unfold gaussianBlockDensity
    positivity
  have h := gaussianCellJointDensity_factor A hv hA x y
  simp only [gaussianCellJointDensity, indicator_of_mem hx] at h
  rw [cascade_gaussian_joint_density_factor hv] at h
  apply (eq_div_iff hp.ne').2
  unfold cascadeGaussianCellProbability
  rw [← mul_div_assoc]
  apply (div_eq_iff hg.ne').2
  unfold cascadeGaussianConditionalPdf cascadeGaussianCellTilt
  linear_combination -h

/-- The cell probability is the integral of the unrestricted conditional
density over the encoder cell. -/
theorem cascadeGaussianCellProbability_eq_integral {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) {v : ℝ} (hv : 0 < v) (hA : volume A ≠ 0)
    (hAm : MeasurableSet A) (y : EuclideanSpace ℝ (Fin n)) :
    cascadeGaussianCellProbability A v y = ∫ x in A, cascadeGaussianConditionalPdf v y x := by
  have hP := cascadeGaussianCellProbability_pos A hv hA y
  have hZ := gaussianCellPartition_pos A (by positivity : 0 < (1+v⁻¹)/2) hA (v⁻¹ • y)
  have hEq : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict A),
      cascadeGaussianConditionalPdf v y x =
        cascadeGaussianCellProbability A v y * cascadeGaussianCellTilt A v y x := by
    filter_upwards [ae_restrict_mem (μ := volume) hAm] with x hx
    have h := (eq_div_iff hP.ne').1 (cascadeGaussianCellTilt_eq_conditional_div A hv hA hx y)
    linarith only [h, mul_comm (cascadeGaussianCellProbability A v y) (cascadeGaussianCellTilt A v y x)]
  rw [integral_congr_ae hEq, integral_const_mul]
  unfold cascadeGaussianCellTilt
  rw [integral_div]
  change cascadeGaussianCellProbability A v y = cascadeGaussianCellProbability A v y *
    (gaussianCellPartition A ((1+v⁻¹)/2) (v⁻¹ • y) /
      gaussianCellPartition A ((1+v⁻¹)/2) (v⁻¹ • y))
  rw [div_self hZ.ne', mul_one]

/-- Exact on-cell log-density loss from revealing the encoder's message. -/
theorem cascade_gaussian_cell_log_density {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) {v : ℝ} (hv : 0 < v) (hA : volume A ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ A) (y : EuclideanSpace ℝ (Fin n)) :
    -Real.log (cascadeGaussianCellTilt A v y x) =
      -Real.log (cascadeGaussianConditionalPdf v y x) +
        Real.log (cascadeGaussianCellProbability A v y) := by
  have hp : 0 < cascadeGaussianConditionalPdf v y x := by
    unfold cascadeGaussianConditionalPdf gaussianBlockDensity
    positivity
  have hApos := cascadeGaussianCellProbability_pos A hv hA y
  rw [cascadeGaussianCellTilt_eq_conditional_div A hv hA hx y, Real.log_div hp.ne' hApos.ne']
  ring

/-- The unrestricted conditional Gaussian is a translated probability density. -/
theorem integrable_cascadeGaussianConditionalPdf {n : ℕ} {v : ℝ} (hv : 0 < v)
    (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (cascadeGaussianConditionalPdf v y) volume ∧
      (∫ x, cascadeGaussianConditionalPdf v y x) = 1 := by
  let q := cascadeGaussianConditionalPdf v y
  have hvar : 0 < v/(1+v) := by positivity
  have hqprob : IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (q x))) :=
    cascade_isotropic_reference_prob (n := n) hvar ((1+v)⁻¹ • y)
  have hq : Measurable q := (continuous_gaussianBlockDensity _).measurable.comp
    (measurable_id.sub_const _)
  have hq₀ (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ q x := by
    unfold q cascadeGaussianConditionalPdf gaussianBlockDensity
    positivity
  have hfin : ∫⁻ x, ENNReal.ofReal (q x) ∂volume = 1 := by
    simpa only [withDensity_apply _ MeasurableSet.univ, restrict_univ] using hqprob.measure_univ
  have hi : Integrable q volume := by
    letI : IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (q x))) := hqprob
    have h : Integrable (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ))
        (volume.withDensity (fun x => ENNReal.ofReal (q x))) := integrable_const _
    rw [integrable_withDensity_iff_integrable_smul' hq.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
    simpa only [ENNReal.toReal_ofReal (hq₀ _), smul_eq_mul, mul_one] using h
  refine ⟨hi, ?_⟩
  have he := ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hq₀)
  rw [hfin] at he
  have := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hq₀), ENNReal.toReal_one] using this

/-- The conditional cell probability formula includes null encoder cells. -/
theorem cascadeGaussianCellProbability_eq_integral_all {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin n))) {v : ℝ} (hv : 0 < v)
    (hAm : MeasurableSet A) (y : EuclideanSpace ℝ (Fin n)) :
    cascadeGaussianCellProbability A v y = ∫ x in A, cascadeGaussianConditionalPdf v y x := by
  by_cases hA : volume A = 0
  · have hr : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict A = 0 :=
      Measure.restrict_eq_zero.2 hA
    simp [cascadeGaussianCellProbability, gaussianCellObservationDensity, gaussianCellPartition, hr]
  · exact cascadeGaussianCellProbability_eq_integral A hv hA hAm y

/-- The probabilities of the finite encoder cells sum to one at each observation. -/
theorem cascade_gaussian_cell_probability_partition {n : ℕ} {M : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    (f : EuclideanSpace ℝ (Fin n) → M) (hf : Measurable f) {v : ℝ} (hv : 0 < v)
    (y : EuclideanSpace ℝ (Fin n)) :
    (∑ m, cascadeGaussianCellProbability (f ⁻¹' {m}) v y) = 1 ∧
      ∀ m, 0 ≤ cascadeGaussianCellProbability (f ⁻¹' {m}) v y := by
  let A (m : M) := f ⁻¹' {m}
  have hA (m : M) : MeasurableSet (A m) := hf (measurableSet_singleton m)
  have hpart : (⋃ m, A m) = univ := by
    ext x
    exact ⟨fun _ => mem_univ x, fun _ => mem_iUnion.2 ⟨f x, rfl⟩⟩
  have hd : Pairwise (Disjoint on A) := by
    intro m m' hmm
    apply Set.disjoint_left.2
    intro x hx hy
    exact hmm (hx.symm.trans hy)
  have hq := integrable_cascadeGaussianConditionalPdf hv y
  have hInt (m : M) : cascadeGaussianCellProbability (A m) v y =
      ∫ x in A m, cascadeGaussianConditionalPdf v y x :=
    cascadeGaussianCellProbability_eq_integral_all (A m) hv (hA m) y
  constructor
  · change (∑ m, cascadeGaussianCellProbability (A m) v y) = 1
    simp_rw [hInt]
    rw [← integral_iUnion_fintype hA hd (fun _ => hq.1.integrableOn), hpart, restrict_univ, hq.2]
  · intro m
    change 0 ≤ cascadeGaussianCellProbability (A m) v y
    rw [hInt m]
    apply integral_nonneg
    intro x
    unfold cascadeGaussianConditionalPdf gaussianBlockDensity
    positivity

end InfoTheory.PaperProofs.CascadeRateDistortion
