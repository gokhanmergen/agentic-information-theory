import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianObservation
import Mathlib.MeasureTheory.Group.Prod

/-!
# Conditional laws on Gaussian message cells

Shearing the product law of independent source and noise gives the actual
joint observation law on the cell. Its rectangular integrals are the
normalized Gaussian tilt against the side-information density.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def gaussianObservationShear : E × E ≃ᵐ E × E where
  toFun z := (z.1, z.1 + z.2)
  invFun z := (z.1, z.2 - z.1)
  left_inv := fun z => by simp [add_sub_cancel_left]
  right_inv := fun z => by simp [sub_eq_add_neg, add_comm, add_left_comm]
  measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)

/-- Joint law of source and side information restricted by the source encoder cell.
Its total mass is the prior probability of the cell. -/
noncomputable def gaussianCellJointLaw (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (v : ℝ) :
    Measure ((EuclideanSpace ℝ (Fin n)) × (EuclideanSpace ℝ (Fin n))) :=
  (((gaussianBlock n 1).restrict A).prod (gaussianBlock n v)).map gaussianObservationShear

/-- The density of the restricted joint law, including the finite-message cell indicator. -/
noncomputable def gaussianCellJointDensity (A : Set E) (v : ℝ) (z : E × E) : ℝ :=
  A.indicator (gaussianBlockDensity 1) z.1 * gaussianBlockDensity v (z.2 - z.1)

private theorem measurable_gaussianCellJointDensity {A : Set E} (hA : MeasurableSet A) (v : ℝ) :
    Measurable (gaussianCellJointDensity A v) := by
  unfold gaussianCellJointDensity
  exact ((continuous_gaussianBlockDensity 1).measurable.indicator hA |>.comp measurable_fst).mul
    ((continuous_gaussianBlockDensity v).measurable.comp (measurable_snd.sub measurable_fst))

/-- The density follows by a unit-Jacobian shear of the independent Gaussian block laws. -/
theorem gaussianCellJointLaw_eq_density (n : ℕ) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) {v : ℝ} (hv : 0 < v) :
    gaussianCellJointLaw n A v = (volume.prod volume).withDensity
      (fun z => ENNReal.ofReal (gaussianCellJointDensity A v z)) := by
  have hp (u : ℝ) : Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (gaussianBlockDensity u x)) :=
    (continuous_gaussianBlockDensity u).measurable.ennreal_ofReal
  rw [gaussianCellJointLaw, gaussianBlock_eq_density n (by norm_num : 0 < (1 : ℝ)),
    gaussianBlock_eq_density n hv, restrict_withDensity hA, ← withDensity_indicator hA,
    prod_withDensity ((hp 1).indicator hA) (hp v)]
  rw [InfoTheory.Bridge.map_withDensity_of_measurePreserving gaussianObservationShear
    (measurePreserving_prod_add volume volume)]
  · congr 1
    funext z
    by_cases hz : z.1 ∈ A
    · change A.indicator (fun x => ENNReal.ofReal (gaussianBlockDensity 1 x)) z.1 *
        ENNReal.ofReal (gaussianBlockDensity v (z.2-z.1)) = _
      rw [gaussianCellJointDensity, indicator_of_mem hz, indicator_of_mem hz,
        ENNReal.ofReal_mul]
      unfold gaussianBlockDensity
      positivity
    · simp [gaussianObservationShear, gaussianCellJointDensity, hz]
  · exact (((hp 1).indicator hA).comp measurable_fst).mul ((hp v).comp measurable_snd)

/-- The marginal density of side information with the cell indicator retained. -/
noncomputable def gaussianCellObservationDensity (A : Set E) (v : ℝ) (y : E) : ℝ :=
  gaussianBlockDensity 1 (0 : E) * gaussianBlockDensity v y *
    gaussianCellPartition A ((1+v⁻¹)/2) (v⁻¹ • y)

/-- Normalized posterior on a cell at a fixed observation. -/
noncomputable def gaussianCellPosterior (A : Set E) (v : ℝ) (y : E) : Measure E :=
  let w := gaussianCellWeight ((1+v⁻¹)/2) (v⁻¹ • y)
  let Z := gaussianCellPartition A ((1+v⁻¹)/2) (v⁻¹ • y)
  (volume.restrict A).withDensity (fun x => ENNReal.ofReal (w x / Z))

/-- The tilt is a probability law at each observation when the encoder cell has positive volume. -/
theorem gaussianCellPosterior_isProbabilityMeasure (A : Set E) {v : ℝ} (hv : 0 < v)
    (hA : volume A ≠ 0) (y : E) : IsProbabilityMeasure (gaussianCellPosterior A v y) := by
  let a := (1+v⁻¹)/2
  let θ := v⁻¹ • y
  have ha : 0 < a := by dsimp [a]; positivity
  have hz := gaussianCellPartition_pos A ha hA θ
  refine ⟨?_⟩
  rw [gaussianCellPosterior, withDensity_apply _ MeasurableSet.univ, restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_gaussianCellWeight A ha θ).div_const _)
    (Filter.Eventually.of_forall fun x => div_nonneg (Real.exp_pos _).le hz.le),
    integral_div]
  change ENNReal.ofReal (gaussianCellPartition A a θ / gaussianCellPartition A a θ) = 1
  rw [div_self hz.ne', ENNReal.ofReal_one]

/-- The normalized posterior has the exact vector mean appearing in the Jacobian theorem. -/
theorem gaussianCellPosterior_mean (A : Set E) {v : ℝ} (hv : 0 < v)
    (hA : volume A ≠ 0) (y : E) :
    (∫ x, x ∂(gaussianCellPosterior A v y)) = gaussianObservationMean A v y := by
  let a := (1+v⁻¹)/2
  let θ := v⁻¹ • y
  let Z := gaussianCellPartition A a θ
  have ha : 0 < a := by dsimp [a]; positivity
  have hz : 0 < Z := gaussianCellPartition_pos A ha hA θ
  have hw : Measurable (fun x => gaussianCellWeight a θ x / Z) := by
    unfold gaussianCellWeight
    fun_prop
  change (∫ x, x ∂(volume.restrict A).withDensity
    (fun x => ENNReal.ofReal (gaussianCellWeight a θ x / Z))) =
      Z⁻¹ • gaussianCellFirstMoment A a θ
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun x => (ENNReal.ofReal (gaussianCellWeight a θ x / Z)).toReal • x) =
      fun x => Z⁻¹ • (gaussianCellWeight a θ x • x) := by
    funext x
    rw [ENNReal.toReal_ofReal (show 0 ≤ gaussianCellWeight a θ x / Z from
      div_nonneg (Real.exp_pos _).le hz.le),
      div_eq_inv_mul, mul_smul]
  rw [heq, integral_smul]
  rfl

/-- The full joint density factors into the observation density and the normalized tilt. -/
theorem gaussianCellJointDensity_factor (A : Set E) {v : ℝ} (hv : 0 < v)
    (hA : volume A ≠ 0) (x y : E) :
    gaussianCellJointDensity A v (x,y) =
      gaussianCellObservationDensity A v y *
        A.indicator (fun x => gaussianCellWeight ((1+v⁻¹)/2) (v⁻¹ • y) x /
          gaussianCellPartition A ((1+v⁻¹)/2) (v⁻¹ • y)) x := by
  by_cases hx : x ∈ A
  · simp only [gaussianCellJointDensity, gaussianCellObservationDensity, indicator_of_mem hx]
    have hZ := gaussianCellPartition_pos A (by positivity : 0 < (1+v⁻¹)/2) hA (v⁻¹ • y)
    rw [mul_assoc, mul_div_cancel₀ (gaussianCellWeight ((1+v⁻¹)/2) (v⁻¹ • y) x) hZ.ne']
    simp only [gaussianBlockDensity, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      neg_zero, zero_div, Real.exp_zero, mul_one]
    linear_combination ((1 / Real.sqrt (2 * Real.pi)) ^ Module.finrank ℝ E *
      (1 / Real.sqrt (2 * Real.pi * v)) ^ Module.finrank ℝ E) *
        gaussianObservation_likelihood_factor hv x y
  · simp [gaussianCellJointDensity, hx]

/-- Bayes' rule on each cell, expressed as equality on measurable rectangles of the actual joint law. -/
theorem gaussianCellJointLaw_rect (n : ℕ) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) {v : ℝ} (hv : 0 < v)
    {B C : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    gaussianCellJointLaw n A v (B ×ˢ C) =
      ∫⁻ y in C, ENNReal.ofReal (gaussianCellObservationDensity A v y) *
        gaussianCellPosterior A v y B := by
  rw [gaussianCellJointLaw_eq_density n hA hv, withDensity_apply _ (hB.prod hC),
    setLIntegral_prod_symm _ (measurable_gaussianCellJointDensity hA v).ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro y
  have ha : 0 < (1+v⁻¹)/2 := by positivity
  have hZ := gaussianCellPartition_pos A ha hAv (v⁻¹ • y)
  have hp : 0 ≤ gaussianCellObservationDensity A v y := by
    unfold gaussianCellObservationDensity gaussianBlockDensity
    positivity
  let f := fun x => gaussianCellWeight ((1+v⁻¹)/2) (v⁻¹ • y) x /
    gaussianCellPartition A ((1+v⁻¹)/2) (v⁻¹ • y)
  have hf : Measurable f := by
    unfold f gaussianCellWeight
    fun_prop
  simp_rw [gaussianCellJointDensity_factor A hv hAv, ENNReal.ofReal_mul hp]
  change (∫⁻ x in B, ENNReal.ofReal (gaussianCellObservationDensity A v y) *
    ENNReal.ofReal (A.indicator f x)) = _
  rw [lintegral_const_mul _ ((hf.indicator hA).ennreal_ofReal)]
  congr 1
  have hind : (fun x => ENNReal.ofReal (A.indicator f x)) = A.indicator
      (fun x => ENNReal.ofReal (f x)) := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hind, setLIntegral_indicator hA, gaussianCellPosterior, withDensity_apply _ hB,
    restrict_restrict hB, inter_comm]

/-- The second marginal of the restricted joint law is absolutely continuous,
with the density obtained by the partition integral. -/
theorem gaussianCellJointLaw_snd (n : ℕ) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) {v : ℝ} (hv : 0 < v) :
    (gaussianCellJointLaw n A v).snd =
      volume.withDensity (fun y => ENNReal.ofReal (gaussianCellObservationDensity A v y)) := by
  ext C hC
  rw [Measure.snd_apply hC, ← univ_prod,
    gaussianCellJointLaw_rect n hA hAv hv MeasurableSet.univ hC, withDensity_apply _ hC]
  apply lintegral_congr
  intro y
  haveI := gaussianCellPosterior_isProbabilityMeasure A hv hAv y
  simp

instance gaussianBlock_isProbabilityMeasure (n : ℕ) (v : ℝ) :
    IsProbabilityMeasure (gaussianBlock n v) := by
  unfold gaussianBlock InfoTheory.awgnNoise
  infer_instance

private theorem gaussianBlockDensity_pos {v : ℝ} (hv : 0 < v) (x : E) :
    0 < gaussianBlockDensity v x := by
  unfold gaussianBlockDensity
  exact mul_pos (pow_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))) _) (Real.exp_pos _)

/-- The Gaussian prior gives positive probability to each positive-volume encoder cell. -/
theorem gaussianBlock_cell_pos (n : ℕ) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) : 0 < gaussianBlock n 1 A := by
  rw [gaussianBlock_eq_density n (by norm_num : 0 < (1 : ℝ)), withDensity_apply _ hA]
  rw [lintegral_pos_iff_support ((continuous_gaussianBlockDensity 1).measurable.ennreal_ofReal)]
  have h : Function.support (fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (gaussianBlockDensity 1 x)) = univ :=
    eq_univ_of_forall fun x => (ENNReal.ofReal_pos.mpr (gaussianBlockDensity_pos one_pos x)).ne'
  rwa [h, Measure.restrict_apply_univ, pos_iff_ne_zero]

/-- The actual conditional law of side information on an encoder cell, normalized
by the prior probability of that cell. -/
noncomputable def gaussianCellObservationLaw (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (v : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (gaussianBlock n 1 A)⁻¹ • (gaussianCellJointLaw n A v).snd

theorem gaussianCellObservationLaw_isProbabilityMeasure (n : ℕ)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hAv : volume A ≠ 0)
    (v : ℝ) : IsProbabilityMeasure (gaussianCellObservationLaw n A v) := by
  have hm := gaussianBlock_cell_pos n hA hAv
  refine ⟨?_⟩
  rw [gaussianCellObservationLaw, Measure.smul_apply, smul_eq_mul, Measure.snd_apply
    MeasurableSet.univ, preimage_univ, gaussianCellJointLaw, Measure.map_apply
    gaussianObservationShear.measurable MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
    Measure.prod_prod, Measure.restrict_apply_univ, measure_univ, mul_one,
    ENNReal.inv_mul_cancel hm.ne' (measure_ne_top _ _)]

/-- The density of the normalized side-information law on any positive-volume cell. -/
theorem gaussianCellObservationLaw_eq_density (n : ℕ)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hAv : volume A ≠ 0)
    {v : ℝ} (hv : 0 < v) :
    gaussianCellObservationLaw n A v = volume.withDensity
      (fun y => ENNReal.ofReal (gaussianCellObservationDensity A v y /
        (gaussianBlock n 1 A).toReal)) := by
  have hm := gaussianBlock_cell_pos n hA hAv
  have hm' := measure_ne_top (gaussianBlock n 1) A
  have hZ : Continuous (gaussianCellPartition A ((1+v⁻¹)/2)) :=
    continuous_iff_continuousAt.2 fun θ =>
      (hasFDerivAt_gaussianCellPartition A (by positivity : 0 < (1+v⁻¹)/2) θ).continuousAt
  have hp : Measurable (fun y => ENNReal.ofReal (gaussianCellObservationDensity A v y)) := by
    unfold gaussianCellObservationDensity
    exact (((continuous_gaussianBlockDensity v).const_mul _).mul
      (hZ.comp (continuous_const_smul _))).measurable.ennreal_ofReal
  rw [gaussianCellObservationLaw, gaussianCellJointLaw_snd n hA hAv hv, ← withDensity_smul _ hp]
  congr 1
  funext y
  change (gaussianBlock n 1 A)⁻¹ * ENNReal.ofReal (gaussianCellObservationDensity A v y) = _
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos
    (ENNReal.toReal_pos hm.ne' hm'), ENNReal.ofReal_toReal hm']

/-- A normalized Gaussian cell remains absolutely continuous after the conditional-mean map. -/
theorem gaussianCellMeanLaw_absolutelyContinuous (n : ℕ)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hAv : volume A ≠ 0)
    {v : ℝ} (hv : 0 < v) :
    (gaussianCellObservationLaw n A v).map (gaussianObservationMean A v) ≪ volume := by
  rw [gaussianCellObservationLaw_eq_density n hA hAv hv]
  have hc := gaussianObservationMean_contDiff A hv hAv
  rw [map_density_of_injective_derivative volume (gaussianObservationMean_embedding A hv hAv)
    (fderiv ℝ (gaussianObservationMean A v))
    (fun y => (hc.differentiable (by simp) y).hasFDerivAt)
    (gaussianObservationJacobian_pos A hv hAv)]
  exact withDensity_absolutelyContinuous _ _

/-- At nonzero blocklength the posterior mean cannot agree with finite-range reconstruction. -/
theorem gaussianCellMean_finite_reconstruction_ae (n : ℕ) (hn : 0 < n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hAv : volume A ≠ 0)
    {v : ℝ} (hv : 0 < v) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hg : (range g).Finite) :
    ∀ᵐ y ∂(gaussianCellObservationLaw n A v), gaussianObservationMean A v y ≠ g y := by
  let μ := gaussianCellObservationLaw n A v
  let f := gaussianObservationMean A v
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hnull := gaussianCellMeanLaw_absolutelyContinuous n hA hAv hv (hg.measure_zero volume)
  have hmap := Measure.map_apply (gaussianObservationMean_embedding A hv hAv).measurable
    hg.measurableSet (μ := μ)
  rw [hmap] at hnull
  have h : ∀ᵐ y ∂μ, y ∉ f ⁻¹' range g := by
    apply ae_iff.2
    simp only [not_not]
    exact hnull
  exact h.mono fun y hy he => hy ⟨y, he.symm⟩

/-- The finite-reconstruction residual is strictly positive whenever it is integrable. -/
theorem gaussianCellMean_finite_reconstruction_sq_pos (n : ℕ) (hn : 0 < n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hAv : volume A ≠ 0)
    {v : ℝ} (hv : 0 < v) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hg : (range g).Finite)
    (hin : Integrable (fun y => ‖gaussianObservationMean A v y - g y‖ ^ 2)
      (gaussianCellObservationLaw n A v)) :
    0 < ∫ y, ‖gaussianObservationMean A v y - g y‖ ^ 2 ∂(gaussianCellObservationLaw n A v) := by
  let μ := gaussianCellObservationLaw n A v
  haveI : IsProbabilityMeasure μ := gaussianCellObservationLaw_isProbabilityMeasure n hA hAv v
  rw [integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hin]
  have hAE := gaussianCellMean_finite_reconstruction_ae n hn hA hAv hv g hg
  have hUniv : Function.support (fun y => ‖gaussianObservationMean A v y - g y‖ ^ 2) =ᵐ[μ] univ := by
    filter_upwards [hAE] with y hy
    simp [hy, Function.mem_support, sub_eq_zero]
  rw [measure_congr hUniv, measure_univ]
  exact zero_lt_one

/-- The observation-to-posterior entropy identity on an actual finite-message Gaussian cell. -/
theorem gaussianCellMeanLaw_entropy (n : ℕ)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hAv : volume A ≠ 0) {v : ℝ}
    (hv : 0 < v) :
    let μ := gaussianCellObservationLaw n A v
    let p := fun y => gaussianCellObservationDensity A v y / (gaussianBlock n 1 A).toReal
    let f := gaussianObservationMean A v
    let C := fun y => gaussianCellCovariance A ((1+v⁻¹)/2) (v⁻¹ • y)
    let q := posteriorPushDensity (gaussianObservationMean_embedding A hv hAv) (fderiv ℝ f) p
    Integrable (fun y => Real.log (p y)) μ →
    Integrable (fun y => Real.log (C y).det) μ →
    μ.map f = volume.withDensity (fun y => ENNReal.ofReal (q y)) ∧
    Integrable (fun y => Real.log (q y)) (μ.map f) ∧
    -(∫ y, Real.log (q y) ∂(μ.map f)) =
      -(∫ y, Real.log (p y) ∂μ) + (∫ y, Real.log (C y).det ∂μ) - (n : ℝ) * Real.log v := by
  dsimp only
  have hp (y : EuclideanSpace ℝ (Fin n)) :
      0 < gaussianCellObservationDensity A v y / (gaussianBlock n 1 A).toReal := by
    unfold gaussianCellObservationDensity
    exact div_pos (mul_pos (mul_pos (gaussianBlockDensity_pos one_pos _) (gaussianBlockDensity_pos hv _))
      (gaussianCellPartition_pos A (by positivity : 0 < (1+v⁻¹)/2) hAv _))
      (ENNReal.toReal_pos (gaussianBlock_cell_pos n hA hAv).ne' (measure_ne_top _ _))
  simp only [gaussianCellObservationLaw_eq_density n hA hAv hv]
  simpa only [finrank_euclideanSpace_fin] using gaussianObservationMean_entropy A hv hAv _ hp
    (gaussianCellObservationLaw_eq_density n hA hAv hv ▸
      gaussianCellObservationLaw_isProbabilityMeasure n hA hAv v)

end InfoTheory.PaperProofs.CascadeRateDistortion
