import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianFirstHop
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianCellIntegration

/-!
# Entropy loss through the finite first-hop message

The encoder's conditional probabilities against the Gaussian observation
give the exact conditional entropy reduction with the stated finite
alphabet charge. Null cells are retained with zero contribution.
-/

open MeasureTheory MeasureTheory.Measure Set Function
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem measurable_gaussianCellProbability {n : ℕ} (A : Set (Block n)) {v : ℝ}
    (hv : 0 < v) : Measurable (cascadeGaussianCellProbability A v) := by
  have hZ : Continuous (gaussianCellPartition A ((1+v⁻¹)/2)) :=
    continuous_iff_continuousAt.2 fun θ =>
      (hasFDerivAt_gaussianCellPartition A (by positivity : 0 < (1+v⁻¹)/2) θ).continuousAt
  unfold cascadeGaussianCellProbability gaussianCellObservationDensity
  exact (((continuous_gaussianBlockDensity v).const_mul _).mul
    (hZ.comp (continuous_const_smul _))).measurable.div
    (continuous_gaussianBlockDensity _).measurable

/-- A null encoder cell has zero joint mass. -/
theorem cascade_gaussian_null_cell {n : ℕ} {A : Set (Block n)}
    (hA : MeasurableSet A) (hAv : volume A = 0) {v : ℝ} (hv : 0 < v) :
    gaussianCellJointLaw n A v = 0 := by
  rw [gaussianCellJointLaw]
  have hprior : gaussianBlock n 1 ≪ (volume : Measure (Block n)) := by
    rw [gaussianBlock_eq_density n (by norm_num : (0 : ℝ) < 1)]
    exact withDensity_absolutelyContinuous _ _
  rw [Measure.restrict_eq_zero.2 (hprior hAv), Measure.zero_prod, Measure.map_zero]

/-- The observation marginal of a positive cell is the global Gaussian
observation law weighted by the conditional probability of the cell. -/
theorem cascade_gaussian_observation_cell_density {n : ℕ} {A : Set (Block n)}
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) {v : ℝ} (hv : 0 < v) :
    (gaussianCellJointLaw n A v).snd = (gaussianBlock n (1+v)).withDensity
      (fun y => ENNReal.ofReal (cascadeGaussianCellProbability A v y)) := by
  have hsum : 0 < 1 + v := by positivity
  have hpos (y : Block n) : 0 < gaussianBlockDensity (1+v) y := by unfold gaussianBlockDensity; positivity
  rw [gaussianCellJointLaw_snd n hA hAv hv, gaussianBlock_eq_density n hsum,
    ← withDensity_mul volume (continuous_gaussianBlockDensity _).measurable.ennreal_ofReal
      (measurable_gaussianCellProbability A hv).ennreal_ofReal]
  congr 1
  funext y
  change ENNReal.ofReal (gaussianCellObservationDensity A v y) =
    ENNReal.ofReal (gaussianBlockDensity (1+v) y) * ENNReal.ofReal (cascadeGaussianCellProbability A v y)
  rw [← ENNReal.ofReal_mul (hpos y).le]
  congr 1
  unfold cascadeGaussianCellProbability
  field_simp [(hpos y).ne']

private theorem gaussian_cell_weighted_log_integrable {n : ℕ} {v : ℝ} (hv : 0 < v)
    (A : Set (Block n)) (h₀ : ∀ y, 0 ≤ cascadeGaussianCellProbability A v y)
    (h₁ : ∀ y, cascadeGaussianCellProbability A v y ≤ 1) :
    Integrable (fun y => cascadeGaussianCellProbability A v y *
      Real.log (cascadeGaussianCellProbability A v y)) (gaussianBlock n (1+v)) := by
  let p := cascadeGaussianCellProbability A v
  let μ := gaussianBlock n (1+v)
  have hp := measurable_gaussianCellProbability A hv
  refine (integrable_const (1 : ℝ) (μ := μ)).mono' (hp.mul hp.log).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  change ‖p y * Real.log (p y)‖ ≤ 1
  by_cases h : p y = 0
  · simp [h]
  have h' := lt_of_le_of_ne (h₀ y) (Ne.symm h)
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (h₀ y)
    (Real.log_nonpos (h₀ y) (h₁ y)))]
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr h')
  rw [Real.log_inv] at ht
  have hm := mul_le_mul_of_nonneg_left ht (h₀ y)
  rw [mul_sub, mul_inv_cancel₀ h, mul_one, mul_neg] at hm
  linarith [h₀ y]

/-- The exact conditional log-density loss on an encoder cell holds in
the integrated conditional law, with all integrals finite. -/
theorem cascade_gaussian_cell_entropy_identity {n : ℕ} {v : ℝ} (hv : 0 < v)
    (A : Set (Block n)) (hA : MeasurableSet A) (h₀ : ∀ y, 0 ≤ cascadeGaussianCellProbability A v y)
    (h₁ : ∀ y, cascadeGaussianCellProbability A v y ≤ 1) :
    let μ := gaussianCellJointLaw n A v
    let ν := gaussianBlock n (1+v)
    let p := cascadeGaussianCellProbability A v
    let h := fun y => -(∫ x, Real.log (cascadeGaussianCellDensity A v y x)
      ∂(gaussianCellPosterior A v y))
    Integrable h μ.snd ∧
    (∫ y, h y ∂μ.snd) =
      -(∫ z, Real.log (cascadeGaussianConditionalPdf v z.2 z.1) ∂μ) +
        ∫ y, p y * Real.log (p y) ∂ν := by
  intro μ ν p h
  by_cases hAv : volume A = 0
  · have hμ : μ = 0 := cascade_gaussian_null_cell hA hAv hv
    have hp (y : Block n) : p y = 0 := by
      rw [show p y = cascadeGaussianCellProbability A v y by rfl,
        cascadeGaussianCellProbability_eq_integral_all A hv hA,
        Measure.restrict_eq_zero.2 hAv, integral_zero_measure]
    simp [hμ, Measure.snd, hp]
  have hY : μ.snd = ν.withDensity (fun y => ENNReal.ofReal (p y)) :=
    cascade_gaussian_observation_cell_density hA hAv hv
  have hp := measurable_gaussianCellProbability A hv
  have hLogp : Integrable (fun y => Real.log (p y)) μ.snd := by
    rw [hY, cascade_integrable_density_mul ν p hp h₀]
    exact gaussian_cell_weighted_log_integrable hv A h₀ h₁
  let L := fun z : Block n × Block n => Real.log (cascadeGaussianConditionalPdf v z.2 z.1)
  have hμ : μ = (gaussianCellJointLaw n univ v).restrict (Prod.fst ⁻¹' A) :=
    cascade_gaussian_joint_restrict hA hv
  have hL : Integrable L μ := hμ.symm ▸ (cascade_gaussian_conditional_log_integrable hv).restrict
  have hcomp : Integrable (fun z : Block n × Block n => Real.log (p z.2)) μ :=
    Integrable.comp_measurable hLogp measurable_snd
  let f := fun z : Block n × Block n => -Real.log (cascadeGaussianCellDensity A v z.2 z.1)
  have hAlg : (fun z => -L z + Real.log (p z.2)) =ᵐ[μ] f := by
    have hMem : ∀ᵐ z ∂μ, z.1 ∈ A := by
      rw [hμ]
      exact ae_restrict_mem (measurable_fst hA)
    filter_upwards [hMem] with z hz
    have hpoint := cascade_gaussian_cell_log_density A hv hAv hz z.2
    change -L z + Real.log (p z.2) = -Real.log (cascadeGaussianCellDensity A v z.2 z.1)
    rw [show cascadeGaussianCellDensity A v z.2 z.1 = cascadeGaussianCellTilt A v z.2 z.1 from
      indicator_of_mem hz _]
    exact hpoint.symm
  have hi : Integrable f μ := (hL.neg.add hcomp).congr hAlg
  have hOut := cascade_gaussian_cell_integral hA hAv hv f hi
  have hInner (y : Block n) : (∫ x, f (x,y) ∂(gaussianCellPosterior A v y)) = h y :=
    integral_neg _
  simp_rw [hInner] at hOut
  refine ⟨hOut.1, hOut.2.symm.trans ?_⟩
  have hadd := integral_add hL.neg hcomp
  simp only [Pi.neg_apply] at hadd
  rw [← integral_congr_ae hAlg, hadd, integral_neg]
  change -(∫ z, L z ∂μ) + (∫ z, Real.log (p z.2) ∂μ) = _
  rw [← integral_map measurable_snd.aemeasurable hp.log.aestronglyMeasurable]
  change -(∫ z, L z ∂μ) + (∫ y, Real.log (p y) ∂μ.snd) = _
  rw [hY, cascade_integral_density_mul ν p hp h₀]


set_option maxHeartbeats 850000 in
/-- Averaging over the full finite encoder partition gives the exact first-hop
Gaussian entropy loss and its logarithmic cardinality bound. -/
theorem cascade_gaussian_first_hop_entropy {n : ℕ} {M : Type*} [Fintype M] [Nonempty M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (f : Block n → M) (hf : Measurable f)
    {v : ℝ} (hv : 0 < v) :
    let A := fun m => f ⁻¹' {m}
    let H := ∫ y, (∑ m, -(cascadeGaussianCellProbability (A m) v y *
      Real.log (cascadeGaussianCellProbability (A m) v y))) ∂(gaussianBlock n (1+v))
    let h := fun m y => -(∫ x, Real.log (cascadeGaussianCellDensity (A m) v y x)
      ∂(gaussianCellPosterior (A m) v y))
    (0 ≤ H ∧ H ≤ Real.log (Fintype.card M)) ∧
    (∀ m, Integrable (h m) (gaussianCellJointLaw n (A m) v).snd) ∧
    (∑ m, ∫ y, h m y ∂(gaussianCellJointLaw n (A m) v).snd) =
      (n : ℝ)/2 * Real.log (2 * Real.pi * Real.exp 1 * (v/(1+v))) - H := by
  intro A H h
  let μ := gaussianCellJointLaw n univ v
  let ν := gaussianBlock n (1+v)
  let p := fun m => cascadeGaussianCellProbability (A m) v
  let L := fun z : Block n × Block n => Real.log (cascadeGaussianConditionalPdf v z.2 z.1)
  have hA (m : M) : MeasurableSet (A m) := hf (measurableSet_singleton m)
  have hP (y : Block n) : (∑ m, p m y) = 1 ∧ ∀ m, 0 ≤ p m y :=
    cascade_gaussian_cell_probability_partition f hf hv y
  have hP₀ (m : M) (y : Block n) : 0 ≤ p m y := (hP y).2 m
  have hP₁ (m : M) (y : Block n) : p m y ≤ 1 := by
    rw [← (hP y).1]
    exact Finset.single_le_sum (fun m' _ => hP₀ m' y) (Finset.mem_univ m)
  have hi (m : M) : Integrable (fun y => p m y * Real.log (p m y)) ν :=
    gaussian_cell_weighted_log_integrable hv (A m) (hP₀ m) (hP₁ m)
  have hsum : Integrable (fun y => ∑ m, -(p m y * Real.log (p m y))) ν :=
    integrable_finsetSum _ fun m _ => (hi m).neg
  have hEntropy (y : Block n) := cascade_finite_entropy_nats_bounds (fun m => p m y)
    (hP y).2 (hP y).1
  have hcell (m : M) := cascade_gaussian_cell_entropy_identity hv (A m) (hA m) (hP₀ m) (hP₁ m)
  refine ⟨⟨integral_nonneg (fun y => (hEntropy y).1), ?_⟩, fun m => (hcell m).1, ?_⟩
  · change (∫ y, (∑ m, -(p m y * Real.log (p m y))) ∂ν) ≤ _
    have hle := integral_mono hsum (integrable_const (Real.log (Fintype.card M)))
      (fun y => (hEntropy y).2)
    rwa [integral_const, probReal_univ, one_smul] at hle
  · have hcellEq (m : M) : (∫ y, h m y ∂(gaussianCellJointLaw n (A m) v).snd) =
        -(∫ z, L z ∂(gaussianCellJointLaw n (A m) v)) +
          ∫ y, p m y * Real.log (p m y) ∂ν := (hcell m).2
    change (∑ m, ∫ y, h m y ∂(gaussianCellJointLaw n (A m) v).snd) = _
    simp_rw [hcellEq, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hpart : (⋃ m, (Prod.fst : Block n × Block n → Block n) ⁻¹' A m) = univ := by
      ext z
      exact ⟨fun _ => mem_univ z, fun _ => mem_iUnion.2 ⟨f z.1, rfl⟩⟩
    have hm (m : M) : MeasurableSet ((Prod.fst : Block n × Block n → Block n) ⁻¹' A m) := measurable_fst (hA m)
    have hd : Pairwise (Disjoint on (fun m => (Prod.fst : Block n × Block n → Block n) ⁻¹' A m)) := by
      intro m m' hmm
      apply Set.disjoint_left.2
      intro z hz hz'
      exact hmm (hz.symm.trans hz')
    have hL : Integrable L μ := cascade_gaussian_conditional_log_integrable hv
    have hpartition := integral_iUnion_fintype (f := L) (μ := μ) hm hd
      (fun _ => hL.integrableOn)
    rw [hpart, restrict_univ] at hpartition
    have hR (m : M) : gaussianCellJointLaw n (A m) v = μ.restrict ((Prod.fst : Block n × Block n → Block n) ⁻¹' A m) :=
      cascade_gaussian_joint_restrict (hA m) hv
    simp_rw [hR, ← hpartition]
    have hn : H = -(∑ m, ∫ y, p m y * Real.log (p m y) ∂ν) := by
      change (∫ y, (∑ m, -(p m y * Real.log (p m y))) ∂ν) = _
      have hsumNeg := integral_finsetSum (μ := ν) (f := fun m =>
        -(fun y => p m y * Real.log (p m y))) Finset.univ (fun m _ => (hi m).neg)
      simp only [Pi.neg_apply] at hsumNeg
      rw [hsumNeg]
      simp only [integral_neg, Finset.sum_neg_distrib]
    rw [hn, ← cascade_gaussian_conditional_entropy (n := n) hv]
    change -(∫ z, L z ∂μ) + _ = -(∫ z, L z ∂μ) - _
    ring


set_option maxHeartbeats 900000 in
/-- Every positive-mass observation cell has integrable normalized log
density. This removes the observation-density hypothesis in the posterior
mean's change-of-variables identity. -/
theorem cascade_gaussian_observation_log_integrable {n : ℕ} {A : Set (Block n)}
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) {v : ℝ} (hv : 0 < v) :
    Integrable (fun y => Real.log (gaussianCellObservationDensity A v y /
      (gaussianBlock n 1 A).toReal)) (gaussianCellObservationLaw n A v) := by
  let μ := (gaussianCellJointLaw n A v).snd
  let ν := gaussianBlock n (1+v)
  let p := cascadeGaussianCellProbability A v
  let m := gaussianBlock n 1 A
  have hM := gaussianBlock_cell_pos n hA hAv
  have hMfinite := measure_ne_top (gaussianBlock n 1) A
  have hmR : 0 < m.toReal := ENNReal.toReal_pos hM.ne' hMfinite
  have hpos (y : Block n) := cascadeGaussianCellProbability_pos A hv hAv y
  have hP₀ (y : Block n) : 0 ≤ p y := (hpos y).le
  have hP₁ (y : Block n) : p y ≤ 1 := by
    have hq := integrable_cascadeGaussianConditionalPdf hv y
    have hq₀ (x : Block n) : 0 ≤ cascadeGaussianConditionalPdf v y x := by
      unfold cascadeGaussianConditionalPdf gaussianBlockDensity
      positivity
    change cascadeGaussianCellProbability A v y ≤ 1
    rw [cascadeGaussianCellProbability_eq_integral_all A hv hA, ← hq.2]
    exact setIntegral_le_integral hq.1 (Filter.Eventually.of_forall hq₀)
  have hP := measurable_gaussianCellProbability A hv
  have hLaw : μ = ν.withDensity (fun y => ENNReal.ofReal (p y)) :=
    cascade_gaussian_observation_cell_density hA hAv hv
  have hμle : μ ≤ ν := by
    have hAE : (fun y => ENNReal.ofReal (p y)) ≤ᵐ[ν] (1 : Block n → ℝ≥0∞) :=
      Filter.Eventually.of_forall fun y =>
        (ENNReal.ofReal_le_ofReal (hP₁ y)).trans_eq ENNReal.ofReal_one
    calc
      μ = ν.withDensity (fun y => ENNReal.ofReal (p y)) := hLaw
      _ ≤ ν.withDensity 1 := withDensity_mono (μ := ν) hAE
      _ = ν := withDensity_one
  letI : IsFiniteMeasure μ := isFiniteMeasure_of_le ν hμle
  have hLogP : Integrable (fun y => Real.log (p y)) μ := by
    rw [hLaw, cascade_integrable_density_mul ν p hP hP₀]
    exact gaussian_cell_weighted_log_integrable hv A hP₀ hP₁
  have hSum : 0 < 1+v := by positivity
  have hLogG := (integrable_gaussianBlock_log_density n hSum).mono_measure hμle
  have hμ : μ = m • gaussianCellObservationLaw n A v := cascade_gaussian_observation_mass hA hAv v
  have hInt : Integrable (fun y => Real.log (gaussianCellObservationDensity A v y / m.toReal)) μ := by
    refine ((hLogG.add hLogP).sub (integrable_const (Real.log m.toReal))).congr
      (Filter.Eventually.of_forall fun y => ?_)
    have hpY : 0 < gaussianBlockDensity (1+v) y := by
      unfold gaussianBlockDensity
      positivity
    have hId : gaussianCellObservationDensity A v y = gaussianBlockDensity (1+v) y * p y := by
      unfold p cascadeGaussianCellProbability
      field_simp [hpY.ne']
    change Real.log (gaussianBlockDensity (1+v) y) + Real.log (p y) - Real.log m.toReal =
      Real.log (gaussianCellObservationDensity A v y / m.toReal)
    rw [hId, Real.log_div (mul_pos hpY (hpos y)).ne' hmR.ne', Real.log_mul hpY.ne' (hpos y).ne']
  rw [hμ] at hInt
  exact (integrable_smul_measure hM.ne' hMfinite).1 hInt

end InfoTheory.PaperProofs.CascadeRateDistortion
