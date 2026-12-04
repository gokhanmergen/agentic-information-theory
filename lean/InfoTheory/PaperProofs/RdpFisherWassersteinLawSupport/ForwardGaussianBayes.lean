import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianDerivative

/-!
# Bayes identities for the forward Gaussian law

The kernel-weighted source average is the conditional expectation given
the actual noisy observation. Specializing to a coordinate of the source
turns the derivative formula into the Tweedie identity.
-/

open MeasureTheory InformationTheory
open scoped ENNReal ContDiff

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

def heatNumerator (ξ : Measure (Coordinates d)) (t : ℝ)
    (f : Coordinates d → ℝ) (y : Coordinates d) : ℝ :=
  ∫ x, heatKernel t (y - x) * f x ∂ξ

/-- The posterior average computed with the actual normalized likelihood. -/
def forwardGaussianBayes (ξ : Measure (Coordinates d)) (t : ℝ)
    (f : Coordinates d → ℝ) (y : Coordinates d) : ℝ :=
  heatNumerator ξ t f y / forwardGaussianDensity ξ t y

private theorem heatNumerator_measurable (ξ : Measure (Coordinates d)) [IsFiniteMeasure ξ]
    (t : ℝ) {f : Coordinates d → ℝ} (hf : Measurable f) :
    Measurable (heatNumerator ξ t f) := by
  have hK : Measurable (fun p : Coordinates d × Coordinates d => heatKernel t (p.2 - p.1)) :=
    (heatKernel_continuous t).measurable.comp (measurable_snd.sub measurable_fst)
  exact (hK.mul (hf.comp measurable_fst)).stronglyMeasurable.integral_prod_left'.measurable

theorem forwardGaussianBayes_measurable (ξ : Measure (Coordinates d)) [IsFiniteMeasure ξ]
    (t : ℝ) {f : Coordinates d → ℝ} (hf : Measurable f) :
    Measurable (forwardGaussianBayes ξ t f) :=
  (heatNumerator_measurable ξ t hf).div (forwardGaussianDensity_measurable ξ t)

private theorem heatSource_weighted_integrable (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    {t : ℝ} (ht : 0 < t) {f : Coordinates d → ℝ} (hf : Measurable f) (hfi : Integrable f ξ) :
    Integrable (fun p : Coordinates d × Coordinates d => heatKernel t (p.2 - p.1) * f p.1)
      (ξ.prod volume) := by
  have hi : Integrable (fun p : Coordinates d × Coordinates d => f p.1) (forwardGaussianJoint ξ t) := by
    apply (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rwa [forwardGaussianJoint_fst]
  rw [forwardGaussianJoint_eq_density ξ ht] at hi
  have hK : Measurable (fun p : Coordinates d × Coordinates d => ENNReal.ofReal
    (heatKernel t (p.2 - p.1))) :=
    ENNReal.measurable_ofReal.comp ((heatKernel_continuous t).measurable.comp
      (measurable_snd.sub measurable_fst))
  have hp (p : Coordinates d × Coordinates d) : 0 ≤ heatKernel t (p.2 - p.1) :=
    (heatKernel_pos ht _).le
  simpa only [ENNReal.toReal_ofReal (hp _), smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' hK (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).1 hi

private theorem integrable_density_ratio {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) {p g : Ω → ℝ} (hpm : Measurable p) (hp : ∀ x, 0 < p x)
    (hg : Integrable g ν) :
    Integrable (fun x => g x / p x) (ν.withDensity (fun x => ENNReal.ofReal (p x))) := by
  apply (integrable_withDensity_iff_integrable_smul' hpm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  refine hg.congr (ae_of_all _ fun x => ?_)
  change g x = (ENNReal.ofReal (p x)).toReal • (g x / p x)
  rw [ENNReal.toReal_ofReal (hp x).le, smul_eq_mul, mul_div_cancel₀ _ (hp x).ne']

section

attribute [local irreducible] heatKernel forwardGaussianDensity

private theorem forwardGaussianBayes_integrable (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    {t : ℝ} (ht : 0 < t) {f : Coordinates d → ℝ} (hf : Measurable f) (hfi : Integrable f ξ) :
    Integrable (forwardGaussianBayes ξ t f) (forwardGaussianLaw ξ t) := by
  have hw := heatSource_weighted_integrable ξ ht hf hfi
  have hN : Integrable (heatNumerator ξ t f) (volume : Measure (Coordinates d)) := hw.integral_prod_right
  have hRatio := integrable_density_ratio (volume : Measure (Coordinates d))
    (p := forwardGaussianDensity ξ t) (g := heatNumerator ξ t f)
    (forwardGaussianDensity_measurable ξ t) (forwardGaussianDensity_pos ξ ht) hN
  rw [forwardGaussianLaw_eq_density ξ ht]
  exact hRatio

end

private theorem forwardGaussianBayes_setIntegral (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    {t : ℝ} (ht : 0 < t) {f : Coordinates d → ℝ} (hf : Measurable f) (hfi : Integrable f ξ)
    {A : Set (Coordinates d)} (hA : MeasurableSet A) :
    (∫ p in Prod.snd ⁻¹' A, forwardGaussianBayes ξ t f p.2 ∂(forwardGaussianJoint ξ t)) =
      ∫ p in Prod.snd ⁻¹' A, f p.1 ∂(forwardGaussianJoint ξ t) := by
  have hB := hA.preimage (measurable_snd : Measurable (Prod.snd : Coordinates d × Coordinates d → _))
  rw [← integral_indicator hB, ← integral_indicator hB]
  have hL : (Prod.snd ⁻¹' A).indicator (fun p : Coordinates d × Coordinates d =>
    forwardGaussianBayes ξ t f p.2) = (A.indicator (forwardGaussianBayes ξ t f)) ∘ Prod.snd :=
      funext fun p => rfl
  rw [hL]
  change (∫ p : Coordinates d × Coordinates d,
    A.indicator (forwardGaussianBayes ξ t f) p.2 ∂(forwardGaussianJoint ξ t)) = _
  rw [← integral_map measurable_snd.aemeasurable
    (((forwardGaussianBayes_measurable ξ t hf).indicator hA).aestronglyMeasurable)]
  change (∫ y, A.indicator (forwardGaussianBayes ξ t f) y ∂(forwardGaussianLaw ξ t)) = _
  have hK₂ : Measurable (fun y => ENNReal.ofReal (forwardGaussianDensity ξ t y)) :=
    ENNReal.measurable_ofReal.comp (forwardGaussianDensity_measurable ξ t)
  have hK : Measurable (fun p : Coordinates d × Coordinates d => ENNReal.ofReal
    (heatKernel t (p.2 - p.1))) :=
    ENNReal.measurable_ofReal.comp ((heatKernel_continuous t).measurable.comp
      (measurable_snd.sub measurable_fst))
  rw [forwardGaussianLaw_eq_density ξ ht, integral_withDensity_eq_integral_toReal_smul hK₂
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    forwardGaussianJoint_eq_density ξ ht, integral_withDensity_eq_integral_toReal_smul hK
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hw := (heatSource_weighted_integrable ξ ht hf hfi).indicator hB
  have he (p : Coordinates d × Coordinates d) : (ENNReal.ofReal (heatKernel t (p.2 - p.1))).toReal •
    (Prod.snd ⁻¹' A).indicator (fun p : Coordinates d × Coordinates d => f p.1) p =
    (Prod.snd ⁻¹' A).indicator (fun p => heatKernel t (p.2 - p.1) * f p.1) p := by
    by_cases hp : p.2 ∈ A <;> simp [Set.indicator, hp, ENNReal.toReal_ofReal (heatKernel_pos ht _).le, smul_eq_mul]
  simp_rw [he]
  rw [integral_prod_symm _ hw]
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ A
  · rw [Set.indicator_of_mem hy, ENNReal.toReal_ofReal (forwardGaussianDensity_pos ξ ht y).le,
      smul_eq_mul, forwardGaussianBayes, mul_div_cancel₀ _ (forwardGaussianDensity_pos ξ ht y).ne']
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change heatKernel t (y - x) * f x =
        (Prod.snd ⁻¹' A).indicator (fun p : Coordinates d × Coordinates d =>
          heatKernel t (p.2 - p.1) * f p.1) (x, y)
      rw [Set.indicator_of_mem (show (x,y) ∈ Prod.snd ⁻¹' A from hy)]
  · simp [Set.indicator, hy]

theorem forwardGaussianBayes_ae_condExp (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    {t : ℝ} (ht : 0 < t) {f : Coordinates d → ℝ} (hf : Measurable f) (hfi : Integrable f ξ) :
    (fun p : Coordinates d × Coordinates d => forwardGaussianBayes ξ t f p.2) =ᵐ[forwardGaussianJoint ξ t]
      (forwardGaussianJoint ξ t)[(fun p : Coordinates d × Coordinates d => f p.1) |
        MeasurableSpace.comap Prod.snd inferInstance] := by
  let μ := forwardGaussianJoint ξ t
  have hm : Measurable (Prod.snd : Coordinates d × Coordinates d → Coordinates d) := measurable_snd
  have hm' := hm.comap_le
  have hi : Integrable (fun p : Coordinates d × Coordinates d => f p.1) μ := by
    apply (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).mp
    simpa only [μ, forwardGaussianJoint_fst] using hfi
  have hj : Integrable (fun p : Coordinates d × Coordinates d => forwardGaussianBayes ξ t f p.2) μ :=
    (integrable_map_measure (forwardGaussianBayes_measurable ξ t hf).aestronglyMeasurable hm.aemeasurable).mp
      (forwardGaussianBayes_integrable ξ ht hf hfi)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm' hi (fun _ _ _ => hj.integrableOn) ?_ ?_
  · rintro _ ⟨A, hA, rfl⟩ _
    exact forwardGaussianBayes_setIntegral ξ ht hf hfi hA
  · exact ((forwardGaussianBayes_measurable ξ t hf).comp
      (comap_measurable Prod.snd)).aestronglyMeasurable

/-- The score of the actual observation density. -/
def forwardGaussianScore (ξ : Measure (Coordinates d)) (t : ℝ)
    (y : Coordinates d) (i : Fin d) : ℝ :=
  deriv (fun a => Real.log (forwardGaussianDensity ξ t (heatCoordinateShift y i a))) 0

/-- The score times the variance is exactly the posterior displacement,
coordinatewise and at every observation. -/
theorem forwardGaussianBayes_eq_score (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) {t : ℝ} (ht : 0 < t)
    (y : Coordinates d) (i : Fin d) :
    forwardGaussianBayes ξ t (fun x => x i) y = y i + t * forwardGaussianScore ξ t y i := by
  let f := fun x : Coordinates d => heatKernel t (y - x)
  have hI : Integrable f ξ := integrable_heatKernel_sub ξ ht y
  have hm : AEStronglyMeasurable f ξ :=
    ((heatKernel_continuous t).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hB (x : Coordinates d) : ‖f x‖ ≤ (1 / Real.sqrt (2 * Real.pi * t)) ^ d := by
    rw [Real.norm_of_nonneg (heatKernel_pos ht (y - x)).le]
    exact heatKernel_le_scale ht _
  have hi : Integrable (fun x : Coordinates d => x i) ξ := (hξ i).integrable (by norm_num)
  have hmI : Integrable (fun x : Coordinates d => x i * f x) ξ :=
    (hi.bdd_mul hm (ae_of_all _ hB)).congr (ae_of_all _ fun _ => mul_comm _ _)
  have hlog := (forwardGaussianDensity_deriv_coordinate ξ ht y i).log
    (by simpa only [heatCoordinateShift_zero] using (forwardGaussianDensity_pos ξ ht y).ne')
  rw [forwardGaussianScore, hlog.deriv]
  simp only [heatCoordinateShift_zero]
  have hlin (x : Coordinates d) : -(y i - x i) / t * heatKernel t (y - x) =
      (x i * f x - y i * f x) / t := by
    dsimp [f]
    ring
  simp_rw [hlin]
  rw [integral_div, integral_sub hmI (hI.const_mul _), integral_const_mul]
  unfold forwardGaussianBayes heatNumerator forwardGaussianDensity f
  have he : (fun x : Coordinates d => x i * heatKernel t (y - x)) =
      fun x => heatKernel t (y - x) * x i := funext fun _ => mul_comm _ _
  rw [he]
  have hp : (∫ x, heatKernel t (y - x) ∂ξ) ≠ 0 :=
    (forwardGaussianDensity_pos ξ ht y).ne'
  field_simp [hp]
  <;> ring

theorem forwardGaussianScore_measurable (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) {t : ℝ} (ht : 0 < t) :
    Measurable (forwardGaussianScore ξ t) := by
  apply measurable_pi_iff.mpr
  intro i
  have he (y : Coordinates d) : forwardGaussianScore ξ t y i =
      (forwardGaussianBayes ξ t (fun x => x i) y - y i) / t := by
    rw [forwardGaussianBayes_eq_score ξ hξ ht]
    field_simp
    ring
  simp_rw [he]
  exact ((forwardGaussianBayes_measurable ξ t (measurable_pi_apply i)).sub
    (measurable_pi_apply i)).div_const t

/-- The posterior mean under the actual joint law is the observation plus
the heat score multiplied by the variance. -/
theorem forwardGaussianPosterior_ae_tweedie (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) {t : ℝ} (ht : 0 < t) :
    reconstructionPosteriorMean (forwardGaussianJoint ξ t) Prod.fst Prod.snd
      =ᵐ[forwardGaussianJoint ξ t] (fun p => p.2 + t • forwardGaussianScore ξ t p.2) := by
  have h (i : Fin d) : ∀ᵐ p ∂forwardGaussianJoint ξ t,
      reconstructionPosteriorMean (forwardGaussianJoint ξ t) Prod.fst Prod.snd p i =
        (p.2 + t • forwardGaussianScore ξ t p.2) i := by
    have h := forwardGaussianBayes_ae_condExp ξ ht (measurable_pi_apply i)
      ((hξ i).integrable (by norm_num))
    filter_upwards [h] with p hp
    change (forwardGaussianJoint ξ t)[(fun p => p.1 i) | MeasurableSpace.comap Prod.snd inferInstance] p =
      p.2 i + t * forwardGaussianScore ξ t p.2 i
    rw [← hp, forwardGaussianBayes_eq_score ξ hξ ht]
  filter_upwards [ae_all_iff.mpr h] with p hp using funext hp

/-- The Fisher information of the noisy law, with the same coordinate trace
as the Sobolev Fisher energy of the source. -/
def forwardGaussianFisher (ξ : Measure (Coordinates d)) (t : ℝ) : ℝ :=
  ∫ y, squaredError (forwardGaussianScore ξ t y) 0 ∂(forwardGaussianLaw ξ t)

/-- The reconstruction distortion at the forward posterior mean. -/
def forwardGaussianMMSE (ξ : Measure (Coordinates d)) (t : ℝ) : ℝ :=
  ∫ p, squaredError p.1 (reconstructionPosteriorMean
    (forwardGaussianJoint ξ t) Prod.fst Prod.snd p) ∂(forwardGaussianJoint ξ t)

/-- Both coordinates of the forward observation model are square integrable. -/
theorem forwardGaussianJoint_memLp (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) (t : ℝ) (i : Fin d) :
    MemLp (fun p : Coordinates d × Coordinates d => p.1 i) 2 (forwardGaussianJoint ξ t) ∧
      MemLp (fun p : Coordinates d × Coordinates d => p.2 i) 2 (forwardGaussianJoint ξ t) := by
  let F (p : Coordinates d × Coordinates d) := (p.1, p.1 + p.2)
  have hF : Measurable F := by fun_prop
  have hm : MemLp (fun x : Coordinates d => x i) 2 ((forwardGaussianJoint ξ t).map Prod.fst) := by
    rw [forwardGaussianJoint_fst]
    exact hξ i
  refine ⟨hm.comp_of_map measurable_fst.aemeasurable, ?_⟩
  have hf : MemLp (fun p : Coordinates d × Coordinates d => p.1 i) 2 (forwardGaussianInput ξ t) := by
    unfold forwardGaussianInput
    exact (hξ i).comp_measurePreserving (measurePreserving_fst (ν := heatNoise d t))
  have hs : MemLp (fun p : Coordinates d × Coordinates d => p.2 i) 2 (forwardGaussianInput ξ t) := by
    unfold forwardGaussianInput
    exact (heatNoise_memLp t i 2 (by norm_num)).comp_measurePreserving (measurePreserving_snd (μ := ξ))
  change MemLp (fun p : Coordinates d × Coordinates d => p.2 i) 2 ((forwardGaussianInput ξ t).map F)
  apply (memLp_map_measure_iff ((measurable_pi_apply i).comp measurable_snd).aestronglyMeasurable hF.aemeasurable).mpr
  exact hf.add hs

/-- The independent Gaussian noise contributes exactly `d * t` squared
distortion when the raw observation is used as the reproduction. -/
theorem forwardGaussianJoint_raw_distortion (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    {t : ℝ} (ht : 0 < t) :
    (∫ p, squaredError p.1 p.2 ∂(forwardGaussianJoint ξ t)) = (d : ℝ) * t := by
  have hM : Measurable (fun p : Coordinates d × Coordinates d => squaredError p.1 p.2) := by
    unfold squaredError
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp measurable_fst).sub
        ((measurable_pi_apply i).comp measurable_snd)).pow_const 2
  rw [forwardGaussianJoint, integral_map (by fun_prop) hM.aestronglyMeasurable]
  have he (p : Coordinates d × Coordinates d) :
      squaredError p.1 (p.1 + p.2) = squaredError p.2 0 := by
    unfold squaredError
    apply Finset.sum_congr rfl
    simp only [Pi.add_apply, Pi.zero_apply, sub_zero]
    intro i _
    ring
  simp_rw [he]
  have hS : Measurable (fun z : Coordinates d => squaredError z 0) := by
    unfold squaredError
    exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).sub_const _).pow_const 2
  rw [← integral_map measurable_snd.aemeasurable hS.aestronglyMeasurable,
    forwardGaussianInput, Measure.map_snd_prod, measure_univ, one_smul, heatNoise_secondMoment ht]

/-- The Brown identity for the actual conditional mean-squared error at
each positive forward noise variance. -/
theorem forwardGaussianMMSE_eq (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) {t : ℝ} (ht : 0 < t) :
    forwardGaussianMMSE ξ t = (d : ℝ) * t - t ^ 2 * forwardGaussianFisher ξ t := by
  let μ := forwardGaussianJoint ξ t
  have hx (i : Fin d) : MemLp (fun p : Coordinates d × Coordinates d => p.1 i) 2 μ :=
    (forwardGaussianJoint_memLp ξ hξ t i).1
  have hy (i : Fin d) : MemLp (fun p : Coordinates d × Coordinates d => p.2 i) 2 μ :=
    (forwardGaussianJoint_memLp ξ hξ t i).2
  have h := reconstruction_distortion_decomposition μ Prod.fst Prod.snd measurable_snd hx hy
  dsimp only at h
  have hraw := forwardGaussianJoint_raw_distortion ξ ht
  change (∫ p, squaredError p.1 p.2 ∂μ) = _ at hraw
  rw [hraw] at h
  have hm (p : Coordinates d × Coordinates d) :
      squaredError (p.2 + t • forwardGaussianScore ξ t p.2) p.2 =
        t ^ 2 * squaredError (forwardGaussianScore ξ t p.2) 0 := by
    unfold squaredError
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero]
    ring
  have hb : (∫ p, squaredError (reconstructionPosteriorMean μ Prod.fst Prod.snd p) p.2 ∂μ) =
      t ^ 2 * forwardGaussianFisher ξ t := by
    rw [integral_congr_ae ((forwardGaussianPosterior_ae_tweedie ξ hξ ht).mono fun p hp => by
      change reconstructionPosteriorMean μ Prod.fst Prod.snd p =
        p.2 + t • forwardGaussianScore ξ t p.2 at hp
      rw [hp, hm])]
    rw [integral_const_mul]
    unfold forwardGaussianFisher forwardGaussianLaw
    congr 1
    rw [integral_map measurable_snd.aemeasurable]
    have hs := forwardGaussianScore_measurable ξ hξ ht
    apply Measurable.aestronglyMeasurable
    unfold squaredError
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp hs).sub_const _).pow_const 2
  rw [hb] at h
  exact eq_sub_of_add_eq h.symm

/-- An absolutely continuous source of positive dimension has positive
forward conditional mean-squared error at every positive noise variance. -/
theorem forwardGaussianMMSE_pos (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    [Nonempty (Fin d)] (hac : ξ ≪ volume) (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    {t : ℝ} (ht : 0 < t) : 0 < forwardGaussianMMSE ξ t := by
  let μ := forwardGaussianJoint ξ t
  let M := reconstructionPosteriorMean μ Prod.fst Prod.snd
  have hI : Integrable (fun p : Coordinates d × Coordinates d => squaredError p.1 (M p)) μ := by
    unfold squaredError
    refine integrable_finsetSum _ fun i _ => ?_
    have hi := (forwardGaussianJoint_memLp ξ hξ t i).1
    exact (hi.sub (hi.condExp (by norm_num))).integrable_sq
  have hnon (p : Coordinates d × Coordinates d) : 0 ≤ squaredError p.1 (M p) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  change 0 < ∫ p, squaredError p.1 (M p) ∂μ
  by_contra! hn
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnon) hI).mp
    (le_antisymm hn (integral_nonneg hnon))
  obtain ⟨m, hm, hmE⟩ := reconstructionPosteriorMean_factors μ Prod.fst Prod.snd
  change M = m ∘ Prod.snd at hmE
  have he : ∀ᵐ p ∂μ, p.1 = m p.2 := by
    filter_upwards [hzero] with p hp
    ext i
    have hh : (p.1 i - M p i) ^ 2 ≤ squaredError p.1 (M p) :=
      Finset.single_le_sum (fun j _ => sq_nonneg (p.1 j - M p j)) (Finset.mem_univ i)
    change squaredError p.1 (M p) = 0 at hp
    rw [hp] at hh
    have hh' : p.1 i = M p i := by nlinarith [sq_nonneg (p.1 i - M p i)]
    simpa only [hmE, Function.comp_apply] using hh'
  let A : Set (Coordinates d × Coordinates d) := {p | p.1 = m p.2}
  have hA : MeasurableSet A := measurableSet_eq_fun measurable_fst (hm.comp measurable_snd)
  have hprod : (ξ.prod volume) A = 0 := by
    rw [Measure.prod_apply_symm hA]
    have hf (y : Coordinates d) :
      ξ ((fun x : Coordinates d => (x, y)) ⁻¹' A) = 0 := by
      change ξ {x | x = m y} = 0
      exact hac (measure_singleton _)
    simp only [hf, lintegral_zero]
  have hμ : μ ≪ ξ.prod volume := by
    rw [show μ = forwardGaussianJoint ξ t from rfl, forwardGaussianJoint_eq_density ξ ht]
    exact withDensity_absolutelyContinuous _ _
  have hzn := hμ hprod
  have ho : μ A = 1 := by
    have he' : A ∈ ae μ := he
    exact (mem_ae_iff_prob_eq_one hA).mp he'
  exact zero_ne_one (hzn.symm.trans ho)

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
