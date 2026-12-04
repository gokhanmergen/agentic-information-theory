import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianPriorEntropy
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianConditionalDensity

/-!
# Elementary Gaussian observation entropy

Nonnegativity of relative entropy gives the lower bound by the noise
entropy on each encoder cell, independently of the entropy power
inequality.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

set_option maxHeartbeats 1400000 in
/-- Averaging the elementary information inequality on a positive source
cell gives the Gaussian noise-entropy lower bound for its observation. -/
theorem cascade_gaussian_elementary_cell_entropy {n : ℕ} {A : Set (Block n)}
    (hA : MeasurableSet A) (hAv : volume A ≠ 0) {v : ℝ} (hv : 0 < v) :
    (n : ℝ)/2 * Real.log (2 * Real.pi * Real.exp 1 * v) ≤
      -(∫ y, Real.log (gaussianCellObservationDensity A v y / (gaussianBlock n 1 A).toReal)
        ∂(gaussianCellObservationLaw n A v)) := by
  let E := Block n
  let ξ := cascadeGaussianPriorCell A
  let μ := ξ.prod (gaussianBlock n v)
  let ρ := (ξ.prod (volume : Measure E))
  let ν := gaussianCellObservationLaw n A v
  let S : E × E → E × E := fun z => (z.1,z.1+z.2)
  let P : E × E → ℝ := fun z => gaussianBlockDensity v (z.2-z.1)
  let q : E → ℝ := fun y => gaussianCellObservationDensity A v y / (gaussianBlock n 1 A).toReal
  let Q : E × E → ℝ := q ∘ Prod.snd
  letI : IsProbabilityMeasure ξ := cascade_gaussian_prior_cell_probability hA hAv
  letI : IsProbabilityMeasure μ := inferInstance
  letI : IsProbabilityMeasure ν := gaussianCellObservationLaw_isProbabilityMeasure n hA hAv v
  have hS : Measurable S := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have hXm : μ.map Prod.fst = ξ := by dsimp only [μ]; rw [map_fst_prod, measure_univ, one_smul]
  have hNm : μ.map Prod.snd = gaussianBlock n v := by dsimp only [μ]; rw [map_snd_prod, measure_univ, one_smul]
  have hInd : IndepFun (Prod.snd : E × E → E) Prod.fst μ :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable measurable_fst.aemeasurable).2
      (by change μ.map Prod.swap = _; rw [hXm,hNm]; exact Measure.prod_swap)
  have hDens := cascade_gaussian_conditional_density measurable_fst measurable_snd measurable_id hv hNm hInd
  have hPmap : μ.map S = ρ.withDensity (fun z => ENNReal.ofReal (P z)) := by
    have hS' : (fun z : E × E => (z.1,z.2 + z.1)) = S := by
      funext z
      rw [add_comm]
    change μ.map (fun z : E × E => (z.1,z.2 + z.1)) =
      ((μ.map Prod.fst).prod volume).withDensity _ at hDens
    simpa only [hS',hXm,P,ρ,id_eq] using hDens
  have hYmap : (μ.map S).map Prod.snd = ν := by
    rw [Measure.map_map measurable_snd hS]
    exact cascade_gaussian_cell_convolution A v
  have hν : ν = volume.withDensity (fun y => ENNReal.ofReal (q y)) :=
    gaussianCellObservationLaw_eq_density n hA hAv hv
  have hq : Measurable q := by
    have hZ : Continuous (gaussianCellPartition A ((1+v⁻¹)/2)) :=
      continuous_iff_continuousAt.2 fun θ =>
        (hasFDerivAt_gaussianCellPartition A (by positivity : 0 < (1+v⁻¹)/2) θ).continuousAt
    unfold q gaussianCellObservationDensity
    exact (((continuous_gaussianBlockDensity v).const_mul _).mul
      (hZ.comp (continuous_const_smul _))).measurable.div_const _
  have hQ : Measurable Q := hq.comp measurable_snd
  have hP : Measurable P := (continuous_gaussianBlockDensity v).measurable.comp
    (measurable_snd.sub measurable_fst)
  have hP₀ (z : E × E) : 0 ≤ P z := by unfold P gaussianBlockDensity; positivity
  have hq₀ (y : E) : 0 < q y := by
    unfold q gaussianCellObservationDensity
    have hG {t : ℝ} (ht : 0 < t) (z : E) : 0 < gaussianBlockDensity t z := by
      unfold gaussianBlockDensity
      positivity
    exact div_pos (mul_pos (mul_pos (hG one_pos _) (hG hv _))
      (gaussianCellPartition_pos A (by positivity : 0 < (1+v⁻¹)/2) hAv _))
      (ENNReal.toReal_pos (gaussianBlock_cell_pos n hA hAv).ne' (measure_ne_top _ _))
  have hPprob : IsProbabilityMeasure (ρ.withDensity fun z => ENNReal.ofReal (P z)) := by
    rw [← hPmap]
    exact (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  have hQprob : IsProbabilityMeasure (ρ.withDensity fun z => ENNReal.ofReal (Q z)) := by
    have hQR : ρ.withDensity (fun z => ENNReal.ofReal (Q z)) = ξ.prod ν := by
      unfold ρ Q
      rw [hν, prod_withDensity_right hq.ennreal_ofReal]
      rfl
    rw [hQR]
    infer_instance
  have hFp : (fun z => Real.log (P (S z))) = (fun z : E × E => Real.log (gaussianBlockDensity v z.2)) := by
    funext z
    simp [P,S,add_sub_cancel_left]
  have hiN := integrable_gaussianBlock_log_density n hv
  have hiP : Integrable (fun z => Real.log (P z)) (μ.map S) := by
    apply (integrable_map_measure hP.log.aestronglyMeasurable hS.aemeasurable).2
    change Integrable (fun z => Real.log (P (S z))) μ
    rw [hFp]
    have hi := hiN
    rw [← hNm] at hi
    exact hi.comp_measurable measurable_snd
  have hiY := cascade_gaussian_observation_log_integrable hA hAv hv
  have hiQ : Integrable (fun z => Real.log (Q z)) (μ.map S) := by
    have hi : Integrable (fun y => Real.log (q y)) ((μ.map S).map Prod.snd) := by
      rw [hYmap]
      exact hiY
    exact hi.comp_measurable measurable_snd
  have hI := cascade_entropy_le_cross_entropy ρ P Q hP hQ hP₀ (fun z => hq₀ z.2)
    hPprob hQprob (hPmap ▸ hiP) (hPmap ▸ hiQ)
  rw [← hPmap] at hI
  have hIntP : (∫ z, Real.log (P z) ∂(μ.map S)) =
      ∫ y, Real.log (gaussianBlockDensity v y) ∂(gaussianBlock n v) := by
    rw [integral_map hS.aemeasurable hP.log.aestronglyMeasurable,hFp, ← hNm]
    exact (integral_map measurable_snd.aemeasurable
      (continuous_gaussianBlockDensity v).measurable.log.aestronglyMeasurable).symm
  have hIntQ : (∫ z, Real.log (Q z) ∂(μ.map S)) = ∫ y, Real.log (q y) ∂ν := by
    rw [← hYmap, integral_map measurable_snd.aemeasurable hq.log.aestronglyMeasurable]
    rfl
  rw [hIntP,hIntQ,cascade_gaussianBlock_entropy n hv] at hI
  exact hI

/-- The elementary observation entropy inequality averaged over the
encoder's positive-mass cells. -/
theorem cascade_gaussian_elementary_observation_entropy {n : ℕ} {M : Type*} [Fintype M]
    [Nonempty M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (f : Block n → M) (hf : Measurable f) {v : ℝ} (hv : 0 < v) :
    let A := fun m => f ⁻¹' {m}
    let hY := ∑ m, (gaussianBlock n 1 (A m)).toReal * -(∫ y, Real.log
      (gaussianCellObservationDensity (A m) v y / (gaussianBlock n 1 (A m)).toReal)
      ∂(gaussianCellObservationLaw n (A m) v))
    (n : ℝ)/2 * Real.log (2 * Real.pi * Real.exp 1 * v) ≤ hY := by
  intro A hY
  let H := (n : ℝ)/2 * Real.log (2 * Real.pi * Real.exp 1 * v)
  let w := fun m => (gaussianBlock n 1 (A m)).toReal
  have hW : ∑ m, w m = 1 := cascade_gaussian_encoder_mass_sum f hf
  have hSum : (∑ m, w m * H) = H := by rw [← Finset.sum_mul,hW,one_mul]
  change H ≤ hY
  rw [← hSum]
  apply Finset.sum_le_sum
  intro m _
  have hA : MeasurableSet (A m) := hf (measurableSet_singleton m)
  by_cases hz : volume (A m) = 0
  · have hμ : gaussianBlock n 1 ≪ (volume : Measure (Block n)) := by
      rw [gaussianBlock_eq_density n zero_lt_one]
      exact withDensity_absolutelyContinuous _ _
    simp [w,hμ hz]
  · exact mul_le_mul_of_nonneg_left (cascade_gaussian_elementary_cell_entropy hA hz hv)
      ENNReal.toReal_nonneg

end InfoTheory.PaperProofs.CascadeRateDistortion
