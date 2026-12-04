import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianWitnessMeasures

/-!
# The Gaussian witness is the conditional mean

The independent centered residual integrates to zero given the side
information and auxiliary under the witness's actual probability law.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The Gaussian vector itself has a finite first moment. -/
theorem cascade_gaussian_block_integrable_id (n : ℕ) (v : ℝ) :
    Integrable (fun x : Block n => x) (gaussianBlock n v) := by
  have h := (integrable_gaussianBlock_norm_sq n v).add (integrable_const (1 : ℝ))
  refine h.mono' measurable_id.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  change ‖x‖ ≤ ‖x‖ ^ 2 + 1
  nlinarith only [sq_nonneg (‖x‖ - (1/2 : ℝ))]

/-- Each centered Gaussian block has mean zero. -/
theorem cascade_gaussian_block_mean_zero (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    (∫ x, x ∂(gaussianBlock n v)) = 0 := by
  have hMap : (gaussianBlock n v).map (fun x : Block n => -x) = gaussianBlock n v := by
    simpa only [neg_one_smul, neg_one_sq, one_mul] using cascade_gaussian_block_scale n (-1) hv
  have hInt : (∫ x, x ∂(gaussianBlock n v)) = ∫ x, -x ∂(gaussianBlock n v) := by
    calc
      _ = ∫ x, x ∂((gaussianBlock n v).map (fun x : Block n => -x)) := congrArg (fun μ : Measure (Block n) => ∫ x, x ∂μ) hMap.symm
      _ = _ := integral_map measurable_neg.aemeasurable measurable_id.aestronglyMeasurable
  let m : Block n := ∫ x, x ∂(gaussianBlock n v)
  change m = 0
  have hneg : m = -m := by
    change m = ∫ x, (fun y : Block n => -y) x ∂(gaussianBlock n v) at hInt
    change m = ∫ x, (-(fun y : Block n => y)) x ∂(gaussianBlock n v) at hInt
    exact hInt.trans (integral_neg' (fun y : Block n => y))
  have h0 : m+m = 0 := by nth_rw 1 [hneg]; exact neg_add_cancel _
  rw [← two_smul ℝ] at h0
  exact (smul_eq_zero.1 h0).resolve_left (by norm_num)

set_option maxHeartbeats 1200000 in
/-- The explicit witness reconstruction is almost surely the conditional
expectation given both available observations. -/
theorem cascade_gaussian_witness_conditional_mean (n : ℕ) {v D : ℝ}
    (hv : 0 < v) (hD₀ : 0 < D) (hD : D < v/(1+v)) :
    let s := v/(1+v)
    let w := D*s/(s-D)
    let a := (1+v)⁻¹
    let b := s/(s+w)
    let μ := ((gaussianBlock n 1).prod (gaussianBlock n v)).prod (gaussianBlock n w)
    let X := fun z : (Block n × Block n) × Block n => z.1.1
    let Y := fun z : (Block n × Block n) × Block n => z.1.1+z.1.2
    let U := fun z : (Block n × Block n) × Block n => z.1.1+z.2
    let T := fun z => a • Y z + b • (U z-a • Y z)
    let m := MeasurableSpace.comap (fun z => (U z,Y z)) inferInstance
    μ[X | m] =ᵐ[μ] T := by
  intro s w a b μ X Y U T
  dsimp only
  let B := Block n
  let Ω := (B × B) × B
  let E := fun z => X z-T z
  let O := fun z => (U z,Y z)
  have hY : Measurable Y := by unfold Y; fun_prop
  have hU : Measurable U := by unfold U; fun_prop
  have hX : Measurable X := measurable_fst.comp measurable_fst
  have hT : Measurable T := by unfold T; fun_prop
  have hE : Measurable E := hX.sub hT
  have hO : Measurable O := hU.prodMk hY
  obtain ⟨hEm,hTm,hInd⟩ := cascade_gaussian_witness_marginals n hv hD₀ hD
  have hEMap : μ.map E = gaussianBlock n D := hEm
  have hTMap : μ.map T = gaussianBlock n (1-D) := hTm
  have hEi : Integrable E μ := by
    have h := cascade_gaussian_block_integrable_id n D
    rw [← hEMap] at h
    exact h.comp_measurable hE
  have hTi : Integrable T μ := by
    have h := cascade_gaussian_block_integrable_id n (1-D)
    rw [← hTMap] at h
    exact h.comp_measurable hT
  have hEmean : (∫ z, E z ∂μ) = 0 := by
    have h := integral_map hE.aemeasurable
      (measurable_id.aestronglyMeasurable (μ := μ.map E))
    change (∫ x, x ∂μ.map E) = (∫ z, E z ∂μ) at h
    rw [hEMap, cascade_gaussian_block_mean_zero n hD₀.le] at h
    exact h.symm
  let m := MeasurableSpace.comap O (inferInstanceAs (MeasurableSpace (B × B)))
  have hlem : m ≤ Prod.instMeasurableSpace := hO.comap_le
  have hTadd : X = T + E := by
    funext z
    dsimp [E,Pi.add_apply]
    abel
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let mE := MeasurableSpace.comap E (inferInstanceAs (MeasurableSpace B))
  have hleE := hE.comap_le
  have hmE : @Measurable Ω B mE _ E := Measurable.of_comap_le le_rfl
  have hmT : @Measurable Ω B m _ T := by
    let L : B × B → B := fun z => a • z.2 + b • (z.1-a • z.2)
    have hL : Measurable L := by unfold L; fun_prop
    have hmO : @Measurable Ω (B × B) m _ O := Measurable.of_comap_le le_rfl
    change @Measurable Ω B m _ (L ∘ O)
    exact hL.comp hmO
  have hind := hInd
  change Indep mE m μ at hind
  have hEcond := condExp_indep_eq hleE hlem hmE.stronglyMeasurable hind
  rw [hEmean] at hEcond
  have hTcond := condExp_of_stronglyMeasurable hlem hmT.stronglyMeasurable hTi
  have hSum := condExp_add hTi hEi m
  rw [hTadd]
  calc
    _ =ᵐ[μ] μ[T | m] + μ[E | m] := hSum
    _ =ᵐ[μ] T := by
      filter_upwards [hEcond] with z hz
      rw [hTcond, Pi.add_apply, hz, add_zero]

end InfoTheory.PaperProofs.CascadeRateDistortion
