import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianWitness

/-!
# The finite-time Gaussian upper bound on the unconstrained rate gap

After exact posterior reconstruction, the distortion and information
are evaluated at the actual forward law. The logarithmic comparison
retains the Fisher coefficient with the variance in the paper.
-/

open MeasureTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- The forward Gaussian witness bounds the unconstrained rate at any
budget covering its actual MMSE distortion. -/
theorem forwardGaussianSLB_at_budget (hd : 0 < d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hac : ξ ≪ volume) (hent : Integrable (llr ξ volume) ξ)
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) {t : ℝ} (ht : 0 < t)
    {D : ℝ} (hD : 0 < D) (hbudget : forwardGaussianMMSE ξ t ≤ D) :
    0 ≤ unconstrainedRateGap ξ D ∧
      unconstrainedRateGap ξ D ≤ forwardGaussianEntropy ξ t -
        entropyRelativeTo ξ volume + ((d : ℝ) / 2) * (D / ((d : ℝ) * t) - 1) := by
  let μ := forwardGaussianJoint ξ t
  let M := forwardGaussianPosteriorMap ξ t
  let π := forwardGaussianWitness ξ t M
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hM : Measurable M := forwardGaussianPosteriorMap_measurable ξ hξ ht
  have hM₂ := forwardGaussianPosteriorMap_memLp ξ hξ ht
  haveI : IsProbabilityMeasure π := by
    unfold π forwardGaussianWitness
    exact (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMap hM).aemeasurable).mpr inferInstance
  have hπf : π.map Prod.fst = ξ := forwardGaussianWitness_fst ξ t hM
  have hπs : π.map Prod.snd = (forwardGaussianLaw ξ t).map M := forwardGaussianWitness_snd ξ t hM
  have hdx : (∫ p, squaredError p.1 p.2 ∂π) = forwardGaussianMMSE ξ t := by
    unfold π
    rw [forwardGaussianWitness_distortion ξ hξ t hM hM₂]
    have hz : (fun p : Coordinates d × Coordinates d =>
        squaredError (reconstructionPosteriorMean μ Prod.fst Prod.snd p) (M p.2)) =ᵐ[μ] 0 := by
      filter_upwards [forwardGaussianPosterior_ae_tweedie ξ hξ ht] with p hp
      change squaredError _ (M p.2) = 0
      rw [show reconstructionPosteriorMean μ Prod.fst Prod.snd p = M p.2 from hp]
      simp [squaredError]
    rw [integral_congr_ae hz]
    simp only [Pi.zero_apply, integral_zero, add_zero]
  have hπ₁ (i : Fin d) : MemLp (fun p : Coordinates d × Coordinates d => p.1 i) 2 π := by
    have hp : MeasurePreserving Prod.fst π ξ := ⟨measurable_fst, hπf⟩
    exact (hξ i).comp_measurePreserving hp
  have hπ₂ (i : Fin d) : MemLp (fun p : Coordinates d × Coordinates d => p.2 i) 2 π := by
    have hh : MemLp (fun y : Coordinates d => y i) 2 (π.map Prod.snd) := by
      rw [hπs]
      exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hM.aemeasurable).mpr (hM₂ i)
    exact hh.comp_of_map measurable_snd.aemeasurable
  have hπI : Integrable (fun p : Coordinates d × Coordinates d => squaredError p.1 p.2) π :=
    integrable_finsetSum _ fun i _ => ((hπ₁ i).sub (hπ₂ i)).integrable_sq
  have hinfo := forwardGaussianWitness_information_le ξ t hM
  obtain ⟨hfin, hinfo_eq⟩ := forwardGaussianInformation_eq ξ hξ ht
  have hπfin : klDiv (π.map (fun p => (p.2, p.1))) ((π.map Prod.snd).prod ξ) ≠ ⊤ :=
    (lt_of_le_of_lt hinfo (lt_top_iff_ne_top.mpr hfin)).ne
  have hP : π ∈ feasiblePerceptualJointLaws ξ D D := by
    rw [feasiblePerceptualJointLaws_at_distortion_budget]
    exact ⟨inferInstance, hπf, hπI, hdx.le.trans hbudget, hπfin⟩
  let A := (fun p => reconstructionInformationGap p Prod.fst Prod.snd D) ''
    feasiblePerceptualJointLaws ξ D D
  have hA : ∀ r ∈ A, 0 ≤ r := by
    rintro _ ⟨p, hp, rfl⟩
    exact feasible_gap_nonneg hd ξ hξ hac hent hD hp
  have hπmem : reconstructionInformationGap π Prod.fst Prod.snd D ∈ A := ⟨π, hP, rfl⟩
  change 0 ≤ sInf A ∧ sInf A ≤ _
  refine ⟨le_csInf ⟨_, hπmem⟩ hA, (csInf_le ⟨0, hA⟩ hπmem).trans ?_⟩
  have hbd := ENNReal.toReal_mono hfin hinfo
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlog :
      Real.log (2 * Real.pi * Real.exp 1 * D / (d : ℝ)) -
        Real.log (2 * Real.pi * Real.exp 1 * t) =
          Real.log (D / ((d : ℝ) * t)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have hlog' := Real.log_le_sub_one_of_pos (div_pos hD (mul_pos hd' ht))
  have hmul := mul_le_mul_of_nonneg_left hlog' (by positivity : 0 ≤ (d : ℝ) / 2)
  unfold reconstructionInformationGap
  rw [hπf]
  rw [hinfo_eq] at hbd
  have hlog'' := congrArg (fun x : ℝ => (d : ℝ) / 2 * x) hlog
  change (d : ℝ) / 2 * (_ - _) = (d : ℝ) / 2 * _ at hlog''
  linarith only [hbd, hlog'', hmul]

/-- The Gaussian witness gap at its exact MMSE distortion. -/
theorem forwardGaussianSLB_entropy_upper (hd : 0 < d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hac : ξ ≪ volume) (hent : Integrable (llr ξ volume) ξ)
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) {t : ℝ} (ht : 0 < t) :
    let D := forwardGaussianMMSE ξ t
    0 ≤ unconstrainedRateGap ξ D ∧
      unconstrainedRateGap ξ D ≤ forwardGaussianEntropy ξ t -
        entropyRelativeTo ξ volume - t * forwardGaussianFisher ξ t / 2 := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hD := forwardGaussianMMSE_pos ξ hac hξ ht
  obtain ⟨hl, h⟩ := forwardGaussianSLB_at_budget hd ξ hac hent hξ ht hD le_rfl
  refine ⟨hl, h.trans_eq ?_⟩
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [forwardGaussianMMSE_eq ξ hξ ht]
  field_simp
  ring

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
