import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianPaperStatements

/-!
# The actual Gaussian witness for the constrained rate infimum

The rate estimate uses the Gaussian joint law and finite-information
data processing. Distortion and perception are checked before the
infimum is taken.
-/

open MeasureTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

theorem forwardGaussianWitness_mem_feasible
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) {t : ℝ} (ht : 0 < t)
    {m : Coordinates d → Coordinates d} (hm : Measurable m)
    (hm₂ : ∀ i, MemLp (fun y => m y i) 2 (forwardGaussianLaw ξ t)) {D P : ℝ}
    (hD : (∫ z, squaredError z.1 z.2 ∂forwardGaussianWitness ξ t m) ≤ D)
    (hP : squaredWassersteinCost ξ ((forwardGaussianWitness ξ t m).map Prod.snd) ≤ ENNReal.ofReal P) :
    forwardGaussianWitness ξ t m ∈ feasiblePerceptualJointLaws ξ D P := by
  let π := forwardGaussianWitness ξ t m
  have hm' : Measurable (Prod.map (id : Coordinates d → Coordinates d) m) := measurable_id.prodMap hm
  have hpr : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hm'.aemeasurable).mpr inferInstance
  have hf := forwardGaussianWitness_fst ξ t hm
  have hs := forwardGaussianWitness_snd ξ t hm
  have hπ₁ (i : Fin d) : MemLp (fun x => x.1 i) 2 π :=
    (hξ i).comp_measurePreserving ⟨measurable_fst, hf⟩
  have hπ₂ (i : Fin d) : MemLp (fun x => x.2 i) 2 π := by
    have htarget : MemLp (fun y : Coordinates d => y i) 2 (π.map Prod.snd) := by
      rw [hs]
      exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hm.aemeasurable).mpr (hm₂ i)
    exact htarget.comp_of_map measurable_snd.aemeasurable
  have hi : Integrable (fun x => squaredError x.1 x.2) π :=
    integrable_finsetSum _ fun i _ => ((hπ₁ i).sub (hπ₂ i)).integrable_sq
  have hfin :=
    ((forwardGaussianWitness_information_le ξ t hm).trans_lt
      (lt_top_iff_ne_top.mpr (forwardGaussianInformation_eq ξ hξ ht).1)).ne
  exact ⟨hpr, hf, hi, hD, hfin, hP⟩

theorem forwardGaussianPerceptualRateGap_le (hd : 0 < d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    {t : ℝ} (ht : 0 < t) {D P : ℝ} (hD : 0 < D)
    {m : Coordinates d → Coordinates d} (hm : Measurable m)
    (hw : forwardGaussianWitness ξ t m ∈ feasiblePerceptualJointLaws ξ D P) :
    0 ≤ perceptualRateGap ξ D P ∧
      perceptualRateGap ξ D P ≤ forwardGaussianEntropy ξ t - entropyRelativeTo ξ volume +
        ((d : ℝ) / 2) * (D / ((d : ℝ) * t) - 1) := by
  let π := forwardGaussianWitness ξ t m
  let E := (fun q => reconstructionInformationGap q Prod.fst Prod.snd D) '' feasiblePerceptualJointLaws ξ D P
  have hE : ∀ r ∈ E, 0 ≤ r := by
    rintro _ ⟨q, hq, rfl⟩
    exact feasible_gap_nonneg hd ξ A.second_moment A.ac A.finite_entropy hD hq
  have hπE : reconstructionInformationGap π Prod.fst Prod.snd D ∈ E := ⟨π, hw, rfl⟩
  change 0 ≤ sInf E ∧ sInf E ≤ _
  refine ⟨le_csInf ⟨_, hπE⟩ hE, (csInf_le ⟨0, hE⟩ hπE).trans ?_⟩
  obtain ⟨hfin, he⟩ := forwardGaussianInformation_eq ξ A.second_moment ht
  have hI := ENNReal.toReal_mono hfin (forwardGaussianWitness_information_le ξ t hm)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlog : Real.log (2 * Real.pi * Real.exp 1 * D / (d : ℝ)) -
        Real.log (2 * Real.pi * Real.exp 1 * t) =
      Real.log (D / ((d : ℝ) * t)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  have hlog' := Real.log_le_sub_one_of_pos (div_pos hD (mul_pos hd' ht))
  have hmul := mul_le_mul_of_nonneg_left hlog' (by positivity : 0 ≤ (d : ℝ)/2)
  have hlog'' := congrArg (fun x : ℝ => (d : ℝ)/2 * x) hlog
  change (d : ℝ)/2 * (_ - _) = (d : ℝ)/2 * _ at hlog''
  rw [he] at hI
  unfold reconstructionInformationGap
  rw [forwardGaussianWitness_fst ξ t hm]
  linarith only [hI, hlog'', hmul]

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
