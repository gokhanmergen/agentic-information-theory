import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.RdpLocalizationFamilies
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.RdpLocalizationSmoothEndpoint

/-!
# The score and smooth/MMSE marginal targets of localization
-/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- Source displacement by the score at the paper's exact scale. -/
def scoreLocalizationMap (ξ : Measure (Coordinates d)) (A : ForwardSobolevSource ξ)
    (α D : ℝ) (x : Coordinates d) : Coordinates d := x + (α*D/(2*(d : ℝ))) • A.score x

theorem scoreLocalizationMap_aemeasurable (ξ : Measure (Coordinates d))
    (A : ForwardSobolevSource ξ) (α D : ℝ) : AEMeasurable (scoreLocalizationMap ξ A α D) ξ := by
  apply aemeasurable_pi_iff.mpr
  intro i
  change AEMeasurable (fun x : Coordinates d => x i + (α*D/(2*(d : ℝ)))*A.score x i) ξ
  exact (measurable_pi_apply i).aemeasurable.add ((A.score_memLp i).aemeasurable.const_mul _)

theorem scoreLocalizationMap_memLp (ξ : Measure (Coordinates d))
    (A : ForwardSobolevSource ξ) (α D : ℝ) (i : Fin d) :
    MemLp (fun x => scoreLocalizationMap ξ A α D x i) 2 ξ :=
  (A.second_moment i).add ((A.score_memLp i).const_mul _)

theorem scoreLocalizationMap_displacement (ξ : Measure (Coordinates d))
    (A : ForwardSobolevSource ξ) (α : ℝ) {D : ℝ} (hD : 0 < D) :
    transportDisplacementLp ξ D (scoreLocalizationMap ξ A α D) A.second_moment
      (scoreLocalizationMap_memLp ξ A α D) = reconstructionBudgetDisplacement ξ A α := by
  unfold transportDisplacementLp reconstructionBudgetDisplacement normalizedScoreDisplacement
  rw [smul_smul, coordinateDisplacementLp_smul]
  congr 1
  ext x i
  simp only [scoreLocalizationMap,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    add_sub_cancel_left]
  field_simp [hD.ne']

theorem scoreLocalizationMap_displacement_limit (ξ : Measure (Coordinates d))
    (A : ForwardSobolevSource ξ) (α : ℝ) :
    Tendsto (fun D => transportDisplacementLp ξ D (scoreLocalizationMap ξ A α D) A.second_moment
      (scoreLocalizationMap_memLp ξ A α D)) (𝓝[>] 0)
      (𝓝 (reconstructionBudgetDisplacement ξ A α)) := by
  have hpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  exact tendsto_const_nhds.congr' (hpos.mono fun _ hD => (scoreLocalizationMap_displacement ξ A α hD).symm)

theorem sourceProjectionInterpolation_measurable (a : ℝ) {T : Coordinates d → Coordinates d}
    (hT : Measurable T) : Measurable (sourceProjectionInterpolation a T) := by
  unfold sourceProjectionInterpolation
  exact (measurable_id.const_smul (1-a)).add (hT.const_smul a)

theorem sourceProjectionInterpolation_score_limit (ξ : Measure (Coordinates d))
    (A : ForwardSobolevSource ξ) (T : ℝ → Coordinates d → Coordinates d)
    (hT : ∀ D i, MemLp (fun x => T D x i) 2 ξ)
    (hLim : Tendsto (fun D => transportDisplacementLp ξ D (T D) A.second_moment (hT D))
      (𝓝[>] 0) (𝓝 (normalizedScoreDisplacement ξ A.score A.score_memLp))) (α : ℝ) :
    Tendsto (fun D => transportDisplacementLp ξ D (sourceProjectionInterpolation α (T D))
      A.second_moment (sourceProjectionInterpolation_memLp ξ α (T D) A.second_moment (hT D)))
      (𝓝[>] 0) (𝓝 (reconstructionBudgetDisplacement ξ A α)) := by
  exact (hLim.const_smul α).congr fun D =>
    (sourceProjectionInterpolation_displacement ξ D α (T D) A.second_moment (hT D)).symm

/-- Pulling the smooth MMSE interpolation back through the source-to-noise
map leaves the stated interpolating marginal unchanged. -/
theorem smooth_interpolation_law_eq_source_map (hd : 0 < d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (S T : ℝ → Coordinates d → Coordinates d)
    (hS : ∀ t > 0, Measurable (S t)) (hT : ∀ t > 0, Measurable (T t))
    (hSmap : ∀ t > 0, ξ.map (S t) = forwardGaussianLaw ξ t)
    (hInv : ∀ t > 0, (fun x => T t (S t x)) =ᵐ[ξ] id)
    (α : ℝ) {D : ℝ} (hD : 0 < D) :
    ξ.map (sourceProjectionInterpolation α (smoothPosteriorOnSource ξ S D)) =
      (forwardGaussianLaw ξ (D/(d : ℝ))).map
        (fun y => (1-α) • T (D/(d : ℝ)) y + α • forwardGaussianPosteriorMap ξ (D/(d : ℝ)) y) := by
  let t := D/(d : ℝ)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have ht : 0 < t := div_pos hD hd'
  let W (y : Coordinates d) := (1-α) • T t y + α • forwardGaussianPosteriorMap ξ t y
  have hW : Measurable W := ((hT t ht).const_smul (1-α)).add
    ((forwardGaussianPosteriorMap_measurable ξ A.second_moment ht).const_smul α)
  change _ = (forwardGaussianLaw ξ t).map W
  rw [← hSmap t ht, Measure.map_map hW (hS t ht)]
  apply Measure.map_congr
  filter_upwards [hInv t ht] with x hx
  simp only [Function.comp_apply,sourceProjectionInterpolation,smoothPosteriorOnSource,if_pos hD,W,t]
  rw [show T (D/(d : ℝ)) (S (D/(d : ℝ)) x) = x from hx]

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
