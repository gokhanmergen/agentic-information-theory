import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.RdpLocalizationScore

/-!
# Interpolating localization maps on the source
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- The linear interpolation from the identity to a source-based map. -/
def sourceProjectionInterpolation (a : ℝ) (T : Coordinates d → Coordinates d)
    (x : Coordinates d) : Coordinates d :=
  (1-a) • x + a • T x

theorem sourceProjectionInterpolation_memLp (ξ : Measure (Coordinates d))
    (a : ℝ) (T : Coordinates d → Coordinates d)
    (hx : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    (hT : ∀ i, MemLp (fun x => T x i) 2 ξ) (i : Fin d) :
    MemLp (fun x => sourceProjectionInterpolation a T x i) 2 ξ :=
  ((hx i).const_mul (1-a)).add ((hT i).const_mul a)

theorem sourceProjectionInterpolation_displacement
    (ξ : Measure (Coordinates d)) (D a : ℝ) (T : Coordinates d → Coordinates d)
    (hx : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    (hT : ∀ i, MemLp (fun x => T x i) 2 ξ) :
    transportDisplacementLp ξ D (sourceProjectionInterpolation a T) hx
      (sourceProjectionInterpolation_memLp ξ a T hx hT) =
      a • transportDisplacementLp ξ D T hx hT := by
  have he : (fun x => D⁻¹ • (sourceProjectionInterpolation a T x-x)) =
      fun x => a • (D⁻¹ • (T x-x)) := by
    ext x i
    simp only [sourceProjectionInterpolation, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  unfold transportDisplacementLp
  rw [coordinateDisplacementLp_smul]
  congr 1

/-- The optimal map to a given marginal has the smallest normalized
displacement energy among the source-based maps to that marginal. -/
theorem optimal_displacement_norm_le_source_map
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (D : ℝ)
    (T U : Coordinates d → Coordinates d)
    (hT : AEMeasurable T ξ) (hU : Measurable U)
    (hx : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    (hT₂ : ∀ i, MemLp (fun x => T x i) 2 ξ) (hU₂ : ∀ i, MemLp (fun x => U x i) 2 ξ)
    (hOpt : IsQuadraticOptimalPlan ξ (ξ.map T) (ξ.map (fun x => (x,U x)))) :
    ‖transportDisplacementLp ξ D U hx hU₂‖ ≤ ‖transportDisplacementLp ξ D T hx hT₂‖ := by
  have hC := squared_cost_le_common_source ξ (aemeasurable_id (μ := ξ)) hT hx hT₂
  rw [Measure.map_id] at hC
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hC
  have hNon : 0 ≤ ∫ x : Coordinates d, squaredError (id x) (T x) ∂ξ :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [ENNReal.toReal_ofReal hNon] at he
  have hmap := quadraticOptimalPlan_map_targets hU hOpt
  have hμT (i : Fin d) : MemLp (fun y : Coordinates d => y i) 2 (ξ.map T) :=
    (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hT).mpr (hT₂ i)
  have hEU := quadraticOptimalPlan_integral hU hOpt hx hμT
  have hsym : ∀ x : Coordinates d, squaredError x (T x) = squaredError (T x) x := by
    intro x
    unfold squaredError
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [id_eq,hsym] at he
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), transportDisplacementLp_norm_sq,
    transportDisplacementLp_norm_sq, hEU]
  exact div_le_div_of_nonneg_right he (sq_nonneg D)

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
