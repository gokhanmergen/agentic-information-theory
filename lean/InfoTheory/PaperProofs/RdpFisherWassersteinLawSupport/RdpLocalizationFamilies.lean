import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.RdpLocalizationRdpField

/-!
# Optimal maps for arbitrary feasible localization families
-/

open Filter MeasureTheory InformationTheory
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ
private abbrev Joint (d : ℕ) := Coordinates d × Coordinates d

/-- The normalized optimal map exists for an arbitrary family of
actual joint laws, with assumptions only on the right-hand tail on
which the asymptotic localization claims are stated. -/
theorem near_optimal_reconstruction_map_family
    (hd : 0 < d) [Nonempty (Fin d)] (hF : FriedrichsApproximationL2 (Fin d))
    (hOT : AGSQuadraticOptimalMap d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (hloc : ∀ K : Set (Coordinates d), IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ x ∂volume, x ∈ K → A.u x ^ 2 ≤ B)
    (π : ℝ → Measure (Joint d)) {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hBudget : ∀ᶠ D : ℝ in 𝓝[>] 0,
      IsProbabilityMeasure (π D) ∧ (π D).map Prod.fst = ξ ∧
      Integrable (fun z => squaredError z.1 z.2) (π D) ∧
      (∫ z, squaredError z.1 z.2 ∂(π D)) ≤ D ∧
      klDiv ((π D).map (fun z => (z.2,z.1))) (((π D).map Prod.snd).prod ξ) ≠ ⊤)
    (hWBudget : ∀ ε > 0, ∀ᶠ D : ℝ in 𝓝[>] 0,
      (squaredWassersteinCost ξ ((π D).map Prod.snd)).toReal / D^2 ≤
        α^2 * (posteriorFisherEnergy ξ A.score / (4*(d : ℝ)^2)) + ε)
    (hGap : Tendsto (fun D => reconstructionInformationGap (π D) Prod.fst Prod.snd D / D)
      (𝓝[>] 0) (𝓝 (posteriorFisherEnergy ξ A.score / (8 * (d : ℝ)) * (1-α)^2))) :
    ∃ U : ℝ → Coordinates d → Coordinates d, (∀ D, Measurable (U D)) ∧
      ∃ hU₂ : ∀ D i, MemLp (fun x => U D x i) 2 ξ,
        (∀ᶠ D : ℝ in 𝓝[>] 0, IsQuadraticOptimalPlan ξ ((π D).map Prod.snd)
          (ξ.map (fun x => (x,U D x)))) ∧
        Tendsto (fun D => transportDisplacementLp ξ D (U D) A.second_moment (hU₂ D))
          (𝓝[>] 0) (𝓝 (reconstructionBudgetDisplacement ξ A α)) := by
  classical
  let good (D : ℝ) : Prop := IsProbabilityMeasure (π D) ∧ (π D).map Prod.fst = ξ ∧
    Integrable (fun z => squaredError z.1 z.2) (π D)
  let ρ (D : ℝ) := if good D then π D else ξ.prod ξ
  have hEq : ∀ᶠ D in 𝓝[>] (0 : ℝ), ρ D = π D := hBudget.mono fun _ h =>
    if_pos ⟨h.1,h.2.1,h.2.2.1⟩
  haveI (D : ℝ) : IsProbabilityMeasure (ρ D) := by
    by_cases h : good D
    · rw [show ρ D = π D from if_pos h]
      exact h.1
    · rw [show ρ D = ξ.prod ξ from if_neg h]
      infer_instance
  have hsrc (D : ℝ) : (ρ D).map Prod.fst = ξ := by
    by_cases h : good D
    · rw [show ρ D = π D from if_pos h]
      exact h.2.1
    · simp [ρ,h,Measure.map_fst_prod]
  have hx (D : ℝ) (i : Fin d) : MemLp (fun z : Joint d => z.1 i) 2 (ρ D) :=
    (A.second_moment i).comp_measurePreserving ⟨measurable_fst,hsrc D⟩
  have hy (D : ℝ) (i : Fin d) : MemLp (fun z : Joint d => z.2 i) 2 (ρ D) := by
    by_cases h : good D
    · have he : Integrable (fun z => squaredError z.1 z.2) (ρ D) := by
        rw [show ρ D = π D from if_pos h]
        exact h.2.2
      exact reconstruction_memLp_of_finite_distortion (ρ D) Prod.fst Prod.snd measurable_fst
        measurable_snd (hx D) he i
    · rw [show ρ D = ξ.prod ξ from if_neg h]
      exact (A.second_moment i).comp_measurePreserving measurePreserving_snd
  have hyν (D : ℝ) (i : Fin d) : MemLp (fun y : Coordinates d => y i) 2 ((ρ D).map Prod.snd) :=
    (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
      measurable_snd.aemeasurable).mpr (hy D i)
  haveI (D : ℝ) : IsProbabilityMeasure ((ρ D).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  choose U hU hOpt _ using fun D => hOT ξ ((ρ D).map Prod.snd) A.ac A.second_moment (hyν D)
  have hU₂ (D : ℝ) (i : Fin d) : MemLp (fun x => U D x i) 2 ξ :=
    (hyν D i).comp_measurePreserving ⟨hU D,quadraticOptimalPlan_map_targets (hU D) (hOpt D)⟩
  refine ⟨U,hU,hU₂,?_,?_⟩
  · exact hEq.mono fun D he => he ▸ hOpt D
  · have hB : ∀ᶠ D : ℝ in 𝓝[>] 0,
        Integrable (fun z => squaredError z.1 z.2) (ρ D) ∧
        (∫ z, squaredError z.1 z.2 ∂(ρ D)) ≤ D ∧
        klDiv ((ρ D).map (fun z => (z.2,z.1))) (((ρ D).map Prod.snd).prod ξ) ≠ ⊤ := by
      filter_upwards [hEq,hBudget] with D he h
      rw [he]
      exact h.2.2
    have hW (ε : ℝ) (hε : 0 < ε) : ∀ᶠ D : ℝ in 𝓝[>] 0,
        (squaredWassersteinCost ξ ((ρ D).map Prod.snd)).toReal / D^2 ≤
          α^2 * (posteriorFisherEnergy ξ A.score / (4*(d : ℝ)^2)) + ε := by
      filter_upwards [hEq,hWBudget ε hε] with D he h
      simpa only [he] using h
    have hg : Tendsto (fun D => reconstructionInformationGap (ρ D) Prod.fst Prod.snd D / D)
        (𝓝[>] 0) (𝓝 (posteriorFisherEnergy ξ A.score / (8 * (d : ℝ)) * (1-α)^2)) :=
      hGap.congr' (hEq.mono fun D he => by
        change reconstructionInformationGap (π D) Prod.fst Prod.snd D / D =
          reconstructionInformationGap (ρ D) Prod.fst Prod.snd D / D
        rw [he])
    exact constrained_reproduction_displacement_limit hd hF ξ A hloc ρ hsrc hy hα hα₁
      hB hW hg U hU hOpt

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
