import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.RdpLocalizationPosteriorBudget
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.SobolevPosteriorDrift

/-!
# The near-optimal constrained reproduction field
-/

open Filter MeasureTheory InformationTheory
open scoped ContDiff Topology ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ
private abbrev Joint (d : ℕ) := Coordinates d × Coordinates d

/-- The Fisher-scale component of an arbitrary near-optimal
reproduction field after pulling it back through its optimal map. -/
def reconstructionBudgetDisplacement (ξ : Measure (Coordinates d))
    (A : ForwardSobolevSource ξ) (a : ℝ) : Lp (EuclideanSpace ℝ (Fin d)) 2 ξ :=
  a • normalizedScoreDisplacement ξ A.score A.score_memLp

set_option maxHeartbeats 1800000 in
/-- The two sharp cost budgets and the posterior test limit identify
the normalized optimal reproduction displacement strongly on the
common source. -/
theorem constrained_reproduction_displacement_limit
    (hd : 0 < d) [Nonempty (Fin d)] (hF : FriedrichsApproximationL2 (Fin d))
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (hloc : ∀ K : Set (Coordinates d), IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ x ∂volume, x ∈ K → A.u x ^ 2 ≤ B)
    (π : ℝ → Measure (Joint d)) [hprob : ∀ D, IsProbabilityMeasure (π D)]
    (hsrc : ∀ D, (π D).map Prod.fst = ξ)
    (hy : ∀ D i, MemLp (fun z : Joint d => z.2 i) 2 (π D))
    {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hBudget : ∀ᶠ D : ℝ in 𝓝[>] 0,
      Integrable (fun z => squaredError z.1 z.2) (π D) ∧
      (∫ z, squaredError z.1 z.2 ∂(π D)) ≤ D ∧
      klDiv ((π D).map (fun z => (z.2,z.1))) (((π D).map Prod.snd).prod ξ) ≠ ⊤)
    (hWBudget : ∀ ε > 0, ∀ᶠ D : ℝ in 𝓝[>] 0,
      (squaredWassersteinCost ξ ((π D).map Prod.snd)).toReal / D^2 ≤
        α^2 * (posteriorFisherEnergy ξ A.score / (4*(d : ℝ)^2)) + ε)
    (hGap : Tendsto (fun D => reconstructionInformationGap (π D) Prod.fst Prod.snd D / D)
      (𝓝[>] 0) (𝓝 (posteriorFisherEnergy ξ A.score / (8 * (d : ℝ)) * (1-α)^2)))
    (U : ℝ → Coordinates d → Coordinates d) (hU : ∀ D, Measurable (U D))
    (hOpt : ∀ D, IsQuadraticOptimalPlan ξ ((π D).map Prod.snd) (ξ.map (fun x => (x,U D x)))) :
    let hU₂ (D : ℝ) (i : Fin d) : MemLp (fun x => U D x i) 2 ξ :=
      ((memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
        measurable_snd.aemeasurable).mpr (hy D i)).comp_measurePreserving
        ⟨hU D,quadraticOptimalPlan_map_targets (hU D) (hOpt D)⟩
    Tendsto (fun D => transportDisplacementLp ξ D (U D) A.second_moment (hU₂ D))
      (𝓝[>] 0) (𝓝 (reconstructionBudgetDisplacement ξ A α)) := by
  let hoptMap (D : ℝ) : ξ.map (U D) = (π D).map Prod.snd :=
    quadraticOptimalPlan_map_targets (hU D) (hOpt D)
  let hU₂ (D : ℝ) (i : Fin d) : MemLp (fun x => U D x i) 2 ξ :=
    ((memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
      measurable_snd.aemeasurable).mpr (hy D i)).comp_measurePreserving ⟨hU D,hoptMap D⟩
  let s := A.score
  let J := posteriorFisherEnergy ξ s
  let w := normalizedScoreDisplacement ξ s A.score_memLp
  let a (D : ℝ) := transportDisplacementLp ξ D (U D) A.second_moment (hU₂ D)
  have hx (D : ℝ) (i : Fin d) : MemLp (fun z : Joint d => z.1 i) 2 (π D) :=
    (A.second_moment i).comp_measurePreserving ⟨measurable_fst,hsrc D⟩
  let M (D : ℝ) := reconstructionPosteriorMean (π D) Prod.fst Prod.snd
  choose m hm hM using fun D => reconstructionPosteriorMean_factors (π D) Prod.fst Prod.snd
  let V (D : ℝ) := m D ∘ U D
  have hV (D : ℝ) : Measurable (V D) := (hm D).comp (hU D)
  have hV₂ (D : ℝ) (i : Fin d) : MemLp (fun x => V D x i) 2 ξ := by
    have hMem : MemLp (fun y => m D y i) 2 ((π D).map Prod.snd) := by
      apply (memLp_map_measure_iff ((measurable_pi_apply i).comp (hm D)).aestronglyMeasurable
        measurable_snd.aemeasurable).mpr
      have hC : MemLp (fun z => M D z i) 2 (π D) := (hx D i).condExp (by norm_num)
      unfold M at hC
      rw [hM D] at hC
      exact hC
    exact hMem.comp_measurePreserving ⟨hU D,hoptMap D⟩
  let c (D : ℝ) := transportDisplacementLp ξ D (V D) A.second_moment (hV₂ D)
  let b (D : ℝ) := c D - a D
  have hbd (D : ℝ) := posterior_pullback_law_and_bias ξ (π D) (hU D) (hm D) (hoptMap D) (hM D)
  have hpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have hdn : 0 < (d : ℝ) := by exact_mod_cast hd
  have hJ : 0 ≤ J := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW : ‖w‖^2 = J / (4*(d : ℝ)^2) := by
    rw [show ‖w‖ = Real.sqrt J / (2*(d : ℝ)) from normalizedScoreDisplacement_norm _ _ _,
      div_pow, Real.sq_sqrt hJ]
    ring_nf
  have ha (ε : ℝ) (hε : 0 < ε) : ∀ᶠ D in 𝓝[>] (0 : ℝ), ‖a D‖ ≤ α * ‖w‖ + ε := by
    have hnon : 0 ≤ α * ‖w‖ := mul_nonneg hα (norm_nonneg _)
    have hδ : 0 < (α * ‖w‖ + ε)^2 - (α * ‖w‖)^2 := sub_pos.mpr
      (pow_lt_pow_left₀ (lt_add_of_pos_right _ hε) hnon (by decide : 2 ≠ 0))
    filter_upwards [hWBudget _ hδ] with D hf
    have he := quadraticOptimalPlan_integral (hU D) (hOpt D) A.second_moment
      (fun i => (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
        measurable_snd.aemeasurable).mpr (hy D i))
    rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg hnon hε.le),
      show ‖a D‖^2 = _ from transportDisplacementLp_norm_sq ξ D (U D) A.second_moment (hU₂ D),
      he]
    rw [← hW, ← mul_pow] at hf
    linarith only [hf]
  have hb (ε : ℝ) (hε : 0 < ε) : ∀ᶠ D in 𝓝[>] (0 : ℝ), ‖b D‖ ≤ (1-α)*‖w‖ + ε := by
    have h₁ : 0 ≤ (1-α)*‖w‖ := mul_nonneg (sub_nonneg.mpr hα₁) (norm_nonneg _)
    have ht : Tendsto (fun D => (2/(d : ℝ)) *
        (reconstructionInformationGap (π D) Prod.fst Prod.snd D / D)) (𝓝[>] 0)
        (𝓝 (((1-α)*‖w‖)^2)) := by
      convert hGap.const_mul (2/(d : ℝ)) using 2
      rw [mul_pow,hW]
      unfold J s
      field_simp
      <;> ring
    have hq : ((1-α)*‖w‖)^2 < ((1-α)*‖w‖+ε)^2 :=
      pow_lt_pow_left₀ (lt_add_of_pos_right _ hε) h₁ (by decide : 2 ≠ 0)
    have hn := (tendsto_order.1 ht).2 _ hq
    filter_upwards [hBudget,hpos,hn] with D hcost hD hsmall
    have hId := posterior_bias_normalized_le_information_gap hd ξ A (π D) (hsrc D) hD
      hcost.1 hcost.2.1 hcost.2.2
    rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg h₁ hε.le)]
    change ‖c D - a D‖^2 ≤ _
    rw [show ‖c D - a D‖^2 = _ from transportDisplacementLp_sub_norm_sq ξ D
      (V D) (U D) A.second_moment (hV₂ D) (hU₂ D)]
    change (∫ x, squaredError (m D (U D x)) (U D x) ∂ξ) / D^2 ≤ _
    rw [(hbd D).2]
    exact hId.trans hsmall.le
  have hNc (ε : ℝ) (hε : 0 < ε) : ∀ᶠ D in 𝓝[>] (0 : ℝ), ‖c D‖ ≤ ‖w‖+ε := by
    have hhalf : 0 < ε/2 := by positivity
    filter_upwards [ha (ε/2) hhalf,hb (ε/2) hhalf] with D hA hB
    calc
      _ = ‖a D+b D‖ := by simp [b, add_comm]
      _ ≤ ‖a D‖+‖b D‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [hA,hB]
  have hgap₀ : Tendsto (fun D => reconstructionInformationGap (π D) Prod.fst Prod.snd D)
      (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun D : ℝ => D) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := ht.mul hGap
    rw [zero_mul] at h
    refine h.congr' (hpos.mono fun D hD => ?_)
    field_simp
  have htest := (sobolev_posterior_drift hd hF A.u A.g A.root_memLp A.gradient_memLp A.weak_gradient
    hloc ξ A.density_eq A.finite_entropy π (fun _ => Prod.fst) (fun _ => Prod.snd)
    (fun _ => measurable_fst) (fun _ => measurable_snd) hx hsrc hBudget hgap₀).1
  have hTestV (φ : Coordinates d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) :
      Tendsto (fun D => ((∫ x, φ x ∂(ξ.map (V D))) - ∫ x, φ x ∂ξ) / D) (𝓝[>] 0)
        (𝓝 ((∫ x, ∑ i, s x i * posteriorTestGradient φ x i ∂ξ) / (2*(d : ℝ)))) := by
    have hI (i : Fin d) : Integrable (fun x => s x i * posteriorTestGradient φ x i) ξ :=
      (A.score_memLp i).integrable_mul (compactTestGradient_memLp ξ φ hφ hK i)
    rw [integral_finsetSum _ fun i _ => hI i]
    refine (htest φ hφ hK).congr' (Eventually.of_forall fun D => ?_)
    have h₂ : Measurable (M D) := by unfold M; rw [hM D]; exact (hm D).comp measurable_snd
    change ((∫ z, φ (M D z) ∂(π D)) - ∫ z, φ z.1 ∂(π D)) / D =
      ((∫ x, φ x ∂(ξ.map (m D ∘ U D))) - ∫ x, φ x ∂ξ) / D
    rw [(hbd D).1, ← hsrc D, integral_map h₂.aemeasurable hφ.continuous.aestronglyMeasurable,
      integral_map measurable_fst.aemeasurable hφ.continuous.aestronglyMeasurable]
  have hApprox (ε : ℝ) (hε : 0 < ε) : ∃ φ : Coordinates d → ℝ, ContDiff ℝ ∞ φ ∧
      HasCompactSupport φ ∧ (∫ x, squaredError (posteriorTestGradient φ x) (s x) ∂ξ) < ε := by
    let s' (x : Coordinates d) (i : Fin d) := 2*A.g x i / A.u x
    change ∃ φ : Coordinates d → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x, squaredError (posteriorTestGradient φ x) (s' x) ∂ξ) < ε
    letI : IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (A.u x^2))) :=
      A.density_eq ▸ inferInstance
    rw [A.density_eq]
    exact compact_score_gradient_approximation hF A.u A.g A.root_memLp A.gradient_memLp
      A.weak_gradient hloc ε hε
  have hC := transport_displacement_score_limit hd ξ s A.score_memLp hApprox A.second_moment
    V hV hV₂ hNc hTestV
  have hsum : Tendsto (fun D => a D+b D) (𝓝[>] 0) (𝓝 w) :=
    hC.congr' (Eventually.of_forall fun D => by simp [b,c])
  exact displacement_strong_limit_of_split a b w hα hα₁ hsum ha hb

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
