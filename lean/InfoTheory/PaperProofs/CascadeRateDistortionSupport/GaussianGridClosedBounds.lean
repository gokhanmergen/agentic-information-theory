import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianGridDistortionBounds
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianTailFormula

/-!
# Closed scalar bounds for the Gaussian grid witness

The scalar definitions coincide with the bound expressions in the
manuscript and the certified arithmetic checks.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open InfoTheory.Bridge InfoTheory.Problems.CascadeRateDistortionSideInfo
open scoped NNReal Topology

namespace InfoTheory.PaperProofs.CascadeRateDistortion

noncomputable def cascadeGridRateArgument₁ (Δ L : ℝ) : ℝ :=
  let E := cascadeGridErrorUpper Δ L
  1 + 2*(1/Real.sqrt 2+E.1+(1/2 : ℝ)*E.2.1)^2

noncomputable def cascadeGridRateUpper₂ (Δ L : ℝ) : ℝ :=
  let E := cascadeGridErrorUpper Δ L
  (1/2 : ℝ)*log2 (1+8*(Real.sqrt (5/8)+(1/2 : ℝ)*E.1+(1/4 : ℝ)*E.2.1)^2)

noncomputable def cascadeGridContinuousDistortionUpper (Δ L : ℝ) : ℝ :=
  let E := cascadeGridErrorUpper Δ L
  ((1/2 : ℝ)+(3/2 : ℝ)*E.1+(1/4 : ℝ)*E.2.1+E.2.2)^2

noncomputable def cascadeGridVarianceLower (Δ L : ℝ) : ℝ :=
  1/(2*cascadeGridRateArgument₁ Δ L)

noncomputable def cascadeGridVarianceSlack (Δ L : ℝ) : ℝ :=
  cascadeGridContinuousDistortionUpper Δ L-cascadeGridVarianceLower Δ L

noncomputable def cascadeGridElementaryRateLower (Δ L γ : ℝ) : ℝ :=
  let V := cascadeGridVarianceLower Δ L
  (1/2 : ℝ)*log2 (V^2/(cascadeGridVarianceSlack Δ L+γ))

noncomputable def cascadeGridSharpRateLower (Δ L γ : ℝ) : ℝ :=
  let A := cascadeGridRateArgument₁ Δ L
  let V := cascadeGridVarianceLower Δ L
  (1/2 : ℝ)*log2 ((1+1/A)*V^2/(cascadeGridVarianceSlack Δ L+γ))

/-- Exact first-rate upper bound and limiting upper bounds of the second
rate and squared reconstruction error. -/
theorem cascade_gaussian_grid_witness_closed_bounds {Δ : ℝ} (hΔ : 0 < Δ)
    (M : ℕ) (δ : ℝ) (K : ℕ) :
    let L := (M : ℝ)*Δ
    let E := cascadeGridErrorUpper Δ L
    let Q := jointPrior (cascadeGaussianGridSource Δ M) (cascadeGaussianGridLimitKernel Δ M)
    let a := cascadeGridValue Δ M
    (cascadeGaussianGridWitnessPoint Δ M δ K).1.1 ≤
      (1/2 : ℝ)*log2 (cascadeGridRateArgument₁ Δ L) ∧
    mutualInfo Q ≤ cascadeGridRateUpper₂ Δ L ∧
    (∑ z, Q.pmf z * (a z.1.1-a z.2)^2) ≤
      ((1/2 : ℝ)+(1/2 : ℝ)*E.1+(1/4 : ℝ)*E.2.1+E.2.2)^2 := by
  intro L E Q a
  obtain ⟨h₁,h₂,hD⟩ := cascade_gaussian_grid_moment_bounds hΔ M
  exact ⟨cascade_gaussian_grid_first_rate Δ M δ K (sq_nonneg _) h₁,
    cascade_gaussian_grid_limiting_second_rate Δ M (sq_nonneg _) h₂,hD⟩

/-- The numerical variance floor is a lower bound at every allowed
finite witness first-hop rate. -/
theorem cascade_gaussian_grid_variance_lower {Δ : ℝ} (hΔ : 0 < Δ)
    (M : ℕ) (δ : ℝ) (K : ℕ) :
    let L := (M : ℝ)*Δ
    let W := cascadeGaussianGridWitnessPoint Δ M δ K
    let v₀ := (1/2 : ℝ)*(2 : ℝ)^(-2*W.1.1)
    0 < cascadeGridVarianceLower Δ L ∧ cascadeGridVarianceLower Δ L ≤ v₀ := by
  intro L W v₀
  let A := cascadeGridRateArgument₁ Δ L
  have hA : 0 < A := by
    unfold A cascadeGridRateArgument₁
    positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : W.1.1 ≤ (1/2 : ℝ)*log2 A :=
    (cascade_gaussian_grid_witness_closed_bounds hΔ M δ K).1
  have hRate : 2*W.1.1*Real.log 2 ≤ Real.log A := by
    unfold log2 at hu
    rw [← mul_div_assoc,le_div_iff₀ hlog] at hu
    linarith only [hu]
  have hr : (1/A : ℝ) ≤ (2 : ℝ)^(-2*W.1.1) := by
    rw [one_div,← Real.exp_log hA,← Real.exp_neg,Real.rpow_def_of_pos (by norm_num : 0 < (2:ℝ))]
    apply Real.exp_le_exp.2
    linarith only [hRate]
  refine ⟨by unfold cascadeGridVarianceLower; positivity,?_⟩
  change 1/(2*A) ≤ _
  rw [show (1:ℝ)/(2*A) = (1/2)*(1/A) by ring]
  exact mul_le_mul_of_nonneg_left hr (by norm_num)

end InfoTheory.PaperProofs.CascadeRateDistortion
