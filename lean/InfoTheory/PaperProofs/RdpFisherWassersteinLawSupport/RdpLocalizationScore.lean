import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.RdpLocalizationCoupling

/-!
# Strong identification of the optimal normalized displacement
-/

open Filter MeasureTheory
open scoped InnerProductSpace ContDiff Topology ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- The score vector divided by twice the source dimension. -/
def normalizedScoreDisplacement (ξ : Measure (Coordinates d))
    (s : Coordinates d → Coordinates d) (hs : ∀ i, MemLp (fun x => s x i) 2 ξ) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 ξ :=
  ((2*(d : ℝ))⁻¹ : ℝ) • coordinateDisplacementLp s hs

theorem normalizedScoreDisplacement_norm (ξ : Measure (Coordinates d))
    (s : Coordinates d → Coordinates d) (hs : ∀ i, MemLp (fun x => s x i) 2 ξ) :
    ‖normalizedScoreDisplacement ξ s hs‖ =
      Real.sqrt (posteriorFisherEnergy ξ s) / (2 * (d : ℝ)) := by
  unfold normalizedScoreDisplacement
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
  rw [← Real.sqrt_sq (norm_nonneg (coordinateDisplacementLp s hs)),
    coordinateDisplacementLp_norm_sq]
  rfl

/-- Transfer the compact-test limit for a marginal law to its actual
map displacement. The upper norm budget and compact-gradient
approximation then yield strong convergence. -/
theorem transport_displacement_score_limit (hd : 0 < d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (s : Coordinates d → Coordinates d) (hs : ∀ i, MemLp (fun x => s x i) 2 ξ)
    (hApprox : ∀ ε > 0, ∃ φ : Coordinates d → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x, squaredError (posteriorTestGradient φ x) (s x) ∂ξ) < ε)
    (hx : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    (T : ℝ → Coordinates d → Coordinates d) (hTm : ∀ D, Measurable (T D))
    (hT : ∀ D i, MemLp (fun x => T D x i) 2 ξ)
    (hNorm : ∀ ε > 0, ∀ᶠ D : ℝ in 𝓝[>] 0,
      ‖transportDisplacementLp ξ D (T D) hx (hT D)‖ ≤ ‖normalizedScoreDisplacement ξ s hs‖ + ε)
    (hTest : ∀ φ : Coordinates d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun D => ((∫ x, φ x ∂(ξ.map (T D))) - ∫ x, φ x ∂ξ) / D) (𝓝[>] 0)
        (𝓝 ((∫ x, ∑ i, s x i * posteriorTestGradient φ x i ∂ξ) / (2*(d : ℝ))))) :
    Tendsto (fun D => transportDisplacementLp ξ D (T D) hx (hT D)) (𝓝[>] 0)
      (𝓝 (normalizedScoreDisplacement ξ s hs)) := by
  let w := normalizedScoreDisplacement ξ s hs
  let v (D : ℝ) := transportDisplacementLp ξ D (T D) hx (hT D)
  let a : ℝ := (2*(d : ℝ))⁻¹
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have ha : 0 < a := by dsimp [a]; positivity
  refine displacement_strong_limit_of_approximate_tests v w hNorm ?_
  intro ε hε
  obtain ⟨φ,hφ,hK,hδ⟩ := hApprox ((ε/a)^2) (sq_pos_of_pos (div_pos hε ha))
  let q := coordinateDisplacementLp (posteriorTestGradient φ) (compactTestGradient_memLp ξ φ hφ hK)
  let U := coordinateDisplacementLp s hs
  have hwu : w = a • U := rfl
  refine ⟨a • q,?_,?_⟩
  · rw [hwu, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
      ← lt_div_iff₀' ha, ← sq_lt_sq₀ (norm_nonneg _) (div_nonneg hε.le ha.le),
      norm_sub_rev, coordinateDisplacementLp_sub_norm_sq]
    exact hδ
  · have hBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ D : ℝ in 𝓝[>] 0, ‖v D‖^2 ≤ B :=
      ⟨(‖w‖+1)^2,sq_nonneg _,(hNorm 1 zero_lt_one).mono fun _ h =>
        pow_le_pow_left₀ (norm_nonneg _) h 2⟩
    have hh := (transportDisplacementLp_pairing_limit_iff ξ hx T hTm hT hBound φ hφ hK).mp
      (hTest φ hφ hK)
    have hpair : ⟪w,q⟫_ℝ = (∫ x, ∑ i, s x i * posteriorTestGradient φ x i ∂ξ) / (2*(d : ℝ)) := by
      rw [hwu, real_inner_smul_left, coordinateDisplacementLp_inner, div_eq_inv_mul]
    simpa only [real_inner_smul_right, hpair] using hh.const_mul a

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
