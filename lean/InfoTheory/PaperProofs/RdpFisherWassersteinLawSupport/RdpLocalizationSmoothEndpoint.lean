import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.RdpLocalizationInterpolation

/-!
# The smooth MMSE endpoint and its quadratic optimal displacement
-/

open Filter MeasureTheory
open scoped InnerProductSpace ContDiff Topology ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- The forward MMSE estimator attached to the same actual source
coordinate by the optimal map to the noisy law. -/
def smoothPosteriorOnSource (ξ : Measure (Coordinates d))
    (S : ℝ → Coordinates d → Coordinates d) (D : ℝ) (x : Coordinates d) : Coordinates d :=
  if 0 < D then forwardGaussianPosteriorMap ξ (D/(d : ℝ)) (S (D/(d : ℝ)) x) else x

theorem smoothPosteriorOnSource_measurable (hd : 0 < d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (S : ℝ → Coordinates d → Coordinates d) (hS : ∀ t > 0, Measurable (S t))
    (D : ℝ) : Measurable (smoothPosteriorOnSource ξ S D) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  change Measurable (fun x => smoothPosteriorOnSource ξ S D x)
  by_cases hD : 0 < D
  · have ht := div_pos hD hd'
    simp only [smoothPosteriorOnSource,if_pos hD]
    exact (forwardGaussianPosteriorMap_measurable ξ A.second_moment ht).comp (hS _ ht)
  · simp only [smoothPosteriorOnSource,if_neg hD]
    exact measurable_id

theorem smoothPosteriorOnSource_memLp (hd : 0 < d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (S : ℝ → Coordinates d → Coordinates d) (hS : ∀ t > 0, Measurable (S t))
    (hSmap : ∀ t > 0, ξ.map (S t) = forwardGaussianLaw ξ t)
    (D : ℝ) (i : Fin d) : MemLp (fun x => smoothPosteriorOnSource ξ S D x i) 2 ξ := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  by_cases hD : 0 < D
  · have ht := div_pos hD hd'
    simp only [smoothPosteriorOnSource,if_pos hD]
    exact (forwardGaussianPosteriorMap_memLp ξ A.second_moment ht i).comp_measurePreserving
      ⟨hS _ ht,hSmap _ ht⟩
  · simpa only [smoothPosteriorOnSource,if_neg hD] using A.second_moment i

/-- At variance `D/d`, the common-source posterior displacement
converges strongly at the distortion scale. -/
theorem smoothPosteriorOnSource_displacement_limit (hd : 0 < d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (S : ℝ → Coordinates d → Coordinates d) (hS : ∀ t > 0, Measurable (S t))
    (hSmap : ∀ t > 0, ξ.map (S t) = forwardGaussianLaw ξ t)
    (hLim : Tendsto (fun t : ℝ => ∫ x,
      squaredError ((1/t) • (forwardGaussianPosteriorMap ξ t (S t x)-x))
        ((1/2 : ℝ) • A.score x) ∂ξ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun D => transportDisplacementLp ξ D (smoothPosteriorOnSource ξ S D)
      A.second_moment (smoothPosteriorOnSource_memLp hd ξ A S hS hSmap D))
      (𝓝[>] 0) (𝓝 (normalizedScoreDisplacement ξ A.score A.score_memLp)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have hscale : Tendsto (fun D : ℝ => D/(d : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    have ht : Tendsto (fun D : ℝ => D) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [zero_div] using ht.div_const (d : ℝ),
      hpos.mono fun D hp => div_pos hp hd'⟩
  let V (D : ℝ) := transportDisplacementLp ξ D (smoothPosteriorOnSource ξ S D)
    A.second_moment (smoothPosteriorOnSource_memLp hd ξ A S hS hSmap D)
  let w := normalizedScoreDisplacement ξ A.score A.score_memLp
  have hsq : Tendsto (fun D => ‖V D-w‖^2) (𝓝[>] 0) (𝓝 0) := by
    have hh := (hLim.comp hscale).const_mul ((d : ℝ)^2)⁻¹
    rw [mul_zero] at hh
    refine hh.congr' (hpos.mono fun D hD => ?_)
    let t := D/(d : ℝ)
    have ht : 0 < t := div_pos hD hd'
    change ((d : ℝ)^2)⁻¹ * (∫ x,
      squaredError ((1/t) • (forwardGaussianPosteriorMap ξ t (S t x)-x))
        ((1/2 : ℝ) • A.score x) ∂ξ) = ‖V D-w‖^2
    unfold V w normalizedScoreDisplacement transportDisplacementLp
    rw [coordinateDisplacementLp_smul, coordinateDisplacementLp_sub_norm_sq, ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp only [Function.comp_apply,smoothPosteriorOnSource,if_pos hD,squaredError,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul,Finset.mul_sum]
    unfold t
    exact Finset.sum_congr rfl fun i _ => by field_simp <;> ring
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- Any quadratic optimal map to the same marginal as a strongly
identified displacement has that same strong limit. This applies
directly to the smooth MMSE marginal at variance `D/d`. -/
theorem optimal_transport_same_marginal_score_limit (hd : 0 < d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (s : Coordinates d → Coordinates d) (hs : ∀ i, MemLp (fun x => s x i) 2 ξ)
    (hApprox : ∀ ε > 0, ∃ φ : Coordinates d → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x, squaredError (posteriorTestGradient φ x) (s x) ∂ξ) < ε)
    (hx : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    (V U : ℝ → Coordinates d → Coordinates d)
    (hVm : ∀ D, Measurable (V D)) (hUm : ∀ D, Measurable (U D))
    (hV₂ : ∀ D i, MemLp (fun x => V D x i) 2 ξ) (hU₂ : ∀ D i, MemLp (fun x => U D x i) 2 ξ)
    (hOpt : ∀ D, IsQuadraticOptimalPlan ξ (ξ.map (V D)) (ξ.map (fun x => (x,U D x))))
    (hV : Tendsto (fun D => transportDisplacementLp ξ D (V D) hx (hV₂ D)) (𝓝[>] 0)
      (𝓝 (normalizedScoreDisplacement ξ s hs))) :
    Tendsto (fun D => transportDisplacementLp ξ D (U D) hx (hU₂ D)) (𝓝[>] 0)
      (𝓝 (normalizedScoreDisplacement ξ s hs)) := by
  let w := normalizedScoreDisplacement ξ s hs
  let v (D : ℝ) := transportDisplacementLp ξ D (V D) hx (hV₂ D)
  have hNv (ε : ℝ) (hε : 0 < ε) : ∀ᶠ D in 𝓝[>] (0 : ℝ), ‖v D‖ ≤ ‖w‖+ε :=
    ((tendsto_order.1 hV.norm).2 _ (lt_add_of_pos_right ‖w‖ hε)).mono fun _ hn => hn.le
  have hNu (ε : ℝ) (hε : 0 < ε) : ∀ᶠ D in 𝓝[>] (0 : ℝ),
      ‖transportDisplacementLp ξ D (U D) hx (hU₂ D)‖ ≤ ‖w‖+ε := by
    filter_upwards [hNv ε hε] with D hn
    exact (optimal_displacement_norm_le_source_map ξ D (V D) (U D)
      (hVm D).aemeasurable (hUm D) hx (hV₂ D) (hU₂ D) (hOpt D)).trans hn
  have hMap (D : ℝ) : ξ.map (U D) = ξ.map (V D) :=
    quadraticOptimalPlan_map_targets (hUm D) (hOpt D)
  have hBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ D in 𝓝[>] (0 : ℝ), ‖v D‖^2 ≤ B :=
    ⟨(‖w‖+1)^2,sq_nonneg _,(hNv 1 zero_lt_one).mono fun _ h => pow_le_pow_left₀ (norm_nonneg _) h 2⟩
  refine transport_displacement_score_limit hd ξ s hs hApprox hx U hUm hU₂ hNu ?_
  intro φ hφ hK
  let q := coordinateDisplacementLp (posteriorTestGradient φ) (compactTestGradient_memLp ξ φ hφ hK)
  have hP : Tendsto (fun D => ⟪v D,q⟫_ℝ) (𝓝[>] 0) (𝓝 (⟪w,q⟫_ℝ)) :=
    hV.inner tendsto_const_nhds
  have hconcl : ⟪w,q⟫_ℝ = (∫ x, ∑ i, s x i * posteriorTestGradient φ x i ∂ξ) / (2*(d : ℝ)) := by
    unfold w normalizedScoreDisplacement q
    rw [real_inner_smul_left, coordinateDisplacementLp_inner, div_eq_inv_mul]
  rw [hconcl] at hP
  have he := (transportDisplacementLp_pairing_limit_iff ξ hx V hVm hV₂ hBound φ hφ hK).mpr hP
  exact he.congr fun D => by rw [hMap D]

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
