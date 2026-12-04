import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.CompactScoreApproximation
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.PosteriorTransportDrift
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.PointwiseConverse
import Mathlib.Order.LiminfLimsup

/-!
# Posterior drift for Sobolev sources

The compact-score approximation gives the Fisher constant in the
posterior root-Wasserstein liminf. The source density and information
gap are evaluated for the actual measurable probability couplings.
-/

open MeasureTheory InformationTheory Filter
open scoped BigOperators ENNReal ContDiff Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

universe u

/-- The compact-test limit and posterior transport liminf in Lemma 5. The
square root of the source density has its actual distributional gradient,
and the only approximation premise is the audited Friedrichs theorem. -/
theorem sobolev_posterior_drift {Ω : Type u} [MeasurableSpace Ω] {d : ℕ}
    [Nonempty (Fin d)] (hd : 0 < d) (hF : FriedrichsApproximationL2 (Fin d))
    (u : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → Fin d → ℝ) (hu : MemLp u 2 volume)
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume) (hgrad : HasWeakGradient u g)
    (hloc : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ x ∂volume, x ∈ K → u x ^ 2 ≤ B)
    (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ]
    (hξ : ξ = volume.withDensity (fun x => ENNReal.ofReal (u x ^ 2)))
    (hp : Integrable (llr ξ volume) ξ)
    (μ : ℝ → Measure Ω) [hprob : ∀ D, IsProbabilityMeasure (μ D)]
    (X Y : ℝ → Ω → Fin d → ℝ) (hX : ∀ D, Measurable (X D)) (hY : ∀ D, Measurable (Y D))
    (hx : ∀ D i, MemLp (fun z => X D z i) 2 (μ D)) (hsource : ∀ D, (μ D).map (X D) = ξ)
    (hbudget : ∀ᶠ D in 𝓝[>] (0 : ℝ),
      Integrable (fun z => squaredError (X D z) (Y D z)) (μ D) ∧
      (∫ z, squaredError (X D z) (Y D z) ∂(μ D)) ≤ D ∧
      klDiv ((μ D).map (fun z => (Y D z, X D z))) (((μ D).map (Y D)).prod ξ) ≠ ⊤)
    (hgap : Tendsto (fun D => reconstructionInformationGap (μ D) (X D) (Y D) D)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    let s (x : Fin d → ℝ) (i : Fin d) := 2 * g x i / u x
    let M (D : ℝ) := reconstructionPosteriorMean (μ D) (X D) (Y D)
    (∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun D => ((∫ z, φ (M D z) ∂(μ D)) - ∫ z, φ (X D z) ∂(μ D)) / D)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((∑ i : Fin d, ∫ x, s x i * posteriorTestGradient φ x i ∂ξ) / (2 * (d : ℝ))))) ∧
      ENNReal.ofReal (Real.sqrt (posteriorFisherEnergy ξ s) / (2 * (d : ℝ))) ≤
        liminf (fun D => rootWassersteinCost ξ ((μ D).map (M D)) / ENNReal.ofReal D) (𝓝[>] (0 : ℝ)) := by
  let s (x : Fin d → ℝ) (i : Fin d) := 2 * g x i / u x
  have hweak : HasWeakScore ξ s := by
    rw [hξ]
    exact weak_score_of_sobolev_gradient hF u g hu hg hgrad
  have hs : ∀ i, MemLp (fun x => s x i) 2 ξ := by
    rw [hξ]
    exact square_root_score_memLp u g hu hg
  have hac : ξ ≪ volume := by
    rw [hξ]
    exact withDensity_absolutelyContinuous _ _
  haveI : IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (u x ^ 2))) := by
    rw [← hξ]
    infer_instance
  have happrox : ∀ ε > 0, ∃ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x, squaredError (posteriorTestGradient φ x) (s x) ∂ξ) < ε := by
    rw [hξ]
    exact compact_score_gradient_approximation hF u g hu hg hgrad hloc
  refine ⟨fun φ hφ hc => posterior_compact_test_limit hd ξ s hweak hac hp μ X Y hX hY hx
    hsource hbudget hgap φ hφ hc, ?_⟩
  let M (D : ℝ) := reconstructionPosteriorMean (μ D) (X D) (Y D)
  let R (D : ℝ) := rootWassersteinCost ξ ((μ D).map (M D))
  let a := Real.sqrt (posteriorFisherEnergy ξ s) / (2 * (d : ℝ))
  have ha0 : 0 ≤ a := by
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    dsimp only [a]
    positivity
  change ENNReal.ofReal a ≤ liminf (fun D => R D / ENNReal.ofReal D) (𝓝[>] (0 : ℝ))
  by_contra! h
  obtain ⟨b, hb, hba⟩ := exists_between h
  have ht : b ≠ ⊤ := hba.ne_top
  have hb' : b.toReal < a := by
    have hc := (ENNReal.toReal_lt_toReal ht ENNReal.ofReal_ne_top).2 hba
    simpa [ENNReal.toReal_ofReal ha0] using hc
  have hd' := posterior_transport_drift_of_compact_score hd ξ s hweak hs happrox hac hp
    μ X Y hX hY hx hsource hbudget hgap b.toReal hb'
  have hpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have he : ∀ᶠ D in 𝓝[>] (0 : ℝ), b ≤ R D / ENNReal.ofReal D := by
    filter_upwards [hpos, hd'] with D hD hle
    change b.toReal ≤ (R D).toReal / D at hle
    have hratio : (R D / ENNReal.ofReal D).toReal = (R D).toReal / D := by
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hD.le]
    have hbR : b.toReal ≤ (R D / ENNReal.ofReal D).toReal := hratio.symm ▸ hle
    have hmono := (ENNReal.ofReal_le_ofReal hbR).trans ENNReal.ofReal_toReal_le
    rwa [ENNReal.ofReal_toReal ht] at hmono
  exact hb.not_ge (le_liminf_of_le (by isBoundedDefault) he)

/-- The pointwise converse coefficient for a feasible family of actual
joint laws whose information gap vanishes. The statement retains the
rate of each coupling and the squared perception budget of Theorem 2. -/
theorem feasible_family_pointwise_converse {Ω : Type u} [MeasurableSpace Ω] {d : ℕ}
    [Nonempty (Fin d)] (hd : 0 < d) (hF : FriedrichsApproximationL2 (Fin d))
    (u : (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → Fin d → ℝ) (hu : MemLp u 2 volume)
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume) (hgrad : HasWeakGradient u g)
    (hloc : ∀ K : Set (Fin d → ℝ), IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ x ∂volume, x ∈ K → u x ^ 2 ≤ B)
    (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ]
    (hξ : ξ = volume.withDensity (fun x => ENNReal.ofReal (u x ^ 2)))
    (hp : Integrable (llr ξ volume) ξ)
    (μ : ℝ → Measure Ω) [hprob : ∀ D, IsProbabilityMeasure (μ D)]
    (X Y : ℝ → Ω → Fin d → ℝ) (hX : ∀ D, Measurable (X D)) (hY : ∀ D, Measurable (Y D))
    (hx : ∀ D i, MemLp (fun z => X D z i) 2 (μ D)) (hsource : ∀ D, (μ D).map (X D) = ξ)
    (hbudget : ∀ᶠ D in 𝓝[>] (0 : ℝ),
      Integrable (fun z => squaredError (X D z) (Y D z)) (μ D) ∧
      (∫ z, squaredError (X D z) (Y D z) ∂(μ D)) ≤ D ∧
      klDiv ((μ D).map (fun z => (Y D z, X D z))) (((μ D).map (Y D)).prod ξ) ≠ ⊤)
    (hgap : Tendsto (fun D => reconstructionInformationGap (μ D) (X D) (Y D) D)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    {α : ℝ} (hα : 0 ≤ α)
    (hper : ∀ᶠ D in 𝓝[>] (0 : ℝ), squaredWassersteinCost ξ ((μ D).map (Y D)) ≤
      ENNReal.ofReal (α ^ 2 * (D ^ 2 *
        posteriorFisherEnergy ξ (fun x i => 2 * g x i / u x) / (4 * (d : ℝ) ^ 2)))) :
    let J := posteriorFisherEnergy ξ (fun x i => 2 * g x i / u x)
    ∀ ε > 0, ∀ᶠ D in 𝓝[>] (0 : ℝ),
      J / (8 * (d : ℝ)) * max (1 - α) 0 ^ 2 - ε ≤
        reconstructionInformationGap (μ D) (X D) (Y D) D / D := by
  let s (x : Fin d → ℝ) (i : Fin d) := 2 * g x i / u x
  let J := posteriorFisherEnergy ξ s
  let a := Real.sqrt J / (2 * (d : ℝ))
  let G (D : ℝ) := reconstructionInformationGap (μ D) (X D) (Y D) D
  let w (D : ℝ) := (rootWassersteinCost ξ ((μ D).map (reconstructionPosteriorMean
    (μ D) (X D) (Y D)))).toReal
  let t (D : ℝ) := (rootWassersteinCost ξ ((μ D).map (Y D))).toReal
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hJ : 0 ≤ J := integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have ha : 0 ≤ a := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hweak : HasWeakScore ξ s := by
    rw [hξ]
    exact weak_score_of_sobolev_gradient hF u g hu hg hgrad
  have hs : ∀ i, MemLp (fun x => s x i) 2 ξ := by
    rw [hξ]
    exact square_root_score_memLp u g hu hg
  have hac : ξ ≪ volume := by rw [hξ]; exact withDensity_absolutelyContinuous _ _
  haveI : IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (u x ^ 2))) := by
    rw [← hξ]
    infer_instance
  have happrox : ∀ ε > 0, ∃ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x, squaredError (posteriorTestGradient φ x) (s x) ∂ξ) < ε := by
    rw [hξ]
    exact compact_score_gradient_approximation hF u g hu hg hgrad hloc
  have hbase : ∀ ε > 0, ∀ᶠ D in 𝓝[>] (0 : ℝ), a - ε ≤ w D / D := by
    intro ε hε
    exact posterior_transport_drift_of_compact_score hd ξ s hweak hs happrox hac hp
      μ X Y hX hY hx hsource hbudget hgap (a - ε) (sub_lt_self a hε)
  have hpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have hconv : ∀ᶠ D in 𝓝[>] (0 : ℝ),
      (d : ℝ) / 2 * max (w D / D - α * a) 0 ^ 2 ≤ G D / D := by
    filter_upwards [hpos, hbudget, hper] with D hD ⟨hI, hb, hfin⟩ hP
    letI := hprob D
    have hcost : squaredWassersteinCost ξ ((μ D).map (Y D)) ≠ ⊤ :=
      (hP.trans_lt ENNReal.ofReal_lt_top).ne
    have hinfo' : klDiv ((μ D).map (fun z => (Y D z, X D z)))
        (((μ D).map (Y D)).prod ((μ D).map (X D))) ≠ ⊤ := by rwa [hsource D]
    have hac' : (μ D).map (X D) ≪ volume := by rwa [hsource D]
    have hp' : Integrable (llr ((μ D).map (X D)) volume) ((μ D).map (X D)) := by rwa [hsource D]
    have hcost' : squaredWassersteinCost ((μ D).map (X D)) ((μ D).map (Y D)) ≠ ⊤ := by
      rwa [hsource D]
    have hfinbound := information_gap_ge_transport_difference hd (μ D) (X D) (Y D) (hX D) (hY D)
      (hx D) hac' hp' hD hI hb hinfo' hcost'
    dsimp only at hfinbound
    have hbound : (d : ℝ) / (2 * D) * max (w D - t D) 0 ^ 2 ≤ G D := by
      have hnon : 0 ≤ (klDiv ((μ D).map (fun z => (Y D z,
        Real.sqrt ((d : ℝ) / D) • (X D z - reconstructionPosteriorMean (μ D) (X D) (Y D) z))))
        (((μ D).map (Y D)).prod (standardGaussianCoordinates d))).toReal :=
        ENNReal.toReal_nonneg
      have hle := (le_add_of_nonneg_right hnon).trans hfinbound
      rw [hsource D] at hle
      simpa only [G, reconstructionInformationGap, hsource D] using hle
    have hta : t D ≤ α * D * a := by
      have hsqr : α ^ 2 * (D ^ 2 * J / (4 * (d : ℝ) ^ 2)) = (α * D * a) ^ 2 := by
        dsimp only [a]
        rw [mul_pow, div_pow, Real.sq_sqrt hJ]
        ring
      change squaredWassersteinCost ξ ((μ D).map (Y D)) ≤
        ENNReal.ofReal (α ^ 2 * (D ^ 2 * J / (4 * (d : ℝ) ^ 2))) at hP
      rw [hsqr] at hP
      have hsq := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
      rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hsq
      have hr := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (mul_nonneg (mul_nonneg hα hD.le) ha)] at hr
      simpa only [t, rootWassersteinCost_toReal] using hr
    have hr : t D / D ≤ α * a := (div_le_iff₀ hD).mpr (hta.trans_eq (by ring))
    have hmax : max (w D / D - α * a) 0 ≤ max (w D - t D) 0 / D := by
      rw [← max_div_div_right hD.le, sub_div, zero_div]
      exact max_le_max_right _ (sub_le_sub_left hr _)
    have hsq := pow_le_pow_left₀ (le_max_right _ _) hmax 2
    refine (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (d : ℝ) / 2)).trans ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right hbound hD.le)
    field_simp
    exact le_rfl
  have ht := pointwise_converse_of_posterior_drift (d := (d : ℝ)) (J := J) (α := α)
    hd' hJ (fun D => w D / D) (fun D => G D / D) (fun _ => 0) tendsto_const_nhds hbase
    (hconv.mono fun _ h => by simpa only [add_zero] using h)
  exact ht

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
