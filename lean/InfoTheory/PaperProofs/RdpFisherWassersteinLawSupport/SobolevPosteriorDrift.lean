import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.CompactScoreApproximation
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.PosteriorTransportDrift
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

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
