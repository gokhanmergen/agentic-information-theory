import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianRate
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.SobolevScore

/-!
# Paper statements for the forward Gaussian identities

The Sobolev hypotheses use the square root of the original density.
Measurable representatives are selected only inside the proof and do
not strengthen the source assumptions.
-/

open MeasureTheory Filter
open scoped ENNReal Topology Interval

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- The actual square-root density and its weak gradient in (A1)–(A2). -/
structure ForwardSobolevSource (ξ : Measure (Coordinates d)) where
  u : Coordinates d → ℝ
  g : Coordinates d → Coordinates d
  density_eq : ξ = volume.withDensity (fun x => ENNReal.ofReal (u x ^ 2))
  root_nonnegative : 0 ≤ᵐ[volume] u
  root_memLp : MemLp u 2 volume
  gradient_memLp : ∀ i, MemLp (fun x => g x i) 2 volume
  weak_gradient : HasWeakGradient u g
  second_moment : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ
  finite_entropy : Integrable (llr ξ volume) ξ

/-- The source score makes the zero-density convention of the manuscript. -/
def ForwardSobolevSource.score {ξ : Measure (Coordinates d)} (A : ForwardSobolevSource ξ) :
    Coordinates d → Coordinates d := fun x i => 2 * A.g x i / A.u x

theorem ForwardSobolevSource.score_memLp {ξ : Measure (Coordinates d)}
    (A : ForwardSobolevSource ξ) : ∀ i, MemLp (fun x => A.score x i) 2 ξ := by
  intro i
  simpa only [← A.density_eq, ForwardSobolevSource.score] using square_root_score_memLp A.u A.g A.root_memLp A.gradient_memLp i

theorem ForwardSobolevSource.hasWeakScore [Nonempty (Fin d)] {ξ : Measure (Coordinates d)}
    (A : ForwardSobolevSource ξ) (hF : FriedrichsApproximationL2 (Fin d)) :
    HasWeakScore ξ A.score := by
  change HasWeakScore ξ (fun x i => 2 * A.g x i / A.u x)
  simpa only [← A.density_eq, ForwardSobolevSource.score] using
    weak_score_of_sobolev_gradient hF A.u A.g A.root_memLp A.gradient_memLp A.weak_gradient

theorem ForwardSobolevSource.ac {ξ : Measure (Coordinates d)}
    (A : ForwardSobolevSource ξ) : ξ ≪ volume := by
  rw [A.density_eq]
  exact withDensity_absolutelyContinuous _ _

theorem ForwardSobolevSource.exists_measurable_score [Nonempty (Fin d)]
    {ξ : Measure (Coordinates d)} (A : ForwardSobolevSource ξ)
    (hF : FriedrichsApproximationL2 (Fin d)) :
    ∃ s : Coordinates d → Coordinates d, Measurable s ∧ HasWeakScore ξ s ∧
      (∀ i, MemLp (fun x => s x i) 2 ξ) ∧
      (∫ x, squaredError (s x) 0 ∂ξ) = ∫ x, squaredError (A.score x) 0 ∂ξ := by
  obtain ⟨s, hm, ha, hw, hs⟩ := exists_measurable_weakScore_rep ξ A.score (A.hasWeakScore hF) A.score_memLp
  exact ⟨s, hm, hw, hs, integral_congr_ae (ha.mono fun x hx => congrArg (fun z => squaredError z 0) hx)⟩

/-- The Gaussian smoothing, score, de Bruijn, and Tweedie–Brown identities
of Lemma 1, with the actual probability law and the variance parameter. -/
theorem forwardGaussian_smoothing_paper (hd : 0 < d) [Nonempty (Fin d)]
    (hF : FriedrichsApproximationL2 (Fin d))
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ) :
    let J := ∫ x, squaredError (A.score x) 0 ∂ξ
    AntitoneOn (forwardGaussianFisher ξ) (Set.Ioi 0) ∧
    Tendsto (forwardGaussianFisher ξ) (𝓝[>] (0 : ℝ)) (𝓝 J) ∧
    ∀ t > 0,
      (∀ i, (fun p : Coordinates d × Coordinates d => forwardGaussianScore ξ t p.2 i)
        =ᵐ[forwardGaussianJoint ξ t]
        (forwardGaussianJoint ξ t)[(fun p : Coordinates d × Coordinates d => A.score p.1 i) |
          MeasurableSpace.comap Prod.snd inferInstance]) ∧
      forwardGaussianFisher ξ t ≤ J ∧
      (∀ L, HasEuclideanLipschitzScore L A.score →
        0 ≤ J - forwardGaussianFisher ξ t ∧
        J - forwardGaussianFisher ξ t ≤ (d : ℝ) * L^2 * t) ∧
      forwardGaussianEntropy ξ t - entropyRelativeTo ξ volume =
        (1/2) * (∫ r in (0:ℝ)..t, forwardGaussianFisher ξ r) ∧
      reconstructionPosteriorMean (forwardGaussianJoint ξ t) Prod.fst Prod.snd
        =ᵐ[forwardGaussianJoint ξ t] (fun p => p.2 + t • forwardGaussianScore ξ t p.2) ∧
      forwardGaussianMMSE ξ t = (d : ℝ) * t - t^2 * forwardGaussianFisher ξ t ∧
      0 < forwardGaussianMMSE ξ t := by
  have hmon := forwardGaussianFisher_antitone ξ A.second_moment
  obtain ⟨s, hm, hw, hs, he⟩ := A.exists_measurable_score hF
  have hlim := forwardGaussianFisher_tendsto ξ s hw hs hm
  have hJ (t : ℝ) (ht : 0 < t) := forwardGaussianFisher_le ξ s hw hs ht hm
  rw [he] at hlim
  refine ⟨hmon, hlim, fun t ht => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact forwardGaussianScore_ae_condExp ξ A.score (A.hasWeakScore hF) A.score_memLp ht
  · exact he ▸ hJ t ht
  · intro L hL
    exact forwardGaussianFisher_lipschitz_bound ξ A.second_moment (A.hasWeakScore hF)
      A.score_memLp hL.measurable hL ht
  · exact forwardGaussianDeBruijn_integral hD hE ξ A.ac A.finite_entropy A.second_moment hmon hJ ht
  · exact forwardGaussianPosterior_ae_tweedie ξ A.second_moment ht
  · exact forwardGaussianMMSE_eq ξ A.second_moment ht
  · exact forwardGaussianMMSE_pos ξ A.ac A.second_moment ht

/-- The complete forward-Gaussian Shannon lower bound of Theorem 1. -/
theorem forwardGaussian_slb_paper (hd : 0 < d) [Nonempty (Fin d)]
    (hF : FriedrichsApproximationL2 (Fin d))
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ) :
    (∀ t > 0, forwardGaussianMMSE ξ t = (d : ℝ) * t - t^2 * forwardGaussianFisher ξ t ∧
      0 < forwardGaussianMMSE ξ t ∧
      0 ≤ unconstrainedRateGap ξ (forwardGaussianMMSE ξ t) ∧
      unconstrainedRateGap ξ (forwardGaussianMMSE ξ t) ≤
        (1/2) * ∫ r in (0:ℝ)..t, forwardGaussianFisher ξ r - forwardGaussianFisher ξ t) ∧
    Tendsto (fun D => unconstrainedRateGap ξ D / D) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∀ L, HasEuclideanLipschitzScore L A.score →
      (∀ t > 0, 0 ≤ (∫ x, squaredError (A.score x) 0 ∂ξ) - forwardGaussianFisher ξ t ∧
        (∫ x, squaredError (A.score x) 0 ∂ξ) - forwardGaussianFisher ξ t ≤ (d : ℝ) * L^2 * t ∧
        0 ≤ unconstrainedRateGap ξ (forwardGaussianMMSE ξ t) ∧
        unconstrainedRateGap ξ (forwardGaussianMMSE ξ t) ≤ (d : ℝ) * L^2 / 2 * t^2) ∧
      ∃ C ≥ (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] 0,
        |(d : ℝ) * L^2 / 2 * t^2 - L^2 / (2 * (d : ℝ)) * (forwardGaussianMMSE ξ t)^2| ≤
          C * (forwardGaussianMMSE ξ t)^3 := by
  obtain ⟨s, hm, hw, hs, _⟩ := A.exists_measurable_score hF
  constructor
  · intro t ht
    exact ⟨forwardGaussianMMSE_eq ξ A.second_moment ht,
      forwardGaussianMMSE_pos ξ A.ac A.second_moment ht,
      forwardGaussianSLB_finite_time hD hE hd ξ A.ac A.finite_entropy A.second_moment hw hs hm ht⟩
  · refine ⟨forwardGaussianSLB_gap_div_tendsto_zero hD hE hd ξ A.ac A.finite_entropy
      A.second_moment hw hs hm, ?_⟩
    intro L hL
    have hw' := A.hasWeakScore hF
    have hs' := A.score_memLp
    have hm' := hL.measurable
    obtain ⟨hl, hu⟩ := forwardGaussianSLB_lipschitz hD hE hd ξ A.ac A.finite_entropy
      A.second_moment hw' hs' hm' hL
    refine ⟨fun t ht => ?_, hu⟩
    obtain ⟨hn, hmax⟩ := forwardGaussianFisher_lipschitz_bound ξ A.second_moment hw' hs' hm' hL ht
    exact ⟨hn, hmax, hl t ht⟩

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
