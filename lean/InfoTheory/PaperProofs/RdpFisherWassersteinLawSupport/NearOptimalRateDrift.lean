import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianPaperStatements
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.SobolevPosteriorDrift

/-!
# Near-optimal unconstrained reconstructions

A reconstruction with excess rate o(D) has its own normalized
transport drift bounded below by the same constant as the posterior
mean. The finite-distortion comparison transfers the bound without
requiring the rate infimum to be attained.
-/

open MeasureTheory InformationTheory Filter
open scoped ENNReal Topology ContDiff

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- Part 2 of the high-rate theorem, for arbitrary near-optimal
unconstrained families of the actual probability couplings. -/
theorem near_optimal_unconstrained_drift {Ω : Type*} [MeasurableSpace Ω] (hd : 0 < d)
    [Nonempty (Fin d)] (hF : FriedrichsApproximationL2 (Fin d))
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (hloc : ∀ K : Set (Coordinates d), IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ x ∂volume, x ∈ K → A.u x ^ 2 ≤ B)
    (μ : ℝ → Measure Ω) [hprob : ∀ D, IsProbabilityMeasure (μ D)]
    (X Y : ℝ → Ω → Coordinates d) (hX : ∀ D, Measurable (X D)) (hY : ∀ D, Measurable (Y D))
    (hx : ∀ D i, MemLp (fun z => X D z i) 2 (μ D))
    (hsource : ∀ D, (μ D).map (X D) = ξ)
    (hbudget : ∀ᶠ D in 𝓝[>] (0 : ℝ),
      Integrable (fun z => squaredError (X D z) (Y D z)) (μ D) ∧
      (∫ z, squaredError (X D z) (Y D z) ∂μ D) ≤ D ∧
      klDiv ((μ D).map (fun z => (Y D z, X D z))) (((μ D).map (Y D)).prod ξ) ≠ ⊤)
    (hnear : Tendsto (fun D => (reconstructionInformationGap (μ D) (X D) (Y D) D -
      unconstrainedRateGap ξ D) / D) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ENNReal.ofReal (posteriorFisherEnergy ξ A.score / (4 * (d : ℝ)^2)) ≤
      liminf (fun D => squaredWassersteinCost ξ ((μ D).map (Y D)) / (ENNReal.ofReal D)^2)
        (𝓝[>] (0 : ℝ)) := by
  let J := posteriorFisherEnergy ξ A.score
  let c := Real.sqrt J / (2 * (d : ℝ))
  let f (D : ℝ) := reconstructionInformationGap (μ D) (X D) (Y D) D
  let w (D : ℝ) := squaredWassersteinCost ξ ((μ D).map (Y D))
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hJ : 0 ≤ J := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcsq : c^2 = J / (4 * (d : ℝ)^2) := by
    unfold c
    rw [div_pow, Real.sq_sqrt hJ]
    ring
  have hslb := (forwardGaussian_slb_paper hd hF hD hE ξ A).2.1
  have hd_b : Tendsto (fun D => f D / D) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsum := hnear.add hslb
    simp only [zero_add] at hsum
    apply hsum.congr
    intro D
    change (f D - unconstrainedRateGap ξ D) / D + unconstrainedRateGap ξ D / D = _
    rw [← add_div, sub_add_cancel]
  have hpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have hId : Tendsto (fun D : ℝ => D) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hsmall : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (hd_b.mul hId).congr' (hpos.mono fun D hp =>
      div_mul_cancel₀ (f D) hp.ne')
  haveI : IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (A.u x ^ 2))) := by
    rw [← A.density_eq]
    infer_instance
  have hApprox : ∀ ε > 0, ∃ φ : Coordinates d → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x, squaredError (posteriorTestGradient φ x) (A.score x) ∂ξ) < ε := by
    change ∀ ε > 0, ∃ φ : Coordinates d → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x, squaredError (posteriorTestGradient φ x) (fun i => 2 * A.g x i / A.u x) ∂ξ) < ε
    simpa only [← A.density_eq] using
      compact_score_gradient_approximation hF A.u A.g A.root_memLp A.gradient_memLp A.weak_gradient hloc
  have hdrift := posterior_transport_drift_of_compact_score hd ξ A.score (A.hasWeakScore hF)
    A.score_memLp hApprox A.ac A.finite_entropy μ X Y hX hY hx hsource hbudget hsmall
  rw [← hcsq]
  change ENNReal.ofReal (c^2) ≤ liminf (fun D => w D / (ENNReal.ofReal D)^2) _
  by_contra! h
  obtain ⟨b, hb₁, hb₂⟩ := exists_between h
  have hbfin : b ≠ ⊤ := hb₂.ne_top
  let a := Real.sqrt b.toReal
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have ha₂ : a^2 = b.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  have ha : a < c := by
    have hh := (ENNReal.toReal_lt_toReal hbfin ENNReal.ofReal_ne_top).mpr hb₂
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ← ha₂] at hh
    exact (sq_lt_sq₀ ha₀ hc).mp hh
  let r := (a+c)/2
  let δ := r-a
  have hδ : 0 < δ := by dsimp [δ, r]; linarith
  have hr : r < c := by dsimp [r]; linarith
  have hl := hdrift r hr
  have hsl := (tendsto_order.1 hd_b).2 ((d : ℝ)/2 * δ^2) (by positivity)
  have he : ∀ᶠ D in 𝓝[>] (0 : ℝ), b ≤ w D / (ENNReal.ofReal D)^2 := by
    filter_upwards [hpos, hbudget, hl, hsl] with D hp hbd hpst hsub
    letI := hprob D
    have hfin : w D ≠ ⊤ := by
      have hh := squared_transport_cost_finite_of_coupling (μ D) (X D) (Y D) (hX D) (hY D) hbd.1
      rwa [hsource D] at hh
    have hreal : a ≤ (rootWassersteinCost ξ ((μ D).map (Y D))).toReal / D := by
      by_contra! hlt
      have hab : δ * D ≤ max ((rootWassersteinCost ξ
          ((μ D).map (reconstructionPosteriorMean (μ D) (X D) (Y D)))).toReal -
          (rootWassersteinCost ξ ((μ D).map (Y D))).toReal) 0 := by
        apply le_max_of_le_left
        have h₁ := (le_div_iff₀ hp).mp hpst
        have h₂ := (div_lt_iff₀ hp).mp hlt
        dsimp [δ]
        linarith only [h₁, h₂]
      have hinfo := information_gap_ge_transport_difference hd (μ D) (X D) (Y D)
        (hX D) (hY D) (hx D) ((hsource D).symm ▸ A.ac)
        ((hsource D).symm ▸ A.finite_entropy) hp hbd.1 hbd.2.1
        ((hsource D).symm ▸ hbd.2.2) ((hsource D).symm ▸ hfin)
      dsimp only at hinfo
      rw [hsource D] at hinfo
      have hge := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hδ.le hp.le) hab 2)
        (by positivity : 0 ≤ (d : ℝ)/(2*D))).trans
        ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hinfo)
      have hfeq : f D = (klDiv ((μ D).map (fun z => (Y D z, X D z))) (((μ D).map (Y D)).prod ξ)).toReal -
          (entropyRelativeTo ξ volume - (d : ℝ)/2 * Real.log (2 * Real.pi * Real.exp 1 * D / (d : ℝ))) := by
        unfold f reconstructionInformationGap
        rw [hsource D]
      rw [← hfeq] at hge
      rw [show (d : ℝ) / (2*D) * (δ * D)^2 = ((d : ℝ)/2 * δ^2) * D by field_simp] at hge
      exact ((div_lt_iff₀ hp).mp hsub).not_ge hge
    have hsq := pow_le_pow_left₀ ha₀ hreal 2
    rw [ha₂, div_pow, rootWassersteinCost_toReal, Real.sq_sqrt ENNReal.toReal_nonneg] at hsq
    have hp₂ : (ENNReal.ofReal D)^2 ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hp).ne'
    have hn : w D / (ENNReal.ofReal D)^2 ≠ ⊤ := ENNReal.div_ne_top hfin hp₂
    apply (ENNReal.toReal_le_toReal hbfin hn).mp
    simpa [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofReal hp.le] using hsq
  exact hb₁.not_ge (le_liminf_of_le (by isBoundedDefault) he)

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
