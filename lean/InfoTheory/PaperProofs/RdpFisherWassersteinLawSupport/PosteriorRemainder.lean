import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.GaussianPosteriorExpansion

/-!
# Scaled posterior Taylor remainder

The actual posterior error is compared with a Gaussian reference by a
quadratically weighted relative-entropy estimate. The reference remainder
is bounded by a cubic estimate and the Gaussian fourth moment.
-/

open MeasureTheory InformationTheory
open scoped BigOperators ENNReal ContDiff

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

set_option maxHeartbeats 650000 in
/-- The scaled Taylor remainder is bounded by a Gaussian relative-entropy
error and a term of order `sqrt D` for the actual posterior residual. -/
theorem posterior_taylor_remainder_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 0 < d) (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → Fin d → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hx : ∀ i, MemLp (fun z => X z i) 2 μ)
    (hac : μ.map X ≪ volume) (hp : Integrable (llr (μ.map X) volume) (μ.map X))
    {D : ℝ} (hD : 0 < D) (hdist : Integrable (fun z => squaredError (X z) (Y z)) μ)
    (hbudget : (∫ z, squaredError (X z) (Y z) ∂μ) ≤ D)
    (hinfo : klDiv (μ.map (fun z => (Y z, X z))) ((μ.map Y).prod (μ.map X)) ≠ ⊤)
    (φ : (Fin d → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) {C2 C3 : ℝ} (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (hR : ∀ x v, |posteriorTaylorRemainder φ x v| ≤ C2 * ‖v‖ ^ 2 ∧
      |posteriorTaylorRemainder φ x v| ≤ C3 * ‖v‖ ^ 3) :
    let M := reconstructionPosteriorMean μ X Y
    let fourth := ∫ z, squaredError z 0 ^ 2 ∂(standardGaussianCoordinates d)
    |(∫ z, posteriorTaylorRemainder φ (M z) (X z - M z) ∂μ) / D| ≤
      4 * (C2 / (d : ℝ)) * (Real.sqrt fourth * Real.sqrt (reconstructionInformationGap μ X Y D)) +
      (C3 / (d : ℝ)) * Real.sqrt (D / (d : ℝ)) * (1 + fourth) := by
  let M := reconstructionPosteriorMean μ X Y
  let Z := normalizedPosteriorResidual μ X Y D
  let γ := standardGaussianCoordinates d
  let ν := μ.map Y
  let t := Real.sqrt (D / (d : ℝ))
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht₂ : t ^ 2 = D / (d : ℝ) := Real.sq_sqrt (by positivity)
  have hts : t * Real.sqrt ((d : ℝ) / D) = 1 := by
    dsimp only [t]
    rw [← Real.sqrt_mul (div_nonneg hD.le hd'.le), show D / (d : ℝ) * ((d : ℝ) / D) = 1 by field_simp,
      Real.sqrt_one]
  obtain ⟨m, hm, hM⟩ := reconstructionPosteriorMean_factors μ X Y
  change M = m ∘ Y at hM
  let f (p : (Fin d → ℝ) × (Fin d → ℝ)) := posteriorTaylorRemainder φ (m p.1) (t • p.2) / D
  have hcont : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => posteriorTaylorRemainder φ p.1 p.2) := by
    have h₁ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
    have h₂ : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
      (hφ.fderiv_right (m := 1) (by simp)).continuous_fderiv (by simp)
    let E := Fin d → ℝ
    have hL : Continuous (fun p : E × E => fderiv ℝ φ p.1 p.2) :=
      (h₁.comp continuous_fst).clm_apply continuous_snd
    have hB : Continuous (fun p : E × E => fderiv ℝ (fderiv ℝ φ) p.1 p.2 p.2) :=
      ((h₂.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
    have hH : Continuous (fun p : E × E => directionalHessian φ p.1 p.2) := by
      simpa only [directionalHessian, iteratedFDeriv_two_apply] using hB
    have hplus : Continuous (fun p : E × E => p.1 + p.2) :=
      continuous_fst.add continuous_snd
    exact (((hφ.continuous.comp hplus).sub (hφ.continuous.comp continuous_fst)).sub hL).sub
      (hH.div_const 2)
  have hzm : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => t • p.2) :=
    measurable_snd.const_smul t
  have hpair : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => (m p.1, t • p.2)) :=
    (hm.comp measurable_fst).prodMk hzm
  have hf : Measurable f := (hcont.measurable.comp hpair).div_const D
  have hsquare (z : Fin d → ℝ) : ‖z‖ ^ 2 ≤ squaredError z 0 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (coordinate_norm_le_sqrt_squaredError z) 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (z i))] at h
    simpa [squaredError] using h
  have hfC (p : (Fin d → ℝ) × (Fin d → ℝ)) : |f p| ≤ C2 / (d : ℝ) * squaredError p.2 0 := by
    dsimp only [f]
    rw [abs_div, abs_of_pos hD]
    calc
      _ ≤ (C2 * ‖t • p.2‖ ^ 2) / D := div_le_div_of_nonneg_right ((hR _ _).1) hD.le
      _ = C2 / (d : ℝ) * ‖p.2‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, mul_pow, ht₂]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsquare p.2) (by positivity)
  have hb := normalizedPosteriorResidual_test_bound hd μ X Y hX hY hx hac hp hD hdist
    hbudget hinfo f hf (by positivity : 0 ≤ C2 / (d : ℝ)) hfC
  change |(∫ z, f (Y z, Z z) ∂μ) - ∫ p, f p ∂(ν.prod γ)| ≤ _ at hb
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hγ : IsProbabilityMeasure γ := by
    change IsProbabilityMeasure (standardGaussianCoordinates d)
    rw [standardGaussianCoordinates_eq_pi]
    infer_instance
  have hps : MeasurePreserving Prod.snd (ν.prod γ) γ := measurePreserving_snd
  let K := C3 / (d : ℝ) * t
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let W (z : Fin d → ℝ) := K * (1 + squaredError z 0 ^ 2)
  have hWi : Integrable W γ := ((integrable_const 1).add
      (standardGaussianCoordinates_squaredError_memLp d).integrable_sq).const_mul K
  have hWi' : Integrable W ((ν.prod γ).map Prod.snd) := by rwa [hps.map_eq]
  have hbound (p : (Fin d → ℝ) × (Fin d → ℝ)) : |f p| ≤ W p.2 := by
    change |posteriorTaylorRemainder φ (m p.1) (t • p.2) / D| ≤ _
    rw [abs_div, abs_of_pos hD]
    have hpow : ‖p.2‖ ^ 3 ≤ 1 + squaredError p.2 0 ^ 2 := by
      have h4 : ‖p.2‖ ^ 4 ≤ squaredError p.2 0 ^ 2 := by
        calc
          _ = (‖p.2‖ ^ 2) ^ 2 := by ring
          _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (hsquare p.2) 2
      by_cases hx : ‖p.2‖ ≤ 1
      · exact (pow_le_one₀ (norm_nonneg _) hx).trans (le_add_of_nonneg_right (sq_nonneg _))
      · have h3 : ‖p.2‖ ^ 3 ≤ ‖p.2‖ ^ 4 := by
          rw [pow_succ (‖p.2‖) 3]
          exact le_mul_of_one_le_right (by positivity) (lt_of_not_ge hx).le
        linarith
    calc
      _ ≤ C3 * ‖t • p.2‖ ^ 3 / D := div_le_div_of_nonneg_right (hR _ _).2 hD.le
      _ = K * ‖p.2‖ ^ 3 := by
        unfold K
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, mul_pow, pow_succ t 2, ht₂]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hK
  have hQ : |∫ p, f p ∂(ν.prod γ)| ≤ K * (1 + ∫ z, squaredError z 0 ^ 2 ∂γ) := by
    have hnorm : ‖∫ p, f p ∂(ν.prod γ)‖ ≤ ∫ p, W p.2 ∂(ν.prod γ) :=
      norm_integral_le_of_norm_le (hWi'.comp_measurable measurable_snd)
        (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hbound p)
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans_eq ?_
    rw [← integral_map measurable_snd.aemeasurable hWi'.aestronglyMeasurable, hps.map_eq]
    unfold W
    rw [integral_const_mul, integral_add (integrable_const 1)
      (standardGaussianCoordinates_squaredError_memLp d).integrable_sq]
    simp [γ]
  have he (z : Ω) : f (Y z, Z z) = posteriorTaylorRemainder φ (M z) (X z - M z) / D := by
    unfold f
    have hZ : t • Z z = X z - M z := by
      change t • (Real.sqrt ((d : ℝ) / D) • (X z - M z)) = _
      rw [smul_smul, hts, one_smul]
    rw [hZ, hM, Function.comp_apply]
  have heq : (∫ z, f (Y z, Z z) ∂μ) =
      (∫ z, posteriorTaylorRemainder φ (M z) (X z - M z) ∂μ) / D := by
    simp_rw [he, integral_div]
  dsimp only
  rw [← heq]
  calc
    _ ≤ |(∫ z, f (Y z, Z z) ∂μ) - ∫ p, f p ∂(ν.prod γ)| + |∫ p, f p ∂(ν.prod γ)| := by
      have h := abs_add_le ((∫ z, f (Y z, Z z) ∂μ) - ∫ p, f p ∂(ν.prod γ)) (∫ p, f p ∂(ν.prod γ))
      rwa [sub_add_cancel] at h
    _ ≤ _ := add_le_add hb hQ


end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
