import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.CompactTransport
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.RdpLocalizationCoordinates

/-!
# Identification of transport fields from compact-test limits

Taylor expansion relates normalized changes in test expectations to
Hilbert-space pairings of common-source transport fields.
-/

open MeasureTheory Filter
open scoped InnerProductSpace ContDiff Topology ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

private theorem derivative_eq_coordinate_pair (φ : Coordinates d → ℝ) (x v : Coordinates d) :
    fderiv ℝ φ x v = ∑ i, v i * posteriorTestGradient φ x i := by
  have hv : (∑ i : Fin d, v i • Pi.single i (1 : ℝ)) = v := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  conv_lhs => rw [← hv, map_sum]
  simp [posteriorTestGradient, smul_eq_mul]

theorem compactTestGradient_memLp (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (φ : Coordinates d → ℝ) (hc : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ) (i : Fin d) :
    MemLp (fun x => posteriorTestGradient φ x i) 2 ξ := by
  have hcont := (posteriorTestGradient_contDiff φ hc i).continuous
  obtain ⟨B, hB⟩ := (posteriorTestGradient_hasCompactSupport φ hK i).exists_bound_of_continuous hcont
  exact MemLp.of_bound hcont.aestronglyMeasurable B (ae_of_all _ hB)

/-- Integrate the quadratic Taylor error against the actual source. -/
theorem compact_test_transport_pairing_error (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (φ : Coordinates d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ)
    (hx : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : Coordinates d → Coordinates d) (hT : Measurable T)
        (h₂ : ∀ i, MemLp (fun x => T x i) 2 ξ),
      |(∫ x, φ (T x) ∂ξ) - (∫ x, φ x ∂ξ) -
        (∫ x, ∑ i, (T x i - x i) * posteriorTestGradient φ x i ∂ξ)| ≤
        C * (∫ x, squaredError (T x) x ∂ξ) := by
  obtain ⟨C,hC,hR⟩ := test_linear_error_bound φ hφ hK
  refine ⟨C,hC,?_⟩
  intro T hT h₂
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuous hφ.continuous
  have hf : Integrable φ ξ := (integrable_const B).mono' hφ.continuous.aestronglyMeasurable (ae_of_all _ hB)
  have hfT : Integrable (fun x => φ (T x)) ξ := (integrable_const B).mono'
    (hφ.continuous.measurable.comp hT).aestronglyMeasurable (ae_of_all _ fun x => hB (T x))
  have hp : Integrable (fun x => ∑ i, (T x i - x i) * posteriorTestGradient φ x i) ξ :=
    integrable_finsetSum _ fun i _ => ((h₂ i).sub (hx i)).integrable_mul (compactTestGradient_memLp ξ φ hφ hK i)
  have he : Integrable (fun x => squaredError (T x) x) ξ :=
    integrable_finsetSum _ fun i _ => ((h₂ i).sub (hx i)).integrable_sq
  have hr (x : Coordinates d) :
      ‖φ (T x) - φ x - ∑ i, (T x i - x i) * posteriorTestGradient φ x i‖ ≤ C * squaredError (T x) x := by
    have ht := hR x (T x - x)
    rw [show x + (T x-x) = T x by abel, derivative_eq_coordinate_pair φ x (T x-x)] at ht
    simp only [Pi.sub_apply] at ht
    have hnorm := pow_le_pow_left₀ (norm_nonneg _) (coordinate_norm_le_sqrt_squaredError (T x-x)) 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hnorm
    have hnorm' : ‖T x - x‖^2 ≤ squaredError (T x-x) 0 := by
      simpa only [squaredError, Pi.zero_apply, sub_zero] using hnorm
    have hident : squaredError (T x-x) 0 = squaredError (T x) x := by
      simp only [squaredError, Pi.sub_apply, Pi.zero_apply, sub_zero]
    rw [hident] at hnorm'
    exact ht.trans (mul_le_mul_of_nonneg_left hnorm' hC)
  have hb := norm_integral_le_of_norm_le (he.const_mul C) (ae_of_all _ hr)
  have hδ : Integrable (fun x => φ (T x) - φ x) ξ := hfT.sub hf
  rw [integral_sub hδ hp, integral_sub hfT hf, integral_const_mul, Real.norm_eq_abs] at hb
  exact hb

/-- Actual normalized displacement for a family of maps from the source. -/
def transportDisplacementLp (ξ : Measure (Coordinates d)) (D : ℝ)
    (T : Coordinates d → Coordinates d)
    (hx : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    (hT : ∀ i, MemLp (fun x => T x i) 2 ξ) : Lp (EuclideanSpace ℝ (Fin d)) 2 ξ :=
  coordinateDisplacementLp (fun x => D⁻¹ • (T x-x)) fun i =>
    ((hT i).sub (hx i)).const_mul D⁻¹

theorem transportDisplacementLp_norm_sq (ξ : Measure (Coordinates d)) (D : ℝ)
    (T : Coordinates d → Coordinates d)
    (hx : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    (hT : ∀ i, MemLp (fun x => T x i) 2 ξ) :
    ‖transportDisplacementLp ξ D T hx hT‖^2 = (∫ x, squaredError (T x) x ∂ξ) / D^2 := by
  unfold transportDisplacementLp
  rw [coordinateDisplacementLp_norm_sq]
  have hpoint (x : Coordinates d) :
      squaredError (D⁻¹ • (T x-x)) 0 = (D^2)⁻¹ * squaredError (T x) x := by
    simp only [squaredError, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply,
      sub_zero, mul_pow, inv_pow, Finset.mul_sum]
  simp_rw [hpoint]
  rw [integral_const_mul, div_eq_mul_inv, mul_comm]

/-- If the displacement energy stays bounded, the compact-test limit
depends only on the target law and identifies the corresponding
normalized Hilbert-space pairing. -/
theorem transportDisplacementLp_pairing_limit_iff
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hx : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    (T : ℝ → Coordinates d → Coordinates d) (hTm : ∀ D, Measurable (T D))
    (hT : ∀ D i, MemLp (fun x => T D x i) 2 ξ)
    (hBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ D : ℝ in 𝓝[>] 0,
      ‖transportDisplacementLp ξ D (T D) hx (hT D)‖^2 ≤ B)
    (φ : Coordinates d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ)
    {a : ℝ} :
    Tendsto
      (fun D => ((∫ x, φ x ∂ (ξ.map (T D))) - ∫ x, φ x ∂ξ) / D)
      (𝓝[>] 0) (𝓝 a) ↔
    Tendsto (fun D =>
      ⟪transportDisplacementLp ξ D (T D) hx (hT D),
      coordinateDisplacementLp (posteriorTestGradient φ) (compactTestGradient_memLp ξ φ hφ hK)⟫_ℝ)
      (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨C,hC,hR⟩ := compact_test_transport_pairing_error ξ φ hφ hK hx
  obtain ⟨B,hB,hBound⟩ := hBound
  let e (D : ℝ) := (∫ x, φ (T D x) ∂ξ) - (∫ x, φ x ∂ξ)
  let p (D : ℝ) := ∫ x, ∑ i, (T D x i - x i) * posteriorTestGradient φ x i ∂ξ
  have hLaw (D : ℝ) : ((∫ x, φ x ∂(ξ.map (T D))) - ∫ x, φ x ∂ξ) / D = e D / D := by
    unfold e
    rw [integral_map (hTm D).aemeasurable hφ.continuous.aestronglyMeasurable]
  have hpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have hcap : ∀ᶠ D : ℝ in 𝓝[>] 0, |e D/D - p D/D| ≤ C*B*D := by
    filter_upwards [hBound,hpos] with D hE hD
    have hR' := hR (T D) (hTm D) (hT D)
    rw [transportDisplacementLp_norm_sq] at hE
    have he' := (div_le_iff₀ (sq_pos_of_pos hD)).mp hE
    rw [← sub_div, abs_div, abs_of_pos hD]
    apply (div_le_iff₀ hD).mpr
    have hmul := mul_le_mul_of_nonneg_left he' hC
    nlinarith only [hR',hmul]
  have htop : Tendsto (fun D : ℝ => C*B*D) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun D : ℝ => D) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using h₀.const_mul (C*B)
  have hr : Tendsto (fun D => e D/D - p D/D) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero'
      (Eventually.of_forall fun _ => abs_nonneg _) hcap htop)
  have hPair (D : ℝ) :
      ⟪transportDisplacementLp ξ D (T D) hx (hT D),
        coordinateDisplacementLp (posteriorTestGradient φ) (compactTestGradient_memLp ξ φ hφ hK)⟫_ℝ =
        p D / D := by
    unfold transportDisplacementLp
    rw [coordinateDisplacementLp_inner, div_eq_inv_mul]
    dsimp only [p]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro hTest
    have he := hTest.congr hLaw
    have hpr : Tendsto (fun D => p D / D) (𝓝[>] 0) (𝓝 a) := by
      have hh := he.sub hr
      simp only [sub_zero] at hh
      refine hh.congr fun D => ?_
      change e D / D - (e D / D - p D / D) = p D / D
      ring
    exact hpr.congr fun D => (hPair D).symm
  · intro hP
    have hpr := hP.congr hPair
    have he : Tendsto (fun D => e D / D) (𝓝[>] 0) (𝓝 a) := by
      have hh := hpr.add hr
      simp only [add_zero] at hh
      refine hh.congr fun D => ?_
      change p D / D + (e D / D - p D / D) = e D / D
      ring
    exact he.congr fun D => (hLaw D).symm

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
