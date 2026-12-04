import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianSLB
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianDeBruijn
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianFisherControl

/-!
# First-order tightness of the unconstrained Shannon lower bound

The direct witness is calibrated by its distortion expansion. A small
slack in the quadratic adjustment to the Gaussian variance ensures
feasibility and can be sent to zero after taking the rate limit.
-/

open MeasureTheory Filter
open scoped ENNReal Topology Interval

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

theorem forwardGaussianDeBruijn_average
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hac : ξ ≪ volume) (hent : Integrable (llr ξ volume) ξ)
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    {s : Coordinates d → Coordinates d} (hweak : HasWeakScore ξ s)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ) (hms : Measurable s) :
    Tendsto (fun t => (forwardGaussianEntropy ξ t - entropyRelativeTo ξ volume) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ((∫ x, squaredError (s x) 0 ∂ξ) / 2)) := by
  let J := ∫ x, squaredError (s x) 0 ∂ξ
  have hmono := forwardGaussianFisher_antitone ξ hξ
  have hJ (t : ℝ) (ht : 0 < t) : forwardGaussianFisher ξ t ≤ J :=
    forwardGaussianFisher_le ξ s hweak hs ht hms
  have hJlim := (forwardGaussianFisher_tendsto ξ s hweak hs hms).div_const 2
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hJlim tendsto_const_nhds ?_ ?_
  · refine hp.mono fun t ht => ?_
    have hi := forwardGaussianFisher_intervalIntegrable ξ hmono hJ ht
    have h := intervalIntegral.integral_mono_on_of_le_Ioo ht.le
      (intervalIntegrable_const (c := forwardGaussianFisher ξ t)) hi
      (fun r hr => hmono hr.1 ht hr.2.le)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    rw [forwardGaussianDeBruijn_integral hD hE ξ hac hent hξ hmono hJ ht]
    apply (le_div_iff₀ ht).mpr
    linarith only [h, show forwardGaussianFisher ξ t / 2 * t = t * forwardGaussianFisher ξ t / 2 by ring]
  · refine hp.mono fun t ht => ?_
    have hi := forwardGaussianFisher_intervalIntegrable ξ hmono hJ ht
    have h := intervalIntegral.integral_mono_on_of_le_Ioo ht.le hi
      (intervalIntegrable_const (c := J)) (fun r hr => hJ r hr.1)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    rw [forwardGaussianDeBruijn_integral hD hE ξ hac hent hξ hmono hJ ht]
    apply (div_le_iff₀ ht).mpr
    linarith only [h, show J / 2 * t = t * J / 2 by ring]

theorem forwardGaussianSLB_finite_time
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d) (hd : 0 < d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hac : ξ ≪ volume) (hent : Integrable (llr ξ volume) ξ)
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    {s : Coordinates d → Coordinates d} (hweak : HasWeakScore ξ s)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ) (hms : Measurable s) {t : ℝ}
    (ht : 0 < t) :
    0 ≤ unconstrainedRateGap ξ (forwardGaussianMMSE ξ t) ∧
      unconstrainedRateGap ξ (forwardGaussianMMSE ξ t) ≤
        (1/2) * ∫ r in (0:ℝ)..t, forwardGaussianFisher ξ r - forwardGaussianFisher ξ t := by
  have hmono := forwardGaussianFisher_antitone ξ hξ
  have hJ (t : ℝ) (ht : 0 < t) := forwardGaussianFisher_le ξ s hweak hs ht hms
  have hi := forwardGaussianFisher_intervalIntegrable ξ hmono hJ ht
  obtain ⟨hl, hu⟩ := forwardGaussianSLB_entropy_upper hd ξ hac hent hξ ht
  refine ⟨hl, hu.trans_eq ?_⟩
  rw [forwardGaussianDeBruijn_integral hD hE ξ hac hent hξ hmono hJ ht,
    intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- The unconstrained Shannon lower bound has an error of `o(D)`. -/
theorem forwardGaussianSLB_gap_div_tendsto_zero
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d) (hd : 0 < d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hac : ξ ≪ volume) (hent : Integrable (llr ξ volume) ξ)
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    {s : Coordinates d → Coordinates d} (hweak : HasWeakScore ξ s)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ) (hms : Measurable s) :
    Tendsto (fun D => unconstrainedRateGap ξ D / D) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let J := ∫ x, squaredError (s x) 0 ∂ξ
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have hN : Tendsto (fun D : ℝ => D) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlimit := forwardGaussianFisher_tendsto ξ s hweak hs hms
  have hAvg := forwardGaussianDeBruijn_average hD hE ξ hac hent hξ hweak hs hms
  have hbounds (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ D : ℝ in 𝓝[>] 0, 0 ≤ unconstrainedRateGap ξ D / D ∧
        unconstrainedRateGap ξ D / D < ε := by
    let k := (J - (d : ℝ) * ε) / (d : ℝ)
    let T (D : ℝ) := D / ((d : ℝ) - k * D)
    have ht₀ : Tendsto (fun D : ℝ => (d : ℝ) - k * D) (𝓝[>] 0) (𝓝 (d : ℝ)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hN : Tendsto (fun x => k*x) _ _)
    have hpos := (tendsto_order.1 ht₀).1 0 hd'
    have hT : Tendsto T (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, (hp.and hpos).mono fun D h => div_pos h.1 h.2⟩
      change Tendsto ((fun D : ℝ => D) / (fun D => (d : ℝ) - k * D)) _ _
      simpa only [zero_div] using hN.div ht₀ hd'.ne'
    have hR : Tendsto (fun D => ((d : ℝ) - k * D)⁻¹) (𝓝[>] 0) (𝓝 ((d : ℝ)⁻¹)) :=
      ht₀.inv₀ hd'.ne'
    have hF := hR.mul (hlimit.comp hT)
    have hk : k < (d : ℝ)⁻¹ * J := by
      dsimp [k]
      rw [← div_eq_inv_mul]
      exact div_lt_div_of_pos_right (sub_lt_self _ (mul_pos hd' hε)) hd'
    have hF' := (tendsto_order.1 hF).1 k hk
    have he := ((hAvg.comp hT).mul hR).sub (tendsto_const_nhds (x := k / 2))
    have he' : J / 2 * (d : ℝ)⁻¹ - k / 2 < ε := by
      dsimp [k]
      field_simp
      nlinarith only [mul_pos hd' hε]
    have hEq := (tendsto_order.1 he).2 ε he'
    filter_upwards [hp, hpos, hF', hEq] with D hDp hden hf he
    have hTp : 0 < T D := div_pos hDp hden
    have hscale : T D * ((d : ℝ) - k * D) = D := div_mul_cancel₀ _ hden.ne'
    have hbudget : forwardGaussianMMSE ξ (T D) ≤ D := by
      rw [forwardGaussianMMSE_eq ξ hξ hTp]
      have hh : k * D ≤ T D * forwardGaussianFisher ξ (T D) := by
        calc
          _ ≤ (((d : ℝ) - k * D)⁻¹ * forwardGaussianFisher ξ (T D)) * D :=
            mul_le_mul_of_nonneg_right hf.le hDp.le
          _ = _ := by simp only [T, div_eq_mul_inv]; ring
      calc
        (d : ℝ) * T D - T D ^ 2 * forwardGaussianFisher ξ (T D) =
          T D * ((d : ℝ) - T D * forwardGaussianFisher ξ (T D)) := by ring
        _ ≤ T D * ((d : ℝ) - k * D) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hh _) hTp.le
        _ = D := hscale
    obtain ⟨hl, hu⟩ := forwardGaussianSLB_at_budget hd ξ hac hent hξ hTp hDp hbudget
    have ha : (d : ℝ) / 2 * (D / ((d : ℝ) * T D) - 1) = -(k / 2) * D := by
      dsimp [T]
      field_simp
      ring
    have hb : ((forwardGaussianEntropy ξ (T D) - entropyRelativeTo ξ volume) / T D) *
        ((d : ℝ) - k * D)⁻¹ - k / 2 =
      (forwardGaussianEntropy ξ (T D) - entropyRelativeTo ξ volume + -(k / 2) * D) / D := by
      rw [← div_eq_mul_inv
        ((forwardGaussianEntropy ξ (T D) - entropyRelativeTo ξ volume) / T D) ((d : ℝ) - k*D),
        div_div, hscale, add_div, mul_div_cancel_right₀ _ hDp.ne', sub_eq_add_neg]
    refine ⟨div_nonneg hl hDp.le, ?_⟩
    rw [ha] at hu
    exact (div_le_div_of_nonneg_right hu hDp.le).trans_lt (hb ▸ he)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact (hbounds 1 zero_lt_one).mono fun D h => ha.trans_le h.1
  · intro b hb
    exact (hbounds b hb).mono fun D h => h.2


/-- The explicit Lipschitz-score bound, with the stated distortion
remainder for its quadratic right-hand side. -/
theorem forwardGaussianSLB_lipschitz
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d) (hd : 0 < d)
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hac : ξ ≪ volume) (hent : Integrable (llr ξ volume) ξ)
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    {s : Coordinates d → Coordinates d} (hweak : HasWeakScore ξ s)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ) (hms : Measurable s) {L : ℝ}
    (hL : HasEuclideanLipschitzScore L s) :
    (∀ t > 0, 0 ≤ unconstrainedRateGap ξ (forwardGaussianMMSE ξ t) ∧
      unconstrainedRateGap ξ (forwardGaussianMMSE ξ t) ≤ (d : ℝ) * L^2 / 2 * t^2) ∧
    ∃ C ≥ (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] 0,
      |(d : ℝ) * L^2 / 2 * t^2 - L^2 / (2 * (d : ℝ)) * (forwardGaussianMMSE ξ t)^2| ≤
        C * (forwardGaussianMMSE ξ t)^3 := by
  let J := ∫ x, squaredError (s x) 0 ∂ξ
  have hJ₀ : 0 ≤ J := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJ (t : ℝ) (ht : 0 < t) : forwardGaussianFisher ξ t ≤ J :=
    forwardGaussianFisher_le ξ s hweak hs ht hms
  have hmono := forwardGaussianFisher_antitone ξ hξ
  constructor
  · intro t ht
    obtain ⟨hl, hu⟩ := forwardGaussianSLB_finite_time hD hE hd ξ hac hent hξ hweak hs hms ht
    have hL' := (forwardGaussianFisher_lipschitz_bound ξ hξ hweak hs hms hL ht).2
    have hi := forwardGaussianFisher_intervalIntegrable ξ hmono hJ ht
    have h := intervalIntegral.integral_mono_on_of_le_Ioo ht.le
      (hi.sub (intervalIntegrable_const (c := forwardGaussianFisher ξ t)))
      (intervalIntegrable_const (c := (d : ℝ) * L^2 * t)) (fun r hr => by
        have hb := hJ r hr.1
        change J - forwardGaussianFisher ξ t ≤ (d : ℝ) * L^2 * t at hL'
        linarith only [hb, hL'])
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    refine ⟨hl, hu.trans ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_)⟩
    ring
  · have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    refine ⟨8 * L^2 * J / (d : ℝ)^3, by positivity, ?_⟩
    have hN : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hSmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t * J < (d : ℝ) / 2 := by
      have hh : Tendsto (fun t : ℝ => t * J) (𝓝[>] 0) (𝓝 0) := by
        simpa using hN.mul_const J
      exact (tendsto_order.1 hh).2 _ (by positivity)
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    filter_upwards [hpos, hSmall] with t ht hSmall
    let D := forwardGaussianMMSE ξ t
    let F := forwardGaussianFisher ξ t
    have hBrown : D = (d : ℝ) * t - t^2 * F := forwardGaussianMMSE_eq ξ hξ ht
    have hF₀ : 0 ≤ F := forwardGaussianFisher_nonneg ξ t
    have hFJ : F ≤ J := hJ t ht
    have hdD : 0 ≤ D := by
      letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      exact (forwardGaussianMMSE_pos ξ hac hξ ht).le
    have hDu : D ≤ (d : ℝ) * t := by
      rw [hBrown]
      exact sub_le_self _ (mul_nonneg (sq_nonneg _) hF₀)
    have hDl : (d : ℝ) * t / 2 ≤ D := by
      have hf := (mul_le_mul_of_nonneg_left hFJ (le_of_lt ht)).trans hSmall.le
      have htF := mul_le_mul_of_nonneg_left hf (le_of_lt ht)
      rw [hBrown]
      nlinarith only [htF]
    have htime : t ≤ 2 * D / (d : ℝ) := (le_div_iff₀ hd').mpr (by linarith only [hDl])
    have hFac :
        (d : ℝ) * L^2 / 2 * t^2 - L^2 / (2 * (d : ℝ)) * D^2 =
          L^2 / (2 * (d : ℝ)) * ((d : ℝ) * t - D) * ((d : ℝ) * t + D) := by
      field_simp
      ring
    change |(d : ℝ) * L^2 / 2 * t^2 - L^2 / (2 * (d : ℝ)) * D^2| ≤ _
    have hsum : 0 ≤ (d : ℝ) * t + D := add_nonneg (mul_nonneg hd'.le ht.le) hdD
    have hFac_nonneg : 0 ≤ L^2 / (2 * (d : ℝ)) * ((d : ℝ) * t - D) * ((d : ℝ) * t + D) := by
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hDu)) hsum
    rw [hFac, abs_of_nonneg hFac_nonneg]
    have hA : (d : ℝ) * t - D ≤ t^2 * J := by
      rw [hBrown, sub_sub_cancel]
      exact mul_le_mul_of_nonneg_left hFJ (sq_nonneg _)
    have hB : (d : ℝ) * t + D ≤ 2 * (d : ℝ) * t := by linarith only [hDu]
    have hC := mul_le_mul hA hB hsum
      (mul_nonneg (sq_nonneg _) hJ₀)
    have h₂ : 0 ≤ L^2 / (2 * (d : ℝ)) := by positivity
    calc
      L^2 / (2 * (d : ℝ)) * ((d : ℝ) * t - D) * ((d : ℝ) * t + D) ≤
          L^2 / (2 * (d : ℝ)) * ((t^2 * J) * (2 * (d : ℝ) * t)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hC h₂
      _ = L^2 * J * t^3 := by field_simp
      _ ≤ L^2 * J * (2 * D / (d : ℝ))^3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht.le htime 3) (mul_nonneg (sq_nonneg _) hJ₀)
      _ = _ := by field_simp; ring

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
