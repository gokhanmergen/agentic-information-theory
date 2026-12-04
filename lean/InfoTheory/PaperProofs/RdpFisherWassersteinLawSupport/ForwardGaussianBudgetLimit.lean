import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianRDPWitness

/-!
# Distortion and perception calibration at a fixed profile parameter

The exact witness costs are compared at the calibrated variance.
A positive slack in the variance correction ensures the distortion
inequality, and a positive gap between the interpolation and requested
profile parameters ensures the perception inequality for positive
budgets. Perfect perception uses the return map itself.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

theorem forwardGaussianRDP_fixed_interpolation
    (hD : RioulPositiveTimeDeBruijn d) (hE : RioulGaussianEntropyEndpoint d) (hd : 0 < d)
    [Nonempty (Fin d)] (hF : FriedrichsApproximationL2 (Fin d))
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] (A : ForwardSobolevSource ξ)
    (T : ℝ → Coordinates d → Coordinates d) (hT : ∀ t > 0, Measurable (T t))
    (hmap : ∀ t > 0, (forwardGaussianLaw ξ t).map (T t) = ξ)
    (hQ : Tendsto (fun t => forwardGaussianTransportBias ξ t (T t) / t^2) (𝓝[>] (0 : ℝ))
      (𝓝 (posteriorFisherEnergy ξ A.score / 4)))
    {a α : ℝ} (ha : 0 ≤ a) (hbudget : (a = 0 ∧ α = 0) ∨ a < α) {ε : ℝ} (hε : 0 < ε) :
    let J := posteriorFisherEnergy ξ A.score
    let P (D : ℝ) := α^2 * (D^2 * J / (4*(d : ℝ)^2))
    ∀ᶠ D in 𝓝[>] (0 : ℝ), (feasiblePerceptualJointLaws ξ D (P D)).Nonempty ∧
      0 ≤ perceptualRateGap ξ D (P D) ∧
      perceptualRateGap ξ D (P D) / D < J / (8*(d : ℝ)) * (1-a)^2 + ε := by
  let J := posteriorFisherEnergy ξ A.score
  let P (D : ℝ) := α^2 * (D^2 * J / (4*(d : ℝ)^2))
  let C := J / (8*(d : ℝ)) * (1-a)^2
  let F := forwardGaussianFisher ξ
  let Q (t : ℝ) := forwardGaussianTransportBias ξ t (T t)
  let E (t : ℝ) := forwardGaussianEntropy ξ t - entropyRelativeTo ξ volume
  let κ := J - (1-a)^2 * (J/4)
  let k := κ / (d : ℝ) - ε
  let n (D : ℝ) := (d : ℝ) - k * D
  let t (D : ℝ) := D / n D
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hJ : 0 < J := weakScore_energy_pos ξ A.second_moment hd A.score (A.hasWeakScore hF) A.score_memLp
  obtain ⟨s, hms, hws, hs, hJ'⟩ := A.exists_measurable_score hF
  have hF₀ := forwardGaussianFisher_tendsto ξ s hws hs hms
  have hE₀ := forwardGaussianDeBruijn_average hD hE ξ A.ac A.finite_entropy A.second_moment hws hs hms
  rw [hJ'] at hF₀ hE₀
  have hpos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have hId : Tendsto (fun D : ℝ => D) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hn : Tendsto n (𝓝[>] 0) (𝓝 (d : ℝ)) := by
    simpa [n] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hId :
      Tendsto (fun x => k*x) _ _)
  have hnpos := (tendsto_order.1 hn).1 0 hd'
  have ht : Tendsto t (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, (hpos.and hnpos).mono fun D hp => div_pos hp.1 hp.2⟩
    change Tendsto ((fun D : ℝ => D) / n) _ _
    simpa only [zero_div] using hId.div hn hd'.ne'
  have hinv := hn.inv₀ hd'.ne'
  have hDist := (hF₀.comp ht).sub ((hQ.comp ht).const_mul ((1-a)^2))
  have hDist' := (tendsto_order.1 (hDist.mul hinv)).1 k (by
    change κ / (d : ℝ) - ε < (J - (1-a)^2*(J/4)) * (d : ℝ)⁻¹
    rw [← div_eq_mul_inv]
    exact sub_lt_self _ hε)
  have hI := ((hE₀.comp ht).mul hinv).sub (tendsto_const_nhds (x := k/2))
  have hI' : J/2 * (d : ℝ)⁻¹ - k/2 < C + ε := by
    change J/2 * (d : ℝ)⁻¹ - k/2 < C + ε
    have hh : J/2 * (d : ℝ)⁻¹ - k/2 = C + ε/2 := by
      dsimp [k, κ, C]
      field_simp
      ring
    rw [hh]
    linarith
  have hIlim := (tendsto_order.1 hI).2 (C+ε) hI'
  have hper : ∀ᶠ D in 𝓝[>] (0 : ℝ), a^2 * Q (t D) ≤ P D := by
    rcases hbudget with ⟨rfl, rfl⟩ | hlt
    · exact Eventually.of_forall fun D => by simp [P]
    · have hc := (((hQ.comp ht).mul (hinv.pow 2)).const_mul (a^2))
      have hstrict : a^2 * (J/4 * ((d : ℝ)⁻¹)^2) < α^2 * (J / (4*(d : ℝ)^2)) := by
        have hs := sq_lt_sq₀ ha (ha.trans hlt.le) |>.mpr hlt
        have hp := mul_lt_mul_of_pos_right hs (by positivity : 0 < J / (4*(d : ℝ)^2))
        have he : J/4 * ((d : ℝ)⁻¹)^2 = J / (4*(d : ℝ)^2) := by field_simp
        rwa [he]
      filter_upwards [hpos, hnpos, (tendsto_order.1 hc).2 _ hstrict] with D hDp hnp hcost
      change a^2 * (Q (t D) / (t D)^2 * (n D)⁻¹^2) < α^2 * (J / (4*(d : ℝ)^2)) at hcost
      have hR : Q (t D) / (t D)^2 * (n D)⁻¹^2 = Q (t D) / D^2 := by
        rw [inv_pow, ← div_eq_mul_inv, div_div, ← mul_pow, show t D * n D = D from div_mul_cancel₀ _ hnp.ne']
      rw [hR] at hcost
      have hB := (div_le_iff₀ (sq_pos_of_pos hDp)).mp
        (show a^2 * Q (t D) / D^2 ≤ _ from by simpa only [mul_div_assoc] using hcost.le)
      change a^2 * Q (t D) ≤ α^2 * (D^2 * J / (4*(d : ℝ)^2))
      linarith only [hB, show α^2 * (J / (4 * (d : ℝ)^2)) * D^2 =
        α^2 * (D^2 * J / (4 * (d : ℝ)^2)) by ring]
  filter_upwards [hpos, hnpos, hDist', hIlim, hper] with D hDp hnp hC hI hP
  have htp : 0 < t D := div_pos hDp hnp
  have hscale : t D * n D = D := div_mul_cancel₀ _ hnp.ne'
  have hdist : forwardGaussianMMSE ξ (t D) + (1-a)^2 * Q (t D) ≤ D := by
    change k < (F (t D) - (1-a)^2 * (Q (t D) / (t D)^2)) * (n D)⁻¹ at hC
    have h := mul_le_mul_of_nonneg_right hC.le hDp.le
    have h' : k * D ≤ t D * (F (t D) - (1-a)^2 * (Q (t D) / (t D)^2)) := by
      let v := F (t D) - (1-a)^2 * (Q (t D) / (t D)^2)
      calc
        k * D ≤ v * (n D)⁻¹ * D := h
        _ = (D * (n D)⁻¹) * v := by ring
        _ = t D * v := congrArg (fun u => u * v) (div_eq_mul_inv D (n D)).symm
    rw [forwardGaussianMMSE_eq ξ A.second_moment htp]
    calc
      _ = t D * ((d : ℝ) - t D * (F (t D) - (1-a)^2 * (Q (t D) / (t D)^2))) := by
        field_simp [htp.ne']
        ring
      _ ≤ t D * ((d : ℝ) - k * D) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left h' _) htp.le
      _ = D := hscale
  let m := forwardGaussianInterpolant ξ (t D) a (T (t D))
  have hM := forwardGaussianPosteriorMap_measurable ξ A.second_moment htp
  have hm : Measurable m := by
    apply measurable_pi_iff.mpr
    intro i
    change Measurable (fun y => (1-a) * T (t D) y i + a * forwardGaussianPosteriorMap ξ (t D) y i)
    exact (((measurable_pi_apply i).comp (hT _ htp)).const_mul (1-a)).add
      (((measurable_pi_apply i).comp hM).const_mul a)
  have hT₂ (i : Fin d) : MemLp (fun y => T (t D) y i) 2 (forwardGaussianLaw ξ (t D)) :=
    (A.second_moment i).comp_measurePreserving ⟨hT _ htp, hmap _ htp⟩
  have hm₂ (i : Fin d) : MemLp (fun y => m y i) 2 (forwardGaussianLaw ξ (t D)) :=
    ((hT₂ i).const_mul _).add ((forwardGaussianPosteriorMap_memLp ξ A.second_moment htp i).const_mul _)
  obtain ⟨hmD, hmP⟩ := forwardGaussianInterpolant_costs ξ A.second_moment htp a (hT _ htp) (hmap _ htp)
  have hW := forwardGaussianWitness_mem_feasible ξ A.second_moment htp hm hm₂
    (hmD.trans_le hdist) (hmP.trans (ENNReal.ofReal_le_ofReal hP))
  obtain ⟨hl, hu⟩ := forwardGaussianPerceptualRateGap_le hd ξ A htp hDp hm hW
  refine ⟨⟨_, hW⟩, hl, ?_⟩
  have ha' : (d : ℝ)/2 * (D / ((d : ℝ) * t D) - 1) = -(k/2)*D := by
    dsimp [t, n]
    field_simp
    ring
  rw [ha'] at hu
  have hb : E (t D) / t D * (n D)⁻¹ - k/2 = (E (t D) + -(k/2)*D) / D := by
    rw [← div_eq_mul_inv (E (t D) / t D) (n D), div_div, hscale, add_div,
      mul_div_cancel_right₀ _ hDp.ne', sub_eq_add_neg]
  exact (div_le_div_of_nonneg_right hu hDp.le).trans_lt (hb ▸ hI)

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
