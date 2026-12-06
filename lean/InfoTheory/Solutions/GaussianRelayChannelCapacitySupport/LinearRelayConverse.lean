import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.LinearReferenceConverse

open Filter MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

open InfoTheory.Problems.GaussianRelayChannelCapacity
open InfoTheory.GaussianRelayLinearBridge (linearRelay_logDet_le relayMatrix_of_isLinearRelay)
open Bridge (relay_errProb_lintegral_eq_prod relay_power_lintegral_eq_awgnNoise)

private theorem measurable_mulVec {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (D.mulVec : (Fin n → ℝ) → (Fin n → ℝ)) := by
  apply measurable_pi_iff.mpr
  intro i
  unfold mulVec dotProduct
  fun_prop

private theorem fixed_genie_error {n M : ℕ} (hM : 0 < M)
    (x : Fin M → Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (dec : (Fin n → ℝ) → Fin M) (hdec : Measurable dec) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : ε < δ)
    (herror : (M : ℝ≥0∞)⁻¹ * ∑ m, ((awgnNoise n 1).prod (awgnNoise n 1))
      {p | dec (x m + D *ᵥ p.1 + p.2) ≠ m} ≤ ENNReal.ofReal ε) :
    ∃ zr : Fin n → ℝ, (M : ℝ≥0∞)⁻¹ * ∑ m, (awgnNoise n 1)
      {z | dec (x m + D *ᵥ zr + z) ≠ m} ≤ ENNReal.ofReal δ := by
  classical
  let μ := awgnNoise n 1
  let S (m : Fin M) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {p | dec (x m + D *ᵥ p.1 + p.2) ≠ m}
  have hS (m : Fin M) : MeasurableSet (S m) := by
    have h : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => x m + D *ᵥ p.1 + p.2) :=
      (measurable_const.add ((measurable_mulVec D).comp measurable_fst)).add measurable_snd
    exact ((hdec.comp h) (measurableSet_singleton m)).compl
  let E (zr : Fin n → ℝ) := (M : ℝ≥0∞)⁻¹ * ∑ m, μ {z | dec (x m + D *ᵥ zr + z) ≠ m}
  have hmeas (m : Fin M) : Measurable (fun zr => μ {z | dec (x m + D *ᵥ zr + z) ≠ m}) :=
    measurable_measure_prodMk_left (hS m)
  have hE : (∫⁻ zr, E zr ∂μ) = (M : ℝ≥0∞)⁻¹ * ∑ m, (μ.prod μ) (S m) := by
    unfold E
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun m _ => hmeas m)]
    rw [lintegral_finsetSum' _ (fun m _ => (hmeas m).aemeasurable)]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    exact (Measure.prod_apply (hS m)).symm
  by_contra! hcontra
  have hδ' : ENNReal.ofReal δ ≤ ∫⁻ zr, E zr ∂μ := by
    simpa only [lintegral_const, measure_univ, mul_one] using
      (lintegral_mono (μ := μ) (fun zr => (hcontra zr).le) :
        (∫⁻ _ : Fin n → ℝ, ENNReal.ofReal δ ∂μ) ≤ ∫⁻ zr, E zr ∂μ)
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (hε.trans_lt hδ)).mpr hδ))
    (hδ'.trans (hE.trans_le herror))

/-- At unit gains, the linear relay cannot deliver more than one nat per
two units of source plus relay power. -/
theorem unit_linear_rate_bound (P₁ P₂ R : ℝ) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (_hR : 0 < R)
    (h : IsGaussianRelayAchievable true 1 1 1 P₁ P₂ R) :
    (2 * Real.log 2) * R ≤ P₁ + P₂ := by
  classical
  have hrate := Bridge.rate_le_of_eventually_converse (R := R) (K := (P₁ + P₂)/2) (c := 1)
    (by positivity) (by
      intro δ hδ hδ₁
      obtain ⟨N, _, hc⟩ := h.2 (δ / 2) (by positivity)
      filter_upwards [eventually_ge_atTop N] with n hn
      let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
      have hM : 0 < M := Nat.zero_lt_one.trans_le (le_max_left _ _)
      let m₀ : Fin M := ⟨0,hM⟩
      obtain ⟨enc, relay, dec, hlin, _, hdec, hsource, hrelay, herror⟩ := hc n hn
      obtain ⟨D, hD, hmap⟩ := relayMatrix_of_isLinearRelay (hlin rfl)
      let x := fun m : Fin M => (1 + D) *ᵥ enc m
      have hx (m : Fin M) (zr z : Fin n → ℝ) :
          (fun i => 1 * enc m i + 1 * relay i
            (fun j => 1 * enc m ⟨j.1, Nat.lt_trans j.2 i.2⟩ + zr ⟨j.1, Nat.lt_trans j.2 i.2⟩)
              + z i) = x m + D *ᵥ zr + z := by
        funext i
        simp only [one_mul]
        change enc m i + relay i (fun j => (enc m + zr) ⟨j.1, Nat.lt_trans j.2 i.2⟩) + z i = _
        rw [← hmap (enc m + zr) i]
        simp [x, add_mulVec, one_mulVec, mulVec_add, add_assoc]
      have hpower : (D * D.transpose).trace ≤ (n : ℝ) * P₂ := by
        apply linear_relay_noise_trace_le D (enc m₀) hP₂.le
        rw [← relay_power_lintegral_eq_awgnNoise]
        · have he (zr : Fin n → ℝ) (i : Fin n) :
              (D *ᵥ (enc m₀ + zr)) i = relay i
                (fun j => enc m₀ ⟨j.1, Nat.lt_trans j.2 i.2⟩ + zr ⟨j.1, Nat.lt_trans j.2 i.2⟩) :=
            hmap (enc m₀ + zr) i
          simpa only [one_mul, he] using hrelay m₀
        · apply Finset.measurable_sum
          intro i _
          exact ((measurable_pi_apply i).comp
            ((measurable_mulVec D).comp (measurable_const.add measurable_id))).pow_const _
      have hE : (M : ℝ≥0∞)⁻¹ * ∑ m, ((awgnNoise n 1).prod (awgnNoise n 1))
          {p | dec (x m + D *ᵥ p.1 + p.2) ≠ m} ≤ ENNReal.ofReal (δ / 2) := by
        convert herror using 2
        apply Finset.sum_congr rfl
        intro m _
        have hd : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => x m + D *ᵥ p.1 + p.2) :=
          (measurable_const.add ((measurable_mulVec D).comp measurable_fst)).add measurable_snd
        have hs : MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | dec (x m + D *ᵥ p.1 + p.2) ≠ m} :=
          ((hdec.comp hd) (measurableSet_singleton m)).compl
        rw [← relay_errProb_lintegral_eq_prod hs]
        apply lintegral_congr
        intro zr
        apply lintegral_congr
        intro z
        rw [← hx m zr z]
      obtain ⟨zr, herr⟩ := fixed_genie_error hM x D dec hdec (ε := δ / 2) (δ := δ) (by positivity) (by linarith only [hδ]) hE
      let dec' := fun y => dec (y + D *ᵥ zr)
      have hdec' : Measurable dec' := hdec.comp (measurable_id.add_const _)
      have hs := gaussian_linear_reference_converse hM x dec' hdec'
      let E : ℝ≥0∞ := (M : ℝ≥0∞)⁻¹ * ∑ m, (awgnNoise n 1)
        {z | dec (x m + D *ᵥ zr + z) ≠ m}
      have hEr : E.toReal ≤ δ :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top herr).trans_eq (ENNReal.toReal_ofReal hδ.le)
      have hhs : (1 - E.toReal) * Real.log (M : ℝ) ≤
          (1 / 2) * Real.log (1 + empiricalMoment x).det + 1 := by
        simpa only [E, dec', add_right_comm] using hs
      have hmat : empiricalMoment x = (1 + D) * empiricalMoment enc * star (1 + D) := by
        rw [← mulVec_empiricalMoment, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [hmat] at hhs
      have hlog := linearRelay_logDet_le D (empiricalMoment enc) hD (empiricalMoment_posSemidef enc)
      have hstar : star D = D.transpose := by simp [Matrix.star_eq_conjTranspose]
      rw [hstar] at hlog
      have htr := empiricalMoment_trace_le enc hM hsource
      have hM' : (1 : ℝ) ≤ M := by exact_mod_cast (Nat.succ_le_of_lt hM)
      calc
        _ ≤ (1 - δ) * Real.log (M : ℝ) :=
          mul_le_mul_of_nonneg_left (Bridge.log_max_one_floor_rpow_two_ge n R) (by linarith)
        _ ≤ (1 - E.toReal) * Real.log (M : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hEr]) (Real.log_nonneg hM')
        _ ≤ _ := hhs.trans (by nlinarith only [htr,hpower,hlog]))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh := (le_div_iff₀ hlog).mp hrate
  nlinarith only [hh]

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
