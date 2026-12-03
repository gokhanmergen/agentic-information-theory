import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Thresholds

/-!
# Corollary 1: the small-`ε` leading-coefficient dichotomy

`M_d(ε) / (ε log₂(1/ε)) → 1` for `d = 2` and `→ 2` for `d ≥ 3`, while
`M_d^c(ε) / (ε log₂(1/ε)) → 2` for every `d ≥ 2` (as `ε → 0⁺`), with `M_d`, `M_d^c` the
suprema over all finite alphabets (`miModulus`, `cmiModulus`).
-/

open scoped BigOperators Topology
open InfoTheory InfoTheory.Bridge Filter

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

section Dichotomy

/-- `L(ε) = log₂(1/ε)`. -/
noncomputable def logInv (ε : ℝ) : ℝ := log2 (1 / ε)

lemma logInv_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : 0 < logInv ε := by
  unfold logInv log2
  exact div_pos (Real.log_pos ((one_lt_div h0).mpr h1)) (Real.log_pos (by norm_num))

lemma nplp_eq_mul_logInv {ε : ℝ} (h0 : 0 < ε) : negPLogP ε = ε * logInv ε := by
  unfold negPLogP logInv log2
  simp only [show ¬ (ε ≤ 0) from not_le.mpr h0, ↓reduceIte]
  rw [one_div, Real.log_inv]
  ring

lemma nplp_one_sub_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    0 ≤ negPLogP (1 - ε) ∧ negPLogP (1 - ε) ≤ ε / Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < 1 - ε := by linarith
  refine ⟨?_, ?_⟩
  · unfold negPLogP log2
    simp only [show ¬ (1 - ε ≤ 0) from not_le.mpr hpos, ↓reduceIte]
    have : Real.log (1 - ε) ≤ 0 := Real.log_nonpos hpos.le (by linarith)
    have := div_nonpos_of_nonpos_of_nonneg this hl.le
    nlinarith
  · unfold negPLogP log2
    simp only [show ¬ (1 - ε ≤ 0) from not_le.mpr hpos, ↓reduceIte]
    have h := Real.one_sub_inv_le_log_of_pos hpos
    have : -(1 - ε) * (Real.log (1 - ε) / Real.log 2) = (-(1 - ε) * Real.log (1 - ε)) / Real.log 2 := by
      ring
    rw [this, div_le_div_iff_of_pos_right hl]
    have e : (1 - ε) * (1 - (1 - ε)⁻¹) = -ε := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left h hpos.le]

/-- `ε L ≤ h(ε) ≤ ε L + ε / ln 2` on `(0, 1)`. -/
lemma binaryEntropy_bounds {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ε * logInv ε ≤ binaryEntropy ε ∧ binaryEntropy ε ≤ ε * logInv ε + ε / Real.log 2 := by
  unfold binaryEntropy
  rw [nplp_eq_mul_logInv h0]
  have := nplp_one_sub_le h0.le h1
  constructor <;> linarith [this.1, this.2]

lemma tendsto_inv_logInv : Tendsto (fun ε => (logInv ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Tendsto (fun ε : ℝ => -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h2 : Tendsto logInv (𝓝[>] 0) atTop := by
    have : logInv = fun ε => -Real.log ε / Real.log 2 := by
      funext ε; unfold logInv log2; rw [one_div, Real.log_inv]
    rw [this]
    exact h1.atTop_div_const hl
  exact h2.inv_tendsto_atTop

/-- Squeeze: `c ε L - K ε ≤ f(ε) ≤ c ε L + K ε` near `0⁺` implies `f / (ε L) → c`. -/
lemma ratio_tendsto {f : ℝ → ℝ} {c K ε0 : ℝ} (hε0 : 0 < ε0)
    (hlow : ∀ ε, 0 < ε → ε < ε0 → c * (ε * logInv ε) - K * ε ≤ f ε)
    (hup : ∀ ε, 0 < ε → ε < ε0 → f ε ≤ c * (ε * logInv ε) + K * ε) :
    Tendsto (fun ε => f ε / (ε * logInv ε)) (𝓝[>] 0) (𝓝 c) := by
  have hT := tendsto_inv_logInv
  have hlo : Tendsto (fun ε => c - K * (logInv ε)⁻¹) (𝓝[>] 0) (𝓝 c) := by
    simpa using (hT.const_mul K).const_sub c
  have hhi : Tendsto (fun ε => c + K * (logInv ε)⁻¹) (𝓝[>] 0) (𝓝 c) := by
    simpa using (hT.const_mul K).const_add c
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (min ε0 1) :=
    Ioo_mem_nhdsGT (lt_min hε0 one_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with ε ⟨h0, h1⟩
    have hL := logInv_pos h0 (lt_of_lt_of_le h1 (min_le_right _ _))
    have hεL : 0 < ε * logInv ε := mul_pos h0 hL
    rw [le_div_iff₀ hεL]
    have := hlow ε h0 (lt_of_lt_of_le h1 (min_le_left _ _))
    have e : (c - K * (logInv ε)⁻¹) * (ε * logInv ε) = c * (ε * logInv ε) - K * ε := by
      field_simp
    linarith
  · filter_upwards [hev] with ε ⟨h0, h1⟩
    have hL := logInv_pos h0 (lt_of_lt_of_le h1 (min_le_right _ _))
    have hεL : 0 < ε * logInv ε := mul_pos h0 hL
    rw [div_le_iff₀ hεL]
    have := hup ε h0 (lt_of_lt_of_le h1 (min_le_left _ _))
    have e : (c + K * (logInv ε)⁻¹) * (ε * logInv ε) = c * (ε * logInv ε) + K * ε := by
      field_simp
    linarith

/-! ### Two-sided bounds on the moduli for small `ε` -/

lemma miModulus_two_bounds {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    binaryEntropy ε ≤ miModulus 2 ε ∧ miModulus 2 ε ≤ binaryEntropy ε + ε := by
  constructor
  · obtain ⟨P, Q, _, _, htv, hval⟩ := theorem1_sharp_mi (d := 2) le_rfl h0.le (by linarith)
    rw [phi_two ε (by linarith)] at hval
    refine le_trans (le_abs_self _) (hval ▸ le_miModulus le_rfl ?_)
    exact ⟨Fin 2, Fin 2, inferInstance, inferInstance, P, Q, by simp, htv, rfl⟩
  · refine csSup_le (miGapSet_nonempty le_rfl h0.le) ?_
    rintro t ⟨α, β, _, _, P, Q, hmin, htv, rfl⟩
    exact (binary_mi P Q hmin htv (by linarith)).trans (min_le_right _ _)

lemma miModulus_ge3_bounds {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    2 * binaryEntropy ε + ε * log2 (((2 : ℝ) - 1) * ((d - 2 : ℕ) : ℝ) / 2) ≤ miModulus d ε ∧
      miModulus d ε ≤ 2 * binaryEntropy ε + ε * log2 d := by
  constructor
  · have hm : 1 ≤ d - 2 := by omega
    obtain ⟨htv, hval⟩ := block_lower (k := 2) (m := d - 2) le_rfl hm h0.le h1
    refine le_trans (le_abs_self _) (hval ▸ le_miModulus (by omega) ?_)
    refine ⟨Fin 2 ⊕ Fin (d - 2), Fin 2 ⊕ Fin (d - 2), inferInstance, inferInstance, _, _,
      ?_, htv.le, rfl⟩
    simp only [Fintype.card_sum, Fintype.card_fin, min_self]
    omega
  · refine csSup_le (miGapSet_nonempty (by omega) h0.le) ?_
    rintro t ⟨α, β, _, _, P, Q, hmin, htv, rfl⟩
    obtain ⟨_, _⟩ := card_pos_of_min (by omega) hmin
    have := (mi_general P Q htv h1).trans (min_le_right _ _)
    rwa [hmin] at this

lemma cmiModulus_upper {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    cmiModulus d ε ≤ 2 * binaryEntropy ε + ε * log2 d := by
  refine csSup_le (cmiGapSet_nonempty hd h0.le) ?_
  rintro t ⟨α, β, γ, _, _, _, P, Q, hmin, htv, rfl⟩
  obtain ⟨_, _⟩ := card_pos_of_min hd hmin
  have := (cmi_general P Q htv h1).trans (min_le_right _ _)
  rwa [hmin] at this

lemma cmiModulus_ge3_lower {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    2 * binaryEntropy ε + ε * log2 (((2 : ℝ) - 1) * ((d - 2 : ℕ) : ℝ) / 2) ≤ cmiModulus d ε := by
  have hm : 1 ≤ d - 2 := by omega
  obtain ⟨htv, hval⟩ := block_lower (k := 2) (m := d - 2) le_rfl hm h0.le h1
  rw [mutualInfo_eq_withUnit, mutualInfo_eq_withUnit] at hval
  refine le_trans (le_abs_self _) (hval ▸ le_cmiModulus (by omega) ?_)
  refine ⟨Fin 2 ⊕ Fin (d - 2), Fin 2 ⊕ Fin (d - 2), Unit, inferInstance, inferInstance,
    inferInstance, _, _, ?_, (tvDistance_withUnit_le _ _).trans htv.le, rfl⟩
  simp only [Fintype.card_sum, Fintype.card_fin, min_self]
  omega

lemma cmiModulus_two_lower {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (1 + ε) * binaryEntropy (2 * ε / (1 + ε)) - ε ≤ cmiModulus 2 ε := by
  obtain ⟨htv, hval⟩ := binary_cmi_example h0.le h1
  refine le_trans (le_abs_self _) (hval ▸ le_cmiModulus le_rfl ?_)
  exact ⟨Fin 2, Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, _, _, by simp,
    htv.le, rfl⟩

/-- `(1+ε) h(2ε/(1+ε)) - ε ≥ 2 ε L - 3 ε`. -/
lemma binaryCmi_value_ge {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    2 * (ε * logInv ε) - 3 * ε ≤ (1 + ε) * binaryEntropy (2 * ε / (1 + ε)) - ε := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set u := 2 * ε / (1 + ε) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by rw [hu, div_lt_one (by linarith)]; linarith
  have hrest := (nplp_one_sub_le hu0.le hu1).1
  have hmain : (1 + ε) * negPLogP u = 2 * (ε * logInv ε) - 2 * ε + 2 * ε * log2 (1 + ε) := by
    rw [nplp_eq_mul_logInv hu0]
    unfold logInv log2
    rw [hu, one_div_div, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) h0.ne', one_div, Real.log_inv]
    field_simp
    ring
  have hlog : 0 ≤ log2 (1 + ε) := div_nonneg (Real.log_nonneg (by linarith)) hl.le
  unfold binaryEntropy
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 + ε by linarith) hrest, mul_nonneg h0.le hlog]

/-! ### Corollary 1 -/

/-- **Corollary 1** (`d = 2`, MI): `M_2(ε) / (ε log₂(1/ε)) → 1` as `ε → 0⁺`. -/
theorem dichotomy_mi_two :
    Tendsto (fun ε => miModulus 2 ε / (ε * log2 (1 / ε))) (𝓝[>] 0) (𝓝 1) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ratio_tendsto (f := fun ε => miModulus 2 ε) (K := 1 / Real.log 2 + 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (fun ε h0 h1 => ?_) (fun ε h0 h1 => ?_)
  · have hb := binaryEntropy_bounds h0 (by linarith)
    have hm := (miModulus_two_bounds h0 h1).1
    have : 0 ≤ (1 / Real.log 2 + 1) * ε := by positivity
    linarith [hb.1]
  · have hb := binaryEntropy_bounds h0 (by linarith)
    have hm := (miModulus_two_bounds h0 h1).2
    have e : (1 / Real.log 2 + 1) * ε = ε / Real.log 2 + ε := by ring
    linarith [hb.2]

/-- **Corollary 1** (`d ≥ 3`, MI): `M_d(ε) / (ε log₂(1/ε)) → 2` as `ε → 0⁺`. -/
theorem dichotomy_mi_ge3 {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun ε => miModulus d ε / (ε * log2 (1 / ε))) (𝓝[>] 0) (𝓝 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c1 := log2 (((2 : ℝ) - 1) * ((d - 2 : ℕ) : ℝ) / 2) with hc1
  refine ratio_tendsto (f := fun ε => miModulus d ε)
    (K := |c1| + 2 / Real.log 2 + |log2 d|) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun ε h0 h1 => ?_) (fun ε h0 h1 => ?_)
  · have hb := binaryEntropy_bounds h0 (by linarith)
    have hm := (miModulus_ge3_bounds hd h0 (by linarith)).1
    rw [← hc1] at hm
    have h2 : -(|c1| * ε) ≤ ε * c1 := by
      have := neg_abs_le c1; nlinarith
    have : 0 ≤ (2 / Real.log 2 + |log2 d|) * ε := by positivity
    nlinarith [hb.1]
  · have hb := binaryEntropy_bounds h0 (by linarith)
    have hm := (miModulus_ge3_bounds hd h0 (by linarith)).2
    have h2 : ε * log2 d ≤ |log2 d| * ε := by nlinarith [le_abs_self (log2 (d : ℝ))]
    have : 0 ≤ |c1| * ε := by positivity
    have e : 2 * (ε * logInv ε + ε / Real.log 2) = 2 * (ε * logInv ε) + 2 / Real.log 2 * ε := by
      ring
    nlinarith [hb.2]

/-- **Corollary 1** (CMI): `M_d^c(ε) / (ε log₂(1/ε)) → 2` as `ε → 0⁺`, for every `d ≥ 2`. -/
theorem dichotomy_cmi {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun ε => cmiModulus d ε / (ε * log2 (1 / ε))) (𝓝[>] 0) (𝓝 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c1 := log2 (((2 : ℝ) - 1) * ((d - 2 : ℕ) : ℝ) / 2) with hc1
  refine ratio_tendsto (f := fun ε => cmiModulus d ε)
    (K := |c1| + 3 + 2 / Real.log 2 + |log2 d|) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun ε h0 h1 => ?_) (fun ε h0 h1 => ?_)
  · rcases eq_or_lt_of_le hd with h2 | h3
    · subst h2
      have hm := cmiModulus_two_lower h0 (by linarith)
      have hv := binaryCmi_value_ge h0 (by linarith)
      have : 0 ≤ (|c1| + 2 / Real.log 2 + |log2 (2 : ℕ)|) * ε := by positivity
      nlinarith
    · have hb := binaryEntropy_bounds h0 (by linarith)
      have hm := cmiModulus_ge3_lower (show 3 ≤ d by omega) h0 (by linarith)
      rw [← hc1] at hm
      have h2 : -(|c1| * ε) ≤ ε * c1 := by
        have := neg_abs_le c1; nlinarith
      have : 0 ≤ (3 + 2 / Real.log 2 + |log2 d|) * ε := by positivity
      nlinarith [hb.1]
  · have hb := binaryEntropy_bounds h0 (by linarith)
    have hm := cmiModulus_upper hd h0 (by linarith)
    have h2 : ε * log2 d ≤ |log2 d| * ε := by nlinarith [le_abs_self (log2 (d : ℝ))]
    have : 0 ≤ (|c1| + 3) * ε := by positivity
    have e : 2 * (ε * logInv ε + ε / Real.log 2) = 2 * (ε * logInv ε) + 2 / Real.log 2 * ε := by
      ring
    nlinarith [hb.2]

end Dichotomy

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
