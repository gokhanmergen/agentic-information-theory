import InfoTheory.Problems.TimingChannelGeneralQueue
import Mathlib.Topology.Instances.ENNReal.Lemmas

open scoped ENNReal BigOperators Topology

namespace InfoTheory.Solutions.TimingChannelGeneralQueueSupport

open Filter

/-- The frozen number of equiprobable messages at packet rate one half. -/
noncomputable def fifoCodingMessageCount (R : ℝ) (n : ℕ) : ℕ :=
  Nat.max 1 (Nat.floor (Real.exp (((n : ℝ) / (1 / 2)) * R)))

theorem fifoCodingMessageCount_pos (R : ℝ) (n : ℕ) : 0 < fifoCodingMessageCount R n :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Choose an input packet rate, a threshold exponent, and a positive margin. -/
theorem fifoCodingParameters_exists {R : ℝ} (hR : 0 ≤ R) (hRcap : R < Real.log 2 / 2) :
    ∃ a γ δ : ℝ, 1 / 2 < a ∧ a < 1 ∧ 2 * R < γ ∧ 0 < δ ∧ δ < 1 ∧
      γ ≤ -Real.log a - 2 * δ := by
  have hLow : (1 / 2 : ℝ) < Real.exp (-2 * R) := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]]
    apply Real.exp_lt_exp.mpr
    linarith
  have hHigh : Real.exp (-2 * R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let a := ((1 / 2 : ℝ) + Real.exp (-2 * R)) / 2
  have ha₀ : 1 / 2 < a := by dsimp [a]; linarith
  have ha₁ : a < 1 := by dsimp [a]; linarith
  have hExp : a < Real.exp (-2 * R) := by dsimp [a]; linarith
  have hGap : 2 * R < -Real.log a := by
    have ha : 0 < a := by linarith
    have h := Real.log_lt_log ha hExp
    rw [Real.log_exp] at h
    linarith
  let γ := (2 * R - Real.log a) / 2
  let δ := min (1 / 2 : ℝ) ((-Real.log a - γ) / 2)
  have hγ₀ : 2 * R < γ := by dsimp [γ]; linarith
  have hγ₁ : γ < -Real.log a := by dsimp [γ]; linarith
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  refine ⟨a, γ, δ, ha₀, ha₁, hγ₀, hδ, ?_, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  · have h := min_le_right (1 / 2 : ℝ) ((-Real.log a - γ) / 2)
    change δ ≤ _ at h
    linarith

private theorem fifoCodingMessageCount_sub_one_le (R : ℝ) (n : ℕ) :
    ((fifoCodingMessageCount R n - 1 : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) * (2 * R)) := by
  unfold fifoCodingMessageCount
  have h : (((n : ℝ) / (1 / 2)) * R) = (n : ℝ) * (2 * R) := by ring
  rw [h]
  have hN : Nat.max 1 (Nat.floor (Real.exp ((n : ℝ) * (2 * R)))) - 1 ≤
      Nat.floor (Real.exp ((n : ℝ) * (2 * R))) := by
    change max 1 _ - 1 ≤ _
    rcases le_total 1 (Nat.floor (Real.exp ((n : ℝ) * (2 * R)))) with h | h
    · rw [Nat.max_eq_right h]
      exact Nat.sub_le _ _
    · rw [Nat.max_eq_left h]
      exact Nat.zero_le _
  exact (Nat.cast_le.mpr hN).trans (Nat.floor_le (Real.exp_nonneg _))

private theorem fifoCoding_falseHit_tendsto {a R γ : ℝ} (ha₁ : a < 1) (hγ : 2 * R < γ) :
    Tendsto (fun n : ℕ => ((fifoCodingMessageCount R n - 1 : ℕ) : ℝ≥0∞) *
      ((ENNReal.ofReal (1 - a))⁻¹ / ENNReal.ofReal (Real.exp ((n : ℝ) * γ)))) atTop (𝓝 0) := by
  have hb : 0 < 1 - a := sub_pos.mpr ha₁
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hExp : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (2 * R - γ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hN.atTop_mul_const_of_neg (sub_neg.mpr hγ))
  have hUpper : Tendsto (fun n : ℕ => ENNReal.ofReal
      ((1 - a)⁻¹ * Real.exp ((n : ℝ) * (2 * R - γ)))) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hExp.const_mul (1 - a)⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
  have hBound : ((fifoCodingMessageCount R n - 1 : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * (2 * R))) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (fifoCodingMessageCount_sub_one_le R n)
  refine (mul_le_mul' hBound le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_inv_of_pos hb, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  rw [show ((n : ℝ) * (2 * R - γ)) = (n : ℝ) * (2 * R) - (n : ℝ) * γ by ring,
    Real.exp_sub]
  ring

private theorem fifoCoding_deadline_tendsto {a : ℝ} (ha₀ : 1 / 2 < a) (ha₁ : a < 1) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) / a + 1 / (1 - a)) /
      ENNReal.ofReal ((n : ℝ) / (1 / 2))) atTop (𝓝 (ENNReal.ofReal ((1 / 2) / a))) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hN
  have h := ENNReal.tendsto_ofReal
    (tendsto_const_nhds (x := ((1 / 2 : ℝ) / a)) |>.add (hInv.const_mul ((1 / 2) / (1 - a))))
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← ENNReal.ofReal_div_of_pos (div_pos hn' (by norm_num))]
  congr 1
  have ha : a ≠ 0 := by linarith
  field_simp

/-- Deadline fraction and the error contribution sum to strictly less than
one for all large block lengths. The miss probability can be any sequence
of nonnegative values tending to zero. -/
theorem fifoCodingSlack_eventually {a R γ ε : ℝ} (ha₀ : 1 / 2 < a) (ha₁ : a < 1)
    (hγ : 2 * R < γ) (hε : 0 < ε) (η : ℕ → ℝ≥0∞) (hη : Tendsto η atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((n : ℝ) / a + 1 / (1 - a)) / ENNReal.ofReal ((n : ℝ) / (1 / 2)) +
        (η n + ((fifoCodingMessageCount R n - 1 : ℕ) : ℝ≥0∞) *
          ((ENNReal.ofReal (1 - a))⁻¹ / ENNReal.ofReal (Real.exp ((n : ℝ) * γ)))) /
            ENNReal.ofReal ε < 1 := by
  have hErr := hη.add (fifoCoding_falseHit_tendsto ha₁ hγ)
  have hProb := ENNReal.Tendsto.div_const hErr
    (b := ENNReal.ofReal ε) (Or.inr (ENNReal.ofReal_pos.mpr hε).ne')
  have hAll := (fifoCoding_deadline_tendsto ha₀ ha₁).add hProb
  simp only [add_zero, ENNReal.zero_div] at hAll
  have ha : 0 < a := by linarith
  have hlt : ENNReal.ofReal ((1 / 2 : ℝ) / a) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact (div_lt_one ha).mpr ha₀
  exact hAll.eventually_lt_const hlt

/-- Convert the finite nonnegative error budget to the frozen real average
error criterion. Finiteness follows from the sum bound. -/
theorem fifoCodingAverageError_le {M : ℕ} (hM : 0 < M) {ε : ℝ} (hε : 0 ≤ ε)
    (p : Fin M → ℝ≥0∞) (h : (∑ i, p i) ≤ (M : ℝ≥0∞) * ENNReal.ofReal ε) :
    (1 / (M : ℝ)) * ∑ i, (p i).toReal ≤ ε := by
  have hFinite : (M : ℝ≥0∞) * ENNReal.ofReal ε ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) ENNReal.ofReal_ne_top
  have hi (i : Fin M) : p i ≠ ⊤ := by
    apply ne_of_lt
    exact ((Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)).trans h).trans_lt
      (lt_top_iff_ne_top.mpr hFinite)
  have hSum := ENNReal.toReal_mono hFinite h
  rw [ENNReal.toReal_sum (fun i _ => hi i), ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hε] at hSum
  calc
    _ ≤ (1 / (M : ℝ)) * ((M : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = ε := by
      have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp

/-- A uniform exponential bound on the achievable message counts yields an
upper bound on the frozen rate. The prefactor does not affect the result. -/
theorem fifoCodingRate_le_of_eventual_message_bound {R K c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ n : ℕ in atTop, (fifoCodingMessageCount R n : ℝ) ≤ K * Real.exp (n * c)) :
    R ≤ c / 2 := by
  by_contra! hR
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hx : 0 < 2 * R - c := by linarith
  have hExp : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (2 * R - c))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hN.atTop_mul_const hx)
  have he := (tendsto_atTop.1 hExp) (K + 1)
  obtain ⟨n, hn, hne⟩ := (h.and he).exists
  have hNC : 0 ≤ (n : ℝ) * c := mul_nonneg (Nat.cast_nonneg _) hc
  have hOne : 1 ≤ Real.exp ((n : ℝ) * c) := Real.one_le_exp_iff.mpr hNC
  have hLower : Real.exp ((n : ℝ) * (2 * R)) < (fifoCodingMessageCount R n : ℝ) + 1 := by
    have ht : (((n : ℝ) / (1 / 2)) * R) = (n : ℝ) * (2 * R) := by ring
    unfold fifoCodingMessageCount
    rw [ht]
    have hFloor := Nat.lt_floor_add_one (Real.exp ((n : ℝ) * (2 * R)))
    exact hFloor.trans_le (add_le_add (Nat.cast_le.mpr (le_max_right _ _)) le_rfl)
  have hUpper : Real.exp ((n : ℝ) * (2 * R)) < (K + 1) * Real.exp ((n : ℝ) * c) := by
    rw [add_mul, one_mul]
    exact hLower.trans_le (add_le_add hn hOne)
  have hContr := (div_lt_iff₀ (Real.exp_pos ((n : ℝ) * c))).mpr hUpper
  have hExpo : (n : ℝ) * (2 * R - c) = (n : ℝ) * (2 * R) - (n : ℝ) * c := by ring
  rw [hExpo, Real.exp_sub] at hne
  exact (not_le_of_gt hContr) hne

end InfoTheory.Solutions.TimingChannelGeneralQueueSupport
