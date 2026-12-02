import InfoTheory.Problems.PrimitiveRelayChannelBsc

/-!
# Achievable rates of the primitive BSC relay channel are at most 3

Crude counting converse: a code with `M` messages and average error `≤ 1/2` whose decoder sees
`(Yⁿ, relay index)` satisfies `M ≤ 2 · 4ⁿ`, since the decoder output is a function of
`(Yⁿ, Y_rⁿ) ∈ (Bool × Bool)ⁿ`. Hence every achievable rate is `≤ 3`, which makes the set of
achievable rates bounded above (needed for `le_csSup`).
-/

open scoped BigOperators

namespace InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

open InfoTheory InfoTheory.Problems.PrimitiveRelayChannelBsc

theorem code_card_le {Y : Type*} [Fintype Y] {M : ℕ} (hM : 0 < M) (P : Fin M → Y → ℝ)
    (hP0 : ∀ m y, 0 ≤ P m y) (hP1 : ∀ m y, P m y ≤ 1) (hsum : ∀ m, ∑ y, P m y = 1)
    (d : Y → Fin M)
    (herr : (1 / (M : ℝ)) * ∑ m, ∑ y, (if d y ≠ m then P m y else 0) ≤ 1 / 2) :
    (M : ℝ) ≤ 2 * Fintype.card Y := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hsplit : ∀ m, ∑ y, (if d y ≠ m then P m y else 0) =
      1 - ∑ y, (if d y = m then P m y else 0) := by
    intro m
    rw [← hsum m, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : d y = m <;> simp [h]
  have hcorr : ∑ m, ∑ y, (if d y = m then P m y else 0) ≤ Fintype.card Y := by
    rw [Finset.sum_comm]
    have : ∀ y, ∑ m, (if d y = m then P m y else 0) ≤ 1 := by
      intro y
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      exact hP1 _ _
    calc ∑ y, ∑ m, (if d y = m then P m y else 0) ≤ ∑ _y : Y, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => this y
      _ = Fintype.card Y := by simp
  simp_rw [hsplit] at herr
  rw [Finset.sum_sub_distrib] at herr
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at herr
  rw [one_div, inv_mul_le_iff₀ hMr] at herr
  nlinarith

theorem trans_le_one {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (x : α) (y : β) :
    W.trans x y ≤ 1 := by
  rw [← W.sum_one x]
  exact Finset.single_le_sum (fun y _ => W.nonneg x y) (Finset.mem_univ y)

/-- Every achievable rate is at most `3`. -/
theorem achievable_le_three (p R₀ R : ℝ) (h10 : 0 ≤ p) (h11 : p ≤ 1) (h20 : 0 ≤ p)
    (h21 : p ≤ 1) (hach : IsPrimitiveBscAchievable p p h10 h11 h20 h21 R₀ R) : R ≤ 3 := by
  obtain ⟨_, hach⟩ := hach
  dsimp only at hach
  obtain ⟨N, hN⟩ := hach (1 / 2) (by norm_num)
  by_contra hR
  push_neg at hR
  set n := max N 2 with hn
  obtain ⟨enc, relay, dec, herr⟩ := hN n (le_max_left _ _)
  have hn2 : 2 ≤ n := le_max_right _ _
  set W := bscRelayBroadcast p p h10 h11 h20 h21
  have hM1 : 0 < Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊ := by
    rw [Nat.max_eq_max]; exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hcard := code_card_le hM1 (fun m y => (W.power n).trans (enc m) y)
    (fun m y => (W.power n).nonneg _ _) (fun m y => trans_le_one _ _ _)
    (fun m => (W.power n).sum_one _) (fun y => dec (fun i => (y i).1) (relay (fun i => (y i).2)))
    herr
  have hY : (Fintype.card (Fin n → Bool × Bool) : ℝ) = 4 ^ n := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    norm_num
  rw [hY] at hcard
  -- lower bound on the number of messages
  have hpow : (8 : ℝ) ^ n ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
    rw [show (8 : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * 3) by
      rw [mul_comm, Real.rpow_mul (by norm_num), show ((2 : ℝ) ^ (3 : ℝ)) = 8 by norm_num,
        Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left hR.le (Nat.cast_nonneg n))
  have hfl : 8 ^ n ≤ Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊ := by
    rw [Nat.max_eq_max]
    exact le_trans (Nat.le_floor (by push_cast; exact hpow)) (le_max_right _ _)
  have hflr : ((8 : ℝ) ^ n) ≤ (Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊ : ℝ) := by
    exact_mod_cast hfl
  have h84 : (8 : ℝ) ^ n = 2 ^ n * 4 ^ n := by
    rw [← mul_pow]; norm_num
  have h2n : (4 : ℝ) ≤ 2 ^ n := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn2
  have h4pos : (0 : ℝ) < 4 ^ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h2n h4pos.le]

end InfoTheory.Solutions.PrimitiveRelayChannelBscSupport
