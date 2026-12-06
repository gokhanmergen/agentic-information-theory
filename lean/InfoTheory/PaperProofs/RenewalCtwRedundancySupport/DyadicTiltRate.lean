import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.MinimaxCode

/-! Summation of the dense and sparse dyadic count costs. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped BigOperators

noncomputable def tiltRateConstant (β : ℝ) : ℝ :=
  (1 + Real.log 2 + 2 * (1 + β)) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) +
    2 / (1 - (2 : ℝ) ^ ((1 - β) / 2))

private theorem sum_geometric_shift_le {S : Finset ℕ} {r : ℝ} {f : ℕ → ℕ}
    (hr : 0 ≤ r) (hr' : r < 1) (hinj : Set.InjOn f (S : Set ℕ)) :
    ∑ j ∈ S, r ^ f j ≤ (1 - r)⁻¹ := by
  classical
  rw [← Finset.sum_image hinj]
  have h := summable_geometric_of_lt_one hr hr'
  rw [← tsum_geometric_of_lt_one hr hr']
  exact h.sum_le_tsum _ (fun j _ => pow_nonneg hr _)

private theorem dyadicMean_eq {N : ℕ} (β C : ℝ) (j : ℕ) :
    dyadicMean N β C j =
      (max 1 ((2 : ℝ) ^ β * C) * N) * ((2 : ℝ) ^ j) ^ (-β) := rfl

/-- The sum of all dyadic bins is of order the balancing scale. -/
theorem horizonTiltCost_le {N : ℕ} (hN : 0 < N) {β C : ℝ} (hβ : 1 < β) :
    horizonTiltCost N β C ≤ tiltRateConstant β *
      (max 1 ((2 : ℝ) ^ β * C) * N) ^ (1 / (1 + β)) := by
  let An := max 1 ((2 : ℝ) ^ β * C) * N
  let U := An ^ (1 / (1 + β))
  let J := Nat.log2 ⌊U⌋₊
  let M (j : ℕ) : ℝ := (2 : ℝ) ^ j
  let H (j : ℕ) : ℝ := tiltCost (dyadicMean N β C j) (M j) (dyadicTilt N β C j)
  let r₀ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  let r₁ := (2 : ℝ) ^ ((1 - β) / 2)
  let B := 1 + Real.log 2 + 2 * (1 + β)
  have hmax : 1 ≤ max 1 ((2 : ℝ) ^ β * C) := le_max_left _ _
  have hAn : 1 ≤ An := by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact one_le_mul_of_one_le_of_one_le hmax hN'
  have hU : 1 ≤ U := Real.one_le_rpow hAn (by positivity)
  have hUp : 0 < U := zero_lt_one.trans_le hU
  have hAnU : U ^ (1 + β) = An := by
    dsimp [U]
    rw [one_div, Real.rpow_inv_rpow (by linarith) (by linarith : 1 + β ≠ 0)]
  have hJ : M J ≤ U := by
    have hf : 1 ≤ ⌊U⌋₊ := Nat.le_floor (by simpa using hU)
    have he := Nat.log2_self_le (by omega : ⌊U⌋₊ ≠ 0)
    have he' : M J ≤ (⌊U⌋₊ : ℝ) := by dsimp [M, J]; exact_mod_cast he
    exact he'.trans (Nat.floor_le (by linarith))
  have hJ' : U ≤ M (J + 1) := by
    have hf : 1 ≤ ⌊U⌋₊ := Nat.le_floor (by simpa using hU)
    have he := (Nat.log2_lt (by omega : ⌊U⌋₊ ≠ 0)).1 (Nat.lt_succ_self J)
    have he' : (⌊U⌋₊ : ℝ) + 1 ≤ M (J + 1) := by
      dsimp [M]
      exact_mod_cast (show ⌊U⌋₊ + 1 ≤ 2 ^ (J + 1) from he)
    exact (Nat.lt_floor_add_one U).le.trans he'
  have hMp (j) : 0 < M j := by dsimp [M]; positivity
  have hmean (j) : 0 < dyadicMean N β C j := by
    rw [dyadicMean_eq]
    exact mul_pos (by linarith : 0 < An) (Real.rpow_pos_of_pos (hMp j) _)
  have hratio (j) : dyadicMean N β C j / M j = (U / M j) ^ (1 + β) := by
    rw [dyadicMean_eq, Real.div_rpow hUp.le (hMp j).le, hAnU]
    change An * M j ^ (-β) / M j = An / M j ^ (1 + β)
    have he : M j ^ (1 + β) = M j * M j ^ β := by
      rw [Real.rpow_add (hMp j), Real.rpow_one]
    simp only [he, Real.rpow_neg (hMp j).le, div_eq_mul_inv, mul_inv_rev]
    ring
  have hMmono : Monotone M := fun i j hij => pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₁ : 0 < r₁ := by dsimp [r₁]; positivity
  have hr₀' : r₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr₁' : r₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hB : 0 ≤ B := by dsimp [B]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hsmall (j) (hj : j ≤ J) : H j ≤ B * U * r₀ ^ (J - j) := by
    have hMU : M j ≤ U := (hMmono hj).trans hJ
    have hq : 1 ≤ U / M j := (one_le_div (hMp j)).2 hMU
    have hm : M j ≤ dyadicMean N β C j := by
      apply (one_le_div (hMp j)).1
      rw [hratio]
      exact Real.one_le_rpow hq (by positivity)
    have hlog : Real.log (1 + (U / M j) ^ (1 + β)) ≤
        Real.log 2 + (1 + β) * Real.log (U / M j) := by
      have h1 := Real.one_le_rpow hq (show 0 ≤ 1 + β by positivity)
      have he := Real.log_le_log (by positivity : 0 < 1 + (U / M j) ^ (1 + β))
        (show 1 + (U / M j) ^ (1 + β) ≤ 2 * (U / M j) ^ (1 + β) by linarith)
      rwa [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by positivity)] at he
    have hroot : 1 ≤ (U / M j) ^ (1 / 2 : ℝ) := Real.one_le_rpow hq (by norm_num)
    have hlogroot : Real.log (U / M j) ≤ 2 * (U / M j) ^ (1 / 2 : ℝ) - 2 := by
      have he := Real.log_le_sub_one_of_pos
        (show 0 < (U / M j) ^ (1 / 2 : ℝ) by positivity)
      rw [Real.log_rpow (by positivity)] at he
      linarith
    have he : M j * (U / M j) ^ (1 / 2 : ℝ) = U * (M j / U) ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow hUp.le (hMp j).le, Real.div_rpow (hMp j).le hUp.le]
      have hM' : (M j ^ (1 / 2 : ℝ)) ^ 2 = M j := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hMp j).le]
        norm_num
      have hU' : (U ^ (1 / 2 : ℝ)) ^ 2 = U := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hUp.le]
        norm_num
      rw [← mul_div_assoc, ← mul_div_assoc]
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      simp only [mul_assoc, ← pow_two, hU', hM']
      ring
    have hbin : (M j / U) ^ (1 / 2 : ℝ) ≤ r₀ ^ (J - j) := by
      have hr : M j / U ≤ ((2 : ℝ) ^ (J - j))⁻¹ := by
        apply (div_le_iff₀ hUp).2
        have hmul : M j * (2 : ℝ) ^ (J - j) = M J := by
          dsimp [M]
          rw [← pow_add, Nat.add_sub_of_le hj]
        rw [inv_mul_eq_div]
        apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (J - j))).2
        rwa [hmul]
      have hh := Real.rpow_le_rpow (show 0 ≤ M j / U by positivity) hr
        (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)] at hh
      dsimp [r₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      convert hh using 2 <;> ring
    calc
      H j = M j * (1 + Real.log (1 + (U / M j) ^ (1 + β))) := by
        dsimp [H, dyadicTilt, M] at *
        rw [ite_eq_left hm, dense_bin_tilt_cost (hmean j) (hMp j), hratio]
      _ ≤ M j * (B * (U / M j) ^ (1 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (hMp j).le
        have h := mul_le_mul_of_nonneg_left hlogroot (show 0 ≤ 1 + β by positivity)
        have h' := mul_le_mul_of_nonneg_left hroot
          (show 0 ≤ 1 + Real.log 2 by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
        dsimp [B]
        nlinarith
      _ = B * (U * (M j / U) ^ (1 / 2 : ℝ)) := by rw [← he]; ring
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  have hlarge (j) (hj : J < j) : H j ≤ 2 * U * r₁ ^ (j - (J + 1)) := by
    have hUM : U ≤ M j := hJ'.trans (hMmono (by omega))
    have hratio' : (U / M j) ^ (1 + β) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one (hMp j)).2 hUM) (by positivity)
    have hle : dyadicMean N β C j ≤ M j := by
      apply (div_le_one (hMp j)).1
      rw [hratio]
      exact hratio'
    have hsqrt : Real.sqrt (dyadicMean N β C j * M j) = U * (M j / U) ^ ((1 - β) / 2) := by
      rw [dyadicMean_eq]
      change Real.sqrt (An * M j ^ (-β) * M j) = _
      rw [← hAnU, Real.sqrt_eq_rpow,
        Real.mul_rpow (by positivity) (hMp j).le, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hUp.le, ← Real.rpow_mul (hMp j).le,
        mul_assoc, ← Real.rpow_add (hMp j), Real.div_rpow (hMp j).le hUp.le]
      have ha : -β * (1 / 2) + 1 / 2 = (1 - β) / 2 := by ring
      simp only [ha, div_eq_mul_inv, ← Real.rpow_neg hUp.le,
        show ∀ a b : ℝ, U * (a * b) = (U * b) * a from fun a b => by ring]
      nth_rw 2 [← Real.rpow_one U]
      rw [← Real.rpow_add hUp]
      congr 2
      ring
    have hbin : (M j / U) ^ ((1 - β) / 2) ≤ r₁ ^ (j - (J + 1)) := by
      have hh : (2 : ℝ) ^ (j - (J + 1)) ≤ M j / U := by
        apply (le_div_iff₀ hUp).2
        calc
          _ ≤ (2 : ℝ) ^ (j - (J + 1)) * M (J + 1) := by gcongr
          _ = _ := by dsimp [M]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hh (show (1 - β) / 2 ≤ 0 by linarith)
      dsimp [r₁]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm ((1 - β) / 2)]
    have hcost : H j ≤ 2 * Real.sqrt (dyadicMean N β C j * M j) := by
      rcases eq_or_lt_of_le hle with he | he
      · have ht : M j / dyadicMean N β C j = 1 := by rw [he, div_self (hMp j).ne']
        have hd : dyadicTilt N β C j = 1 + Real.sqrt (M j / dyadicMean N β C j) := by
          unfold dyadicTilt
          rw [ite_eq_left (show (2 : ℝ) ^ j ≤ dyadicMean N β C j from he.ge), ht,
            Real.sqrt_one]
        change tiltCost _ _ (dyadicTilt N β C j) ≤ _
        rw [hd]
        exact sparse_bin_tilt_cost (hmean j) (hMp j)
      · change tiltCost _ _ (dyadicTilt N β C j) ≤ _
        rw [dyadicTilt, ite_eq_right (not_le.mpr he)]
        exact sparse_bin_tilt_cost (hmean j) (hMp j)
    rw [hsqrt] at hcost
    exact hcost.trans (by rw [← mul_assoc]; gcongr)
  change ∑ j : Fin (N + 2), H j ≤ _
  rw [Fin.sum_univ_eq_sum_range]
  let S := Finset.range (N + 2)
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := S) (p := fun j => j ≤ J) (f := H)
  change ∑ j ∈ S, H j ≤ _
  rw [← hsplit]
  have h₀ : ∑ j ∈ S.filter (fun j => j ≤ J), H j ≤ B * U * (1 - r₀)⁻¹ := by
    have hs : ∑ j ∈ S.filter (fun j => j ≤ J), r₀ ^ (J - j) ≤ (1 - r₀)⁻¹ :=
      sum_geometric_shift_le hr₀.le hr₀' (by
        intro i hi j hj h
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        omega)
    exact (Finset.sum_le_sum fun j hj => hsmall j (Finset.mem_filter.mp hj).2).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hs (by positivity))
  have h₁ : ∑ j ∈ S.filter (fun j => ¬ j ≤ J), H j ≤ 2 * U * (1 - r₁)⁻¹ := by
    have hs : ∑ j ∈ S.filter (fun j => ¬ j ≤ J), r₁ ^ (j - (J + 1)) ≤ (1 - r₁)⁻¹ :=
      sum_geometric_shift_le hr₁.le hr₁' (by
        intro i hi j hj h
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        change i - (J + 1) = j - (J + 1) at h
        omega)
    exact (Finset.sum_le_sum fun j hj => hlarge j (not_le.mp (Finset.mem_filter.mp hj).2)).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hs (by positivity))
  calc
    _ ≤ _ := add_le_add h₀ h₁
    _ = _ := by dsimp only [tiltRateConstant, r₀, r₁, B]; ring

end InfoTheory.PaperProofs.RenewalCtwRedundancy
