module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.EpochFailureSum

@[expose] public section

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- The accepted converse scales are bounded above and below in
terms of their initial log width and threshold floor. -/
theorem converse_threshold_count (A x₀ B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hInit : B ≤ x₀) :
    ∃ K : ℕ, (∀ k ≤ K, B ≤ converseLogScale A x₀ k) ∧
      converseLogScale A x₀ (K+1) < B ∧
      Real.log x₀ / Real.log 2 - Real.log (B+4*Real.log x₀+2*Real.log A) / Real.log 2 - 1 ≤ K ∧
      (K:ℝ) ≤ Real.log x₀ / Real.log 2 := by
  obtain ⟨K,hPrev,hAfter,hLow⟩ := exists_converseLogScale_cutoff A x₀ B hA hB hInit
  have hX : 0 < x₀ := by linarith
  have h₂ : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hPow (n : ℕ) : 0 < (2:ℝ)^n := by positivity
  let D := B+4*Real.log x₀+2*Real.log A
  have hD : 0 < D := by
    dsimp [D]
    have hx := Real.log_nonneg (hB.trans hInit)
    have ha := Real.log_nonneg hA
    linarith
  have hLow' : x₀/(2:ℝ)^(K+1) < D := hLow
  have hLogLow := Real.log_le_log (div_pos hX (hPow _)) hLow'.le
  rw [Real.log_div hX.ne' (hPow _).ne',Real.log_pow,Nat.cast_add,Nat.cast_one] at hLogLow
  have hUp := (hB.trans (hPrev K le_rfl)).trans
    (converseLogScale_le A x₀ B hA hB K (fun k hk => hPrev k hk.le))
  have hExpUp : (2:ℝ)^K ≤ x₀ := by simpa using (le_div_iff₀ (hPow _)).mp hUp
  have hLogUp := Real.log_le_log (hPow _) hExpUp
  rw [Real.log_pow] at hLogUp
  refine ⟨K,hPrev,hAfter,?_,(le_div_iff₀ h₂).mpr hLogUp⟩
  change Real.log x₀/Real.log 2-Real.log D/Real.log 2-1 ≤ (K:ℝ)
  calc
    _ = (Real.log x₀-Real.log D-Real.log 2)/Real.log 2 := by field_simp [h₂.ne']
    _ ≤ _ := (div_le_iff₀ h₂).mpr (by linarith only [hLogLow])


/-- The exponential form of the converse recurrence has exactly the
square-root normalization and the squared log correction in the paper. -/
theorem converse_threshold_step (A x₀ : ℝ) (hA : 0 < A) (k : ℕ)
    (hx : 0 < converseLogScale A x₀ k) :
    Real.exp (converseLogScale A x₀ (k+1)) =
      Real.sqrt (Real.exp (converseLogScale A x₀ k))/(A*(converseLogScale A x₀ k)^2) := by
  rw [converseLogScale, Real.exp_sub, Real.exp_sub, Real.exp_half, show
    2*Real.log (converseLogScale A x₀ k) =
      ((2:ℕ):ℝ)*Real.log (converseLogScale A x₀ k) from rfl,
    Real.exp_nat_mul, Real.exp_log hx, Real.exp_log hA]
  rw [div_div, mul_comm A]

/-- Future levels at least B force earlier levels to exceed the
corresponding dyadic multiple of B. -/
theorem converse_backward_dyadic (A x₀ B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (K : ℕ) (hPrior : ∀ k ≤ K, B ≤ converseLogScale A x₀ k)
    (k : ℕ) (hk : k ≤ K) :
    B*(2:ℝ)^(K-k) ≤ converseLogScale A x₀ k := by
  have hTwo (i : ℕ) (hi : i ≤ K) :
      2*converseLogScale A x₀ (i+1) ≤ converseLogScale A x₀ i := by
    rw [converseLogScale]
    have hx := Real.log_nonneg (hB.trans (hPrior i hi))
    have ha := Real.log_nonneg hA
    linarith
  have hAux (j : ℕ) (hj : j ≤ K) : B*(2:ℝ)^j ≤ converseLogScale A x₀ (K-j) := by
    induction j with
    | zero => simpa using hPrior K le_rfl
    | succ j ih =>
      have hei : K-(j+1)+1 = K-j := by omega
      have hb := hTwo (K-(j+1)) (Nat.sub_le _ _)
      rw [hei] at hb
      rw [pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num)).trans (by linarith)
  have he : K-(K-k) = k := by omega
  simpa only [he] using hAux (K-k) (Nat.sub_le _ _)

/-- The threshold recurrence turns the stopped-tube bounds into a summable
aggregate of conditional epoch failures. -/
theorem converse_epoch_failure_sum (A x₀ B C : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (K : ℕ) (hPrior : ∀ k ≤ K, B ≤ converseLogScale A x₀ k) (p : ℕ → ℝ)
    (hP : ∀ k < K, p k ≤
      3/(converseLogScale A x₀ k)^2+C*Real.exp (-converseLogScale A x₀ k/16)) :
    ∑ k ∈ Finset.range K, p k ≤ (4/3:ℝ)*(3+1024*C)/B^2 := by
  rw [← Finset.sum_range_reflect p K]
  refine epoch_failures_sum_le B C (by linarith) hC
    (fun j => converseLogScale A x₀ (K-1-j)) (fun j => p (K-1-j)) K ?_ ?_
  · intro j hj
    have hk : K-1-j ≤ K := by omega
    have hBack := converse_backward_dyadic A x₀ B hA hB K hPrior (K-1-j) hk
    have hPow : (2:ℝ)^j ≤ 2^(K-(K-1-j)) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ = B*(2:ℝ)^j := mul_comm _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left hPow (by linarith)).trans hBack
  · intro j hj
    exact hP _ (by omega)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
