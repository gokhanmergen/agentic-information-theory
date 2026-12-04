module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.SwitchingAsymptotic

@[expose] public section

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- The deterministic log-threshold recursion for the cyclic converse. -/
def converseLogScale (A x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k+1 => converseLogScale A x₀ k/2 - 2*Real.log (converseLogScale A x₀ k) - Real.log A

theorem converseLogScale_le (A x₀ B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (n : ℕ)
    (hPrev : ∀ k < n, B ≤ converseLogScale A x₀ k) :
    converseLogScale A x₀ n ≤ x₀/2^n := by
  induction n with
  | zero => simp [converseLogScale]
  | succ n ih =>
    have hpn : B ≤ converseLogScale A x₀ n := hPrev n (Nat.lt_succ_self _)
    have hLog : 0 ≤ Real.log (converseLogScale A x₀ n) := Real.log_nonneg (hB.trans hpn)
    have hA' := Real.log_nonneg hA
    have hu := ih (fun k hk => hPrev k (Nat.lt_succ_of_lt hk))
    rw [converseLogScale,pow_succ,← div_div]
    linarith only [hu,hLog,hA']

/-- Before the first threshold crossing, each iteration loses at most
a fixed logarithmic error from pure halving. This yields the converse
count with the manuscript's three-logarithm term and its four-logarithm
remainder. -/
theorem exists_converseLogScale_cutoff (A x₀ B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hInit : B ≤ x₀) :
    ∃ K : ℕ, (∀ k ≤ K, B ≤ converseLogScale A x₀ k) ∧
      converseLogScale A x₀ (K+1) < B ∧
      x₀/2^(K+1) < B+4*Real.log x₀+2*Real.log A := by
  classical
  have hExists : ∃ n, converseLogScale A x₀ n < B := by
    by_contra! hNot
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt x₀ (by norm_num : (1:ℝ) < 2)
    have hp : 0 < (2:ℝ)^n := by positivity
    have h := (le_div_iff₀ hp).mp ((hNot n).trans (converseLogScale_le A x₀ B hA hB n
      (fun k _ => hNot k)))
    exact (not_lt_of_ge ((le_mul_of_one_le_left hp.le hB).trans h)) hn
  let n := Nat.find hExists
  have hCross : converseLogScale A x₀ n < B := Nat.find_spec hExists
  have hn : n ≠ 0 := by
    intro he
    rw [he] at hCross
    exact (not_lt_of_ge hInit) hCross
  obtain ⟨K,hK⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hPrior : ∀ j ≤ K, B ≤ converseLogScale A x₀ j := by
    intro j hj
    exact not_lt.mp (Nat.find_min hExists (by change j<n; omega))
  have hAfter : converseLogScale A x₀ (K+1) < B := by
    rw [hK] at hCross
    exact hCross
  let C := 4*Real.log x₀+2*Real.log A
  have hC : 0 ≤ C := by
    have h₁ := Real.log_nonneg (hB.trans hInit)
    have h₂ := Real.log_nonneg hA
    dsimp [C]
    positivity
  have hLow (j : ℕ) (hj : j ≤ K+1) : x₀/2^j-C ≤ converseLogScale A x₀ j := by
    induction j with
    | zero => simp [converseLogScale,sub_le_self _ hC]
    | succ j ih =>
      have hj' : j ≤ K := by omega
      have hPrev := hPrior j hj'
      have hUp := converseLogScale_le A x₀ B hA hB j (fun k hk => hPrior k (by omega))
      have hOne : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
      have hUp' : converseLogScale A x₀ j ≤ x₀ :=
        hUp.trans (div_le_self (by linarith) hOne)
      have hLog := Real.log_le_log (zero_lt_one.trans_le (hB.trans hPrev)) hUp'
      have hlow := ih (by omega)
      rw [converseLogScale,pow_succ,← div_div]
      dsimp only [C] at hlow ⊢
      linarith only [hlow,hLog]
  have hfinal := hLow (K+1) le_rfl
  exact ⟨K,hPrior,hAfter,by dsimp only [C] at hfinal; linarith only [hfinal,hAfter]⟩

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
