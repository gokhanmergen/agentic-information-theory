import InfoTheory.Known.Certificates.QuantumEntropyPowerSharp

/-! Comparison to the one-mode coefficient in OpenAI's Comparator statement.
The upstream convention differs by parity on the second input and output modes. -/

open scoped BigOperators
open InfoTheory.Problems.QuantumEntropyPowerSharp

namespace InfoTheory.QuantumEntropyPowerAttempt

theorem fact_eq_factorial (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, Nat.factorial_succ, ih]

theorem binom_eq_choose (n k : ℕ) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
      cases k with
      | zero => rfl
      | succ k => rw [binom, Nat.choose_succ_succ, ih, ih]

/-- The exact upstream convention for a one-mode coefficient. -/
noncomputable def upstreamCoefficient (eta : ℝ) (k l m n : ℕ) : ℝ :=
  if k + l = m + n then
    Real.sqrt (((k.factorial : ℝ) * l.factorial) / (m.factorial * n.factorial)) *
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (n + 1),
        if p + q = k then
          (m.choose p : ℝ) * n.choose q * Real.sqrt eta ^ p *
            (-Real.sqrt (1 - eta)) ^ (m - p) *
            Real.sqrt (1 - eta) ^ q * Real.sqrt eta ^ (n - q)
        else 0
  else 0

private theorem sign_change {k l m n p q : ℕ} (hN : k + l = m + n)
    (hk : p + q = k) (hp : p ≤ m) :
    (-1 : ℝ) ^ (m - p) = (-1 : ℝ) ^ (n + l) * (-1 : ℝ) ^ q := by
  have he : n + l + q = (m - p) + 2 * n := by omega
  rw [← pow_add, he, pow_add, pow_mul]
  norm_num

theorem upstreamCoefficient_eq (eta : ℝ) (k l m n : ℕ) :
    upstreamCoefficient eta k l m n =
      (-1 : ℝ) ^ (n + l) * beamSplitterEntry eta k l m n := by
  unfold upstreamCoefficient beamSplitterEntry
  split_ifs with hN
  · simp only [fact_eq_factorial, binom_eq_choose, Nat.cast_mul]
    rw [← mul_left_comm, ← Fin.sum_univ_eq_sum_range]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Fin.sum_univ_eq_sum_range]
    by_cases hp : p.val ≤ k ∧ k - p.val ≤ n
    · obtain ⟨hp₁, hp₂⟩ := hp
      rw [ite_eq_left ⟨hp₁, hp₂⟩]
      rw [Finset.sum_eq_single (⟨k - p.val, by omega⟩ : Fin (n + 1))]
      · have hk : p.val + (k - p.val) = k := by omega
        rw [ite_eq_left hk, neg_pow, sign_change hN hk (Nat.le_of_lt_succ p.isLt)]
        simp only [pow_add]
        ring
      · intro q _ hq
        have hne : p.val + q.val ≠ k := by
          intro he
          apply hq
          apply Fin.ext
          change q.val = k - p.val
          omega
        rw [ite_eq_right hne]
      · simp
    · rw [ite_eq_right hp, mul_zero]
      apply Finset.sum_eq_zero
      intro q _
      refine ite_eq_right ?_
      intro he
      exact hp ⟨by omega, by omega⟩
  · simp

#print axioms upstreamCoefficient_eq

end InfoTheory.QuantumEntropyPowerAttempt
