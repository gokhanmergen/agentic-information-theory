import InfoTheory.Problems.InsertionDeletionChannel
import InfoTheory.Problems.DeletionChannel
import InfoTheory.Known.Channels

open scoped BigOperators

namespace InfoTheory.Attempts.InsertionDeletionChannel

open InfoTheory.Problems.InsertionDeletionChannel

private lemma deletionProb_count (d : ℝ) (x y : List Bool) :
    deletionProb d x y = (subseqCount x y : ℝ) * (1 - d) ^ y.length * d ^ (x.length - y.length) := by
  rw [deletionProb]
  split_ifs with h
  · rfl
  · rw [Known.subseqCount_eq_zero_of_length_lt x y (by omega)]
    simp

private lemma deletionProb_cons_nil (d : ℝ) (a : Bool) (x : List Bool) :
    deletionProb d (a :: x) [] = d * deletionProb d x [] := by
  have count_nil (v : List Bool) : subseqCount v [] = 1 := by cases v <;> rfl
  simp [deletionProb_count, count_nil, pow_succ, mul_comm]

private lemma deletionProb_cons_cons (d : ℝ) (a b : Bool) (x y : List Bool) :
    deletionProb d (a :: x) (b :: y) =
      d * deletionProb d x (b :: y) + if a = b then (1 - d) * deletionProb d x y else 0 := by
  simp only [deletionProb_count, subseqCount, List.length_cons, Nat.add_sub_add_right, Nat.cast_add]
  by_cases hlen : y.length + 1 ≤ x.length
  · have hexp : x.length - y.length = (x.length - (y.length + 1)) + 1 := by omega
    by_cases hab : a = b
    · simp only [hab, ite_true, pow_succ (1 - d), hexp, pow_succ d]
      ring
    · simp only [hab, ite_false, Nat.cast_zero, add_zero]
      rw [hexp, pow_succ]
      ring
  · have hz : subseqCount x (b :: y) = 0 :=
      Known.subseqCount_eq_zero_of_length_lt x (b :: y) (by simp; omega)
    rw [hz]
    by_cases hab : a = b
    · simp [hab, pow_succ]
      ring
    · simp [hab]

/-- Setting the replacement probability to zero gives the exact deletion likelihood. -/
theorem idsProb_eq_deletionProb (d : ℝ) (x y : List Bool) :
    idsProb d 0 x y = deletionProb d x y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [idsProb, deletionProb, subseqCount]
    | cons b y => simp [idsProb, deletionProb]
  | cons a x ih =>
    cases y with
    | nil => simp [idsProb, ih, deletionProb_cons_nil]
    | cons b y =>
      cases y <;> simp [idsProb, ih, deletionProb_cons_cons]

private lemma sumByLength {n m : ℕ} (hn : n ≤ m)
    (f : ∀ k : ℕ, (Fin k → Bool) → ℝ)
    (hf : ∀ k > n, ∀ v, f k v = 0) :
    (∑ v : (Σ k : Fin (m + 1), Fin k.val → Bool), f v.1.val v.2)
      = ∑ v : (Σ k : Fin (n + 1), Fin k.val → Bool), f v.1.val v.2 := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  let F (k : ℕ) := ∑ v : Fin k → Bool, f k v
  change (∑ k : Fin (m + 1), F k.val) = ∑ k : Fin (n + 1), F k.val
  rw [Fin.sum_univ_eq_sum_range F, Fin.sum_univ_eq_sum_range F]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ hk
  apply Finset.sum_eq_zero
  intro v _
  apply hf
  rw [Finset.mem_range] at hk
  omega

private lemma deletionProb_ofFn_zero {n k : ℕ} (hk : n < k) (x : Fin n → Bool)
    (y : Fin k → Bool) : deletionProb d (List.ofFn x) (List.ofFn y) = 0 := by
  simp [deletionProb, Nat.not_le_of_lt hk]

theorem idsMI_eq_deletionChannelMI (d : ℝ) (n : ℕ) (P : ProbDist (Fin n → Bool)) :
    idsMI d 0 n P = deletionChannelMI d n P := by
  unfold idsMI deletionChannelMI
  simp only [idsProb_eq_deletionProb]
  congr 1
  · apply sumByLength (n := n) (m := 2 * n) (by omega)
      (fun k (v : Fin k → Bool) =>
        negPLogP (∑ x, P.pmf x * deletionProb d (List.ofFn x) (List.ofFn v)))
    intro k hk v
    simp [deletionProb_ofFn_zero hk, negPLogP]
  · apply Finset.sum_congr rfl
    intro x _
    congr 1
    apply sumByLength (n := n) (m := 2 * n) (by omega)
      (fun k (v : Fin k → Bool) => negPLogP (deletionProb d (List.ofFn x) (List.ofFn v)))
    intro k hk v
    simp [deletionProb_ofFn_zero hk, negPLogP]

theorem idsCapacity_eq_binaryDeletionCapacity (d : ℝ) :
    idsCapacity d 0 = binaryDeletionCapacity d := by
  simp only [idsCapacity, binaryDeletionCapacity, idsMaxMI, binaryDeletionMaxMI,
    idsMI_eq_deletionChannelMI]

/-- Joint convexity implies the frozen deletion-only convexity proposition. -/
theorem deletion_slice (h : InfoTheory.Problems.InsertionDeletionChannel.Statement) :
    InfoTheory.Problems.DeletionChannel.Statement := by
  intro d₁ d₂ t h₁ h₁' h₂ h₂' ht ht'
  have hd := h d₁ 0 d₂ 0 t h₁.le le_rfl (by simpa using h₁'.le)
    h₂.le le_rfl (by simpa using h₂'.le) ht ht'
  simpa only [mul_zero, add_zero, idsCapacity_eq_binaryDeletionCapacity] using hd

end InfoTheory.Attempts.InsertionDeletionChannel

#print axioms InfoTheory.Attempts.InsertionDeletionChannel.deletion_slice
