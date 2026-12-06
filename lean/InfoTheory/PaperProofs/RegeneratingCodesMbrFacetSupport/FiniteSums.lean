import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.RegeneratingCodesMbrFacet

theorem sum_Ico_diff (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ j ∈ Ico a b, (f (j + 1) - f j)) = f b - f a := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [sum_Ico_succ_top h, ih h]
      ring
    · have he : a = b + 1 := by omega
      subst a
      simp

theorem sum_Ico_by_parts (f g : ℕ → ℝ) {a b : ℕ} (hab : a < b) :
    (∑ j ∈ Ico a b, g j * (f (j + 1) - f j)) =
      g (b - 1) * f b - g a * f a +
        ∑ j ∈ Ico (a + 1) b, (g (j - 1) - g j) * f j := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a < b
    · rw [sum_Ico_succ_top h.le, ih h, sum_Ico_succ_top (by omega : a + 1 ≤ b)]
      simp
      ring
    · have he : b = a := by omega
      subst b
      rw [sum_Ico_succ_top le_rfl]
      simp
      ring

theorem sum_Ico_Ico_flip (F : ℕ → ℕ → ℝ) (a b k : ℕ) :
    (∑ j ∈ Ico a b, ∑ i ∈ Ico (j + 1) k, F j i) =
      ∑ i ∈ Ico a k, ∑ j ∈ Ico a (min b i), F j i := by
  classical
  have hrow (j : ℕ) (hj : j ∈ Ico a b) :
      Ico (j + 1) k = (Ico a k).filter (fun i => j < i) := by
    have hja := (mem_Ico.mp hj).1
    ext i
    simp only [mem_Ico, mem_filter]
    omega
  have hcol (i : ℕ) : Ico a (min b i) = (Ico a b).filter (fun j => j < i) := by
    ext j
    simp only [mem_Ico, mem_filter]
    omega
  calc
    _ = ∑ j ∈ Ico a b, ∑ i ∈ Ico a k, if j < i then F j i else 0 := by
      refine sum_congr rfl fun j hj => ?_
      rw [hrow j hj, sum_filter]
    _ = ∑ i ∈ Ico a k, ∑ j ∈ Ico a b, if j < i then F j i else 0 := sum_comm
    _ = _ := by refine sum_congr rfl fun i _ => ?_; rw [hcol i, sum_filter]

theorem sum_weighted_tail (k : ℕ) (g e : ℕ → ℝ) :
    (∑ j ∈ Ico 0 k, g j * ∑ i ∈ Ico (j + 1) k, e i) =
      ∑ i ∈ Ico 0 k, (∑ j ∈ Ico 0 i, g j) * e i := by
  simp_rw [mul_sum]
  rw [sum_Ico_Ico_flip _ 0 k k]
  refine sum_congr rfl fun i hi => ?_
  rw [min_eq_right (mem_Ico.mp hi).2.le, sum_mul]

theorem sum_Ico_reverse (k : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Ico 1 k, f (k - i)) = ∑ i ∈ Ico 1 k, f i := by
  refine sum_bij (fun i _ => k - i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [mem_Ico] at hi ⊢
    omega
  · intro i hi j hj he
    rw [mem_Ico] at hi hj
    omega
  · intro i hi
    rw [mem_Ico] at hi
    exact ⟨k - i, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩

theorem sum_triangular_coefficients (k : ℕ) (t : ℝ) (w o : ℕ → ℝ) :
    (∑ m ∈ Ico 1 k, w m * ((t + 1) * o (k - m) + ∑ r ∈ Ico 1 (k - m), o r)) =
      ∑ r ∈ Ico 1 k, ((t + 1) * w (k - r) + ∑ m ∈ Ico 1 (k - r), w m) * o r := by
  have he (r : ℕ) :
      ((t + 1) * w (k - r) + ∑ m ∈ Ico 1 (k - r), w m) * o r =
        (t + 1) * w (k - r) * o r + (∑ m ∈ Ico 1 (k - r), w m) * o r := add_mul _ _ _
  simp_rw [he, mul_add, sum_add_distrib]
  congr 1
  · rw [← sum_Ico_reverse k (fun r => (t + 1) * w (k - r) * o r)]
    refine sum_congr rfl fun m hm => ?_
    simp only [mem_Ico] at hm
    rw [show k - (k - m) = m by omega]
    ring
  · simp_rw [mul_sum, sum_mul]
    have hrow (m : ℕ) : Ico 1 (k - m) = (Ico 1 k).filter (fun r => m + r < k) := by
      ext r
      simp only [mem_Ico, mem_filter]
      omega
    simp_rw [hrow, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    simp only [Nat.add_comm r]

theorem sum_linear_range (d : ℝ) (n : ℕ) :
    (∑ j ∈ range n, (d - (j : ℝ))) = n * (2 * d - n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem sum_linear_Ico (d : ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ j ∈ Ico a b, (d - (j : ℝ))) =
      ((b : ℝ) - a) * (2 * d - a - b + 1) / 2 := by
  have hs := sum_Ico_consecutive (fun j => d - (j : ℝ)) (Nat.zero_le a) hab
  rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, sum_linear_range, sum_linear_range] at hs
  nlinarith only [hs]

end InfoTheory.PaperProofs.RegeneratingCodesMbrFacet
