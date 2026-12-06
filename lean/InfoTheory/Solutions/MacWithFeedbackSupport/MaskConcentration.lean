import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

private def maskSign {k : ℕ} (m : Finset (Fin k)) (i : Fin k) : ℝ :=
  if i ∈ m then 1 else -1

private def toggleMask {k : ℕ} (i : Fin k) : Finset (Fin k) ≃ Finset (Fin k) :=
  Function.Involutive.toPerm (fun m => if i ∈ m then m.erase i else insert i m) (by
    intro m
    by_cases hi : i ∈ m
    · simp [hi]
    · simp [hi])

private theorem maskSign_toggle {k : ℕ} (m : Finset (Fin k)) (i : Fin k) :
    maskSign (toggleMask i m) i = -maskSign m i := by
  change maskSign (if i ∈ m then m.erase i else insert i m) i = _
  by_cases hi : i ∈ m <;> simp [maskSign, hi]

private theorem maskSign_toggle_of_ne {k : ℕ} (m : Finset (Fin k)) {i j : Fin k} (h : i ≠ j) :
    maskSign (toggleMask i m) j = maskSign m j := by
  change maskSign (if i ∈ m then m.erase i else insert i m) j = _
  by_cases hi : i ∈ m <;> simp [maskSign, hi, h.symm]

private theorem maskSign_sum_mul {k : ℕ} (i j : Fin k) :
    (∑ m : Finset (Fin k), maskSign m i * maskSign m j) =
      if i = j then (2 : ℝ) ^ k else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    have hs (m : Finset (Fin k)) : maskSign m i * maskSign m i = 1 := by
      by_cases hi : i ∈ m <;> simp [maskSign, hi]
    simp [hs, Fintype.card_finset]
  · rw [ite_eq_right hij]
    have h := (toggleMask i).sum_comp (fun m => maskSign m i * maskSign m j)
    simp only [maskSign_toggle, maskSign_toggle_of_ne _ hij, neg_mul, Finset.sum_neg_distrib] at h
    linarith only [h]

private theorem maskSign_sum {k : ℕ} (m : Finset (Fin k)) :
    (∑ i, maskSign m i) = 2 * (m.card : ℝ) - k := by
  have hs (i : Fin k) : maskSign m i = (if i ∈ m then 2 else 0) - 1 := by
    by_cases hi : i ∈ m <;> norm_num [maskSign, hi]
  have hc : (m.card : ℝ) = ∑ i : Fin k, if i ∈ m then 1 else 0 := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hc, Finset.mul_sum]
  simp_rw [hs, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp

/-- The second moment of the signed retention-count deviation under independent half erasures. -/
theorem half_mask_second_moment (k : ℕ) :
    (∑ m : Finset (Fin k), (2 * (m.card : ℝ) - k)^2) = (2 : ℝ)^k * k := by
  calc
    _ = ∑ m : Finset (Fin k), ∑ i : Fin k, ∑ j : Fin k, maskSign m i * maskSign m j := by
      simp only [← maskSign_sum, pow_two]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
    _ = ∑ i : Fin k, ∑ j : Fin k, ∑ m : Finset (Fin k), maskSign m i * maskSign m j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by simp [maskSign_sum_mul, mul_comm]

/-- Chebyshev's bound for a threshold below the mean number of retained symbols. -/
theorem half_mask_lower_tail {k m : ℕ} (hm : (2 : ℝ) * m < k) :
    (1 / 2 : ℝ)^k * ((Finset.univ.filter (fun s : Finset (Fin k) => s.card < m)).card : ℝ) ≤
      (k : ℝ) / (k - 2 * m)^2 := by
  let t := Finset.univ.filter (fun s : Finset (Fin k) => s.card < m)
  let d := (k : ℝ) - 2 * m
  have hd : 0 < d := sub_pos.mpr hm
  have hpoint (s : Finset (Fin k)) (hs : s ∈ t) : d^2 ≤ (2 * (s.card : ℝ) - k)^2 := by
    have hcard : (s.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast
      (Finset.mem_filter.mp hs).2.le
    have hle : d ≤ (k : ℝ) - 2 * s.card := by dsimp [d]; linarith
    rw [← neg_sub (k : ℝ) (2 * s.card), neg_sq]
    exact pow_le_pow_left₀ hd.le hle 2
  have htotal : (t.card : ℝ) * d^2 ≤ (2 : ℝ)^k * k := calc
    _ = ∑ _s ∈ t, d^2 := by simp
    _ ≤ ∑ s ∈ t, (2 * (s.card : ℝ) - k)^2 := Finset.sum_le_sum hpoint
    _ ≤ ∑ s : Finset (Fin k), (2 * (s.card : ℝ) - k)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := half_mask_second_moment k
  apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
  calc
    _ = (1 / 2 : ℝ)^k * ((t.card : ℝ) * d^2) := by ring
    _ ≤ (1 / 2 : ℝ)^k * ((2 : ℝ)^k * k) := mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.half_mask_second_moment,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.half_mask_lower_tail] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
