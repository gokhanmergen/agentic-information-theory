import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

/-- A deficit on one class of erasure masks survives averaging. In the application the
weights are normalized retained-letter counts and the singled-out class has one retention. -/
theorem weighted_deficit {ι : Type*} [Fintype ι] (j : ι) (w g : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwSum : ∑ i, w i = 1)
    {cap deficit : ℝ} (hg : ∀ i, g i ≤ cap) (hj : g j + deficit ≤ cap) :
    (∑ i, w i * g i) ≤ cap - w j * deficit := by
  classical
  let correction : ι → ℝ := fun i => if i = j then w j * deficit else 0
  have hc : ∑ i, correction i = w j * deficit := by
    rw [Finset.sum_eq_single j]
    · simp [correction]
    · intro i _ hij
      simp [correction, hij]
    · exact fun hj => (hj (Finset.mem_univ j)).elim
  have htotal : ∑ i, w i * cap = cap := by rw [← Finset.sum_mul, hwSum, one_mul]
  have hpoint i : w i * g i ≤ w i * cap - correction i := by
    by_cases hij : i = j
    · subst i
      simpa [correction, mul_sub, le_sub_iff_add_le, ← mul_add] using
        (mul_le_mul_of_nonneg_left hj (hw j))
    · simpa [correction, hij] using mul_le_mul_of_nonneg_left (hg i) (hw i)
  calc
    (∑ i, w i * g i) ≤ ∑ i, (w i * cap - correction i) :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = cap - w j * deficit := by rw [Finset.sum_sub_distrib, htotal, hc]

/-- For `n + 1` uses with independent half erasures, bound the sum of the contributions
from masks with positive retention counts. The coefficient of the one-letter deficit is
exactly `2 ^ (-(n + 1))`. -/
theorem half_thinning_bound (n : ℕ) (g : ℕ → ℝ) {cap deficit : ℝ}
    (hg : ∀ m, 0 < m → g m ≤ cap) (h₁ : g 1 + deficit ≤ cap) :
    ((1 / 2 : ℝ) ^ (n + 1) / (n + 1 : ℕ)) *
        (∑ i : Fin (n + 1), ((i.val + 1 : ℕ) : ℝ) * ((n + 1).choose (i.val + 1) : ℝ) *
          g (i.val + 1)) ≤
      cap / 2 - (1 / 2 : ℝ) ^ (n + 1) * deficit := by
  let w : Fin (n + 1) → ℝ := fun i => (n.choose i.val : ℝ) / 2 ^ n
  have hsum : ∑ i : Fin (n + 1), (n.choose i.val : ℝ) = 2 ^ n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (n.choose i : ℝ))]
    exact_mod_cast Nat.sum_range_choose n
  have hsumW : ∑ i, w i = 1 := by
    simp only [w, div_eq_mul_inv, ← Finset.sum_mul, hsum]
    exact mul_inv_cancel₀ (by positivity)
  have hgap := weighted_deficit (0 : Fin (n + 1)) w (fun i => g (i.val + 1))
    (fun _ => by dsimp [w]; positivity) hsumW (fun i => hg _ (Nat.succ_pos i.val)) h₁
  have hcomb (i : Fin (n + 1)) :
      ((i.val + 1 : ℕ) : ℝ) * ((n + 1).choose (i.val + 1) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (n.choose i.val : ℝ) := by
    exact_mod_cast (mul_comm ((n + 1).choose (i.val + 1)) (i.val + 1)).symm.trans
      (Nat.add_one_mul_choose_eq n i.val).symm
  have hw₀ : w 0 = (1 / 2 : ℝ) ^ n := by
    simp [w, one_div, inv_pow]
  have hsum' : ((1 / 2 : ℝ) ^ (n + 1) / (n + 1 : ℕ)) *
      (∑ i : Fin (n + 1), ((i.val + 1 : ℕ) : ℝ) * ((n + 1).choose (i.val + 1) : ℝ) *
        g (i.val + 1)) = (1 / 2) * ∑ i : Fin (n + 1), w i * g (i.val + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcomb]
    dsimp [w]
    rw [pow_succ, div_pow]
    simp only [one_pow, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [hsum']
  calc
    _ ≤ (1 / 2 : ℝ) * (cap - w 0 * deficit) := mul_le_mul_of_nonneg_left hgap (by norm_num)
    _ = _ := by rw [hw₀, pow_succ]; ring

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.weighted_deficit,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.half_thinning_bound] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
