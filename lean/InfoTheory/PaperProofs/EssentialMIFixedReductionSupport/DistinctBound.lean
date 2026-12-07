import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Sampling
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Collision bound for uniform ordered samples -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

private theorem one_sub_sum_le_prod {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1) :
    1 - ∑ i ∈ S, g i ≤ ∏ i ∈ S, (1 - g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi hInd =>
    have hsplit := hg i (Finset.mem_insert_self i S)
    have hS : ∀ j ∈ S, 0 ≤ g j ∧ g j ≤ 1 := fun j hj =>
      hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hn : 0 ≤ ∑ j ∈ S, g j := Finset.sum_nonneg fun j hj => (hS j hj).1
    have h := mul_le_mul_of_nonneg_left (hInd hS) (sub_nonneg.mpr hsplit.2)
    nlinarith only [h, mul_nonneg hsplit.1 hn]

private theorem sum_real_range (k : ℕ) :
    (∑ i ∈ Finset.range k, (i : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

/-- The uniform probability of no collision is at least one minus the
sum of the pairwise collision probabilities. -/
theorem iidInjectiveMass_uniform_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    1 - ((k : ℝ) * ((k : ℝ) - 1) / 2) / (Fintype.card ι : ℝ) ≤
      iidInjectiveMass k (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) := by
  let n := Fintype.card ι
  have hn : (0 : ℝ) < n := by dsimp [n]; positivity
  have hni (i : ℕ) (hi : i ∈ Finset.range k) : i ≤ n :=
    (Nat.le_of_lt (Finset.mem_range.mp hi)).trans hk
  have he : iidInjectiveMass k (fun _ : ι => (n : ℝ)⁻¹) =
      ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) := by
    rw [iidInjectiveMass_uniform, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    change (∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ)) / (n : ℝ) ^ k = _
    have hpow : (∏ i ∈ Finset.range k, (n : ℝ)) = (n : ℝ) ^ k := by simp
    rw [← hpow, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Nat.cast_sub (hni i hi)]
    field_simp [hn.ne']
  rw [he, ← sum_real_range, Finset.sum_div]
  exact one_sub_sum_le_prod _ _ fun i hi =>
    ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast hni i hi)⟩

end InfoTheory.PaperProofs.EssentialMIFixedReduction
