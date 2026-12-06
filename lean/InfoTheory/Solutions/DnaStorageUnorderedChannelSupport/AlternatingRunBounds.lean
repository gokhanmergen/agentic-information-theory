import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.AlternatingRunChannel
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.RunInformation
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.RunDiscrimination

/-!
# Bit discrimination and vanishing probabilities for alternating runs
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

open Bridge

def decodeRunPair {k : ℕ} (z : RunPair k) : Bool := z.2.val < z.1.val

theorem runPairRow_error_le {k : ℕ} (hk : 0 < k) (x : Bool)
    {d : ℝ} (hd : 1 - d ∈ Set.Icc 0 1) (hp : 0 < 1 - d) :
    (∑ z : RunPair k, if x ≠ decodeRunPair z then (runPairRow k x d hd).pmf z else 0) ≤
      5 / (9 * (k : ℝ) * (1 - d)) := by
  classical
  let P := (survivingRun (firstRun k x) (1 - d) hd).prod
    (survivingRun (secondRun k x) (1 - d) hd)
  let f : RunPair k → ℝ := fun z => if x ≠ decodeRunPair z then 1 else 0
  have he := sum_pmf_mul_comp P (packRunLengths k x) f
  have hchange : (∑ z : RunPair k, if x ≠ decodeRunPair z then (runPairRow k x d hd).pmf z else 0) =
      ∑ z, P.pmf z * f (packRunLengths k x z) := by
    rw [he]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : x ≠ decodeRunPair z <;> simp [hz, f, runPairRow, P]
  rw [hchange]
  cases x
  · change (∑ z : Fin (k + 1) × Fin (4 * k + 1),
      ((survivingRun k (1 - d) hd).pmf z.1 * (survivingRun (4 * k) (1 - d) hd).pmf z.2) *
        (if false ≠ decide (z.2.val < z.1.val) then 1 else 0)) ≤ _
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_).trans
      (alternatingRun_discrimination_le k hk (1 - d) hd hp)
    by_cases h : i.val < j.val
    · simp [h, Nat.le_of_lt h, mul_comm]
    · by_cases hle : i.val ≤ j.val
      · simpa [h, hle] using mul_nonneg ((survivingRun (4 * k) (1 - d) hd).nonneg i)
          ((survivingRun k (1 - d) hd).nonneg j)
      · simp [h, hle]
  · change (∑ z : Fin (4 * k + 1) × Fin (k + 1),
      ((survivingRun (4 * k) (1 - d) hd).pmf z.1 * (survivingRun k (1 - d) hd).pmf z.2) *
        (if true ≠ decide (z.2.val < z.1.val) then 1 else 0)) ≤ _
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_).trans
      (alternatingRun_discrimination_le k hk (1 - d) hd hp)
    by_cases h : j.val < i.val
    · simp [h, Nat.not_le.mpr h]
    · simp [h, Nat.le_of_not_gt h]

theorem runPair_error_le {k : ℕ} (hk : 0 < k)
    {d : ℝ} (hd : 1 - d ∈ Set.Icc 0 1) (hp : 0 < 1 - d) :
    estErrorProb ((runPairDMC k d hd).joint ProbDist.uniform) decodeRunPair ≤
      5 / (9 * (k : ℝ) * (1 - d)) := by
  classical
  rw [estErrorProb, Fintype.sum_prod_type]
  have h (x : Bool) : (∑ z : RunPair k, if x ≠ decodeRunPair z then
      (ProbDist.uniform : ProbDist Bool).pmf x * (runPairRow k x d hd).pmf z else 0) =
      (ProbDist.uniform : ProbDist Bool).pmf x *
        (∑ z : RunPair k, if x ≠ decodeRunPair z then (runPairRow k x d hd).pmf z else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
  calc
    _ = ∑ x : Bool, (ProbDist.uniform : ProbDist Bool).pmf x *
        (∑ z : RunPair k, if x ≠ decodeRunPair z then (runPairRow k x d hd).pmf z else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Eq.trans (b := ∑ z : RunPair k, if x ≠ decodeRunPair z then
        (ProbDist.uniform : ProbDist Bool).pmf x * (runPairRow k x d hd).pmf z else 0) ?_ (h x)
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases he : decodeRunPair z = x
      · simp [he]
      · simp [he, Ne.symm he, DMC.joint, runPairDMC]
    _ ≤ _ := by
      refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (runPairRow_error_le hk x hd hp) (ProbDist.uniform.nonneg x)).trans_eq ?_
      rw [← Finset.sum_mul, ProbDist.sum_one, one_mul]

private theorem sum_survivingRun_zero (n : ℕ) (d : ℝ) (hd : 1 - d ∈ Set.Icc 0 1) :
    (∑ i : Fin (n + 1), if i.val = 0 then (survivingRun n (1 - d) hd).pmf i else 0) = d ^ n := by
  classical
  rw [Finset.sum_eq_single 0]
  · simp [survivingRun_zero]
  · intro i _ hi
    have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [hn]
  · simp

theorem runPair_vanishing {k : ℕ} (x : Bool) {d : ℝ} (hd : 1 - d ∈ Set.Icc 0 1) :
    (∑ z : RunPair k, if z.1.val = 0 then (runPairRow k x d hd).pmf z else 0) = d ^ firstRun k x ∧
    (∑ z : RunPair k, if z.2.val = 0 then (runPairRow k x d hd).pmf z else 0) = d ^ secondRun k x := by
  classical
  let P := survivingRun (firstRun k x) (1 - d) hd
  let Q := survivingRun (secondRun k x) (1 - d) hd
  let f (z : RunPair k) : ℝ := if z.1.val = 0 then 1 else 0
  let g (z : RunPair k) : ℝ := if z.2.val = 0 then 1 else 0
  have hf := sum_pmf_mul_comp (P.prod Q) (packRunLengths k x) f
  have hg := sum_pmf_mul_comp (P.prod Q) (packRunLengths k x) g
  simp only [f, g, packRunLengths, Fin.val_castLE, mul_ite, mul_zero, mul_one] at hf hg
  have hrow : runPairRow k x d hd = (P.prod Q).map (packRunLengths k x) := rfl
  rw [hrow, ← hf, ← hg]
  constructor
  · rw [Fintype.sum_prod_type]
    simp only [ProbDist.prod]
    refine (Finset.sum_congr rfl (g := fun i => if i.val = 0 then P.pmf i else 0)
      fun i _ => ?_).trans (sum_survivingRun_zero _ _ hd)
    by_cases h : i.val = 0 <;> simp [h, ← Finset.mul_sum, Q.sum_one]
  · rw [Fintype.sum_prod_type_right]
    simp only [ProbDist.prod]
    refine (Finset.sum_congr rfl (g := fun i => if i.val = 0 then Q.pmf i else 0)
      fun i _ => ?_).trans (sum_survivingRun_zero _ _ hd)
    by_cases h : i.val = 0 <;> simp [h, ← Finset.sum_mul, P.sum_one]

run_cmd do
  for decl in [``runPairRow_error_le, ``runPair_error_le, ``runPair_vanishing] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
