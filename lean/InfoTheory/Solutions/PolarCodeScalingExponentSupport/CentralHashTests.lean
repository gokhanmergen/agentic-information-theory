import InfoTheory.Solutions.PolarCodeScalingExponentSupport.PrefixAveraging
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.UniformEntropy
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.ListEntropy
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.LabeledLaw

/-! Hash-dependent tests for the two sides of the central entropy window. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

variable {L X Y K : Type*} [Fintype L] [Fintype X] [Fintype Y] [Fintype K]

/-- Keep individual source masses up to the prescribed cap. -/
noncomputable def retained (P : ProbDist X) (cap : ℝ) (x : X) : ℝ :=
  if P.pmf x ≤ cap then P.pmf x else 0

private theorem retained_le (P : ProbDist X) (cap : ℝ) (x : X) :
    retained P cap x ≤ P.pmf x := by
  unfold retained
  split_ifs
  · rfl
  · exact P.nonneg x

/-- Low-side test: the deviation of retained mass from uniform of the same mass. -/
noncomputable def leftHashTest (Q : ProbDist L) (P : L → ProbDist X) (f : X → Y) (cap : ℝ) : ℝ :=
  ∑ l, Q.pmf l * ∑ y,
    |hashMass f (retained (P l) cap) y - (∑ x, retained (P l) cap x) / (Fintype.card Y : ℝ)|

/-- The discarded mass is determined by the labeled source alone. -/
noncomputable def leftDiscard (Q : ProbDist L) (P : L → ProbDist X) (cap : ℝ) : ℝ :=
  ∑ l, Q.pmf l * (1 - ∑ x, retained (P l) cap x)

theorem leftHashTest_nonneg (Q : ProbDist L) (P : L → ProbDist X) (f : X → Y) (cap : ℝ) :
    0 ≤ leftHashTest Q P f cap := Finset.sum_nonneg fun l _ =>
  mul_nonneg (Q.nonneg l) (Finset.sum_nonneg fun y _ => abs_nonneg _)

theorem leftHashTest_expected [Nonempty Y] (π : ProbDist K) (Q : ProbDist L)
    (P : L → ProbDist X) (f : K → X → Y) {cap : ℝ} (hc : 0 ≤ cap)
    (hcollision : ∀ x y, x ≠ y → hashCollision π f x y ≤ 1 / (Fintype.card Y : ℝ)) :
    (∑ k, π.pmf k * leftHashTest Q P (f k) cap) ≤ Real.sqrt ((Fintype.card Y : ℝ) * cap) := by
  apply truncated_hash_average_deviation_le π Q f (fun l => retained (P l) cap) hc
  · intro l x
    unfold retained
    split_ifs
    · exact (P l).nonneg _
    · rfl
  · intro l x
    unfold retained
    split_ifs with h
    · exact h
    · exact hc
  · intro l
    rw [← (P l).sum_one]
    exact Finset.sum_le_sum fun x _ => retained_le (P l) cap x
  · exact hcollision

theorem leftHashTest_entropy_deficit [Nonempty Y] (Q : ProbDist L)
    (P : L → ProbDist X) (f : X → Y) (cap : ℝ) :
    log2 (Fintype.card Y : ℝ) - ∑ l, Q.pmf l * shannonEntropy ((P l).map f) ≤
      ((1 + Real.log (Fintype.card Y : ℝ)) / Real.log 2) *
        (leftHashTest Q P f cap + 2 * leftDiscard Q P cap) := by
  have he (l : L) := entropy_deficit_le_truncated_hash (P l) f (retained (P l) cap)
    (retained_le (P l) cap)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset L)) fun l _ =>
    mul_le_mul_of_nonneg_left (he l) (Q.nonneg l)
  have hleft :
      (∑ l, Q.pmf l * (log2 (Fintype.card Y : ℝ) - shannonEntropy ((P l).map f))) =
        log2 (Fintype.card Y : ℝ) - ∑ l, Q.pmf l * shannonEntropy ((P l).map f) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Q.sum_one, one_mul]
  rw [← hleft]
  refine h.trans_eq ?_
  unfold leftHashTest leftDiscard
  conv_rhs =>
    rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

open Classical in
/-- The words having conditional probability at least the inverse list budget. -/
noncomputable def heavyList (P : ProbDist X) (B : ℝ) : Finset X :=
  Finset.univ.filter fun x => 1 / B ≤ P.pmf x

private theorem heavyList_card (P : ProbDist X) {B : ℝ} (hB : 0 < B) :
    ((heavyList P B).card : ℝ) ≤ B := by
  classical
  let S := heavyList P B
  have h : (∑ x ∈ S, 1 / B) ≤ 1 := by
    calc
      _ ≤ ∑ x ∈ S, P.pmf x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
      _ ≤ _ := by
        rw [← P.sum_one]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => P.nonneg x)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at h
  exact (div_le_iff₀ hB).mp h |>.trans_eq (one_mul _)

/-- High-side test: hash collisions among listed words. -/
noncomputable def rightHashTest (Q : ProbDist L) (P : L → ProbDist X) (f : X → Y) (B : ℝ) : ℝ :=
  ∑ l, Q.pmf l * listedHashConflict f (P l).pmf (heavyList (P l) B)

open Classical in
/-- The mass outside the high-side list. -/
noncomputable def rightDiscard (Q : ProbDist L) (P : L → ProbDist X) (B : ℝ) : ℝ :=
  ∑ l, Q.pmf l * ∑ x, if x ∉ heavyList (P l) B then (P l).pmf x else 0

theorem rightHashTest_nonneg (Q : ProbDist L) (P : L → ProbDist X) (f : X → Y) (B : ℝ) :
    0 ≤ rightHashTest Q P f B := by
  unfold rightHashTest listedHashConflict
  exact Finset.sum_nonneg fun l _ => mul_nonneg (Q.nonneg l)
    (Finset.sum_nonneg fun x _ => by split_ifs; exact (P l).nonneg _; rfl)

theorem rightHashTest_expected (π : ProbDist K) (Q : ProbDist L) (P : L → ProbDist X)
    (f : K → X → Y) {B δ : ℝ} (hB : 0 < B) (hδ : 0 ≤ δ)
    (hcollision : ∀ x y, x ≠ y → hashCollision π f x y ≤ δ) :
    (∑ k, π.pmf k * rightHashTest Q P (f k) B) ≤ B * δ := by
  refine listedHashConflict_average_le π Q f (fun l => (P l).pmf) (fun l => (P l).nonneg)
    (fun l => heavyList (P l) B) B (fun l => heavyList_card (P l) hB) ?_ hδ hcollision
  intro l
  rw [← (P l).sum_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => (P l).nonneg x)

theorem rightHashTest_entropy_residual [Nonempty X] (Q : ProbDist L)
    (P : L → ProbDist X) (f : X → Y) (B : ℝ) {e : ℝ} (he : e ≤ 1 / 2)
    (hbudget : rightHashTest Q P f B + rightDiscard Q P B ≤ e) :
    (∑ l, Q.pmf l * (shannonEntropy (P l) - shannonEntropy ((P l).map f))) ≤
      binaryEntropy e + e * log2 (Fintype.card X : ℝ) := by
  classical
  rw [← labelJoint_hash_residual]
  apply residual_entropy_le_of_list (labelJoint Q P) (fun _ => f) (fun l => heavyList (P l) B) he
  refine le_trans (le_of_eq ?_) hbudget
  unfold rightHashTest rightDiscard
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [labelJoint_pmf, listedHashConflict]
  have hd (x : X) : (if x ∉ heavyList (P l) B then Q.pmf l * (P l).pmf x else 0) =
      Q.pmf l * (if x ∉ heavyList (P l) B then (P l).pmf x else 0) := by split_ifs <;> simp
  simp_rw [hd, ← Finset.mul_sum]
  have hc (x : X) : (if ∃ x' ∈ heavyList (P l) B, x' ≠ x ∧ f x = f x' then
      Q.pmf l * (P l).pmf x else 0) = Q.pmf l * (if ∃ x' ∈ heavyList (P l) B, x' ≠ x ∧
        f x = f x' then (P l).pmf x else 0) := by split_ifs <;> simp
  simp_rw [hc, ← Finset.mul_sum]
  rw [add_comm]

run_cmd do
  for decl in [``leftHashTest_expected, ``leftHashTest_entropy_deficit,
      ``rightHashTest_expected, ``rightHashTest_entropy_residual] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
