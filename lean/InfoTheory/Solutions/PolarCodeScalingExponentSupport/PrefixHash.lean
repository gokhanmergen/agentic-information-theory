import InfoTheory.Solutions.PolarCodeScalingExponentSupport.Translation

/-!
# Truncated prefix hashing

The two estimates charge only the hash-dependent truncated source mass.
Atypical source mass need not enter the Markov test on hash families.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]

open Classical in
/-- The image mass of a finite nonnegative source under a hash. -/
noncomputable def hashMass (f : X → Y) (q : X → ℝ) (y : Y) : ℝ :=
  ∑ x, if f x = y then q x else 0

open Classical in
/-- The pairwise collision probability for the sampled hash. -/
noncomputable def hashCollision (P : ProbDist K) (f : K → X → Y) (x x' : X) : ℝ :=
  ∑ k, if f k x = f k x' then P.pmf k else 0

private theorem hashMass_sum (f : X → Y) (q : X → ℝ) :
    ∑ y, hashMass f q y = ∑ x, q x := by
  classical
  unfold hashMass
  rw [Finset.sum_comm]
  simp

open Classical in
private theorem hashMass_squares (f : X → Y) (q : X → ℝ) :
    (∑ y, hashMass f q y ^ 2) =
      ∑ x, ∑ x', if f x = f x' then q x * q x' else 0 := by
  classical
  unfold hashMass
  have hmul (x x' : X) (y : Y) :
      (if f x = y then q x else 0) * (if f x' = y then q x' else 0) =
        if f x = y ∧ f x' = y then q x * q x' else 0 := by
    by_cases hx : f x = y <;> by_cases hx' : f x' = y <;> simp [hx, hx']
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum, hmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  by_cases h : f x = f x'
  · simp [← h]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun y _ => ?_
    exact ite_eq_right (fun he => h (he.1.trans he.2.symm))

private theorem expectation_squares (P : ProbDist K) (f : K → X → Y) (q : X → ℝ) :
    (∑ k, P.pmf k * (∑ y, hashMass (f k) q y ^ 2)) =
      ∑ x, ∑ x', q x * q x' * hashCollision P f x x' := by
  classical
  simp_rw [hashMass_squares, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  unfold hashCollision
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : f k x = f k x' <;> simp [h, mul_comm]

private theorem centered_squares (f : X → Y) (q : X → ℝ) [Nonempty Y] :
    let d := ∑ x, q x
    (∑ y, (hashMass f q y - d / (Fintype.card Y : ℝ)) ^ 2) =
      (∑ y, hashMass f q y ^ 2) - d ^ 2 / (Fintype.card Y : ℝ) := by
  let d := ∑ x, q x
  let n : ℝ := Fintype.card Y
  have hn : n ≠ 0 := by
    dsimp [n]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Y ≠ 0)
  change (∑ y, (hashMass f q y - d / n) ^ 2) = (∑ y, hashMass f q y ^ 2) - d ^ 2 / n
  have hpoint (y : Y) : (hashMass f q y - d / n) ^ 2 =
      hashMass f q y ^ 2 - (2 * (d / n)) * hashMass f q y + (d / n) ^ 2 := by ring
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hashMass_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (∑ y, hashMass f q y ^ 2) - 2 * (d / n) * d + n * (d / n) ^ 2 = _
  field_simp
  <;> ring

/-- The expected squared centered mass after hashing is at most the sum of
squared retained input masses. A bound on distinct-pair collisions suffices. -/
theorem truncated_hash_centered_squares_le [Nonempty Y] (P : ProbDist K)
    (f : K → X → Y) (q : X → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hcollision : ∀ x x', x ≠ x' → hashCollision P f x x' ≤ 1 / (Fintype.card Y : ℝ)) :
    let d := ∑ x, q x
    (∑ k, P.pmf k * ∑ y, (hashMass (f k) q y - d / (Fintype.card Y : ℝ)) ^ 2) ≤
      ∑ x, q x ^ 2 := by
  classical
  let d := ∑ x, q x
  let n : ℝ := Fintype.card Y
  change (∑ k, P.pmf k * ∑ y, (hashMass (f k) q y - d / n) ^ 2) ≤ _
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Y)
  have hbase : (∑ x, ∑ x', q x * q x' * hashCollision P f x x') ≤
      d ^ 2 / n + ∑ x, q x ^ 2 := by
    calc
      _ ≤ ∑ x, ∑ x', (q x * q x' / n + (if x = x' then q x ^ 2 else 0)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => ?_
        by_cases h : x = x'
        · subst x'
          simp only [hashCollision, ite_true, ProbDist.sum_one, mul_one]
          rw [pow_two]
          exact le_add_of_nonneg_left (div_nonneg (mul_nonneg (hq x) (hq x)) hn.le)
        · rw [ite_eq_right h, add_zero, div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left (hcollision x x' h) (mul_nonneg (hq x) (hq x'))
      _ = _ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
        simp only [d, pow_two, eq_comm]
        simp [← Finset.sum_mul]
  have hcenter (k : K) : (∑ y, (hashMass (f k) q y - d / n) ^ 2) =
      (∑ y, hashMass (f k) q y ^ 2) - d ^ 2 / n :=
    centered_squares (f k) q
  simp_rw [hcenter, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul (f := P.pmf), P.sum_one, one_mul, expectation_squares]
  linarith only [hbase]

open Classical in
/-- Mass of listed words whose hash value is shared by another listed word.
Words outside the list are deliberately excluded from this quantity. -/
noncomputable def listedHashConflict (f : X → Y) (q : X → ℝ) (S : Finset X) : ℝ :=
  ∑ x ∈ S, if ∃ x' ∈ S, x' ≠ x ∧ f x = f x' then q x else 0

/-- The expected listed collision mass is bounded by list size times the
pairwise hash-collision probability times the retained probability mass. -/
theorem listedHashConflict_expectation_le (P : ProbDist K)
    (f : K → X → Y) (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) (S : Finset X)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hcollision : ∀ x x', x ≠ x' → hashCollision P f x x' ≤ δ) :
    (∑ k, P.pmf k * listedHashConflict (f k) q S) ≤
      (S.card : ℝ) * δ * ∑ x ∈ S, q x := by
  classical
  have hpoint (k : K) (x : X) :
      (if ∃ x' ∈ S, x' ≠ x ∧ f k x = f k x' then q x else 0) ≤
        ∑ x' ∈ S.erase x, if f k x = f k x' then q x else 0 := by
    split_ifs with h
    · obtain ⟨x', hx', hne, he⟩ := h
      exact (show q x = (if f k x = f k x' then q x else 0) by simp [he]).le.trans
        (Finset.single_le_sum (f := fun z => if f k x = f k z then q x else 0)
          (fun z _ => by split_ifs; exacts [hq x, le_rfl])
          (Finset.mem_erase.mpr ⟨hne, hx'⟩))
    · exact Finset.sum_nonneg fun z _ => by split_ifs; exacts [hq x, le_rfl]
  calc
    _ ≤ ∑ k, P.pmf k * ∑ x ∈ S, ∑ x' ∈ S.erase x, if f k x = f k x' then q x else 0 :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun x _ => hpoint k x) (P.nonneg k)
    _ = ∑ x ∈ S, ∑ x' ∈ S.erase x, q x * hashCollision P f x x' := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [hashCollision, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : f k x = f k x' <;> simp [h, mul_comm]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      calc
        _ ≤ ∑ _x' ∈ S.erase x, q x * δ :=
          Finset.sum_le_sum fun x' hx' => mul_le_mul_of_nonneg_left
            (hcollision _ _ (Finset.mem_erase.mp hx').1.symm) (hq x)
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hs : ((S.erase x).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_erase_le
          have hm := mul_le_mul_of_nonneg_right hs (mul_nonneg (hq x) hδ)
          convert hm using 1 <;> ring

run_cmd do
  for decl in [``truncated_hash_centered_squares_le, ``listedHashConflict_expectation_le] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
