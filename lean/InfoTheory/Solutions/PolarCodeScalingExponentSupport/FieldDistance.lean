import InfoTheory.Solutions.PolarCodeScalingExponentSupport.FieldCollision

/-! A finite union bound for both distance tests on one field multiplier. -/

open scoped BigOperators Matrix

namespace InfoTheory.Solutions.PolarCodeScalingExponent

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [Fintype F] [DecidableEq F] {ℓ : ℕ}

local instance instFieldDistanceNonzeroScalar : Nonempty {a : F // a ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩

local notation "NonzeroWords" => {v : Fin ℓ → ZMod 2 // v ≠ 0}
local notation "NonzeroScalars" => {a : F // a ≠ 0}

open Classical in
private theorem field_union_bound (S : Finset NonzeroWords)
    (orbit : NonzeroWords → NonzeroScalars ≃ NonzeroWords) (A : Finset (Fin ℓ)) :
    (∑ a : NonzeroScalars, if ∃ x ∈ S, ∀ i ∈ A, (orbit x a).val i = 0 then
      (ProbDist.uniform : ProbDist NonzeroScalars).pmf a else 0) ≤
      (S.card : ℝ) * (((2 ^ (ℓ - A.card) - 1 : ℕ) : ℝ) / ((2 ^ ℓ - 1 : ℕ) : ℝ)) := by
  let P : ProbDist NonzeroScalars := ProbDist.uniform
  calc
    _ ≤ ∑ a, ∑ x ∈ S, if ∀ i ∈ A, (orbit x a).val i = 0 then P.pmf a else 0 := by
      refine Finset.sum_le_sum fun a _ => ?_
      split_ifs with h
      · obtain ⟨x, hx, hz⟩ := h
        calc
          P.pmf a = (if ∀ i ∈ A, (orbit x a).val i = 0 then P.pmf a else 0) :=
            (ite_eq_left hz).symm
          _ ≤ _ := Finset.single_le_sum
            (f := fun v => if ∀ i ∈ A, (orbit v a).val i = 0 then P.pmf a else 0)
            (fun v _ => by split_ifs; exacts [P.nonneg _, le_rfl]) hx
      · exact Finset.sum_nonneg fun v _ => by split_ifs; exacts [P.nonneg _, le_rfl]
    _ = _ := by
      rw [Finset.sum_comm]
      have horbit (x : NonzeroWords) : (∑ a : NonzeroScalars,
          if ∀ i ∈ A, (orbit x a).val i = 0 then P.pmf a else 0) =
          ((2 ^ (ℓ - A.card) - 1 : ℕ) : ℝ) / ((2 ^ ℓ - 1 : ℕ) : ℝ) :=
        uniform_nonzeroOrbit_zeroOn (orbit x) A
      simp_rw [horbit]
      simp [nsmul_eq_mul]

open Classical in
/-- For a candidate list of nonzero low-weight vectors, bound the failure
probability when testing both the suffix-row span and the prefix-column
span. The row-span membership calculation uses multiplication by the
inverse, and the inverse-column membership calculation by the multiplier.
The symmetry estimates apply to these opposite actions on the same sample. -/
theorem field_distance_failure_le
    (E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F) (S : Finset NonzeroWords)
    (A B : Finset (Fin ℓ)) (e : NonzeroScalars ≃ NonzeroScalars) :
    (∑ a : NonzeroScalars,
      if (∃ x ∈ S, ∀ i ∈ A, (x.val ᵥ* multiplicationKernel E (e a).val) i = 0) ∨
        (∃ x ∈ S, ∀ i ∈ B, (multiplicationKernel E a.val *ᵥ x.val) i = 0) then
        (ProbDist.uniform : ProbDist NonzeroScalars).pmf a else 0) ≤
      (S.card : ℝ) * (((2 ^ (ℓ - A.card) - 1 : ℕ) : ℝ) / ((2 ^ ℓ - 1 : ℕ) : ℝ) +
        ((2 ^ (ℓ - B.card) - 1 : ℕ) : ℝ) / ((2 ^ ℓ - 1 : ℕ) : ℝ)) := by
  let row (x : NonzeroWords) := e.trans (multiplicationKernel_rowOrbit E x.val x.property)
  let col (x : NonzeroWords) := multiplicationKernel_columnOrbit E x.val x.property
  let R (a : NonzeroScalars) := ∃ x ∈ S, ∀ i ∈ A, (x.val ᵥ* multiplicationKernel E (e a).val) i = 0
  let C (a : NonzeroScalars) := ∃ x ∈ S, ∀ i ∈ B, (multiplicationKernel E a.val *ᵥ x.val) i = 0
  let P : ProbDist NonzeroScalars := ProbDist.uniform
  have hrow : (∑ a, if R a then P.pmf a else 0) ≤
      (S.card : ℝ) * (((2 ^ (ℓ - A.card) - 1 : ℕ) : ℝ) / ((2 ^ ℓ - 1 : ℕ) : ℝ)) :=
    field_union_bound S row A
  have hcol : (∑ a, if C a then P.pmf a else 0) ≤
      (S.card : ℝ) * (((2 ^ (ℓ - B.card) - 1 : ℕ) : ℝ) / ((2 ^ ℓ - 1 : ℕ) : ℝ)) :=
    field_union_bound S col B
  change (∑ a, if R a ∨ C a then P.pmf a else 0) ≤ _
  rw [mul_add]
  have hcombined := add_le_add hrow hcol
  rw [← Finset.sum_add_distrib] at hcombined
  refine (Finset.sum_le_sum fun a _ => ?_).trans hcombined
  by_cases hr : R a <;> by_cases hc : C a <;> simp [hr, hc, P.nonneg]

run_cmd do
  let decl := ``field_distance_failure_le
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
