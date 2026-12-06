import InfoTheory.Solutions.PolarCodeScalingExponentSupport.TensorRows

/-!
# Factoring the likelihood after fixing previous rows

All later row entries remain in the sum. A bijection in each row and
transposition of the resulting table make these sums independent by column.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

open Classical in
/-- Fix every earlier row, and constrain the current raw row by `accept`.
Summing over later rows factors into one sum per column after the row
bijection. -/
theorem tensor_likelihood_factor {B : Type*} [Fintype B] [DecidableEq B] {ℓ : ℕ}
    (a : Fin ℓ) (e : (B → ZMod 2) ≃ (B → ZMod 2)) (previous : Fin ℓ → B → ZMod 2)
    (accept : (B → ZMod 2) → Prop) (w : B → (Fin ℓ → ZMod 2) → ℝ) :
    (∑ raw : Fin ℓ → B → ZMod 2,
      if (∀ i, i < a → raw i = previous i) ∧ accept (raw a) then
        ∏ j, w j (fun i => e (raw i) j) else 0) =
      ∑ v : B → ZMod 2, if accept v then
        ∏ j, ∑ z : Fin ℓ → ZMod 2,
          if (∀ i, i < a → z i = e (previous i) j) ∧ z a = e v j then w j z else 0
        else 0 := by
  classical
  let prior (raw : Fin ℓ → B → ZMod 2) := ∀ i, i < a → raw i = previous i
  let value (raw : Fin ℓ → B → ZMod 2) := ∏ j, w j (fun i => e (raw i) j)
  have hfiber (v : B → ZMod 2) :
      (∑ raw : Fin ℓ → B → ZMod 2, if prior raw ∧ raw a = v then value raw else 0) =
        ∏ j, ∑ z : Fin ℓ → ZMod 2,
          if (∀ i, i < a → z i = e (previous i) j) ∧ z a = e v j then w j z else 0 := by
    let tab : (B → Fin ℓ → ZMod 2) ≃ (Fin ℓ → B → ZMod 2) := {
      toFun z i := e.symm (fun j => z j i)
      invFun u j i := e (u i) j
      left_inv z := by funext j i; simp
      right_inv u := by funext i; simp
    }
    rw [← tab.sum_comp, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    let cond (j : B) := (∀ i, i < a → z j i = e (previous i) j) ∧ z j a = e v j
    have hcond : (prior (tab z) ∧ tab z a = v) ↔ ∀ j, cond j := by
      change ((∀ i, i < a → e.symm (fun j => z j i) = previous i) ∧
        e.symm (fun j => z j a) = v) ↔ ∀ j, cond j
      constructor
      · rintro ⟨hprev, hcur⟩ j
        constructor
        · intro i hi
          exact congrFun (e.symm_apply_eq.mp (hprev i hi)) j
        · exact congrFun (e.symm_apply_eq.mp hcur) j
      · intro h
        constructor
        · intro i hi
          exact e.symm_apply_eq.mpr (funext fun j => (h j).1 i hi)
        · exact e.symm_apply_eq.mpr (funext fun j => (h j).2)
    have hw : value (tab z) = ∏ j, w j (z j) := by
      unfold value
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      funext i
      exact congrFun (e.apply_symm_apply _) j
    by_cases h : ∀ j, cond j
    · rw [ite_eq_left (hcond.mpr h), hw]
      exact Finset.prod_congr rfl fun j _ => (ite_eq_left (h j)).symm
    · rw [ite_eq_right (mt hcond.mp h)]
      obtain ⟨j, hj⟩ := not_forall.mp h
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm
  have hsum :
      (∑ raw : Fin ℓ → B → ZMod 2, if prior raw ∧ accept (raw a) then value raw else 0) =
        ∑ v : B → ZMod 2, if accept v then
          ∑ raw : Fin ℓ → B → ZMod 2, if prior raw ∧ raw a = v then value raw else 0
        else 0 := by
    have hswap (v : B → ZMod 2) :
        (if accept v then
          ∑ raw : Fin ℓ → B → ZMod 2, if prior raw ∧ raw a = v then value raw else 0
        else 0) =
          ∑ raw : Fin ℓ → B → ZMod 2, if prior raw ∧ raw a = v ∧ accept v then value raw else 0 := by
      by_cases hv : accept v <;> simp [hv]
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun raw _ => ?_
    rw [Finset.sum_eq_single (raw a)]
    · by_cases h : prior raw ∧ accept (raw a) <;> simp_all
    · intro v _ hv
      simp [Ne.symm hv]
    · simp
  change (∑ raw, if prior raw ∧ accept (raw a) then value raw else 0) = _
  simpa only [hfiber] using hsum

run_cmd do
  let decl := ``tensor_likelihood_factor
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
