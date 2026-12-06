import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace ErasureRigidity

/-- Polarization into signed cubes of centered linear forms. -/
theorem cubic_polarization (a b : ℝ) :
    6 * (a * b ^ 2) = (a + b) ^ 3 + (a - b) ^ 3 - 2 * a ^ 3 := by
  ring

/-- The cubic terms vanish simultaneously only at the prior or a simplex vertex. -/
theorem posterior_eq_prior_or_vertex
    {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (q r : I → ℝ) (hqpos : ∀ i, 0 < q i)
    (hq : ∑ i, q i = 1) (hr : ∑ i, r i = 1)
    (third : ∀ i j : I, ∃ k, k ≠ i ∧ k ≠ j) :
    (∀ i j k, j ≠ i → k ≠ i → j ≠ k →
      r i * (r j / q j - r k / q k) ^ 2 = 0) ↔
      r = q ∨ ∃ i, r i = 1 ∧ ∀ j, j ≠ i → r j = 0 := by
  constructor
  · intro hzero
    by_cases hsingle : ∃ i, ∀ j, j ≠ i → r j = 0
    · obtain ⟨i, hi⟩ := hsingle
      have hsum : ∑ j, r j = r i :=
        Finset.sum_eq_single i (fun j _ hji => hi j hji)
          (fun hi' => (hi' (Finset.mem_univ i)).elim)
      exact Or.inr ⟨i, hsum.symm.trans hr, hi⟩
    · push Not at hsingle
      have hnonzero (x : I) : r x ≠ 0 := by
        intro hx
        have hex : ∃ a, r a ≠ 0 := by
          by_contra! h
          simp [h] at hr
        obtain ⟨a, ha⟩ := hex
        obtain ⟨b, hba, hb⟩ := hsingle a
        have hxa : x ≠ a := by
          rintro rfl
          exact ha hx
        have hbx : b ≠ x := by
          rintro rfl
          exact hb hx
        have hproduct := hzero a b x hba hxa hbx
        simp [hx, ha, hb, (hqpos b).ne'] at hproduct
      have hratio (i j : I) : r i / q i = r j / q j := by
        by_cases hij : i = j
        · rw [hij]
        obtain ⟨k, hki, hkj⟩ := third i j
        have hproduct := hzero k i j hki.symm hkj.symm hij
        have hsquare := (mul_eq_zero.mp hproduct).resolve_left (hnonzero k)
        rw [pow_two] at hsquare
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsquare).elim id id)
      obtain ⟨a⟩ := ‹Nonempty I›
      have hmul (i : I) : r i = (r a / q a) * q i :=
        (div_eq_iff (hqpos i).ne').mp (hratio i a)
      have hfactor : r a / q a = 1 := by
        calc
          r a / q a = ∑ i, (r a / q a) * q i := by
            rw [← Finset.mul_sum, hq, mul_one]
          _ = ∑ i, r i := Finset.sum_congr rfl (fun i _ => (hmul i).symm)
          _ = 1 := hr
      exact Or.inl (funext fun i => by simpa [hfactor] using hmul i)
  · rintro (rfl | ⟨a, _, ha⟩) i j k hji hki _
    · simp [(hqpos j).ne', (hqpos k).ne']
    · by_cases hia : i = a
      · subst i
        simp [ha j hji, ha k hki]
      · simp [ha i hia]

end ErasureRigidity

open Lean in
run_cmd
  for declName in [`ErasureRigidity.cubic_polarization,
      `ErasureRigidity.posterior_eq_prior_or_vertex] do
    let axioms ← Lean.collectAxioms declName
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{declName} depends on non-standard axiom {axiomName}"
