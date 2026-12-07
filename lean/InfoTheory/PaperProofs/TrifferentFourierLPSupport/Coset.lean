import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.GroupTheory.QuotientGroup.Finite

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.TrifferentFourierLP

/-- The proportion of the uniform code lying in each fiber of a coset projection. -/
noncomputable def fiberMass {α Q : Type*} [DecidableEq Q] (C : Finset α)
    (q : α → Q) (a : Q) : ℝ := (C.filter (fun x => q x = a)).card / C.card

/-- Shannon entropy, in nats, of a law on a finite alphabet. -/
noncomputable def finiteEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ x, -(p x * Real.log (p x))

private theorem split_entropy {Q H : Type*} [Fintype Q] [Fintype H] [Nonempty H]
    (p : Q → ℝ) (hp : ∀ q, 0 ≤ p q) (hsum : ∑ q, p q = 1) :
    finiteEntropy (fun x : Q × H => p x.1 / Fintype.card H) =
      finiteEntropy p + Real.log (Fintype.card H) := by
  have hN : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  unfold finiteEntropy
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have h (q : Q) : (Fintype.card H : ℝ) * -(p q / Fintype.card H *
      Real.log (p q / Fintype.card H)) =
        -(p q * Real.log (p q)) + p q * Real.log (Fintype.card H) := by
    obtain hq | hq := (hp q).eq_or_lt
    · simp [← hq]
    · rw [Real.log_div hq.ne' hN.ne']
      field_simp
      ring
  simp_rw [h, sum_add_distrib, ← sum_mul, hsum, one_mul]

/-- In coset coordinates, adding a uniform subgroup element has law
`(q, h) ↦ P(Q = q) / |H|`. Twice its entropic Ruzsa distance from the
uniform code is the expected log-size loss plus the expected log-density defect. -/
theorem coset_ruzsa_localization {α Q H : Type*} [DecidableEq Q] [Fintype Q]
    [Fintype H] [Nonempty H] (C : Finset α) (hC : C.Nonempty) (q : α → Q) :
    let p := fiberMass C q
    let smoothed : Q × H → ℝ := fun a => p a.1 / Fintype.card H
    2 * (finiteEntropy smoothed - Real.log C.card / 2 -
      Real.log (Fintype.card H) / 2) =
      ∑ a, p a *
        ((Real.log C.card - Real.log (C.filter (fun x => q x = a)).card) +
        (Real.log (Fintype.card H) - Real.log (C.filter (fun x => q x = a)).card)) := by
  dsimp only
  have hM : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hp (a : Q) : 0 ≤ fiberMass C q a := by unfold fiberMass; positivity
  have hsum : ∑ a, fiberMass C q a = 1 := by
    unfold fiberMass
    rw [← sum_div]
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    simp [hM.ne']
  rw [split_entropy _ hp hsum]
  have he (a : Q) : fiberMass C q a *
      ((Real.log C.card - Real.log (C.filter (fun x => q x = a)).card) +
      (Real.log (Fintype.card H) - Real.log (C.filter (fun x => q x = a)).card)) =
        2 * -(fiberMass C q a * Real.log (fiberMass C q a)) +
          fiberMass C q a * (Real.log (Fintype.card H) - Real.log C.card) := by
    unfold fiberMass
    by_cases hz : (C.filter fun x => q x = a).card = 0
    · simp [hz]
    · rw [Real.log_div (Nat.cast_ne_zero.mpr hz) hM.ne']
      ring
  simp_rw [he, sum_add_distrib, ← mul_sum, ← sum_mul, hsum, one_mul]
  unfold finiteEntropy
  ring

/-- Probability mass at `z` of (X + U_H), where (X) is uniform on `C`.
For each codeword (x) in the coset of (z), exactly one subgroup element
satisfies (x + h = z). -/
noncomputable def uniformSumMass {G : Type*} [AddCommGroup G] (C : Finset G)
    (H : AddSubgroup G) [Fintype H] (z : G) : ℝ := by
  classical
  exact (C.filter (fun x => z - x ∈ H)).card / ((C.card : ℝ) * Fintype.card H)

/-- The localization identity for a uniform code and a uniform additive subgroup. -/
theorem coset_ruzsa_localization_addSubgroup {G : Type*} [AddCommGroup G] [Fintype G]
    (C : Finset G) (hC : C.Nonempty) (H : AddSubgroup G) [Fintype H] [Fintype (G ⧸ H)]
    [DecidableEq (G ⧸ H)] :
    2 * (finiteEntropy (uniformSumMass C H) - Real.log C.card / 2 -
      Real.log (Fintype.card H) / 2) =
      ∑ a : G ⧸ H, fiberMass C (fun x : G => (x : G ⧸ H)) a *
        ((Real.log C.card - Real.log (C.filter (fun x : G => (x : G ⧸ H) = a)).card) +
        (Real.log (Fintype.card H) - Real.log (C.filter (fun x : G => (x : G ⧸ H) = a)).card)) := by
  classical
  let q (x : G) : G ⧸ H := x
  let e : G ≃ (G ⧸ H) × H := AddSubgroup.addGroupEquivQuotientProdAddSubgroup
  have he (z : G) : (e z).1 = q z := rfl
  have hm (z : G) : uniformSumMass C H z =
      fiberMass C q (e z).1 / Fintype.card H := by
    unfold uniformSumMass fiberMass
    rw [he, div_div]
    have hf : C.filter (fun x => z - x ∈ H) = C.filter (fun x => q x = q z) := by
      ext x
      simp only [mem_filter, q]
      rw [eq_comm (a := (x : G ⧸ H)), QuotientAddGroup.eq_iff_sub_mem]
    rw [hf]
  have hent : finiteEntropy (uniformSumMass C H) =
      finiteEntropy (fun x : (G ⧸ H) × H => fiberMass C q x.1 / Fintype.card H) := by
    unfold finiteEntropy
    simp only [hm]
    exact e.sum_comp (fun x : (G ⧸ H) × H =>
      -(fiberMass C q x.1 / Fintype.card H * Real.log (fiberMass C q x.1 / Fintype.card H)))
  rw [hent]
  exact coset_ruzsa_localization (H := H) C hC q

end InfoTheory.PaperProofs.TrifferentFourierLP
