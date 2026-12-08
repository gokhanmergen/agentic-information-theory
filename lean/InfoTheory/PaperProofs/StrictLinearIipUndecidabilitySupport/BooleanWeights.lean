import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Boolean-lattice inversion and its uniform coordinate error bound. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Finset

variable {α : Type*} [DecidableEq α]

/-- Boolean-lattice Möbius coefficients. -/
def booleanWeight (x : Finset α → ℝ) (U : Finset α) : ℝ :=
  ∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card) * x T

private theorem interval_cancel (T V : Finset α) (hTV : T ⊆ V) :
    (∑ U ∈ V.powerset.filter (fun U => T ⊆ U), (-1 : ℝ) ^ (U.card - T.card)) =
      if T = V then 1 else 0 := by
  have h : V.powerset.filter (fun U => T ⊆ U) = ((V \ T).powerset).image (T ∪ ·) := by
    rw [← Icc_eq_filter_powerset, Icc_eq_image_powerset hTV]
  rw [h, sum_image]
  · have hcard (U : Finset α) (hU : U ∈ (V \ T).powerset) :
        (T ∪ U).card - T.card = U.card := by
      have hd : Disjoint T U := disjoint_sdiff.mono_right (mem_powerset.mp hU)
      rw [card_union_of_disjoint hd, Nat.add_sub_cancel_left]
    simp only [sum_congr rfl (fun U hU => congrArg ((-1 : ℝ) ^ ·) (hcard U hU))]
    by_cases h : T = V
    · subst T
      simp
    · have hn : (V \ T).Nonempty := sdiff_nonempty.2 (fun h' => h (Subset.antisymm hTV h'))
      have hz := sum_powerset_neg_one_pow_card_of_nonempty hn
      rw [if_neg h]
      exact_mod_cast hz
  · intro U hU W hW he
    have hdisj (X : Finset α) (hX : X ∈ (V \ T).powerset) : Disjoint T X :=
      disjoint_sdiff.mono_right (mem_powerset.mp hX)
    have hrec (X : Finset α) (hX : X ∈ (V \ T).powerset) : (T ∪ X) \ T = X := by
      ext a
      have hd := Finset.disjoint_left.mp (hdisj X hX)
      simpa only [mem_sdiff, mem_union] using
        (show (a ∈ T ∨ a ∈ X) ∧ a ∉ T ↔ a ∈ X from
          ⟨fun h => h.1.resolve_left h.2, fun hx => ⟨Or.inr hx, fun ht => hd ht hx⟩⟩)
    simpa only [hrec _ hU, hrec _ hW] using congrArg (fun E => E \ T) he

/-- Summing the Möbius coefficients over subsets recovers the original table. -/
theorem sum_booleanWeight (x : Finset α → ℝ) (V : Finset α) :
    (∑ U ∈ V.powerset, booleanWeight x U) = x V := by
  have hinner (U : Finset α) (hU : U ∈ V.powerset) :
      booleanWeight x U =
        ∑ T ∈ V.powerset, if T ⊆ U then (-1 : ℝ) ^ (U.card - T.card) * x T else 0 := by
    rw [← sum_filter, booleanWeight]
    congr 1
    ext T
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h.trans (mem_powerset.mp hU), h⟩, And.right⟩
  rw [sum_congr rfl hinner, sum_comm]
  have hout (T : Finset α) (hT : T ∈ V.powerset) :
      (∑ U ∈ V.powerset, if T ⊆ U then (-1 : ℝ) ^ (U.card - T.card) * x T else 0) =
        if T = V then x V else 0 := by
    rw [← sum_filter, ← sum_mul, interval_cancel T V (mem_powerset.mp hT)]
    split_ifs with h
    · rw [h, one_mul]
    · rw [zero_mul]
  rw [sum_congr rfl hout]
  simp

/-- Perturbing the table by at most `ε` per coordinate perturbs each coefficient
by at most the number of coordinates that can change times `ε`. -/
theorem booleanWeight_perturbation (x y : Finset α → ℝ) (U : Finset α)
    (T₀ : Finset (Finset α)) {ε : ℝ}
    (hε : 0 ≤ ε) (hbound : ∀ T ∈ U.powerset, |x T - y T| ≤ ε)
    (hzero : ∀ T ∈ U.powerset, T ∉ T₀ → x T = y T) :
    |booleanWeight x U - booleanWeight y U| ≤ T₀.card * ε := by
  classical
  rw [booleanWeight, booleanWeight, ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (T : Finset α) (hT : T ∈ U.powerset) :
      |(-1 : ℝ) ^ (U.card - T.card) * x T - (-1 : ℝ) ^ (U.card - T.card) * y T| =
        |x T - y T| := by
    rw [← mul_sub, abs_mul, abs_pow]
    norm_num
  rw [sum_congr rfl hterm]
  have hf : (∑ T ∈ U.powerset, |x T - y T|) =
      ∑ T ∈ U.powerset.filter (· ∈ T₀), |x T - y T| := by
    rw [sum_filter]
    apply sum_congr rfl
    intro T hT
    split_ifs with hT₀
    · rfl
    · simp [hzero T hT hT₀]
  rw [hf]
  calc
    _ ≤ ∑ _ ∈ U.powerset.filter (· ∈ T₀), ε := sum_le_sum fun T hT =>
      hbound T (mem_filter.mp hT).1
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card fun _ hT => (mem_filter.mp hT).2)) hε

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.StrictLinearIipUndecidability.sum_booleanWeight,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.booleanWeight_perturbation] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
