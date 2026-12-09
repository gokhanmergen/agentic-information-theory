import Mathlib

/-!
# Linear information inequalities with a single negative coefficient are Shannon-type

Let `f` be a polymatroid on a finite ground set (`f ∅ = 0`, monotone, submodular).  Consider a
linear functional with exactly one negative coefficient,
`∑_{S ∈ F} a S * f S - b * f T` with all `a S ≥ 0`.  Evaluating it on the entropic vectors
`r {t}` (one fair bit carried by the single variable `t`) shows that validity on entropic vectors
forces `b ≤ ∑_{S ∈ F, t ∈ S} a S` for every `t ∈ T`.  The theorem `one_negative_shannon` shows that
this "singleton covering" condition already implies the inequality for **every** polymatroid.
Hence a valid linear information inequality with at most one negative coefficient is
Shannon-type (it is implied by monotonicity and submodularity), and validity is decided by the
`|T|` linear conditions above.

The proof is the chain (greedy) argument: order `T`, and compare `f (S ∩ T)` with the sum of the
marginal increments of `T` along the chain, via submodularity.
-/

namespace InfoTheory.PaperProofs.OneNegativeInformationInequality

open Finset

variable {α : Type*} [DecidableEq α]

/-- Chain lemma: under the singleton covering condition,
`b * f T ≤ ∑_{S ∈ F} a S * f (S ∩ T)`. -/
theorem chain_bound (f : Finset α → ℝ) (h0 : f ∅ = 0)
    (hmono : ∀ X Y : Finset α, X ⊆ Y → f X ≤ f Y)
    (hsub : ∀ X Y : Finset α, f (X ∪ Y) + f (X ∩ Y) ≤ f X + f Y)
    (F : Finset (Finset α)) (a : Finset α → ℝ) (ha : ∀ S ∈ F, 0 ≤ a S) (b : ℝ) :
    ∀ T : Finset α, (∀ t ∈ T, b ≤ ∑ S ∈ F, if t ∈ S then a S else 0) →
      b * f T ≤ ∑ S ∈ F, a S * f (S ∩ T) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp [h0]
  | @insert x T hx ih =>
    intro hcov
    have ih' := ih (fun t ht => hcov t (mem_insert_of_mem ht))
    set Δ := f (insert x T) - f T with hΔ
    have hΔnn : 0 ≤ Δ := by
      have := hmono T (insert x T) (subset_insert x T); linarith
    -- per-set increment
    have hinc : ∀ S ∈ F,
        a S * f (S ∩ T) + (if x ∈ S then a S else 0) * Δ ≤ a S * f (S ∩ insert x T) := by
      intro S hS
      by_cases hxS : x ∈ S
      · have hEq : S ∩ insert x T = insert x (S ∩ T) := by
          ext y; simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨hy, rfl | hy'⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hy, hy'⟩
          · rintro (rfl | ⟨hy, hy'⟩)
            · exact ⟨hxS, Or.inl rfl⟩
            · exact ⟨hy, Or.inr hy'⟩
        have hU : insert x (S ∩ T) ∪ T = insert x T := by
          ext y; simp only [mem_union, mem_insert, mem_inter]; tauto
        have hI : insert x (S ∩ T) ∩ T = S ∩ T := by
          ext y; simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨rfl | ⟨hy, hy'⟩, hyT⟩
            · exact absurd hyT hx
            · exact ⟨hy, hy'⟩
          · rintro ⟨hy, hy'⟩; exact ⟨Or.inr ⟨hy, hy'⟩, hy'⟩
        have hs := hsub (insert x (S ∩ T)) T
        rw [hU, hI] at hs
        rw [if_pos hxS, hEq]
        have : f (S ∩ T) + Δ ≤ f (insert x (S ∩ T)) := by rw [hΔ]; linarith
        nlinarith [ha S hS]
      · have hEq : S ∩ insert x T = S ∩ T := by
          ext y; simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨hy, rfl | hy'⟩
            · exact absurd hy hxS
            · exact ⟨hy, hy'⟩
          · rintro ⟨hy, hy'⟩; exact ⟨hy, Or.inr hy'⟩
        rw [if_neg hxS, hEq]; simp
    have hsum := Finset.sum_le_sum hinc
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
    have hcx := hcov x (mem_insert_self x T)
    have hmul : b * Δ ≤ (∑ S ∈ F, if x ∈ S then a S else 0) * Δ :=
      mul_le_mul_of_nonneg_right hcx hΔnn
    have : b * f (insert x T) = b * f T + b * Δ := by rw [hΔ]; ring
    linarith

/-- **One negative coefficient ⇒ Shannon-type.**  If `a ≥ 0` on `F` and every `t ∈ T` is
covered with weight at least `b` (`b ≤ ∑_{S ∈ F, t ∈ S} a S`), then
`b * f T ≤ ∑_{S ∈ F} a S * f S` for every polymatroid `f`. -/
theorem one_negative_shannon (f : Finset α → ℝ) (h0 : f ∅ = 0)
    (hmono : ∀ X Y : Finset α, X ⊆ Y → f X ≤ f Y)
    (hsub : ∀ X Y : Finset α, f (X ∪ Y) + f (X ∩ Y) ≤ f X + f Y)
    (F : Finset (Finset α)) (a : Finset α → ℝ) (ha : ∀ S ∈ F, 0 ≤ a S) (b : ℝ)
    (T : Finset α) (hcov : ∀ t ∈ T, b ≤ ∑ S ∈ F, if t ∈ S then a S else 0) :
    b * f T ≤ ∑ S ∈ F, a S * f S := by
  have h1 := chain_bound f h0 hmono hsub F a ha b T hcov
  have h2 : ∑ S ∈ F, a S * f (S ∩ T) ≤ ∑ S ∈ F, a S * f S := by
    apply Finset.sum_le_sum
    intro S hS
    exact mul_le_mul_of_nonneg_left (hmono _ _ inter_subset_left) (ha S hS)
  linarith

/-- The covering condition is also necessary: evaluating the inequality at the "one fair bit on
`t`" vector `r_t S = 1[t ∈ S]` (an entropic vector) gives exactly `b ≤ ∑_{S ∋ t} a S`. -/
theorem covering_necessary (F : Finset (Finset α)) (a : Finset α → ℝ) (b : ℝ)
    (T : Finset α) (t : α) (ht : t ∈ T)
    (hvalid : b * (if t ∈ T then (1 : ℝ) else 0) ≤
      ∑ S ∈ F, a S * (if t ∈ S then (1 : ℝ) else 0)) :
    b ≤ ∑ S ∈ F, if t ∈ S then a S else 0 := by
  rw [if_pos ht, mul_one] at hvalid
  calc b ≤ _ := hvalid
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S _
      split_ifs <;> simp

run_cmd do
  for result in #[``chain_bound, ``one_negative_shannon, ``covering_necessary] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.OneNegativeInformationInequality
