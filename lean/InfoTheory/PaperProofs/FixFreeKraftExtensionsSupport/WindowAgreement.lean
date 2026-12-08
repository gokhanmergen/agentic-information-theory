import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.WindowCounts
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.Residual

/-! A quantitative agreement bound for thresholds of overlapping cyclic windows. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

private def leftBad (h d l : ℕ) [NeZero h] : Finset (ZMod h) :=
  univ.filter fun i => i.val < d ∨ h < i.val + l

private def rightBad (h d l : ℕ) [NeZero h] : Finset (ZMod h) :=
  univ.filter fun i => h < d + i.val + l

private theorem leftBad_card {h d l : ℕ} [NeZero h] (hl : 1 ≤ l) (hfit : d + l ≤ h) :
    (leftBad h d l).card ≤ d + l - 1 := by
  rw [← card_range (d + l - 1)]
  let f (i : ZMod h) : ℕ := if i.val < d then i.val else d + (i.val - (h - l + 1))
  apply card_le_card_of_injOn f
  · intro i hi
    have huv := i.val_lt
    change i ∈ leftBad h d l at hi
    have h := (mem_filter.mp hi).2
    change f i ∈ range _
    rw [mem_range]
    dsimp [f]
    split_ifs <;> omega
  · intro i hi j hj he
    change i ∈ leftBad h d l at hi
    change j ∈ leftBad h d l at hj
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    apply ZMod.val_injective h
    change f i = f j at he
    dsimp [f] at he
    split_ifs at he <;> omega

private theorem rightBad_card {h d l : ℕ} [NeZero h] (hfit : d + l ≤ h) :
    (rightBad h d l).card ≤ d + l - 1 := by
  rw [← card_range (d + l - 1)]
  let f (i : ZMod h) := i.val - (h - (d + l) + 1)
  apply card_le_card_of_injOn f
  · intro i hi
    have hil := i.val_lt
    have h := (mem_filter.mp hi).2
    change f i ∈ range _
    rw [mem_range]
    dsimp [f]
    omega
  · intro i hi j hj he
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    apply ZMod.val_injective h
    change f i = f j at he
    dsimp [f] at he
    omega

private def leftIndex {h d : ℕ} [NeZero h] : ZMod h ↪ Fin (h + d) :=
  ⟨fun i => ⟨i.val, by have := i.val_lt; omega⟩,
    fun a b h => ZMod.val_injective _ (congrArg Fin.val h)⟩

private def rightIndex {h d : ℕ} [NeZero h] : ZMod h ↪ Fin (h + d) :=
  ⟨fun i => ⟨d + i.val, by have := i.val_lt; omega⟩,
    fun a b h => ZMod.val_injective _ (Nat.add_left_cancel (congrArg Fin.val h))⟩

theorem left_card_window {h d : ℕ} [NeZero h] (B : Finset (ZMod h → α)) :
    ((univ : Finset (Fin (h + d) → α)).filter fun w => leftWindow w ∈ B).card =
      B.card * Fintype.card α ^ d := by
  have heq : (univ.filter fun w : Fin (h + d) → α =>
      (fun i => w (leftIndex i)) ∈ B) = univ.filter (fun w => leftWindow w ∈ B) := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    rfl
  have hcard := card_restrict_words (leftIndex (h := h) (d := d)) B
  rwa [heq, Fintype.card_fin, ZMod.card, Nat.add_sub_cancel_left] at hcard

theorem right_card_window {h d : ℕ} [NeZero h] (B : Finset (ZMod h → α)) :
    ((univ : Finset (Fin (h + d) → α)).filter fun w => rightWindow w ∈ B).card =
      B.card * Fintype.card α ^ d := by
  have heq : (univ.filter fun w : Fin (h + d) → α =>
      (fun i => w (rightIndex i)) ∈ B) = univ.filter (fun w => rightWindow w ∈ B) := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    rfl
  have hcard := card_restrict_words (rightIndex (h := h) (d := d)) B
  rwa [heq, Fintype.card_fin, ZMod.card, Nat.add_sub_cancel_left] at hcard

/-- At most a proportion `2(d+l−1)/h` of extended words have unequal labels
on their two windows. -/
theorem cyclic_window_mismatch_card {h d l : ℕ} [NeZero h] {Y : Type*} [LinearOrder Y]
    (hl : 1 ≤ l) (hfit : d + l ≤ h) (rank : (Fin l → α) → Y) :
    ((univ : Finset (Fin (h + d) → α)).filter fun w =>
      cyclicMinimum rank (leftWindow w) ≠ cyclicMinimum rank (rightWindow w)).card * h ≤
        2 * (d + l - 1) * Fintype.card α ^ (h + d) := by
  classical
  let BadL : Finset (ZMod h → α) :=
    univ.filter fun w => ∀ i, IsMinimizer (cyclicLabelAt rank) w i → i ∈ leftBad h d l
  let BadR : Finset (ZMod h → α) :=
    univ.filter fun w => ∀ i, IsMinimizer (cyclicLabelAt rank) w i → i ∈ rightBad h d l
  let El : Finset (Fin (h + d) → α) := univ.filter fun w => leftWindow w ∈ BadL
  let Er : Finset (Fin (h + d) → α) := univ.filter fun w => rightWindow w ∈ BadR
  have hsub : (univ.filter fun w : Fin (h+d) → α =>
      cyclicMinimum rank (leftWindow w) ≠ cyclicMinimum rank (rightWindow w)) ⊆ El ∪ Er := by
    intro w hw
    by_contra houtside
    have hn := (mem_filter.mp hw).2
    have hL : leftWindow w ∉ BadL := fun hm => houtside (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hm⟩))
    have hR : rightWindow w ∉ BadR := fun hm => houtside (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hm⟩))
    have hL' : ∃ i, IsMinimizer (cyclicLabelAt rank) (leftWindow w) i ∧ i ∉ leftBad h d l := by
      by_contra! ht
      exact hL (mem_filter.mpr ⟨mem_univ _, ht⟩)
    have hR' : ∃ i, IsMinimizer (cyclicLabelAt rank) (rightWindow w) i ∧ i ∉ rightBad h d l := by
      by_contra! ht
      exact hR (mem_filter.mpr ⟨mem_univ _, ht⟩)
    obtain ⟨i, hi, hib⟩ := hL'
    obtain ⟨j, hj, hjb⟩ := hR'
    have hii : ¬ (i.val < d ∨ h < i.val + l) := fun hc => hib (mem_filter.mpr ⟨mem_univ _, hc⟩)
    have hjj : ¬ h < d + j.val + l := fun hc => hjb (mem_filter.mpr ⟨mem_univ _, hc⟩)
    apply hn
    rw [cyclicMinimum_eq rank _ _ hi, cyclicMinimum_eq rank _ _ hj]
    exact cyclic_window_minima_agree rank w hi hj (by omega) (by omega) (by omega)
  have hl' : El.card * h ≤ (d + l - 1) * Fintype.card α ^ (h + d) := by
    rw [show El.card = BadL.card * Fintype.card α ^ d by apply left_card_window, pow_add]
    have hc := (cyclic_minimizers_bad_card rank (leftBad h d l)).trans
      (Nat.mul_le_mul_left _ (leftBad_card hl hfit))
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_right (Fintype.card α ^ d) hc
  have hr' : Er.card * h ≤ (d + l - 1) * Fintype.card α ^ (h + d) := by
    rw [show Er.card = BadR.card * Fintype.card α ^ d by apply right_card_window, pow_add]
    have hc := (cyclic_minimizers_bad_card rank (rightBad h d l)).trans
      (Nat.mul_le_mul_left _ (rightBad_card hfit))
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul_right (Fintype.card α ^ d) hc
  have he := Nat.mul_le_mul_right h ((card_le_card hsub).trans (card_union_le El Er))
  rw [Nat.add_mul] at he
  rw [Nat.mul_assoc, Nat.two_mul]
  exact he.trans (Nat.add_le_add hl' hr')

end InfoTheory.PaperProofs.FixFreeKraftExtensions

open Lean Elab Command in
run_cmd do
  let name := ``InfoTheory.PaperProofs.FixFreeKraftExtensions.cyclic_window_mismatch_card
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for dependency in ← collectAxioms name do
    unless allowed.contains dependency do
      throwError "{name} depends on nonstandard axiom {dependency}"
