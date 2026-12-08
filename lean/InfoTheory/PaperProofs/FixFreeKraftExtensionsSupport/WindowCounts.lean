import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.CyclicWindows
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Fintype.Sum

/-! Exact finite counting of window projections and cyclic minimum atoms. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Restricting a uniformly enumerated word to a set of indices has a constant
number of completions. -/
theorem card_restrict_words {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]
    [DecidableEq X] (e : I ↪ X) (B : Finset (I → α)) :
    ((univ : Finset (X → α)).filter fun w => (fun i => w (e i)) ∈ B).card =
      B.card * Fintype.card α ^ (Fintype.card X - Fintype.card I) := by
  classical
  let J := {x : X // x ∉ Set.range e}
  let split : I ⊕ J ≃ X :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl J)).trans
      (Equiv.sumCompl (fun x : X => x ∈ Set.range e))
  let equiv : (X → α) ≃ (I → α) × (J → α) :=
    (Equiv.arrowCongr split.symm (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow I J α)
  have he (w : X → α) : (equiv w).1 = fun i => w (e i) := rfl
  have hcard := Fintype.card_congr split
  rw [Fintype.card_sum] at hcard
  rw [show Fintype.card X - Fintype.card I = Fintype.card J by omega]
  rw [← Fintype.card_fun, ← card_univ, ← card_product]
  apply card_nbij' equiv equiv.symm
  · intro w hw
    change w ∈ univ.filter (fun w => (fun i => w (e i)) ∈ B) at hw
    change equiv w ∈ B ×ˢ (univ : Finset (J → α))
    simpa only [mem_product, he, mem_univ, and_true] using (mem_filter.mp hw).2
  · intro p hp
    change p ∈ B ×ˢ (univ : Finset (J → α)) at hp
    change equiv.symm p ∈ univ.filter (fun w => (fun i => w (e i)) ∈ B)
    rw [mem_filter, ← he, equiv.apply_symm_apply]
    exact ⟨mem_univ _, (mem_product.mp hp).1⟩
  · exact fun w _ => equiv.symm_apply_apply w
  · exact fun w _ => equiv.apply_symm_apply w

/-- Lexicographic order can be implemented by any fixed indexing of the
length-`l` substrings. Only injectivity of the indexing is used. -/
noncomputable def cyclicMinimum {h l : ℕ} [NeZero h] {Y : Type*} [LinearOrder Y]
    (rank : (Fin l → α) → Y) (w : ZMod h → α) : Y :=
  let labels := (univ : Finset (ZMod h)).image (cyclicLabelAt rank w)
  labels.min' (univ_nonempty.image _)

theorem cyclicMinimum_eq {h l : ℕ} [NeZero h] {Y : Type*} [LinearOrder Y]
    (rank : (Fin l → α) → Y) (w : ZMod h → α) (i : ZMod h)
    (hi : IsMinimizer (cyclicLabelAt rank) w i) :
    cyclicMinimum rank w = cyclicLabelAt rank w i := by
  unfold cyclicMinimum
  let labels := (univ : Finset (ZMod h)).image (cyclicLabelAt rank w)
  have hm := min'_mem labels (univ_nonempty.image _)
  obtain ⟨j, _, hj⟩ := mem_image.mp hm
  exact le_antisymm (min'_le _ _ (mem_image_of_mem _ (mem_univ i))) (hj ▸ hi j)

/-- Each atom of the window label has at most `h q^(h-l)` windows. -/
theorem cyclicMinimum_atom_card {h l : ℕ} [NeZero h] {Y : Type*} [LinearOrder Y]
    (hl : l ≤ h) (rank : (Fin l → α) → Y) (hrank : Function.Injective rank)
    (u : Fin l → α) :
    ((univ : Finset (ZMod h → α)).filter fun w => cyclicMinimum rank w = rank u).card ≤
      h * Fintype.card α ^ (h - l) := by
  classical
  let E (i : ZMod h) : Finset (ZMod h → α) :=
    univ.filter fun w => cyclicSubstring l w i = u
  have hsub : (univ.filter fun w => cyclicMinimum rank w = rank u) ⊆ univ.biUnion E := by
    intro w hw
    have heq := (mem_filter.mp hw).2
    unfold cyclicMinimum at heq
    have hm := min'_mem ((univ : Finset (ZMod h)).image (cyclicLabelAt rank w))
      (univ_nonempty.image _)
    rw [heq] at hm
    obtain ⟨i, _, hi⟩ := mem_image.mp hm
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hrank hi⟩⟩
  have hE (i : ZMod h) : (E i).card = Fintype.card α ^ (h - l) := by
    let e : Fin l ↪ ZMod h := ⟨fun j => i + (j.val : ZMod h), by
      intro a b he
      have he' := congrArg ZMod.val (add_left_cancel he)
      rw [ZMod.val_natCast_of_lt (a.isLt.trans_le hl),
        ZMod.val_natCast_of_lt (b.isLt.trans_le hl)] at he'
      exact Fin.ext he'⟩
    have heq : (univ.filter fun w : ZMod h → α =>
        (fun j => w (e j)) ∈ ({u} : Finset (Fin l → α))) = E i := by
      ext w
      simp only [E, mem_filter, mem_univ, true_and, mem_singleton]
      rfl
    have hh := card_restrict_words e ({u} : Finset (Fin l → α))
    rw [heq, card_singleton, one_mul, ZMod.card, Fintype.card_fin] at hh
    exact hh
  calc
    _ ≤ (univ.biUnion E).card := card_le_card hsub
    _ ≤ ∑ i : ZMod h, (E i).card := card_biUnion_le
    _ = _ := by simp [hE, ZMod.card]

end InfoTheory.PaperProofs.FixFreeKraftExtensions

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.FixFreeKraftExtensions.card_restrict_words,
      ``InfoTheory.PaperProofs.FixFreeKraftExtensions.cyclicMinimum_atom_card] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
