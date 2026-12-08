import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Lean.Util.CollectAxioms

/-! Finite rotation counting for minimizing window positions. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset
open scoped Classical

variable {W I Y : Type*} [Fintype W] [Fintype I] [DecidableEq I] [Nonempty I] [LinearOrder Y]

/-- A position attaining the smallest label in a window. -/
def IsMinimizer (label : W → I → Y) (w : W) (i : I) : Prop :=
  ∀ j, label w i ≤ label w j

private theorem exists_minimizer (label : W → I → Y) (w : W) :
    ∃ i, IsMinimizer label w i := by
  let F := univ.image (label w)
  have hn : F.Nonempty := univ_nonempty.image _
  obtain ⟨i, _, hi⟩ := mem_image.mp (min'_mem F hn)
  refine ⟨i, fun j => ?_⟩
  rw [hi]
  exact min'_le F _ (mem_image_of_mem _ (mem_univ j))

/-- Count windows whose minimizing positions are all bad. For each window and
rotation, transport a selected minimizer. For a fixed initial window each bad
position can occur at most once. This counts ties without requiring a unique minimum. -/
theorem cardinal_all_minimizers_bad [DecidableEq W] (label : W → I → Y)
    (rotation : I → W ≃ W) (move : I → I → I)
    (hmove : ∀ i, Function.Injective (fun j => move j i))
    (hmin : ∀ j w i, IsMinimizer label w i →
      IsMinimizer label (rotation j w) (move j i))
    (bad : Finset I) :
    ((univ : Finset W).filter fun w =>
      ∀ i, IsMinimizer label w i → i ∈ bad).card * Fintype.card I ≤
      Fintype.card W * bad.card := by
  classical
  let B : Finset W := univ.filter fun w => ∀ i, IsMinimizer label w i → i ∈ bad
  let G : Finset (W × I) := univ.filter fun wj => rotation wj.2 wj.1 ∈ B
  let h : W × I → W × I := fun (w,j) => (rotation j w, j)
  let inv : W × I → W × I := fun (w,j) => ((rotation j).symm w,j)
  have hcard : G.card = (B ×ˢ (univ : Finset I)).card := by
    apply card_nbij' h inv
    · rintro ⟨w,j⟩ hw
      change (w,j) ∈ G at hw
      change h (w,j) ∈ B ×ˢ (univ : Finset I)
      simpa [G, h] using hw
    · rintro ⟨w,j⟩ hw
      change (w,j) ∈ B ×ˢ (univ : Finset I) at hw
      change inv (w,j) ∈ G
      simpa [G, inv] using hw
    · rintro ⟨w,j⟩ _
      simp [h, inv]
    · rintro ⟨w,j⟩ _
      simp [h, inv]
  choose pick hpick using exists_minimizer label
  let encode : W × I → W × I := fun (w,j) => (w, move j (pick w))
  have hcount : G.card ≤ ((univ : Finset W) ×ˢ bad).card := by
    apply card_le_card_of_injOn encode
    · rintro ⟨w,j⟩ hw
      change (w,j) ∈ G at hw
      change encode (w,j) ∈ (univ : Finset W) ×ˢ bad
      have hm : rotation j w ∈ B := (mem_filter.mp hw).2
      simp only [encode, mem_product, mem_univ, true_and]
      exact (mem_filter.mp hm).2 _ (hmin j w _ (hpick w))
    · rintro ⟨w,j⟩ _ ⟨w',j'⟩ _ hEq
      have hw : w = w' := congrArg Prod.fst hEq
      subst w'
      have hj : j = j' := hmove (pick w) (congrArg Prod.snd hEq)
      subst j'
      rfl
  rw [hcard, card_product, card_product, card_univ, card_univ] at hcount
  exact hcount

/-- Minima in two windows agree if each has a minimizing substring that occurs
at a shared position in the other window. -/
theorem window_minima_agree (a b : I → Y) {i j : I}
    (hi : ∀ k, a i ≤ a k) (hj : ∀ k, b j ≤ b k)
    (hleft : ∃ k, a i = b k) (hright : ∃ k, b j = a k) :
    a i = b j := by
  obtain ⟨k, hk⟩ := hleft
  obtain ⟨l, hl⟩ := hright
  exact le_antisymm (hl ▸ hi l) (hk ▸ hj k)

end InfoTheory.PaperProofs.FixFreeKraftExtensions

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.FixFreeKraftExtensions.cardinal_all_minimizers_bad,
      ``InfoTheory.PaperProofs.FixFreeKraftExtensions.window_minima_agree] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
