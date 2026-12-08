import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.FixedGapExtension
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.CyclicThresholds

/-! The half-Kraft fixed-gap theorem instantiated with cyclic window labels. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- At a fixed alphabet size, old maximum length and gap, the half-Kraft favorable-end
construction has a uniform lower threshold on the first new length. -/
theorem extendsBy_fixedGap_of_half_kraft {m d : ℕ} (hq : 2 ≤ Fintype.card α)
    (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ∃ k₀ : ℕ, ∀ C : List (List α), IsBifix C → (∀ w ∈ C, w.length ≤ m) →
      kraft C = 1 / 2 →
      (∃ x ∈ allowedLeft C m, ∃ y ∈ allowedRight C m,
        (allowedPrepends d (allowedLeft C m) x).card +
          (allowedAppends d (allowedRight C m) y).card ≤ Fintype.card α ^ d) →
      ∀ k ≥ k₀, ∀ r s : ℕ, kraft C + (r : ℚ) / (Fintype.card α : ℚ) ^ k +
        (s : ℚ) / (Fintype.card α : ℚ) ^ (k + d) ≤ 3 / 4 →
        ExtendsBy C k (k + d) r s := by
  apply extendsBy_fixedGap_of_windowTests hq hm hd
  intro h l hl hdl t ht ht₁
  letI : NeZero h := ⟨by omega⟩
  let label := cyclicWordLabel (α := α) (h := h) l
  obtain ⟨z, hLower, hUpper⟩ := exists_windowThreshold label ht ht₁
    (density_cyclicWordLabel_atom (α := α) (h := h) (l := l) (by omega))
  exact ⟨windowThreshold label z, hLower, hUpper,
    cyclic_threshold_deficit (α := α) (h := h) (d := d) (l := l) hl hdl z⟩

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for dependency in ← collectAxioms ``extendsBy_fixedGap_of_half_kraft do
    unless allowed.contains dependency do
      throwError "The fixed-gap extension depends on nonstandard axiom {dependency}"

end InfoTheory.PaperProofs.FixFreeKraftExtensions
