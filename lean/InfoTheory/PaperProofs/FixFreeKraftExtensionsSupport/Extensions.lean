import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.Codes

/-! Exact extensions when the initial Kraft sum is at least one half. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- The first new layer fits whenever the two end blocks are disjoint and the total Kraft
budget is at most 3/4. -/
theorem exists_firstLayer {C : List (List α)} {m k r : ℕ}
    (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m) (hk : 2 * m ≤ k)
    (hK : kraft C + (r : ℚ) / (Fintype.card α : ℚ) ^ k ≤ 3 / 4) :
    ∃ D : Finset (Word α k),
      D ⊆ endBlocks (by omega : m ≤ k) (by omega : m ≤ k)
        (allowedLeft C m) (allowedRight C m) ∧ D.card = r := by
  apply exists_subset_card_eq
  apply card_le_of_le_density
  rw [density_endBlocks (by omega), density_allowedLeft hC hCm, density_allowedRight hC hCm]
  nlinarith [sq_nonneg ((1 / 2 : ℚ) - kraft C)]

/-- If the Kraft sum already stored in the code is at least one half, the residual identity
gives the 3/4 extension for all gaps of at least the previous maximum length. -/
theorem extendsBy_of_half_le {C : List (List α)} {m k L r s : ℕ}
    (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m) (hm : 1 ≤ m)
    (hk : 2 * m ≤ k) (hgap : k + m ≤ L) (hp : 1 / 2 ≤ kraft C)
    (hK : kraft C + (r : ℚ) / (Fintype.card α : ℚ) ^ k +
      (s : ℚ) / (Fintype.card α : ℚ) ^ L ≤ 3 / 4) :
    ExtendsBy C k L r s := by
  obtain ⟨D, hD, hr⟩ := exists_firstLayer hC hCm hk (r := r) (by
    have hs : 0 ≤ (s : ℚ) / (Fintype.card α : ℚ) ^ L := by positivity
    linarith)
  apply extendsBy_of_overlap hC hCm (by omega) (by omega) hgap
    (density_allowedLeft hC hCm) (density_allowedRight hC hCm) D hD hr ?_ hK
  have h1 : 2 * (1 / 2 - kraft C) * density D ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (density_nonneg D)
  have h2 : 0 ≤ density (overlap (by omega : k ≤ L) D) := density_nonneg _
  linarith [sq_nonneg ((1 / 2 : ℚ) - kraft C)]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.FixFreeKraftExtensions
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"

end InfoTheory.PaperProofs.FixFreeKraftExtensions
