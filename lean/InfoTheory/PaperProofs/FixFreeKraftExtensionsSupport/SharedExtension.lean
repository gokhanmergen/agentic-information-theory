import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.PartialCross
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.SymmetricEnds

/-! The exact arbitrary-alphabet extension with a shared block at least as long
as the old codewords. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Two arbitrary integer multiplicities can be appended to any fixed code of maximum
length at most m, when the old maximum fits in the shared block and the shared block
fits in half of a first-layer word. -/
theorem extendsBy_sharedBlocks {C : List (List α)} {m b k L r s : ℕ}
    (hq : 2 ≤ Fintype.card α) (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m)
    (hm : 1 ≤ m) (hmb : m ≤ b) (hk : 2 * b ≤ k) (hL : L + b = 2 * k)
    (hK : kraft C + (r : ℚ) / (Fintype.card α : ℚ) ^ k +
      (s : ℚ) / (Fintype.card α : ℚ) ^ L ≤ 3 / 4) :
    ExtendsBy C k L r s := by
  letI : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hb : 1 ≤ b := hm.trans hmb
  have hCb : ∀ c ∈ C, c.length ≤ b := fun c hc => (hCm c hc).trans hmb
  by_cases hS : allowedLeft C b = allowedRight C b
  · exact extendsBy_sharedBlocks_of_symmetric hC hCb hb hk hL hS hK
  have hb2 : 2 ≤ b := by
    by_contra! h
    have h' : b = 1 := by omega
    subst b
    exact hS (allowed_symm_of_length_one hCb)
  have hM : (4 : ℚ) ≤ (Fintype.card α : ℚ) ^ b := by
    exact_mod_cast (show 4 ≤ Fintype.card α ^ b from
      (Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega) hb2))
  have hp : 1 / (Fintype.card α : ℚ) ^ b ≤ kraft C := by
    cases C with
    | nil => exfalso; exact hS (allowed_symm_of_zero_kraft b (by simp [kraft]))
    | cons c T =>
      have hlen : c.length ≤ b := hCb c (by simp)
      have hqb : (1 : ℚ) ≤ Fintype.card α := by exact_mod_cast (show 1 ≤ Fintype.card α by omega)
      have hpw := pow_le_pow_right₀ hqb hlen
      have hpos : 0 < (Fintype.card α : ℚ) ^ c.length := by positivity
      have hbase := one_div_le_one_div_of_le hpos hpw
      have hRest : 0 ≤ kraft T := List.sum_nonneg (by
        intro p hp
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hp
        positivity)
      change 1 / (Fintype.card α : ℚ) ^ b ≤ ((Fintype.card α : ℚ) ^ c.length)⁻¹ + kraft T
      rw [← one_div]
      linarith
  exact extendsBy_sharedBlocks_nonsymmetric hC hCm hm hmb hk hL hM hp hK

/-- Exact 3/4 Kraft extension for 3k/2 ≤ L ≤ 2k − m. -/
theorem extendsBy_twoLayer {C : List (List α)} {m k L r s : ℕ}
    (hq : 2 ≤ Fintype.card α) (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m) (hm : 1 ≤ m)
    (hLo : 3 * k ≤ 2 * L) (hHi : L + m ≤ 2 * k)
    (hK : kraft C + (r : ℚ) / (Fintype.card α : ℚ) ^ k +
      (s : ℚ) / (Fintype.card α : ℚ) ^ L ≤ 3 / 4) :
    ExtendsBy C k L r s :=
  extendsBy_sharedBlocks (b := 2 * k - L) hq hC hCm hm (by omega) (by omega) (by omega) hK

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
