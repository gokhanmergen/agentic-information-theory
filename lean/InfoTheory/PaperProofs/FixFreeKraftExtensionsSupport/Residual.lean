import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.Overlap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Exact residual densities after choosing a layer. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

def endBlocks {m n L : ℕ} (hm : m ≤ L) (hn : n ≤ L) (A : Finset (Word α m))
    (B : Finset (Word α n)) : Finset (Word α L) :=
  univ.filter fun w => front hm w ∈ A ∧ back hn w ∈ B

@[simp] theorem mem_endBlocks {m n L : ℕ} (hm : m ≤ L) (hn : n ≤ L)
    (A : Finset (Word α m)) (B : Finset (Word α n)) (w : Word α L) :
    w ∈ endBlocks hm hn A B ↔ front hm w ∈ A ∧ back hn w ∈ B := by
  simp [endBlocks]

theorem density_endBlocks [Nonempty α] {m n L : ℕ} (h : m + n ≤ L)
    (A : Finset (Word α m)) (B : Finset (Word α n)) :
    density (endBlocks (by omega : m ≤ L) (by omega : n ≤ L) A B) =
      density A * density B := by
  have hq : (Fintype.card α : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  let d := L - (m + n)
  have hL : m + d + n = L := by dsimp [d]; omega
  simp only [density, endBlocks, card_joinEnds hL, Nat.cast_mul]
  rw [← hL, pow_add, pow_add]
  field_simp [hq]
  push_cast
  ring

def residual {m k L : ℕ} (hm : m ≤ k) (hk : k ≤ L) (A B : Finset (Word α m))
    (D : Finset (Word α k)) : Finset (Word α L) :=
  (endBlocks (hm.trans hk) (hm.trans hk) A B).filter
    fun w => front hk w ∉ D ∧ back hk w ∉ D

@[simp] theorem mem_residual {m k L : ℕ} (hm : m ≤ k) (hk : k ≤ L)
    (A B : Finset (Word α m)) (D : Finset (Word α k)) (w : Word α L) :
    w ∈ residual hm hk A B D ↔
      (front (hm.trans hk) w ∈ A ∧ back (hm.trans hk) w ∈ B) ∧
        front hk w ∉ D ∧ back hk w ∉ D := by
  simp [residual]

theorem density_union_add_inter {n : ℕ} (S T : Finset (Word α n)) :
    density (S ∪ T) + density (S ∩ T) = density S + density T := by
  simp only [density, ← add_div, ← Nat.cast_add, card_union_add_card_inter]

theorem density_sdiff_add {n : ℕ} {S T : Finset (Word α n)} (h : S ⊆ T) :
    density (T \ S) + density S = density T := by
  simp only [density, ← add_div, ← Nat.cast_add, card_sdiff_add_card_eq_card h]

omit [DecidableEq α] in
theorem density_nonneg {n : ℕ} (S : Finset (Word α n)) : 0 ≤ density S := by
  unfold density
  positivity

omit [DecidableEq α] in
theorem card_le_of_le_density [Nonempty α] {n : ℕ} {s : ℕ} {D : Finset (Word α n)}
    (h : (s : ℚ) / (Fintype.card α : ℚ) ^ n ≤ density D) :
    s ≤ D.card := by
  unfold density at h
  have hq : (0 : ℚ) < Fintype.card α := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  exact_mod_cast (div_le_div_iff_of_pos_right (pow_pos hq _)).mp h

/-- Residual density for possibly unequal allowed densities at the two ends. -/
theorem density_residual [Nonempty α] {m k L : ℕ} (hm : m ≤ k) (hgap : k + m ≤ L)
    (A B : Finset (Word α m)) (D : Finset (Word α k))
    (hD : D ⊆ endBlocks hm hm A B) :
    density (residual hm (by omega : k ≤ L) A B D) =
      density A * density B - (density A + density B) * density D +
        density (overlap (by omega : k ≤ L) D) := by
  have hk : k ≤ L := by omega
  let U := endBlocks (hm.trans hk) (hm.trans hk) A B
  let S := endBlocks hk (hm.trans hk) D B
  let T := endBlocks (hm.trans hk) hk A D
  have hSUB : S ∪ T ⊆ U := by
    intro w hw
    rcases mem_union.mp hw with hs | ht
    · obtain ⟨hd, hb⟩ := (mem_endBlocks ..).mp hs
      exact (mem_endBlocks ..).mpr ⟨by
        simpa only [front_front] using ((mem_endBlocks ..).mp (hD hd)).1, hb⟩
    · obtain ⟨ha, hd⟩ := (mem_endBlocks ..).mp ht
      exact (mem_endBlocks ..).mpr ⟨ha, by
        simpa only [back_back] using ((mem_endBlocks ..).mp (hD hd)).2⟩
  have hInter : S ∩ T = overlap hk D := by
    ext w
    simp only [S, T, mem_inter, mem_endBlocks, overlap, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hd, _⟩, ⟨_, ht⟩⟩
      exact ⟨hd, ht⟩
    · rintro ⟨hd, ht⟩
      exact ⟨⟨hd, by simpa only [back_back] using ((mem_endBlocks ..).mp (hD ht)).2⟩,
        ⟨by simpa only [front_front] using ((mem_endBlocks ..).mp (hD hd)).1, ht⟩⟩
  have hRes : residual hm hk A B D = U \ (S ∪ T) := by
    ext w
    simp only [U, S, T, mem_residual, mem_sdiff, mem_union, mem_endBlocks]
    tauto
  have hu : density U = density A * density B := density_endBlocks (by omega) A B
  have hs : density S = density D * density B := density_endBlocks hgap D B
  have ht : density T = density A * density D := density_endBlocks (by omega) A D
  have h1 := density_union_add_inter S T
  have h2 := density_sdiff_add hSUB
  rw [hInter, hs, ht] at h1
  rw [← hRes, hu] at h2
  linear_combination h2 - h1

/-- The 3/4 residual identity for common allowed density u = 1 - p. -/
theorem density_residual_threeQuarters [Nonempty α] {m k L : ℕ}
    (hm : m ≤ k) (hgap : k + m ≤ L) (A B : Finset (Word α m)) (D : Finset (Word α k))
    (hD : D ⊆ endBlocks hm hm A B) (p : ℚ)
    (hA : density A = 1 - p) (hB : density B = 1 - p) :
    density (residual hm (by omega : k ≤ L) A B D) =
      (3 / 4 - p - density D) + (1 / 2 - p) ^ 2 -
        2 * (1 / 2 - p) * density D + density (overlap (by omega : k ≤ L) D) := by
  rw [density_residual hm hgap A B D hD, hA, hB]
  ring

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
