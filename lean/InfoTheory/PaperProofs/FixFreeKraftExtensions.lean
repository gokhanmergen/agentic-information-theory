import InfoTheory.Known.Certificates.FixFreeCodesThreeQuarters
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.Iteration
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.Obstruction
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.AdjacentExtension
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.FixedGapCyclic
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.AdjacentSeed

/-!
# Fix-free Kraft extensions

This module gives exact counts for overlapping end shadows, two-layer extensions
with shared blocks, sufficiently late adjacent lengths, and the fixed 32-word
obstruction at gap three. Both overlapping regimes and the adjacent-length
regime can be iterated from a realized initial code. The binary statements use the list code and
Kraft sum of the three-quarters conjecture.
-/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open InfoTheory.Problems.FixFreeCodesThreeQuarters (IsFixFree kraftSum)

theorem binary_isBifix_iff (C : List (List Bool)) : IsBifix C ↔ IsFixFree C := Iff.rfl

theorem binary_kraft_eq (C : List (List Bool)) : kraft C = kraftSum (C.map List.length) := by
  simp [kraft, kraftSum, List.map_map, Function.comp_def, inv_pow, one_div]

/-- Exact binary one-bit-overlap extension in the frozen code model. -/
theorem binary_oneBit_extension {C : List (List Bool)} {m k r s : ℕ}
    (hC : IsFixFree C) (hCm : ∀ c ∈ C, c.length ≤ m) (hm : 1 ≤ m) (hk : 2 * m ≤ k)
    (hK : kraftSum (C.map List.length) + (r : ℚ) / 2 ^ k +
      (s : ℚ) / 2 ^ (2 * k - 1) ≤ 3 / 4) :
    ∃ D E : List (List Bool), IsFixFree (C ++ D ++ E) ∧
      D.map List.length = List.replicate r k ∧ E.map List.length = List.replicate s (2 * k - 1) := by
  exact extendsBy_oneBit ((binary_isBifix_iff C).mpr hC) hCm hm hk
    (by rwa [binary_kraft_eq])

/-- Exact binary adjacent-layer extension in the frozen code model. -/
theorem binary_adjacent_extension {C : List (List Bool)} {m k r s : ℕ}
    (hC : IsFixFree C) (hCm : ∀ c ∈ C, c.length ≤ m) (hm : 1 ≤ m)
    (hk : 2 * m + 2 + adjacentWindow m ≤ k)
    (hK : kraftSum (C.map List.length) + (r : ℚ) / 2 ^ k + (s : ℚ) / 2 ^ (k + 1) ≤ 3 / 4) :
    ∃ D E : List (List Bool), IsFixFree (C ++ D ++ E) ∧
      D.map List.length = List.replicate r k ∧ E.map List.length = List.replicate s (k + 1) := by
  exact extendsBy_adjacent ((binary_isBifix_iff C).mpr hC) hCm hm hk (by rwa [binary_kraft_eq])

/-- A fixed binary initial code of 32 length-six words obstructs the specified gap-three
extension for all k ≥ 12, even though its final requested Kraft sum is strictly below 3/4. -/
theorem binary_gapThree_obstruction :
    ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = List.replicate 32 6 ∧
      ∀ k ≥ 12,
        (¬ ∃ D E : List (List Bool), IsFixFree (C ++ D ++ E) ∧
          D.map List.length = List.replicate 1 k ∧
          E.map List.length = List.replicate (2 ^ (k + 1) - 9) (k + 3)) ∧
        kraftSum (C.map List.length) + (1 : ℚ) / 2 ^ k +
          ((2 ^ (k + 1) - 9 : ℕ) : ℚ) / 2 ^ (k + 3) =
            3 / 4 - (1 : ℚ) / 2 ^ (k + 3) := by
  refine ⟨initialGapThreeCode, gapThreeCode_isBifix, gapThreeCode_lengths, ?_⟩
  intro k hk
  exact ⟨gapThreeCode_noExtension hk, by rw [← binary_kraft_eq]; exact gapThreeCode_requestedKraft hk⟩

/-- A length list with the prescribed four adjacent-seed/shared-block counts. -/
def fourLengthProfile (h a b c d : ℕ) : List ℕ :=
  List.replicate a h ++ List.replicate b (h + 1) ++
    List.replicate c (2 * h + 2) ++ List.replicate d (3 * h + 3)

theorem fourLengthProfile_realizable {h a b c d : ℕ} (hh : 1 ≤ h)
    (hK : kraftSum (fourLengthProfile h a b c d) ≤ 3 / 4) :
    ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = fourLengthProfile h a b c d := by
  have hK' : (a : ℚ) / 2 ^ h + (b : ℚ) / 2 ^ (h + 1) +
      (c : ℚ) / 2 ^ (2 * h + 2) + (d : ℚ) / 2 ^ (3 * h + 3) ≤ 3 / 4 := by
    simpa [fourLengthProfile, kraftSum, List.map_append, List.sum_append, List.sum_replicate,
      nsmul_eq_mul, div_eq_mul_inv, inv_pow, one_div, add_assoc] using hK
  have hb : (a : ℚ) / 2 ^ h + (b : ℚ) / 2 ^ (h + 1) ≤ 3 / 4 := by
    have h1 : 0 ≤ (c : ℚ) / 2 ^ (2 * h + 2) := by positivity
    have h2 : 0 ≤ (d : ℚ) / 2 ^ (3 * h + 3) := by positivity
    linarith
  obtain ⟨A, B, hAB, hA, hB⟩ := adjacent_seed hh hb
  simp only [List.nil_append] at hAB
  have hABm : ∀ w ∈ A ++ B, w.length ≤ h + 1 := by
    intro w hw
    rcases List.mem_append.mp hw with hwa | hwb
    · have hw' := (List.eq_replicate_iff.mp hA).2 _ (List.mem_map_of_mem hwa)
      omega
    · have hw' := (List.eq_replicate_iff.mp hB).2 _ (List.mem_map_of_mem hwb)
      omega
  have hab : kraft (A ++ B) = (a : ℚ) / 2 ^ h + (b : ℚ) / 2 ^ (h + 1) := by
    rw [kraft_append, kraft_layer hA, kraft_layer hB]
  obtain ⟨P, Q, hPQ, hP, hQ⟩ := extendsBy_twoLayer (r := c) (s := d)
    (m := h + 1) (k := 2 * h + 2) (L := 3 * h + 3) (by decide) hAB hABm (by omega)
    (by omega) (by omega) (by rw [hab]; simpa using hK')
  exact ⟨A ++ B ++ P ++ Q, hPQ,
    by simp [fourLengthProfile, List.map_append, hA, hB, hP, hQ]⟩

/-- Every binary profile on (h, h+1, 2h+2, 3h+3) is realizable at the stated
Kraft threshold, in the original order of the profile. -/
theorem fourLength_realizable {h : ℕ} (hh : 1 ≤ h) {ls : List ℕ}
    (hls : ∀ l ∈ ls, l = h ∨ l = h + 1 ∨ l = 2 * h + 2 ∨ l = 3 * h + 3)
    (hK : kraftSum ls ≤ 3 / 4) :
    ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = ls := by
  let a := ls.count h
  let b := ls.count (h + 1)
  let c := ls.count (2 * h + 2)
  let d := ls.count (3 * h + 3)
  have hp : ls.Perm (fourLengthProfile h a b c d) := by
    apply List.perm_iff_count.mpr
    intro i
    simp only [fourLengthProfile, List.count_append, List.count_replicate, beq_iff_eq]
    by_cases e₁ : i = h
    · subst i
      dsimp [a, b, c, d]
      split_ifs <;> omega
    by_cases e₂ : i = h + 1
    · subst i
      dsimp [a, b, c, d]
      split_ifs <;> omega
    by_cases e₃ : i = 2 * h + 2
    · subst i
      dsimp [a, b, c, d]
      split_ifs <;> omega
    by_cases e₄ : i = 3 * h + 3
    · subst i
      dsimp [a, b, c, d]
      split_ifs <;> omega
    have hin : i ∉ ls := fun hi => (hls i hi).elim e₁ (fun hi =>
      hi.elim e₂ (fun hi => hi.elim e₃ e₄))
    simp [List.count_eq_zero_of_not_mem hin, Ne.symm e₁, Ne.symm e₂, Ne.symm e₃, Ne.symm e₄]
  apply InfoTheory.Known.Certificates.FixFreeCodesThreeQuarters.realizable_of_perm hp.symm
  apply fourLengthProfile_realizable hh
  rwa [← InfoTheory.Known.Certificates.FixFreeCodesThreeQuarters.kraftSum_perm hp]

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
