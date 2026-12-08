import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.Extensions

/-! Fully occupied crosses in the common end-block rectangle. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- All eligible words whose initial or final block belongs to a completed set of blocks. -/
def fullCross {b k : ℕ} (hk : b ≤ k) (A B T : Finset (Word α b)) : Finset (Word α k) :=
  (endBlocks hk hk A B).filter fun w => front hk w ∈ T ∨ back hk w ∈ T

/-- Exact first-layer density when a collection of common rows and columns is complete. -/
theorem density_fullCross {b k : ℕ} (hk : 2 * b ≤ k) (A B T : Finset (Word α b))
    (hTA : T ⊆ A) (hTB : T ⊆ B) :
    density (fullCross (by omega : b ≤ k) A B T) =
      density T * (density A + density B) - (density T) ^ 2 := by
  let hbk : b ≤ k := by omega
  let R := endBlocks hbk hbk T B
  let S := endBlocks hbk hbk A T
  let I := endBlocks hbk hbk T T
  have hU : fullCross hbk A B T = R ∪ S := by
    ext w
    simp only [fullCross, R, S, mem_filter, mem_endBlocks, mem_union]
    by_cases h₁ : front hbk w ∈ T <;> by_cases h₂ : back hbk w ∈ T
    · simp [h₁, h₂, hTA h₁, hTB h₂]
    · simp [h₁, h₂, hTA h₁]
    · simp [h₁, h₂, hTB h₂]
    · simp [h₁, h₂]
  have hI : R ∩ S = I := by
    ext w
    simp only [R, S, I, mem_inter, mem_endBlocks]
    constructor
    · rintro ⟨⟨h₁, _⟩, ⟨_, h₂⟩⟩; exact ⟨h₁, h₂⟩
    · rintro ⟨h₁, h₂⟩; exact ⟨⟨h₁, hTB h₂⟩, ⟨hTA h₁, h₂⟩⟩
  have hEq := density_union_add_inter R S
  rw [hI, ← hU] at hEq
  have hR : density R = density T * density B := density_endBlocks (by omega) T B
  have hS : density S = density A * density T := density_endBlocks (by omega) A T
  have hI' : density I = density T * density T := density_endBlocks (by omega) T T
  rw [hR, hS, hI'] at hEq
  linear_combination hEq

theorem column_card_ge_fullCross {b k : ℕ} (hk : 2 * b ≤ k)
    (A B T : Finset (Word α b)) (D : Finset (Word α k))
    (hTB : T ⊆ B) (hD : fullCross (by omega : b ≤ k) A B T ⊆ D)
    (z : Word α b) (hz : z ∈ T) :
    ((A.card : ℚ) * (Fintype.card α : ℚ) ^ (k - 2 * b)) ≤ (column (by omega : b ≤ k) D z).card := by
  let q : ℚ := Fintype.card α
  let d := k - 2 * b
  have hd : b + d + b = k := by dsimp [d]; omega
  let hb : b ≤ k := by omega
  let W : Finset (Word α k) := endBlocks hb hb A {z}
  have hcount : W.card = A.card * Fintype.card α ^ d := by
    dsimp [W, endBlocks]
    rw [card_joinEnds hd, card_singleton, mul_one]
  have hs : W ⊆ column hb D z := by
    intro w hw
    obtain ⟨h₁, h₂⟩ := (mem_endBlocks ..).mp hw
    rw [mem_singleton] at h₂
    apply mem_filter.mpr
    refine ⟨hD (mem_filter.mpr ⟨(mem_endBlocks ..).mpr ⟨h₁, ?_⟩, Or.inr ?_⟩), h₂⟩
    · rw [h₂]; exact hTB hz
    · rwa [h₂]
  have hle := card_le_card hs
  rw [hcount] at hle
  simpa [q, d] using (show ((A.card * Fintype.card α ^ d : ℕ) : ℚ) ≤ _ by exact_mod_cast hle)

theorem row_card_ge_fullCross {b k : ℕ} (hk : 2 * b ≤ k)
    (A B T : Finset (Word α b)) (D : Finset (Word α k))
    (hTA : T ⊆ A) (hD : fullCross (by omega : b ≤ k) A B T ⊆ D)
    (z : Word α b) (hz : z ∈ T) :
    ((B.card : ℚ) * (Fintype.card α : ℚ) ^ (k - 2 * b)) ≤ (row (by omega : b ≤ k) D z).card := by
  let q : ℚ := Fintype.card α
  let d := k - 2 * b
  have hd : b + d + b = k := by dsimp [d]; omega
  let hb : b ≤ k := by omega
  let W : Finset (Word α k) := endBlocks hb hb {z} B
  have hcount : W.card = Fintype.card α ^ d * B.card := by
    dsimp [W, endBlocks]
    rw [card_joinEnds hd, card_singleton, one_mul]
  have hs : W ⊆ row hb D z := by
    intro w hw
    obtain ⟨h₁, h₂⟩ := (mem_endBlocks ..).mp hw
    rw [mem_singleton] at h₁
    apply mem_filter.mpr
    refine ⟨hD (mem_filter.mpr ⟨(mem_endBlocks ..).mpr ⟨?_, h₂⟩, Or.inl ?_⟩), h₁⟩
    · rw [h₁]; exact hTA hz
    · rwa [h₁]
  have hle := card_le_card hs
  rw [hcount] at hle
  simpa [q, d, mul_comm] using (show ((Fintype.card α ^ d * B.card : ℕ) : ℚ) ≤ _ by exact_mod_cast hle)

/-- Fully occupied rows and columns force at least the stated overlap contribution. -/
theorem density_overlap_ge_fullCross {b k L : ℕ} (hk : 2 * b ≤ k) (hkL : k ≤ L)
    (hL : L + b = 2 * k) (A B T : Finset (Word α b)) (D : Finset (Word α k))
    (hTA : T ⊆ A) (hTB : T ⊆ B) (hD : fullCross (by omega : b ≤ k) A B T ⊆ D) :
    density (overlap hkL D) ≥ density T * density A * density B := by
  let q : ℚ := Fintype.card α
  let d := k - 2 * b
  let hb : b ≤ k := by omega
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (T.card : ℚ) * ((B.card : ℚ) * q ^ d * (A.card * q ^ d)) ≤
      ∑ z : Word α b, ((row hb D z).card : ℚ) * (column hb D z).card := by
    calc _ = ∑ _z ∈ T, ((B.card : ℚ) * q ^ d * (A.card * q ^ d)) := by
                  simp [nsmul_eq_mul]
         _ ≤ ∑ z ∈ T, ((row hb D z).card : ℚ) * (column hb D z).card := by
                  apply sum_le_sum
                  intro z hz
                  exact mul_le_mul (row_card_ge_fullCross hk A B T D hTA hD z hz)
                    (column_card_ge_fullCross hk A B T D hTB hD z hz)
                    (by positivity) (by positivity)
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => by positivity)
  rw [density_overlap hb hkL hL]
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (q ^ L)⁻¹ by positivity)
  refine le_trans ?_ hmul
  change density T * density A * density B ≤
    (q ^ L)⁻¹ * (T.card * (B.card * q ^ d * (A.card * q ^ d)))
  have hpow : q ^ L = q ^ b * q ^ b * q ^ b * q ^ d * q ^ d := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    dsimp [d]
    omega
  unfold density
  change (T.card / q ^ b) * (A.card / q ^ b) * (B.card / q ^ b) ≤ _
  rw [hpow]
  field_simp
  exact le_of_eq (by ring)

theorem density_common_ge {b : ℕ} (A B : Finset (Word α b)) :
    density A + density B - 1 ≤ density (A ∩ B) := by
  have hu : density (A ∪ B) ≤ 1 := by
    have hq : (0 : ℚ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    rw [density, div_le_iff₀ (pow_pos hq _), one_mul]
    have hcard := card_le_univ (A ∪ B)
    rw [card_word] at hcard
    exact_mod_cast hcard
  linarith [density_union_add_inter A B]

theorem exists_between {β : Type*} [DecidableEq β] {U F : Finset β} {r : ℕ}
    (hFU : F ⊆ U) (hF : F.card ≤ r) (hU : r ≤ U.card) :
    ∃ D : Finset β, F ⊆ D ∧ D ⊆ U ∧ D.card = r := by
  have hc := card_sdiff_add_card_eq_card hFU
  obtain ⟨S, hS, hs⟩ := exists_subset_card_eq (show r - F.card ≤ (U \ F).card by omega)
  refine ⟨F ∪ S, subset_union_left, union_subset hFU (hS.trans sdiff_subset), ?_⟩
  have hDisj : Disjoint F S := disjoint_sdiff.mono_right hS
  rw [card_union_of_disjoint hDisj, hs]
  omega

/-- The shared-block extension holds for every count large enough to complete all common
rows and columns. -/
theorem extendsBy_sharedBlocks_of_saturation {C : List (List α)} {m b k L r s : ℕ}
    (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m) (hm : 1 ≤ m) (hmb : m ≤ b)
    (hk : 2 * b ≤ k) (hL : L + b = 2 * k)
    (hsat : (fullCross (by omega : b ≤ k) (allowedLeft C b) (allowedRight C b)
      (allowedLeft C b ∩ allowedRight C b)).card ≤ r)
    (hK : kraft C + (r : ℚ) / (Fintype.card α : ℚ) ^ k +
      (s : ℚ) / (Fintype.card α : ℚ) ^ L ≤ 3 / 4) :
    ExtendsBy C k L r s := by
  have hgap : k + b ≤ L := by omega
  have hCb : ∀ c ∈ C, c.length ≤ b := fun w hw => (hCm w hw).trans hmb
  by_cases hhalf : 1 / 2 ≤ kraft C
  · exact extendsBy_of_half_le hC hCb (by omega) hk hgap hhalf hK
  let A := allowedLeft C b
  let B := allowedRight C b
  let u := 1 - kraft C
  let U := endBlocks (by omega : b ≤ k) (by omega : b ≤ k) A B
  let F : Finset (Word α k) := fullCross (by omega) A B (A ∩ B)
  have hA : density A = u := density_allowedLeft hC hCb
  have hB : density B = u := density_allowedRight hC hCb
  have hu : density U = u ^ 2 := by
    rw [show density U = density A * density B from density_endBlocks (by omega) _ _, hA, hB]
    ring
  have hr : r ≤ U.card := by
    apply card_le_of_le_density
    rw [hu]
    dsimp [u]
    have hs : 0 ≤ (s : ℚ) / (Fintype.card α : ℚ) ^ L := by positivity
    nlinarith [sq_nonneg ((1 / 2 : ℚ) - kraft C)]
  obtain ⟨D, hFD, hDU, hCard⟩ := exists_between (F := F) (U := U)
    (filter_subset _ _) hsat hr
  have hdu : density D ≤ u ^ 2 := by
    rw [← hu]
    unfold density
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hDU) (by positivity)
  have hT := density_common_ge A B
  rw [hA, hB] at hT
  have hJ := density_overlap_ge_fullCross hk (show k ≤ L by omega) hL A B (A ∩ B) D
    inter_subset_left inter_subset_right hFD
  rw [hA, hB] at hJ
  have ht : 2 * (1 / 2 - kraft C) ≤ density (A ∩ B) := by dsimp [u] at hT; linarith
  have he : 0 ≤ 2 * (1 / 2 - kraft C) := by linarith
  have hj₁ := mul_le_mul_of_nonneg_left hdu he
  have hj₂ := mul_le_mul_of_nonneg_right ht (sq_nonneg u)
  apply extendsBy_of_overlap hC hCb (by omega) (by omega) hgap hA hB D hDU hCard ?_ hK
  nlinarith [sq_nonneg ((1 / 2 : ℚ) - kraft C)]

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
