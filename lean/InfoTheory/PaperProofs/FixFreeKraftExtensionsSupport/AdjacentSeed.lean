import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.OneBit
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.SharedBlocks

/-! A parity construction for the initial pair of adjacent lengths. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset
open scoped BigOperators

private def parity : List Bool → Bool
  | [] => false
  | a :: xs => a ^^ parity xs

private theorem parity_append (xs ys : List Bool) :
    parity (xs ++ ys) = (parity xs ^^ parity ys) := by
  induction xs with
  | nil => simp [parity]
  | cons a xs ih => simp [parity, ih]

private theorem xor_false_eq {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem word_eq_bit (w : Word Bool 1) : ∃ a, w = bitWord a := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp w.property
  exact ⟨a, Subtype.ext ha⟩

private def evenWords (k : ℕ) : Finset (Word Bool k) :=
  univ.filter fun w => parity w.val = false

private theorem card_even_row {b k : ℕ} (hk : b + 1 = k) (z : Word Bool b) :
    (row (by omega : b ≤ k) (evenWords k) z).card = 1 := by
  have h : row (by omega : b ≤ k) (evenWords k) z = {join hk z (bitWord (parity z.val))} := by
    ext w
    simp only [row, evenWords, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hp, hz⟩
      have hJ := join_eq hk w
      obtain ⟨a, ha⟩ := word_eq_bit (back (show 1 ≤ k by omega) w)
      rw [hz, ha] at hJ
      rw [← hJ] at hp
      change parity (z.val ++ [a]) = false at hp
      rw [parity_append] at hp
      change (parity z.val ^^ (a ^^ false)) = false at hp
      rw [Bool.xor_false] at hp
      rw [(xor_false_eq hp).symm] at hJ
      exact hJ.symm
    · rintro rfl
      simp only [front_join, and_true]
      change parity (z.val ++ [parity z.val]) = false
      simp [parity_append, parity]
  rw [h, card_singleton]

private theorem card_even_col {b k : ℕ} (hk : b + 1 = k) (z : Word Bool b) :
    (column (by omega : b ≤ k) (evenWords k) z).card = 1 := by
  let hk' : 1 + b = k := by omega
  have h : column (by omega : b ≤ k) (evenWords k) z = {join hk' (bitWord (parity z.val)) z} := by
    ext w
    simp only [column, evenWords, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hp, hz⟩
      have hJ := join_eq hk' w
      obtain ⟨a, ha⟩ := word_eq_bit (front (show 1 ≤ k by omega) w)
      rw [hz, ha] at hJ
      rw [← hJ] at hp
      change (a ^^ parity z.val) = false at hp
      rw [xor_false_eq hp] at hJ
      exact hJ.symm
    · rintro rfl
      simp only [back_join, and_true]
      change (parity z.val ^^ parity z.val) = false
      exact Bool.xor_self _
  rw [h, card_singleton]

private theorem card_of_rows {b k : ℕ} (hb : b ≤ k) (D : Finset (Word Bool k)) :
    D.card = ∑ z : Word Bool b, (row hb D z).card := by
  exact card_eq_sum_card_fiberwise (f := front hb) (t := univ) (fun _ _ => mem_univ _)

private theorem card_of_cols {b k : ℕ} (hb : b ≤ k) (D : Finset (Word Bool k)) :
    D.card = ∑ z : Word Bool b, (column hb D z).card := by
  exact card_eq_sum_card_fiberwise (f := back hb) (t := univ) (fun _ _ => mem_univ _)

private theorem parity_overlap_bound {b k : ℕ} (hk : b + 1 = k) (D : Finset (Word Bool k))
    (hD : D ⊆ evenWords k ∨ evenWords k ⊆ D) :
    density D - 1 / 4 ≤ density (overlap (Nat.le_succ k) D) := by
  let hb : b ≤ k := by omega
  have hp (z : Word Bool b) :
      ((row hb D z).card : ℚ) + (column hb D z).card ≤
        ((row hb D z).card : ℚ) * (column hb D z).card + 1 := by
    rcases hD with h | h
    · have hr := card_le_card (filter_subset_filter (p := fun w => front hb w = z) h)
      have hc := card_le_card (filter_subset_filter (p := fun w => back hb w = z) h)
      change (row hb D z).card ≤ (row hb (evenWords k) z).card at hr
      change (column hb D z).card ≤ (column hb (evenWords k) z).card at hc
      rw [card_even_row hk] at hr
      rw [card_even_col hk] at hc
      have hr' : ((row hb D z).card : ℚ) ≤ 1 := by exact_mod_cast hr
      have hc' : ((column hb D z).card : ℚ) ≤ 1 := by exact_mod_cast hc
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hc')]
    · have hr := card_le_card (filter_subset_filter (p := fun w => front hb w = z) h)
      have hc := card_le_card (filter_subset_filter (p := fun w => back hb w = z) h)
      change (row hb (evenWords k) z).card ≤ (row hb D z).card at hr
      change (column hb (evenWords k) z).card ≤ (column hb D z).card at hc
      rw [card_even_row hk] at hr
      rw [card_even_col hk] at hc
      have hr' : (1 : ℚ) ≤ (row hb D z).card := by exact_mod_cast hr
      have hc' : (1 : ℚ) ≤ (column hb D z).card := by exact_mod_cast hc
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hc')]
  have hs := sum_le_sum (s := (univ : Finset (Word Bool b))) (fun z _ => hp z)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, card_word,
    Fintype.card_bool] at hs
  have hr : ((D.card : ℚ)) = ∑ z : Word Bool b, ((row hb D z).card : ℚ) := by
    exact_mod_cast card_of_rows hb D
  have hc : ((D.card : ℚ)) = ∑ z : Word Bool b, ((column hb D z).card : ℚ) := by
    exact_mod_cast card_of_cols hb D
  rw [← hr, ← hc] at hs
  rw [density_overlap hb (Nat.le_succ k) (show k + 1 + b = 2 * k by omega)]
  simp only [density, Fintype.card_bool, Nat.cast_ofNat, pow_succ]
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ ((2 : ℚ) ^ (k + 1))⁻¹ by positivity)
  push_cast at hh
  have hU : ((2 : ℚ) ^ (k + 1))⁻¹ * (2 : ℚ) ^ b = 1 / 4 := by
    rw [show k + 1 = b + 2 by omega, pow_add]
    field_simp
    norm_num
  have hV : ((2 : ℚ) ^ (k + 1))⁻¹ * ((D.card : ℚ) + D.card) = D.card / (2 : ℚ) ^ k := by
    rw [pow_succ]
    field_simp
    ring
  rw [hV] at hh
  rw [mul_add, hU] at hh
  rw [pow_succ] at hh
  linarith only [hh]

/-- Every binary profile on two adjacent positive lengths has a realization at the
three-quarters bound. The initial code layer is chosen inside or around the even-parity layer. -/
theorem adjacent_seed {k r s : ℕ} (hk : 1 ≤ k)
    (hK : (r : ℚ) / 2 ^ k + (s : ℚ) / 2 ^ (k + 1) ≤ 3 / 4) :
    ExtendsBy ([] : List (List Bool)) k (k + 1) r s := by
  have hr : r ≤ Fintype.card (Word Bool k) := by
    have h1 : (r : ℚ) / 2 ^ k ≤ 1 := by
      have h2 : 0 ≤ (s : ℚ) / 2 ^ (k + 1) := by positivity
      linarith
    rw [div_le_iff₀ (by positivity), one_mul] at h1
    rw [card_word, Fintype.card_bool]
    exact_mod_cast h1
  have hfit : ∃ D : Finset (Word Bool k), D.card = r ∧
      (D ⊆ evenWords k ∨ evenWords k ⊆ D) := by
    rcases le_total r (evenWords k).card with h | h
    · obtain ⟨D, hs, hr⟩ := exists_subset_card_eq h
      exact ⟨D, hr, Or.inl hs⟩
    · obtain ⟨D, hs, _, hr⟩ := exists_between (subset_univ (evenWords k)) h (by simpa using hr)
      exact ⟨D, hr, Or.inr hs⟩
  obtain ⟨D, hD, he⟩ := hfit
  have hJ := parity_overlap_bound (show k - 1 + 1 = k by omega) D he
  have hC : IsBifix ([] : List (List Bool)) := by simp [IsBifix]
  have hCm : ∀ c ∈ ([] : List (List Bool)), c.length ≤ 0 := by simp
  apply extendsBy_of_overlap hC hCm (by omega) (by omega) (by omega)
    (density_allowedLeft hC hCm) (density_allowedRight hC hCm) D ?_ hD ?_ ?_
  · intro w _
    simp
  · norm_num [kraft]
    linarith only [hJ]
  · simpa [kraft] using hK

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
