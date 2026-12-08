import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.Codes
import Mathlib.Algebra.Order.Floor.Div

/-! The transition-deficit bound from a chain of overlapping equal-length windows. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- A block of length `m` starting at position `i` in a longer word. -/
private def windowAt {n m : ℕ} (i : ℕ) (hi : i + m ≤ n) (w : Word α n) : Word α m :=
  front (by omega) (back (by omega : n - i ≤ n) w)

omit [Fintype α] [DecidableEq α] [Nonempty α] in
private theorem windowAt_val {n m i : ℕ} (hi : i + m ≤ n) (w : Word α n) :
    (windowAt i hi w).val = (w.val.drop i).take m := by
  simp [windowAt, front, back, show n - (n - i) = i by omega]

omit [Fintype α] [DecidableEq α] [Nonempty α] in
private theorem front_windowAt {n m d i : ℕ} (hi : i + (m + d) ≤ n) (w : Word α n) :
    front (by omega : m ≤ m + d) (windowAt i hi w) =
      windowAt i (by omega : i + m ≤ n) w := by
  apply Subtype.ext
  change (windowAt i hi w).val.take m = _
  rw [windowAt_val, windowAt_val, List.take_take, Nat.min_eq_left (by omega : m ≤ m + d)]

omit [Fintype α] [DecidableEq α] [Nonempty α] in
private theorem back_windowAt {n m d i : ℕ} (hi : i + (m + d) ≤ n) (w : Word α n) :
    back (by omega : m ≤ m + d) (windowAt i hi w) =
      windowAt (i + d) (by omega : (i + d) + m ≤ n) w := by
  apply Subtype.ext
  change (windowAt i hi w).val.drop (m + d - m) = _
  rw [windowAt_val, windowAt_val, List.drop_take, List.drop_drop]
  simp

/-- A uniformly sampled window has the same density of an event as an isolated block. -/
private theorem density_windowAt {n m i : ℕ} (hi : i + m ≤ n) (S : Finset (Word α m)) :
    density (univ.filter (fun w : Word α n => windowAt i hi w ∈ S)) = density S := by
  let e : Word α n ≃ Word α i × (Word α m × Word α (n - i - m)) :=
    (splitEquiv (by omega : i + (n - i) = n)).trans
      ((Equiv.refl _).prodCongr (splitEquiv (by omega : m + (n - i - m) = n - i)))
  have he : (univ.filter (fun w : Word α n => windowAt i hi w ∈ S)).map e.toEmbedding =
      univ ×ˢ (S ×ˢ univ) := by
    ext x
    rw [mem_map_equiv]
    simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
    have hmid (w : Word α n) : (e w).2.1 = windowAt i hi w := rfl
    rw [← hmid, Equiv.apply_symm_apply]
  have hcard : (univ.filter (fun w : Word α n => windowAt i hi w ∈ S)).card =
      Fintype.card α ^ i * (S.card * Fintype.card α ^ (n - i - m)) := by
    rw [← card_map e.toEmbedding, he, card_product, card_product, card_univ, card_univ,
      card_word, card_word]
  have hq : (Fintype.card α : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  unfold density
  have hpow : (Fintype.card α : ℚ) ^ n =
      (Fintype.card α : ℚ) ^ i *
        ((Fintype.card α : ℚ) ^ m * (Fintype.card α : ℚ) ^ (n - i - m)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hcard, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hpow]
  field_simp [hq]

private theorem density_complement {m : ℕ} (A : Finset (Word α m)) :
    density (univ \ A) = 1 - density A := by
  have h := density_sdiff_add (subset_univ A)
  have hu : density (univ : Finset (Word α m)) = 1 := by
    rw [density, card_univ, card_word, Nat.cast_pow, div_self (by positivity)]
  rw [hu] at h
  linarith

/-- The density of the two-end event contributing to a transition out of `A`. -/
private theorem density_transition_out {m d : ℕ} (A : Finset (Word α m)) :
    density (endBlocks (by omega : m ≤ m + d) (by omega : m ≤ m + d) A (univ \ A)) =
      density A - density (endBlocks (by omega : m ≤ m + d) (by omega : m ≤ m + d) A A) := by
  let T := univ.filter (fun w : Word α (m + d) => windowAt 0 (by omega) w ∈ A)
  let I := endBlocks (by omega : m ≤ m + d) (by omega : m ≤ m + d) A A
  have hstart (w : Word α (m + d)) :
      windowAt 0 (by omega : 0 + m ≤ m + d) w = front (by omega) w := by
    apply Subtype.ext
    simp [windowAt_val, front]
  have hi : I ⊆ T := by
    intro w hw
    exact mem_filter.2 ⟨mem_univ _, (hstart w).symm ▸ (mem_endBlocks ..).1 hw |>.1⟩
  have he : T \ I = endBlocks (by omega : m ≤ m + d) (by omega : m ≤ m + d) A (univ \ A) := by
    ext w
    simp [T, I, hstart]
    tauto
  have hT : density T = density A := density_windowAt (by omega : 0 + m ≤ m + d) A
  have hd := density_sdiff_add hi
  rw [he, hT] at hd
  linarith

private theorem exists_exit (P : ℕ → Prop) {j : ℕ} (h₀ : P 0) (hj : ¬ P j) :
    ∃ t < j, P t ∧ ¬ P (t + 1) := by
  induction j with
  | zero => exact (hj h₀).elim
  | succ j ih =>
    by_cases hPj : P j
    · exact ⟨j, Nat.lt_succ_self _, hPj, hj⟩
    · obtain ⟨i, hi, hPi, hPi'⟩ := ih hPj
      exact ⟨i, hi.trans (Nat.lt_succ_self _), hPi, hPi'⟩

/-- Any block family of density `u` loses at least `u (1-u) / j` in the joint
density of two successive length-`m` windows separated by a shift of `d` letters,
provided `j` shifts can make their endpoints disjoint. -/
theorem transition_deficit {m d j : ℕ} (hj : 0 < j) (hm : m ≤ j * d)
    (A : Finset (Word α m)) :
    density A * (1 - density A) / (j : ℚ) ≤
      density A - density (endBlocks (by omega : m ≤ m + d) (by omega : m ≤ m + d) A A) := by
  classical
  let N := j * d + m
  let E : Finset (Word α N) := endBlocks (by dsimp [N]; omega) (by dsimp [N]; omega) A (univ \ A)
  let Q : Finset (Word α (m + d)) := endBlocks (by omega) (by omega) A (univ \ A)
  have hWindow (i : Fin j) : i.val * d + (m + d) ≤ N := by
    have hi := Nat.mul_le_mul_right d (show i.val + 1 ≤ j from i.isLt)
    dsimp [N]
    rw [Nat.add_mul, one_mul] at hi
    omega
  let T (i : Fin j) : Finset (Word α N) := univ.filter fun w => windowAt _ (hWindow i) w ∈ Q
  have hsub : E ⊆ (univ : Finset (Fin j)).biUnion T := by
    intro w hw
    obtain ⟨hf, hb⟩ := (mem_endBlocks ..).1 hw
    have hb' : back (by dsimp [N]; omega : m ≤ N) w ∉ A := (mem_sdiff.1 hb).2
    let P (i : ℕ) := if hi : i * d + m ≤ N then windowAt (i * d) hi w ∈ A else False
    have hP₀ : P 0 := by
      unfold P
      rw [dite_eq_left (by dsimp [N]; omega)]
      have he : windowAt (0 * d) (by dsimp [N]; omega : 0 * d + m ≤ N) w =
          front (by dsimp [N]; omega) w := by
        apply Subtype.ext
        simp [windowAt_val, front]
      exact he.symm ▸ hf
    have hPj : ¬ P j := by
      unfold P
      rw [dite_eq_left (by dsimp [N]; omega)]
      have he : windowAt (j * d) (by dsimp [N]; omega : j * d + m ≤ N) w =
          back (by dsimp [N]; omega) w := by
        apply Subtype.ext
        rw [windowAt_val]
        change (w.val.drop (j * d)).take m = w.val.drop (N - m)
        rw [show N - m = j * d by dsimp [N]; omega]
        apply List.take_of_length_le
        rw [List.length_drop, w.property, show N - j * d = m by dsimp [N]; omega]
      simpa only [he] using hb'
    obtain ⟨t, ht, htP, htP'⟩ := exists_exit P hP₀ hPj
    let i : Fin j := ⟨t, ht⟩
    have hwlim : t * d + (m + d) ≤ N := hWindow i
    simp only [P, dite_eq_left (by omega : t * d + m ≤ N)] at htP
    simp only [P, dite_eq_left (by rw [Nat.add_mul, one_mul]; omega :
      (t + 1) * d + m ≤ N)] at htP'
    refine mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, (mem_endBlocks ..).2 ?_⟩⟩
    change front _ (windowAt (t * d) hwlim w) ∈ A ∧
      back _ (windowAt (t * d) hwlim w) ∈ univ \ A
    rw [front_windowAt hwlim w, back_windowAt hwlim w]
    exact ⟨htP, mem_sdiff.2 ⟨mem_univ _, by simpa only [Nat.add_mul, one_mul] using htP'⟩⟩
  have hcard : E.card ≤ ∑ i : Fin j, (T i).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hq : (0 : ℚ) < Fintype.card α := by positivity
  have hsum : density E ≤ ∑ i : Fin j, density (T i) := by
    simp only [density, ← Finset.sum_div, ← Nat.cast_sum]
    exact (div_le_div_iff_of_pos_right (pow_pos hq _)).mpr (by exact_mod_cast hcard)
  have hE : density E = density A * (1 - density A) := by
    unfold E
    rw [density_endBlocks (by dsimp [N]; omega), density_complement]
  have hT (i : Fin j) : density (T i) = density Q := density_windowAt _ _
  have hQ : density Q = density A -
      density (endBlocks (by omega : m ≤ m + d) (by omega : m ≤ m + d) A A) :=
    density_transition_out A
  simp only [hE, hT, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hQ] at hsum
  rw [div_le_iff₀ (by exact_mod_cast hj)]
  simpa only [mul_comm (j : ℚ)] using hsum

/-- Equation (7), with the exact ceiling number of shifts. -/
theorem transition_deficit_product {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (A B : Finset (Word α m)) (hAB : density A = density B) :
    (density A * (1 - density A) / (↑(m ⌈/⌉ d) : ℚ)) ^ 2 ≤
      (density A - density (endBlocks (by omega : m ≤ m + d) (by omega : m ≤ m + d) A A)) *
      (density B - density (endBlocks (by omega : m ≤ m + d) (by omega : m ≤ m + d) B B)) := by
  let j := m ⌈/⌉ d
  have hle : m ≤ j * d := by
    simpa [j, mul_comm] using le_smul_ceilDiv (b := m) hd
  have hj : 0 < j := by
    by_contra! h
    have h0 : j = 0 := by omega
    simp [h0] at hle
    omega
  have hA := transition_deficit hj hle A
  have hB := transition_deficit hj hle B
  conv at hB => lhs; rw [← hAB]
  have hcompl := density_nonneg (univ \ A)
  rw [density_complement] at hcompl
  have hz : 0 ≤ density A * (1 - density A) / (j : ℚ) :=
    div_nonneg (mul_nonneg (density_nonneg A) hcompl) (by positivity)
  rw [pow_two]
  exact mul_le_mul hA hB hz (hz.trans hA)

end InfoTheory.PaperProofs.FixFreeKraftExtensions

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.FixFreeKraftExtensions.transition_deficit,
      ``InfoTheory.PaperProofs.FixFreeKraftExtensions.transition_deficit_product] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
