import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.Extensions
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.OneBitSelection

/-! Two-layer extensions with one shared bit. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset
open scoped BigOperators

def bitWord (b : Bool) : Word Bool 1 := ⟨[b], rfl⟩

private theorem bitWord_injective : Function.Injective bitWord := by
  intro a b hab
  simpa [bitWord] using congrArg Subtype.val hab

private theorem bitWords_univ : (univ : Finset (Word Bool 1)) =
    {bitWord false, bitWord true} := by decide

private theorem bitWords_sum {R : Type*} [AddCommMonoid R] (f : Word Bool 1 → R) :
    (∑ z, f z) = f (bitWord false) + f (bitWord true) := by
  rw [bitWords_univ, sum_insert (by decide), sum_singleton]

def bitCell {k : ℕ} (h : 1 ≤ k) (U : Finset (Word Bool k)) (i j : Bool) :
    Finset (Word Bool k) :=
  (row h U (bitWord i)).filter fun w => back h w = bitWord j

private theorem row_card_bitCells {k : ℕ} (h : 1 ≤ k) (U : Finset (Word Bool k)) (i : Bool) :
    (row h U (bitWord i)).card = (bitCell h U i false).card + (bitCell h U i true).card := by
  rw [card_eq_sum_card_fiberwise (f := back h) (t := univ) (fun _ _ => mem_univ _), bitWords_sum]
  rfl

private theorem col_card_bitCells {k : ℕ} (h : 1 ≤ k) (U : Finset (Word Bool k)) (j : Bool) :
    (column h U (bitWord j)).card = (bitCell h U false j).card + (bitCell h U true j).card := by
  rw [card_eq_sum_card_fiberwise (f := front h) (t := univ) (fun _ _ => mem_univ _), bitWords_sum]
  have hh (i : Bool) : ((column h U (bitWord j)).filter fun w => front h w = bitWord i) =
      bitCell h U i j := by
    ext w
    simp only [bitCell, column, row, mem_filter]
    tauto
  rw [hh, hh]

private theorem card_bitRows {k : ℕ} (h : 1 ≤ k) (U : Finset (Word Bool k)) :
    U.card = (row h U (bitWord false)).card + (row h U (bitWord true)).card := by
  rw [card_eq_sum_card_fiberwise (f := front h) (t := univ) (fun _ _ => mem_univ _), bitWords_sum]
  rfl

private theorem card_bitCols {k : ℕ} (h : 1 ≤ k) (U : Finset (Word Bool k)) :
    U.card = (column h U (bitWord false)).card + (column h U (bitWord true)).card := by
  rw [card_eq_sum_card_fiberwise (f := back h) (t := univ) (fun _ _ => mem_univ _), bitWords_sum]
  rfl

private theorem card_bitCells {k : ℕ} (h : 1 ≤ k) (U : Finset (Word Bool k)) :
    U.card = (bitCell h U false false).card + (bitCell h U false true).card +
      (bitCell h U true false).card + (bitCell h U true true).card := by
  rw [card_bitRows h U, row_card_bitCells, row_card_bitCells]
  omega

private theorem bitCell_shape {m k : ℕ} (h1 : 1 ≤ m) (hm : m ≤ k)
    (A B : Finset (Word Bool m)) (i j : Bool) :
    bitCell (h1.trans hm) (endBlocks hm hm A B) i j =
      endBlocks hm hm (row h1 A (bitWord i)) (column h1 B (bitWord j)) := by
  ext w
  simp only [bitCell, row, column, mem_filter, mem_endBlocks, front_front, back_back]
  tauto

private theorem density_row_le_half {m : ℕ} (h : 1 ≤ m) (A : Finset (Word Bool m)) (i : Bool) :
    density (row h A (bitWord i)) ≤ 1 / 2 := by
  let V : Finset (Word Bool m) := endBlocks h (Nat.zero_le m)
    {bitWord i} (univ : Finset (Word Bool 0))
  have hs : row h A (bitWord i) ⊆ V := by
    intro w hw
    simp [row, V] at hw ⊢
    exact hw.2
  have hd : density V = 1 / 2 := by
    rw [show density V = density {bitWord i} * density (univ : Finset (Word Bool 0)) from
      density_endBlocks (by omega) _ _]
    norm_num [density, card_word]
  rw [← hd, density, density]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hs) (by positivity)

private theorem density_column_le_half {m : ℕ} (h : 1 ≤ m) (B : Finset (Word Bool m)) (i : Bool) :
    density (column h B (bitWord i)) ≤ 1 / 2 := by
  let V : Finset (Word Bool m) := endBlocks (Nat.zero_le m) h
    (univ : Finset (Word Bool 0)) {bitWord i}
  have hs : column h B (bitWord i) ⊆ V := by
    intro w hw
    simp [column, V] at hw ⊢
    exact hw.2
  have hd : density V = 1 / 2 := by
    rw [show density V = density (univ : Finset (Word Bool 0)) * density {bitWord i} from
      density_endBlocks (by omega) _ _]
    norm_num [density, card_word]
  rw [← hd, density, density]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hs) (by positivity)

private theorem density_bitOverlap {k L : ℕ} (h : 1 ≤ k) (hk : k ≤ L) (hL : L + 1 = 2 * k)
    (U : Finset (Word Bool k)) :
    density (overlap hk U) = oneBitOverlap
      (density (bitCell h U false false)) (density (bitCell h U false true))
      (density (bitCell h U true false)) (density (bitCell h U true true)) := by
  rw [density_overlap h hk hL, bitWords_sum, row_card_bitCells, row_card_bitCells,
    col_card_bitCells, col_card_bitCells]
  have hpow : (2 : ℚ) ^ (k * 2) = 2 ^ L * 2 := by
    rw [show k * 2 = L + 1 by omega, pow_succ]
  simp only [Fintype.card_bool, Nat.cast_ofNat, Nat.cast_add, density, oneBitOverlap]
  have hne (j : ℕ) : (2 : ℚ) ^ j ≠ 0 := by positivity
  calc _ = (((((bitCell h U false false).card : ℚ) + (bitCell h U false true).card) *
        ((bitCell h U false false).card + (bitCell h U true false).card) +
        (((bitCell h U true false).card : ℚ) + (bitCell h U true true).card) *
        ((bitCell h U false true).card + (bitCell h U true true).card)) / (2 : ℚ) ^ L) := by
          rw [div_eq_mul_inv]
          ring
    _ = _ := by
      field_simp [hne]
      ring_nf
      rw [hpow]
      ring

private theorem exists_exact_bitCells {k : ℕ} (h : 1 ≤ k) (U : Finset (Word Bool k))
    (n : Bool → Bool → ℕ)
    (hn : ∀ i j, n i j ≤ (bitCell h U i j).card) :
    ∃ S ⊆ U, ∀ i j, (bitCell h S i j).card = n i j := by
  classical
  have hs (i j : Bool) : ∃ T ⊆ bitCell h U i j, T.card = n i j :=
    exists_subset_card_eq (hn i j)
  choose T hT hN using hs
  let S := (univ : Finset (Bool × Bool)).biUnion fun b => T b.1 b.2
  have hmem (w : Word Bool k) (a b : Bool) (hw : w ∈ T a b) :
      w ∈ U ∧ front h w = bitWord a ∧ back h w = bitWord b := by
    have hh := hT a b hw
    simp only [bitCell, row, mem_filter] at hh
    exact ⟨hh.1.1, hh.1.2, hh.2⟩
  have hSU : S ⊆ U := by
    intro w hw
    obtain ⟨⟨a, b⟩, _, hb⟩ := mem_biUnion.mp hw
    exact (hmem w a b hb).1
  refine ⟨S, hSU, fun i j => ?_⟩
  have he : bitCell h S i j = T i j := by
    ext w
    simp only [bitCell, row, mem_filter]
    constructor
    · rintro ⟨⟨hw, hf⟩, hb⟩
      obtain ⟨⟨a, b⟩, _, hmem'⟩ := mem_biUnion.mp hw
      obtain ⟨_, hfa, hba⟩ := hmem w a b hmem'
      have ei := bitWord_injective (hfa.symm.trans hf)
      have ej := bitWord_injective (hba.symm.trans hb)
      simpa [ei, ej] using hmem'
    · intro hw
      obtain ⟨_, hf, hb⟩ := hmem w i j hw
      exact ⟨⟨mem_biUnion.mpr ⟨(i, j), mem_univ _, hw⟩, hf⟩, hb⟩
  rw [he, hN]

/-- For every fixed binary fix-free code and k ≥ 2m, all integer multiplicities
at k and 2k-1 fit at Kraft sum at most 3/4. -/
theorem extendsBy_oneBit {C : List (List Bool)} {m k r s : ℕ}
    (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m) (hm : 1 ≤ m) (hk : 2 * m ≤ k)
    (hK : kraft C + (r : ℚ) / 2 ^ k + (s : ℚ) / 2 ^ (2 * k - 1) ≤ 3 / 4) :
    ExtendsBy C k (2 * k - 1) r s := by
  let A := allowedLeft C m
  let B := allowedRight C m
  let hmk : m ≤ k := by omega
  let h1 := hm.trans hmk
  let U := endBlocks hmk hmk A B
  let u := 1 - kraft C
  let e := u - 1 / 2
  let Q : ℚ := 2 ^ k
  have hQ : 0 < Q := by positivity
  have hA : density A = u := density_allowedLeft hC hCm
  have hB : density B = u := density_allowedRight hC hCm
  have hL : k + m ≤ 2 * k - 1 := by omega
  have hkL : k < 2 * k - 1 := by omega
  have hK' : kraft C + (r : ℚ) / (Fintype.card Bool : ℚ) ^ k +
      (s : ℚ) / (Fintype.card Bool : ℚ) ^ (2 * k - 1) ≤ 3 / 4 := by simpa using hK
  by_cases hhalf : 1 / 2 ≤ kraft C
  · exact extendsBy_of_half_le hC hCm hm hk hL hhalf hK'
  have he : 0 < e := by dsimp [e, u]; linarith
  let x (i : Bool) := density (row hm A (bitWord i))
  let y (j : Bool) := density (column hm B (bitWord j))
  have hx : x false + x true = u := by
    rw [← hA]
    unfold x density
    rw [← add_div, ← Nat.cast_add, ← card_bitRows hm A]
  have hy : y false + y true = u := by
    rw [← hB]
    unfold y density
    rw [← add_div, ← Nat.cast_add, ← card_bitCols hm B]
  have hxB (i : Bool) : x i ≤ 1 / 2 := density_row_le_half hm A i
  have hyB (j : Bool) : y j ≤ 1 / 2 := density_column_le_half hm B j
  let c (i j : Bool) := (bitCell h1 U i j).card
  have hCmass (i j : Bool) : mass Q (c i j) = x i * y j := by
    change density (bitCell h1 U i j) = x i * y j
    rw [bitCell_shape hm hmk, density_endBlocks (by omega)]
  have hdiag : 1 ≤ c false false + c true true := by
    have hxf : 0 < x false := by linarith [hxB true]
    have hyf : 0 < y false := by linarith [hyB true]
    have hpos : 0 < mass Q (c false false) := by rw [hCmass]; exact mul_pos hxf hyf
    by_contra h
    have hzero : c false false = 0 := by omega
    simp [hzero, mass] at hpos
  have hfull : 2 * e * mass Q (c false false + c false true + c true false + c true true) -
      e ^ 2 ≤ oneBitOverlap (mass Q (c false false)) (mass Q (c false true))
        (mass Q (c true false)) (mass Q (c true true)) := by
    simp only [mass_add, hCmass]
    have hi : x false * y false + x false * y true + x true * y false + x true * y true = u ^ 2 := by
      calc _ = (x false + x true) * (y false + y true) := by ring
           _ = u ^ 2 := by rw [hx, hy]; ring
    rw [hi]
    have hh := oneBitOverlap_full hx hy (hxB false) (hxB true) (hyB false) (hyB true)
    change 2 * e * u ^ 2 ≤ _ at hh
    linarith only [hh, sq_nonneg e]
  have hc : r ≤ c false false + c false true + c true false + c true true := by
    rw [← card_bitCells h1 U]
    apply card_le_of_le_density
    rw [show density U = density A * density B from density_endBlocks (by omega) _ _, hA, hB]
    dsimp [u]
    have hs : 0 ≤ (s : ℚ) / 2 ^ (2 * k - 1) := by positivity
    nlinarith [sq_nonneg ((1 / 2 : ℚ) - kraft C)]
  obtain ⟨a, b, c', d, ha, hb, hc', hd, hN, hJ⟩ :=
    oneBitSelection Q e _ _ _ _ r hQ hdiag hc hfull
  let n (i j : Bool) := if i then (if j then d else c') else (if j then b else a)
  obtain ⟨S, hSU, hS⟩ := exists_exact_bitCells h1 U n (by
    intro i j
    cases i <;> cases j
    · exact ha
    · exact hb
    · exact hc'
    · exact hd)
  have hCard : S.card = r := by
    rw [card_bitCells h1 S]
    simpa [hS, n] using hN
  apply extendsBy_of_overlap hC hCm (by omega) hkL hL hA hB S hSU hCard ?_ hK'
  rw [density_bitOverlap h1 hkL.le (by omega)]
  simp only [density, Fintype.card_bool, Nat.cast_ofNat, hS, hCard]
  have heq : e = 1 / 2 - kraft C := by dsimp [e, u]; ring
  simpa [heq, Q, n, mass] using hJ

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
