import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ThetaBody
import InfoTheory.Problems.ZeroUndetectedErrorCapacity

/-! The one-use theta witness controls the total tilted mass of all correct pairs. -/

open scoped BigOperators Matrix
open InfoTheory.Problems.ZeroUndetectedErrorCapacity

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The positive input-output incidences of a channel. -/
abbrev Supp (W : DMC X Y) := {p : X × Y // 0 < W.trans p.1 p.2}

noncomputable instance (W : DMC X Y) : Fintype (Supp W) :=
  .ofFinite _

/-- Distinct rows are mutually compatible when both cross transitions are positive. -/
def compatGraph (W : DMC X Y) : SimpleGraph (Supp W) where
  Adj p q := p.val.1 ≠ q.val.1 ∧ 0 < W.trans p.val.1 q.val.2 ∧ 0 < W.trans q.val.1 p.val.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem power_trans_pos_iff (W : DMC X Y) {n : ℕ} (x : Fin n → X) (y : Fin n → Y) :
    0 < (W.power n).trans x y ↔ ∀ i, 0 < W.trans (x i) (y i) := by
  change 0 < ∏ i, W.trans (x i) (y i) ↔ _
  constructor
  · intro h i
    refine lt_of_le_of_ne (W.nonneg _ _) ?_
    intro hz
    exact h.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hz.symm)
  · intro h
    exact Finset.prod_pos fun i _ => h i

/-- A supported pair on the correct decoding event. -/
abbrev CorrectPair (W : DMC X Y) {n M : ℕ} (enc : Fin M → Fin n → X)
    (dec : (Fin n → Y) → Option (Fin M)) :=
  {p : Fin M × (Fin n → Y) // dec p.2 = some p.1 ∧ 0 < (W.power n).trans (enc p.1) p.2}

noncomputable instance (W : DMC X Y) {n M : ℕ} (enc : Fin M → Fin n → X)
    (dec : (Fin n → Y) → Option (Fin M)) : Fintype (CorrectPair W enc dec) :=
  .ofFinite _

/-- Coordinate projection of a supported correct pair to the one-use support. -/
def correctCoord (W : DMC X Y) {n M : ℕ} {enc : Fin M → Fin n → X}
    {dec : (Fin n → Y) → Option (Fin M)} (p : CorrectPair W enc dec) (i : Fin n) : Supp W :=
  ⟨(enc p.val.1 i, p.val.2 i), (power_trans_pos_iff W _ _).mp p.property.2 i⟩

private theorem correctPair_separated (W : DMC X Y) {n M : ℕ}
    {enc : Fin M → Fin n → X} {dec : (Fin n → Y) → Option (Fin M)}
    (hcode : IsZeroUndetectedErrorCode W n M enc dec) {p q : CorrectPair W enc dec}
    (hpq : p ≠ q) :
    ∃ i, (compatGraph W)ᶜ.Adj (correctCoord W p i) (correctCoord W q i) := by
  classical
  by_cases h : p.val.1 = q.val.1
  · have hy : p.val.2 ≠ q.val.2 := fun he => hpq (Subtype.ext (Prod.ext h he))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    refine ⟨i, ((compatGraph W).compl_adj _ _).mpr ⟨?_, ?_⟩⟩
    · exact fun he => hi (congrArg (fun p : Supp W => p.val.2) he)
    · exact fun he => he.1 (congrArg (fun m => enc m i) h)
  · have hz := hcode p.val.1 q.val.1 q.val.2 h q.property.1
    have hnp : ¬ 0 < (W.power n).trans (enc p.val.1) q.val.2 := by rw [hz]; exact lt_irrefl _
    rw [power_trans_pos_iff] at hnp
    obtain ⟨i, hi⟩ := not_forall.mp hnp
    refine ⟨i, ((compatGraph W).compl_adj _ _).mpr ⟨?_, fun ha => hi ha.2.1⟩⟩
    intro he
    have hy : p.val.2 i = q.val.2 i := congrArg (fun p : Supp W => p.val.2) he
    rw [← hy] at hi
    exact hi (correctCoord W p i).2

theorem psd_entrywise_prod {I J : Type*} (s : Finset J) (A : J → Matrix I I ℝ)
    (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (Matrix.of fun i j => ∏ k ∈ s, A k i j).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert Matrix.posSemidef_vecMulVec_self_star (fun _ : I => (1 : ℝ)) using 1
    ext i j
    simp [Matrix.vecMulVec_apply]
  | @insert k s hk ih =>
    have h := (hA k (Finset.mem_insert_self _ _)).hadamard
      (ih fun l hl => hA l (Finset.mem_insert_of_mem hl))
    convert h using 1
    ext i j
    simp only [Matrix.of_apply, Matrix.hadamard_apply, Finset.prod_insert hk]

/-- Finite-block Bessel inequality for strict zero-undetected-error decoding. -/
theorem finiteBlock_bessel (W : DMC X Y) {n M : ℕ}
    {enc : Fin M → Fin n → X} {dec : (Fin n → Y) → Option (Fin M)}
    (hcode : IsZeroUndetectedErrorCode W n M enc dec)
    {w : Supp W → ℝ} (hw : InThetaBody (compatGraph W)ᶜ w) :
    ∑ p : CorrectPair W enc dec, ∏ i, w (correctCoord W p i) ≤ 1 := by
  classical
  obtain ⟨A, ⟨hA, h00, h0, hz⟩, hd⟩ := hw
  let f (i : Fin n) : Option (CorrectPair W enc dec) → Option (Supp W) :=
    Option.map (fun p => correctCoord W p i)
  let B (i : Fin n) := A.submatrix (f i) (f i)
  have hB (i : Fin n) : (B i).PosSemidef := hA.submatrix _
  refine sum_le_one_of_bordered (psd_entrywise_prod Finset.univ B (fun i _ => hB i))
    (by simp [B, f, h00]) (fun p => by simp [B, f, h0, hd])
    (fun p => by simp [B, f, hd]) ?_
  intro p q hpq
  obtain ⟨i, hi⟩ := correctPair_separated W hcode hpq
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hz _ _ hi)

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
