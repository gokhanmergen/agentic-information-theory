import InfoTheory.Solutions.PolarCodeScalingExponentSupport.Translation

/-!
# Bit errors for the frozen successive-cancellation decoder

At an information position, the true-prefix error averaged over zero-frozen
words is the same as the true-prefix error averaged over all raw words.
The argument preserves the frozen decoder's deterministic tie rule.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Problems.PolarCodeScalingExponent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The zero-frozen raw words supported by an information set. -/
def codeWords (A : Finset ι) : Finset (ι → ZMod 2) :=
  Finset.univ.filter (fun u => ∀ i, i ∉ A → u i = 0)

@[simp] theorem mem_codeWords {A : Finset ι} {u : ι → ZMod 2} :
    u ∈ codeWords A ↔ ∀ i, i ∉ A → u i = 0 := by
  simp [codeWords]

private def codeWordsEquiv (A : Finset ι) :
    {u // u ∈ codeWords A} ≃ (A → ZMod 2) where
  toFun u i := u.val i.val
  invFun v := ⟨fun i => if h : i ∈ A then v ⟨i, h⟩ else 0, by
    rw [mem_codeWords]
    intro i hi
    simp [hi]⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ A
    · simp [hi]
    · simpa [hi] using ((mem_codeWords.mp u.property) i hi).symm
  right_inv v := by
    funext i
    simp [i.property]

@[simp] theorem codeWords_card (A : Finset ι) : (codeWords A).card = 2 ^ A.card := by
  rw [← Fintype.card_coe, Fintype.card_congr (codeWordsEquiv A)]
  simp [Fintype.card_pi_const, ZMod.card]

private def flipRawBit (i : ι) (u : ι → ZMod 2) : ι → ZMod 2 :=
  fun j => if j = i then u j + 1 else u j

private theorem flipRawBit_involutive (i : ι) : Function.Involutive (flipRawBit i) := by
  intro u
  funext j
  by_cases h : j = i
  · have h₂ : (1 : ZMod 2) + 1 = 0 := by decide
    simp [flipRawBit, h, add_assoc, h₂]
  · simp [flipRawBit, h]

private theorem flipRawBit_mem (A : Finset ι) (i : ι) (hi : i ∈ A) (u : ι → ZMod 2) :
    u ∈ codeWords A ↔ flipRawBit i u ∈ codeWords A := by
  simp only [mem_codeWords]
  constructor <;> intro h j hj
  · simp [flipRawBit, show j ≠ i from fun hej => hj (hej ▸ hi), h j hj]
  · have hn : j ≠ i := fun hej => hj (hej ▸ hi)
    simpa [flipRawBit, hn] using h j hj

/-- The marginal of a uniformly drawn supported word at any information
coordinate is a fair bit. -/
theorem codeWords_average_coord (A : Finset ι) {i : ι} (hi : i ∈ A)
    (f : ZMod 2 → ℝ) :
    (1 / ((2 ^ A.card : ℕ) : ℝ)) * (∑ u ∈ codeWords A, f (u i)) =
      (f 0 + f 1) / 2 := by
  classical
  let e : (ι → ZMod 2) ≃ (ι → ZMod 2) :=
    ⟨flipRawBit i, flipRawBit i, flipRawBit_involutive i, flipRawBit_involutive i⟩
  have hsum : (∑ u ∈ codeWords A, f (u i + 1)) = ∑ u ∈ codeWords A, f (u i) := by
    refine Finset.sum_bij (fun u _ => e u) ?_ ?_ ?_ ?_
    · intro u hu
      exact (flipRawBit_mem A i hi u).mp hu
    · intro u _ v _ hv
      exact e.injective hv
    · intro v hv
      exact ⟨e.symm v, (flipRawBit_mem A i hi v).mp hv, e.apply_symm_apply v⟩
    · intro u _
      change _ = f (flipRawBit i u i)
      simp [flipRawBit]
  have hpair (u : ι → ZMod 2) : f (u i) + f (u i + 1) = f 0 + f 1 := by
    generalize u i = x
    fin_cases x
    · change f 0 + f (0 + 1) = _
      rw [zero_add]
    · change f 1 + f (1 + 1) = _
      rw [show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
  have hsum' := Finset.sum_congr (s₁ := codeWords A) rfl (fun u _ => hpair u)
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, codeWords_card, nsmul_eq_mul] at hsum'
  have hpos : (0 : ℝ) < ((2 ^ A.card : ℕ) : ℝ) := by positivity
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  apply (mul_left_cancel₀ hpos.ne')
  calc
    _ = (∑ u ∈ codeWords A, f (u i)) + (∑ u ∈ codeWords A, f (u i)) := by
      field_simp
      ring
    _ = _ := hsum'

abbrev PolarWord (ℓ m : ℕ) := (Fin m → Fin ℓ) → ZMod 2
abbrev PolarOutput (ℓ m : ℕ) := (Fin m → Fin ℓ) → Bool

def polarPrefix {ℓ m : ℕ} (hℓ : 0 < ℓ) (t : Fin (ℓ ^ m))
    (u : PolarWord ℓ m) : Fin t.val → ZMod 2 :=
  fun s => u (polarIdx ℓ m hℓ ⟨s.val, s.isLt.trans t.isLt⟩)

noncomputable def polarBscWeight {ℓ m : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (u : PolarWord ℓ m) (y : PolarOutput ℓ m) : ℝ :=
  ∏ j, (bsc p hp₀ hp₁).trans (decide (polarEncode ℓ m G u j = 1)) (y j)

theorem polarBscWeight_nonneg {ℓ m : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (u : PolarWord ℓ m) (y : PolarOutput ℓ m) :
    0 ≤ polarBscWeight G p hp₀ hp₁ u y :=
  Finset.prod_nonneg fun j _ => (bsc p hp₀ hp₁).nonneg _ _

/-- Conditional error of the exact frozen SC decision at one information
coordinate when its prefix is supplied correctly. -/
noncomputable def polarBitErrorGiven {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (t : Fin (ℓ ^ m)) (u : PolarWord ℓ m) : ℝ :=
  ∑ y : PolarOutput ℓ m,
    if scDecoder ℓ m hℓ G p hp₀ hp₁ t y (polarPrefix hℓ t u) ≠ u (polarIdx ℓ m hℓ t)
    then polarBscWeight G p hp₀ hp₁ u y else 0

private def shiftPolarOutput {ℓ m : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2)
    (v : PolarWord ℓ m) (y : PolarOutput ℓ m) : PolarOutput ℓ m :=
  fun j => Bool.xor (y j) (decide (polarEncode ℓ m G v j = 1))

private theorem shiftPolarOutput_involutive {ℓ m : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2)
    (v : PolarWord ℓ m) : Function.Involutive (shiftPolarOutput G v) := by
  intro y
  funext j
  unfold shiftPolarOutput
  cases y j <;> cases decide (polarEncode ℓ m G v j = 1) <;> rfl

private theorem bsc_row_shift (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (a b : ZMod 2) (y : Bool) :
    (bsc p hp₀ hp₁).trans (decide (a + b = 1)) (Bool.xor y (decide (b = 1))) =
      (bsc p hp₀ hp₁).trans (decide (a = 1)) y := by
  fin_cases a <;> fin_cases b <;> cases y <;> rfl

private theorem polarBscWeight_shift {ℓ m : ℕ} (G : Fin ℓ → Fin ℓ → ZMod 2)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (u v : PolarWord ℓ m) (y : PolarOutput ℓ m) :
    polarBscWeight G p hp₀ hp₁ (u + v) (shiftPolarOutput G v y) =
      polarBscWeight G p hp₀ hp₁ u y := by
  unfold polarBscWeight shiftPolarOutput
  rw [polarEncode_add]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Pi.add_apply]
  exact bsc_row_shift p hp₀ hp₁ _ _ _

/-- For a given current bit, adding any offset to the other input bits
preserves the genie error of the actual deterministic decoder. -/
theorem polarBitErrorGiven_eq_of_bit_eq {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (t : Fin (ℓ ^ m)) (u v : PolarWord ℓ m)
    (h : u (polarIdx ℓ m hℓ t) = v (polarIdx ℓ m hℓ t)) :
    polarBitErrorGiven hℓ G p hp₀ hp₁ t u = polarBitErrorGiven hℓ G p hp₀ hp₁ t v := by
  let s := v - u
  have hs : s (polarIdx ℓ m hℓ t) = 0 := by simp [s, h]
  have huv : u + s = v := by dsimp [s]; abel
  let e : PolarOutput ℓ m ≃ PolarOutput ℓ m :=
    ⟨shiftPolarOutput G s, shiftPolarOutput G s,
      shiftPolarOutput_involutive G s, shiftPolarOutput_involutive G s⟩
  unfold polarBitErrorGiven
  conv_rhs => rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hd := scDecoder_translate_of_zero ℓ m hℓ G p hp₀ hp₁ t y (polarPrefix hℓ t u) s hs
  change scDecoder ℓ m hℓ G p hp₀ hp₁ t (e y) (polarPrefix hℓ t (u + s)) = _ at hd
  rw [huv] at hd
  have hw : polarBscWeight G p hp₀ hp₁ v (e y) = polarBscWeight G p hp₀ hp₁ u y := by
    rw [← huv]
    exact polarBscWeight_shift G p hp₀ hp₁ u s y
  simp only [hd, hw, h]

/-- The genie-aided bit error at a coordinate under uniform unrestricted input. -/
noncomputable def polarUniformBitError {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (t : Fin (ℓ ^ m)) : ℝ :=
  (1 / (Fintype.card (PolarWord ℓ m) : ℝ)) *
    ∑ u, polarBitErrorGiven hℓ G p hp₀ hp₁ t u

/-- The same per-bit genie error applies to any information set containing
the current coordinate, including deterministic ties toward zero. -/
theorem polarBitError_average_eq_uniform {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (A : Finset (Fin m → Fin ℓ)) (t : Fin (ℓ ^ m)) (ht : polarIdx ℓ m hℓ t ∈ A) :
    (1 / ((2 ^ A.card : ℕ) : ℝ)) *
      (∑ u ∈ codeWords A, polarBitErrorGiven hℓ G p hp₀ hp₁ t u) =
        polarUniformBitError hℓ G p hp₀ hp₁ t := by
  classical
  let i := polarIdx ℓ m hℓ t
  let f (x : ZMod 2) := polarBitErrorGiven hℓ G p hp₀ hp₁ t (fun _ => x)
  have hgiven (u : PolarWord ℓ m) : polarBitErrorGiven hℓ G p hp₀ hp₁ t u = f (u i) :=
    polarBitErrorGiven_eq_of_bit_eq hℓ G p hp₀ hp₁ t u _ rfl
  simp_rw [polarUniformBitError, hgiven]
  rw [codeWords_average_coord A ht]
  have hfull := codeWords_average_coord (Finset.univ : Finset (Fin m → Fin ℓ))
    (Finset.mem_univ i) f
  have heq : codeWords (Finset.univ : Finset (Fin m → Fin ℓ)) = Finset.univ := by
    ext u
    simp
  rw [heq, Finset.card_univ] at hfull
  simpa [Fintype.card_pi, ZMod.card] using hfull.symm

/-- With the exact tensor encoder and SC decoder, the block error is at most
the sum of its uniform-input genie bit errors at the information indices. -/
theorem polarSCBlockError_le_sum_uniformBitError {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (A : Finset (Fin m → Fin ℓ)) :
    polarSCBlockError ℓ m hℓ G A p hp₀ hp₁ (scDecoder ℓ m hℓ G p hp₀ hp₁) ≤
      ∑ t ∈ Finset.univ.filter (fun t => polarIdx ℓ m hℓ t ∈ A),
        polarUniformBitError hℓ G p hp₀ hp₁ t := by
  classical
  let ts := Finset.univ.filter (fun t => polarIdx ℓ m hℓ t ∈ A)
  let E (u : PolarWord ℓ m) (y : PolarOutput ℓ m) (t : Fin (ℓ ^ m)) :=
    scDecoder ℓ m hℓ G p hp₀ hp₁ t y (polarPrefix hℓ t u) ≠ u (polarIdx ℓ m hℓ t)
  let point (u : PolarWord ℓ m) (y : PolarOutput ℓ m) (t : Fin (ℓ ^ m)) : ℝ :=
    if E u y t then polarBscWeight G p hp₀ hp₁ u y else 0
  have hnon (u y t) : 0 ≤ point u y t := by
    unfold point
    split_ifs
    · exact polarBscWeight_nonneg G p hp₀ hp₁ u y
    · exact le_rfl
  have hpoint (u : PolarWord ℓ m) (y : PolarOutput ℓ m) :
      (if ∃ t, polarIdx ℓ m hℓ t ∈ A ∧ E u y t then polarBscWeight G p hp₀ hp₁ u y else 0) ≤
        ∑ t ∈ ts, point u y t := by
    split_ifs with he
    · obtain ⟨t, ht, herr⟩ := he
      have hmem : t ∈ ts := by simp [ts, ht]
      exact (show polarBscWeight G p hp₀ hp₁ u y = point u y t by simp [point, herr]).le.trans
        (Finset.single_le_sum (fun i _ => hnon u y i) hmem)
    · exact Finset.sum_nonneg fun i _ => hnon u y i
  let c : ℝ := 1 / ((2 ^ A.card : ℕ) : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  unfold polarSCBlockError
  change _ ≤ ∑ t ∈ ts, _
  calc
    _ ≤ c * ∑ u ∈ codeWords A, ∑ y : PolarOutput ℓ m, ∑ t ∈ ts, point u y t := by
      apply mul_le_mul_of_nonneg_left _ hc
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun y _ => hpoint u y
    _ = ∑ t ∈ ts, polarUniformBitError hℓ G p hp₀ hp₁ t := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (PolarOutput ℓ m))) (t := ts)]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      exact polarBitError_average_eq_uniform hℓ G p hp₀ hp₁ A t (Finset.mem_filter.mp ht).2

run_cmd do
  for decl in [``codeWords_card, ``codeWords_average_coord, ``polarBitErrorGiven_eq_of_bit_eq,
      ``polarBitError_average_eq_uniform, ``polarSCBlockError_le_sum_uniformBitError] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
