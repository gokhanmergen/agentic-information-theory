import InfoTheory.Solutions.MacWithFeedbackSupport.DyadicLog
import InfoTheory.Solutions.MacWithFeedbackSupport.SelectorBounds

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open Set

/-- The grid for input biases and bisection midpoints. -/
def biasGrid : ℕ := 4096

structure BiasBox where
  aLo : ℕ
  aHi : ℕ
  bLo : ℕ
  bHi : ℕ

namespace BiasBox

def aMid (box : BiasBox) : ℕ := (box.aLo + box.aHi) / 2
def bMid (box : BiasBox) : ℕ := (box.bLo + box.bHi) / 2

def left (box : BiasBox) : BiasBox := { box with aHi := box.aMid }
def right (box : BiasBox) : BiasBox := { box with aLo := box.aMid }
def bottom (box : BiasBox) : BiasBox := { box with bHi := box.bMid }
def top (box : BiasBox) : BiasBox := { box with bLo := box.bMid }

def unit : BiasBox := ⟨0, biasGrid, 0, biasGrid⟩

end BiasBox

/-- One binary-entropy tangent, encoded by upper bounds on the two negative logarithms. -/
private def crossCoefficients (center : ℕ) : ℤ × ℤ :=
  let den := 2 * biasGrid
  (-(scaledLog2Bounds center den).1, -(scaledLog2Bounds (den - center) den).1)

private noncomputable def crossUpper (center : ℕ) (h0 : 0 < center) (h1 : center < 2 * biasGrid) :
    EntropyUpper := by
  let den := 2 * biasGrid
  let q : ℝ := (center : ℝ) / den
  let coeff := crossCoefficients center
  have hD : (0 : ℝ) < den := by norm_num [den, biasGrid]
  have hS : (0 : ℝ) < dyadicScale := by exact_mod_cast dyadicScale_pos
  have q_bounds : q ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast h0) hD, (div_lt_one hD).2 (by exact_mod_cast h1)⟩
  refine EntropyUpper.of_log_bounds (p := q) (u := (coeff.1 : ℝ) / dyadicScale)
    (v := (coeff.2 : ℝ) / dyadicScale) q_bounds ?_ ?_
  · apply (le_div_iff₀ hS).2
    change -log2 ((center : ℝ) / den) * dyadicScale ≤ ((-(scaledLog2Bounds center den).1 : ℤ) : ℝ)
    push_cast
    linarith only [(scaledLog2Bounds_sound h0 h1.le).1]
  · have heq : 1 - q = ((den - center : ℕ) : ℝ) / den := by
      rw [Nat.cast_sub h1.le]
      dsimp [q]
      field_simp
      rfl
    apply (le_div_iff₀ hS).2
    rw [heq]
    change -log2 (((den - center : ℕ) : ℝ) / den) * dyadicScale ≤
      ((-(scaledLog2Bounds (den - center) den).1 : ℤ) : ℝ)
    push_cast
    linarith only [(scaledLog2Bounds_sound (Nat.sub_pos_of_lt h1)
      (Nat.sub_le den center)).1]

private def tangentNumerator (center : ℕ) (n : ℤ) : ℤ :=
  let c := crossCoefficients center
  n * c.1 + (2 * (biasGrid : ℤ) - n) * c.2 - 2 * n * dyadicScale

/-- Numerator of the rational bilinear upper bound at a corner. The denominator
is `100 * 2 * biasGrid² * dyadicScale`. The weight is a multiple of `1/100`. -/
def cornerNumerator (box : BiasBox) (weight a b : ℕ) : ℤ :=
  let G : ℤ := biasGrid
  let x : ℤ := a
  let y : ℤ := b
  let a₀ := tangentNumerator box.aMid x
  let a₁ := tangentNumerator (biasGrid - box.aMid) (G - x)
  let b₀ := tangentNumerator box.bMid y
  let b₁ := tangentNumerator (biasGrid - box.bMid) (G - y)
  let equal := G * G - G * x - G * y + 2 * x * y
  (weight : ℤ) * (2 * dyadicScale * equal) +
    (100 - (weight : ℤ)) * ((G - y) * a₀ + y * a₁ + (G - x) * b₀ + x * b₁)

def cornerFactor : ℤ := 200 * (biasGrid : ℤ) ^ 2

private noncomputable def boxUpper (box : BiasBox)
    (ha : 0 < box.aMid ∧ box.aMid < biasGrid)
    (hb : 0 < box.bMid ∧ box.bMid < biasGrid) : SelectorUpper where
  firstEntropy := crossUpper biasGrid (by decide) (by decide)
  firstDirect := crossUpper box.aMid ha.1 (by omega)
  firstComplement := crossUpper (biasGrid - box.aMid) (by omega) (by omega)
  secondDirect := crossUpper box.bMid hb.1 (by omega)
  secondComplement := crossUpper (biasGrid - box.bMid) (by omega) (by omega)

private theorem cornerNumerator_spec (box : BiasBox) (weight a b : ℕ)
    (ha : 0 < box.aMid ∧ box.aMid < biasGrid)
    (hb : 0 < box.bMid ∧ box.bMid < biasGrid) :
    (cornerNumerator box weight a b : ℝ) =
      ((cornerFactor : ℝ) * dyadicScale) *
        (boxUpper box ha hb).eval ((weight : ℝ) / 100) 0 (1 - (weight : ℝ) / 100)
          (1 - (weight : ℝ) / 100) ((a : ℝ) / biasGrid) ((b : ℝ) / biasGrid) := by
  unfold cornerNumerator cornerFactor boxUpper SelectorUpper.eval EntropyUpper.eval
    tangentNumerator crossUpper EntropyUpper.of_log_bounds
  simp only
  push_cast
  norm_num [biasGrid, dyadicScale] <;> ring

/-- The only covering operations are midpoint cuts, so a certificate stores the tree
shape and computes its boxes from the unit square. -/
inductive RectangleTree
  | leaf
  | cutFirst (left right : RectangleTree)
  | cutSecond (bottom top : RectangleTree)

namespace RectangleTree

def check (weight : ℕ) (bound : ℤ) (box : BiasBox) : RectangleTree → Bool
  | .leaf =>
      decide (0 < box.aMid ∧ box.aMid < biasGrid ∧ 0 < box.bMid ∧ box.bMid < biasGrid) &&
        decide (cornerNumerator box weight box.aLo box.bLo < bound * cornerFactor) &&
        decide (cornerNumerator box weight box.aLo box.bHi < bound * cornerFactor) &&
        decide (cornerNumerator box weight box.aHi box.bLo < bound * cornerFactor) &&
        decide (cornerNumerator box weight box.aHi box.bHi < bound * cornerFactor)
  | .cutFirst l r => check weight bound box.left l && check weight bound box.right r
  | .cutSecond l r => check weight bound box.bottom l && check weight bound box.top r

private theorem leaf_sound {w : ℕ} (hw : w ≤ 100) (bound : ℤ) (box : BiasBox)
    (h : check w bound box .leaf = true) :
    SelectorRectangle ((w : ℝ) / 100) 0 (1 - (w : ℝ) / 100) (1 - (w : ℝ) / 100)
      ((bound : ℝ) / dyadicScale)
      ((box.aLo : ℝ) / biasGrid) ((box.aHi : ℝ) / biasGrid)
      ((box.bLo : ℝ) / biasGrid) ((box.bHi : ℝ) / biasGrid) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hm, h₁⟩, h₂⟩, h₃⟩, h₄⟩
  let P := boxUpper box ⟨hm.1, hm.2.1⟩ ⟨hm.2.2.1, hm.2.2.2⟩
  have hh : (0 : ℝ) ≤ 1 - (w : ℝ) / 100 := by
    have hw' : (w : ℝ) ≤ 100 := by exact_mod_cast hw
    linarith
  have hs : (0 : ℝ) < dyadicScale := by exact_mod_cast dyadicScale_pos
  have hc : (0 : ℝ) < cornerFactor := by norm_num [cornerFactor, biasGrid]
  have hcorner {a b : ℕ}
      (he : cornerNumerator box w a b < bound * cornerFactor) :
      P.eval ((w : ℝ) / 100) 0 (1 - (w : ℝ) / 100) (1 - (w : ℝ) / 100)
        ((a : ℝ) / biasGrid) ((b : ℝ) / biasGrid) < (bound : ℝ) / dyadicScale := by
    have he' : (cornerNumerator box w a b : ℝ) < (bound : ℝ) * cornerFactor := by
      exact_mod_cast he
    rw [cornerNumerator_spec box w a b ⟨hm.1, hm.2.1⟩ ⟨hm.2.2.1, hm.2.2.2⟩] at he'
    apply (lt_div_iff₀ hs).2
    apply (mul_lt_mul_iff_right₀ hc).1
    convert he' using 1 <;> ring
  intro a b ha hb ha' hb'
  exact P.lt_of_corners le_rfl hh hh ha hb ha' hb'
    (hcorner h₁) (hcorner h₂) (hcorner h₃) (hcorner h₄)

/-- A passing tree bounds the selector integrand everywhere in its rectangle. -/
theorem sound {w : ℕ} (hw : w ≤ 100) (bound : ℤ) (tree : RectangleTree)
    (box : BiasBox) (h : check w bound box tree = true) :
    SelectorRectangle ((w : ℝ) / 100) 0 (1 - (w : ℝ) / 100) (1 - (w : ℝ) / 100)
      ((bound : ℝ) / dyadicScale)
      ((box.aLo : ℝ) / biasGrid) ((box.aHi : ℝ) / biasGrid)
      ((box.bLo : ℝ) / biasGrid) ((box.bHi : ℝ) / biasGrid) := by
  induction tree generalizing box with
  | leaf => exact leaf_sound hw bound box h
  | cutFirst l r ihl ihr =>
      simp only [check, Bool.and_eq_true] at h
      exact SelectorRectangle.split_first (ihl box.left h.1) (ihr box.right h.2)
  | cutSecond l r ihl ihr =>
      simp only [check, Bool.and_eq_true] at h
      exact SelectorRectangle.split_second (ihl box.bottom h.1) (ihr box.top h.2)

end RectangleTree
end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.RectangleTree.sound
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
