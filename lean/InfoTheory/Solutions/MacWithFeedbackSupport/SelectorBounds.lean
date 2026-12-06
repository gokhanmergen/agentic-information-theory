import InfoTheory.Solutions.MacWithFeedbackSupport.RectangleBounds

open Set

namespace InfoTheory.Solutions.MacWithFeedbackSupport

noncomputable def privateTerm (p q : ℝ) : ℝ :=
  (1 - q) * (binaryEntropy (p / 2) - p) +
    q * (binaryEntropy ((1 - p) / 2) - (1 - p))

/-- The weighted integrand evaluated in the random-selector certificate. `d` weights
the equal-input probability, `h` the entropy genie, and `w₁,w₂` the private terms. -/
noncomputable def selectorObjective (d h w₁ w₂ a b : ℝ) : ℝ :=
  d * (1 - a - b + 2 * a * b) + h * binaryEntropy a +
    w₁ * privateTerm a b + w₂ * privateTerm b a

/-- A certified affine upper bound on the binary entropy. -/
structure EntropyUpper where
  u : ℝ
  v : ℝ
  bound : ∀ x ∈ Icc (0 : ℝ) 1, binaryEntropy x ≤ x * u + (1 - x) * v

def EntropyUpper.eval (line : EntropyUpper) (x : ℝ) : ℝ :=
  x * line.u + (1 - x) * line.v

def EntropyUpper.of_log_bounds {p u v : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hu : -log2 p ≤ u) (hv : -log2 (1 - p) ≤ v) :
    EntropyUpper :=
  ⟨u, v, fun _ hx => entropy_le_cross hx hp hu hv⟩

/-- Five affine majorants, at the entropy arguments of the selector integrand. -/
structure SelectorUpper where
  firstEntropy : EntropyUpper
  firstDirect : EntropyUpper
  firstComplement : EntropyUpper
  secondDirect : EntropyUpper
  secondComplement : EntropyUpper

noncomputable def SelectorUpper.eval (p : SelectorUpper) (d h w₁ w₂ a b : ℝ) : ℝ :=
  d * (1 - a - b + 2 * a * b) + h * p.firstEntropy.eval a +
    w₁ * ((1 - b) * (p.firstDirect.eval (a / 2) - a) +
      b * (p.firstComplement.eval ((1 - a) / 2) - (1 - a))) +
    w₂ * ((1 - a) * (p.secondDirect.eval (b / 2) - b) +
      a * (p.secondComplement.eval ((1 - b) / 2) - (1 - b)))

private theorem privateTerm_le (L R : EntropyUpper) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    privateTerm a b ≤ (1 - b) * (L.eval (a / 2) - a) +
      b * (R.eval ((1 - a) / 2) - (1 - a)) := by
  have hl := L.bound (a / 2) ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hr := R.bound ((1 - a) / 2) ⟨by linarith [ha.2], by linarith [ha.1]⟩
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hl _) (sub_nonneg.mpr hb.2))
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hr _) hb.1)

theorem SelectorUpper.sound (p : SelectorUpper) {d h w₁ w₂ a b : ℝ}
    (hh : 0 ≤ h) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    selectorObjective d h w₁ w₂ a b ≤ p.eval d h w₁ w₂ a b := by
  exact add_le_add (add_le_add
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (p.firstEntropy.bound a ha) hh))
    (mul_le_mul_of_nonneg_left (privateTerm_le p.firstDirect p.firstComplement ha hb) hw₁))
    (mul_le_mul_of_nonneg_left (privateTerm_le p.secondDirect p.secondComplement hb ha) hw₂)

private theorem SelectorUpper.eval_bilinear (p : SelectorUpper) (d h w₁ w₂ a b : ℝ) :
    p.eval d h w₁ w₂ a b =
      (p.eval d h w₁ w₂ 1 1 - p.eval d h w₁ w₂ 1 0 - p.eval d h w₁ w₂ 0 1 +
        p.eval d h w₁ w₂ 0 0) * a * b +
      (p.eval d h w₁ w₂ 1 0 - p.eval d h w₁ w₂ 0 0) * a +
      (p.eval d h w₁ w₂ 0 1 - p.eval d h w₁ w₂ 0 0) * b + p.eval d h w₁ w₂ 0 0 := by
  unfold SelectorUpper.eval EntropyUpper.eval
  ring

theorem SelectorUpper.lt_of_corners (p : SelectorUpper)
    {d h w₁ w₂ a b al ah bl bh bound : ℝ}
    (hh : 0 ≤ h) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (ha' : a ∈ Icc al ah) (hb' : b ∈ Icc bl bh)
    (hll : p.eval d h w₁ w₂ al bl < bound)
    (hlh : p.eval d h w₁ w₂ al bh < bound)
    (hhl : p.eval d h w₁ w₂ ah bl < bound)
    (hhh : p.eval d h w₁ w₂ ah bh < bound) :
    selectorObjective d h w₁ w₂ a b < bound := by
  apply (p.sound hh hw₁ hw₂ ha hb).trans_lt
  rw [p.eval_bilinear] at hll hlh hhl hhh ⊢
  exact bilinear_lt_of_corners ha' hb' hll hlh hhl hhh

/-- A strict pointwise upper bound restricted to a rectangle. -/
def SelectorRectangle (d h w₁ w₂ bound al ah bl bh : ℝ) : Prop :=
  ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ∈ Icc al ah → b ∈ Icc bl bh →
    selectorObjective d h w₁ w₂ a b < bound

theorem SelectorRectangle.split_first {d h w₁ w₂ bound al am ah bl bh : ℝ}
    (left : SelectorRectangle d h w₁ w₂ bound al am bl bh)
    (right : SelectorRectangle d h w₁ w₂ bound am ah bl bh) :
    SelectorRectangle d h w₁ w₂ bound al ah bl bh := by
  intro a b ha hb ha' hb'
  rcases le_total a am with ham | hma
  · exact left a b ha hb ⟨ha'.1, ham⟩ hb'
  · exact right a b ha hb ⟨hma, ha'.2⟩ hb'

theorem SelectorRectangle.split_second {d h w₁ w₂ bound al ah bl bm bh : ℝ}
    (left : SelectorRectangle d h w₁ w₂ bound al ah bl bm)
    (right : SelectorRectangle d h w₁ w₂ bound al ah bm bh) :
    SelectorRectangle d h w₁ w₂ bound al ah bl bh := by
  intro a b ha hb ha' hb'
  rcases le_total b bm with hbm | hmb
  · exact left a b ha hb ha' ⟨hb'.1, hbm⟩
  · exact right a b ha hb ha' ⟨hmb, hb'.2⟩

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.SelectorUpper.lt_of_corners,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.SelectorRectangle.split_first,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.SelectorRectangle.split_second] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
