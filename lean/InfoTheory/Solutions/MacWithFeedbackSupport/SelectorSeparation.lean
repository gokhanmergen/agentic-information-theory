import InfoTheory.Solutions.MacWithFeedbackSupport.SelectorBoxes
import InfoTheory.Solutions.MacWithFeedbackSupport.SelectorWitnessArithmetic

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open Set

/-- One witness and two rectangle covers for the endpoints of a weight interval. -/
structure SelectorSeparationPiece where
  left : ℕ
  right : ℕ
  witness : SelectorWitness
  leftCover : RectangleTree
  rightCover : RectangleTree

namespace SelectorSeparationPiece

set_option maxRecDepth 2048

private def separationMargin : ℤ := 549755814

private theorem separationMargin_le : (1 / 2000 : ℝ) ≤ (separationMargin : ℝ) / dyadicScale := by
  norm_num [separationMargin, dyadicScale]

private def bound (s : SelectorSeparationPiece) (w : ℕ) : ℤ :=
  (s.witness.score w).lower - separationMargin

def check (s : SelectorSeparationPiece) : Bool :=
  decide s.witness.Valid &&
    decide (s.left ≤ s.right ∧ s.right ≤ 100) &&
    s.leftCover.check s.left (s.bound s.left) BiasBox.unit &&
    s.rightCover.check s.right (s.bound s.right) BiasBox.unit

private theorem endpoint_sound (s : SelectorSeparationPiece) (hs : s.witness.Valid)
    {w : ℕ} (hw : w ≤ 100) (tree : RectangleTree)
    (ht : tree.check w (s.bound w) BiasBox.unit = true)
    {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    selectorObjective ((w : ℝ) / 100) 0 (1 - (w : ℝ) / 100) (1 - (w : ℝ) / 100) a b +
      1 / 2000 < weightedInformation ((w : ℝ) / 100) (s.witness.scorePair hs) := by
  have h := RectangleTree.sound hw (s.bound w) tree BiasBox.unit ht
  have hbox : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      selectorObjective ((w : ℝ) / 100) 0 (1 - (w : ℝ) / 100) (1 - (w : ℝ) / 100) a b <
        (s.bound w : ℝ) / dyadicScale := by
    intro a ha b hb
    apply h a b ha hb
    · simpa [BiasBox.unit, biasGrid] using ha
    · simpa [BiasBox.unit, biasGrid] using hb
  have hscore := DyadicInterval.lower_sound (s.witness.score_sound hs hw)
  have hfirst := hbox a ha b hb
  unfold bound at hfirst
  push_cast at hfirst
  rw [sub_div] at hfirst
  have linear {f low margin required score : ℝ} (h₁ : f < low - margin)
      (h₂ : low ≤ score) (h₃ : required ≤ margin) : f + required < score := by
    linarith only [h₁, h₂, h₃]
  exact linear hfirst hscore separationMargin_le

private theorem affine_gap_pos {l r w : ℝ} {p : ℝ × ℝ} {a b : ℝ}
    (hw : w ∈ Icc l r)
    (hl : selectorObjective l 0 (1 - l) (1 - l) a b + 1 / 2000 < weightedInformation l p)
    (hr : selectorObjective r 0 (1 - r) (1 - r) a b + 1 / 2000 < weightedInformation r p) :
    selectorObjective w 0 (1 - w) (1 - w) a b + 1 / 2000 < weightedInformation w p := by
  let f (x : ℝ) := weightedInformation x p -
      (selectorObjective x 0 (1 - x) (1 - x) a b + 1 / 2000)
  have hform (x : ℝ) : f x = x * (f 1 - f 0) + f 0 := by
    unfold f weightedInformation selectorObjective
    ring
  have hlim : 0 < f w := by
    by_cases h : 0 ≤ f 1 - f 0
    · have hle := mul_le_mul_of_nonneg_right hw.1 h
      have hl' : 0 < f l := sub_pos.mpr hl
      rw [hform] at hl' ⊢
      linarith only [hl', hle]
    · have hle := mul_le_mul_of_nonpos_right hw.2 (le_of_not_ge h)
      have hr' : 0 < f r := sub_pos.mpr hr
      rw [hform] at hr' ⊢
      linarith only [hr', hle]
  exact sub_pos.mp hlim

/-- The endpoint rectangle checks imply strict support separation throughout the interval. -/
theorem sound (s : SelectorSeparationPiece) (h : s.check = true)
    (w : ℝ) (hw : w ∈ Icc ((s.left : ℝ) / 100) ((s.right : ℝ) / 100)) :
    ∃ q : SelectorWitness, ∃ hq : q.Valid,
      ∀ a b, a ∈ Icc 0 1 → b ∈ Icc 0 1 →
        selectorObjective w 0 (1 - w) (1 - w) a b + 1 / 2000 <
          weightedInformation w (q.scorePair hq) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hs, hlo, hhi⟩, hl⟩, hr⟩
  refine ⟨s.witness, hs, fun a b ha hb => affine_gap_pos (p := s.witness.scorePair hs) hw ?_ ?_⟩
  · exact s.endpoint_sound hs (hlo.trans hhi) s.leftCover hl ha hb
  · exact s.endpoint_sound hs hhi s.rightCover hr ha hb

end SelectorSeparationPiece
end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.SelectorSeparationPiece.sound
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
