import Mathlib.Topology.Sion
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

open Set

namespace InfoTheory.Solutions.MacWithFeedbackSupport

/-- A weighted upper bound combining the sum of the private constraints and the joint constraint. -/
def weightedInformation (w : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - w) * p.1 + w * p.2

/-- The common supporting weight for all horizons, once their downward-closed information
pairs have been assembled into a nonempty compact convex set. -/
theorem exists_supporting_weight {T : Set (ℝ × ℝ)} (hne : T.Nonempty)
    (hc : IsCompact T) (hconv : Convex ℝ T) :
    ∃ w ∈ Icc (0 : ℝ) 1, ∃ p ∈ T,
      weightedInformation w p = min p.1 p.2 ∧
      ∀ q ∈ T, weightedInformation w q ≤ min p.1 p.2 := by
  have hxc : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc 0 1
  have hxn : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_refl _, zero_le_one⟩
  have hy₁ (q : ℝ × ℝ) (_ : q ∈ T) :
      LowerSemicontinuousOn (fun w => weightedInformation w q) (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.lowerSemicontinuousOn
    unfold weightedInformation
    fun_prop
  have hy₂ (q : ℝ × ℝ) (_ : q ∈ T) :
      QuasiconvexOn ℝ (Icc (0 : ℝ) 1) (fun w => weightedInformation w q) := by
    apply ConvexOn.quasiconvexOn
    refine ⟨hxc, ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [weightedInformation, smul_eq_mul]
    apply le_of_eq
    linear_combination -q.1 * hab
  have hx₁ (w : ℝ) (_ : w ∈ Icc (0 : ℝ) 1) :
      UpperSemicontinuousOn (weightedInformation w) T := by
    apply ContinuousOn.upperSemicontinuousOn
    unfold weightedInformation
    fun_prop
  have hx₂ (w : ℝ) (_ : w ∈ Icc (0 : ℝ) 1) :
      QuasiconcaveOn ℝ T (weightedInformation w) := by
    apply ConcaveOn.quasiconcaveOn
    refine ⟨hconv, ?_⟩
    intro x _ y _ a b _ _ _
    simp only [weightedInformation, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    exact ge_of_eq (by ring)
  obtain ⟨w, hw, p, hp, hs⟩ :=
    Sion.exists_isSaddlePointOn hxn hxc isCompact_Icc hy₁ hy₂ hconv hne hc hx₁ hx₂
  have hwp : weightedInformation w p = min p.1 p.2 := by
    apply le_antisymm
    · have hleft := hs 0 (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_refl _, zero_le_one⟩) p hp
      have hright := hs 1 (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_refl _⟩) p hp
      exact le_min
        (hleft.trans_eq (by simp [weightedInformation]))
        (hright.trans_eq (by simp [weightedInformation]))
    · have h0 := mul_le_mul_of_nonneg_left (min_le_left p.1 p.2) (sub_nonneg.mpr hw.2)
      have h1 := mul_le_mul_of_nonneg_left (min_le_right p.1 p.2) hw.1
      unfold weightedInformation
      linarith only [h0, h1]
  exact ⟨w, hw, p, hp, hwp, fun q hq => (hs w hw q hq).trans_eq hwp⟩

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.exists_supporting_weight
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
