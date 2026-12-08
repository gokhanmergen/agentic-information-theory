import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Functional
import Mathlib.Analysis.MeanInequalities

/-! Weighted arithmetic--geometric mean and the theta-body pairing bound. -/

open scoped BigOperators
open Set

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem supportWeight_nonneg {W : DMC X Y} {u : Supp W → ℝ}
    (hu : ∀ p, 0 ≤ u p) (x : X) (y : Y) : 0 ≤ supportWeight W u x y := by
  unfold supportWeight
  split
  · exact hu _
  · exact zero_le_one

theorem rpow_rowCost (W : DMC X Y) {w : Supp W → ℝ}
    (hw : ∀ p, 0 < w p) (x : X) :
    (2 : ℝ) ^ (rowCost W w x) =
      ∏ y, (if 0 < W.trans x y then W.trans x y / supportWeight W w x y else 1)
        ^ W.trans x y := by
  unfold rowCost logLikelihood log2
  rw [Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Finset.prod_congr rfl fun y _ => ?_
  by_cases h : 0 < W.trans x y
  · rw [if_pos h, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (div_pos h (supportWeight_pos hw _ _))]
    congr 1
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  · have hz := le_antisymm (le_of_not_gt h) (W.nonneg x y)
    simp [hz]

/-- Every feasible dual objective is bounded by the exponentiated primal cost. -/
theorem sum_rowGeom_le (W : DMC X Y) {u w : Supp W → ℝ}
    (hu : InThetaBody (compatGraph W) u) (hw : InThetaBody (compatGraph W)ᶜ w)
    (hp : ∀ p, 0 < w p) :
    ∑ x, rowGeom W u x ≤ (2 : ℝ) ^ witnessCost W w := by
  classical
  let U := supportWeight W u
  let B := supportWeight W w
  let a (x : X) (y : Y) := if 0 < W.trans x y then U x y * B x y / W.trans x y else 1
  let m (x : X) (y : Y) :=
    if 0 < W.trans x y then supportWeight W (fun p => u p * w p) x y else 0
  have hn (x : X) (y : Y) : 0 ≤ a x y := by
    unfold a
    split_ifs with h
    · exact div_nonneg (mul_nonneg (supportWeight_nonneg (thetaBody_nonneg hu) _ _)
        (supportWeight_pos hp _ _).le) h.le
    · exact zero_le_one
  have hm (x : X) (y : Y) : 0 ≤ m x y := by
    unfold m
    split_ifs with h
    · rw [supportWeight_of_pos _ h]
      exact mul_nonneg (thetaBody_nonneg hu _) (hp _).le
    · exact le_rfl
  have hrow (x : X) : rowGeom W u x ≤ (2 : ℝ) ^ (rowCost W w x) * ∑ y, m x y := by
    have ha := Real.geom_mean_le_arith_mean_weighted Finset.univ (W.trans x) (a x)
      (fun y _ => W.nonneg x y) (W.sum_one x) (fun y _ => hn x y)
    have he (y : Y) : W.trans x y * a x y = m x y := by
      by_cases h : 0 < W.trans x y
      · simp only [a, m, if_pos h, U, B, supportWeight_of_pos _ h, mul_div_cancel₀ _ h.ne']
      · have hz := le_antisymm (le_of_not_gt h) (W.nonneg x y)
        simp [a, m, hz]
    simp_rw [he] at ha
    have hf : rowGeom W u x =
        (2 : ℝ) ^ rowCost W w x * ∏ y, (a x y) ^ W.trans x y := by
      rw [rowGeom, rpow_rowCost W hp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun y _ => ?_
      by_cases h : 0 < W.trans x y
      · rw [if_pos h, ← Real.mul_rpow (div_nonneg h.le (supportWeight_pos hp _ _).le) (hn x y)]
        congr 1
        simp only [a, if_pos h, U, B]
        symm
        calc
          _ = supportWeight W u x y *
              ((W.trans x y / W.trans x y) *
                (supportWeight W w x y / supportWeight W w x y)) := by ring
          _ = _ := by rw [div_self h.ne', div_self (supportWeight_pos hp x y).ne',
            one_mul, mul_one]
      · have hz := le_antisymm (le_of_not_gt h) (W.nonneg x y)
        simp [hz]
    rw [hf]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  calc
    _ ≤ ∑ x, (2 : ℝ) ^ (rowCost W w x) * ∑ y, m x y :=
      Finset.sum_le_sum fun x _ => hrow x
    _ ≤ ∑ x, (2 : ℝ) ^ witnessCost W w * ∑ y, m x y := by
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (rowCost_le_witnessCost W w x))
        (Finset.sum_nonneg fun y _ => hm x y)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      change (2 : ℝ) ^ witnessCost W w *
        (∑ x, ∑ y, if 0 < W.trans x y then supportWeight W (fun p => u p * w p) x y else 0) ≤ _
      rw [sum_support_rows]
      exact mul_le_of_le_one_right (by positivity) (thetaBody_dot_le_one hu hw)

theorem one_le_dual_sup (W : DMC X Y) [Nonempty X] :
    1 ≤ sSup {t | ∃ u : Supp W → ℝ, InThetaBody (compatGraph W) u ∧
      ∑ x, rowGeom W u x = t} := by
  classical
  obtain ⟨w, hw, hp⟩ := exists_positive_witness W
  let x₀ : X := Classical.arbitrary X
  let u (p : Supp W) : ℝ := if p.val.1 = x₀ then 1 else 0
  have hu : InThetaBody (compatGraph W) u :=
    thetaBody_indicator _ fun _ _ had h h' => had.1 (h.trans h'.symm)
  have hx : rowGeom W u x₀ = 1 := by
    unfold rowGeom
    apply Finset.prod_eq_one
    intro y _
    by_cases h : 0 < W.trans x₀ y <;> simp [supportWeight, h, u]
  have hs : 1 ≤ ∑ x, rowGeom W u x := hx ▸ Finset.single_le_sum
    (fun x _ => Finset.prod_nonneg fun y _ =>
      Real.rpow_nonneg (supportWeight_nonneg (thetaBody_nonneg hu) _ _) _) (Finset.mem_univ x₀)
  have hb : BddAbove {t | ∃ u : Supp W → ℝ, InThetaBody (compatGraph W) u ∧
      ∑ x, rowGeom W u x = t} := by
    refine ⟨(2 : ℝ)^witnessCost W w, ?_⟩
    rintro t ⟨z, hz, ht⟩
    exact ht ▸ sum_rowGeom_le W hz hw hp
  exact hs.trans (le_csSup hb ⟨u, hu, rfl⟩)

/-- Weak duality for the channel functional, including zero dual coordinates. -/
theorem thetaCircDual_le_thetaCirc (W : DMC X Y) [Nonempty X] :
    thetaCircDual W ≤ thetaCirc W := by
  obtain ⟨w, hw, hp⟩ := exists_positive_witness W
  refine le_csInf ⟨_, w, hw, hp, rfl⟩ ?_
  rintro t ⟨v, hv, hvp, rfl⟩
  let S : Set ℝ := {t | ∃ u : Supp W → ℝ, InThetaBody (compatGraph W) u ∧
    ∑ x, rowGeom W u x = t}
  have hn : S.Nonempty := by
    by_contra h
    have hz := Set.not_nonempty_iff_eq_empty.mp h
    have h₁ := one_le_dual_sup W
    change 1 ≤ sSup S at h₁
    rw [hz, Real.sSup_empty] at h₁
    norm_num at h₁
  have hs : sSup S ≤ (2 : ℝ)^witnessCost W v := csSup_le hn
    (fun _ ⟨_, hu, ht⟩ => ht ▸ sum_rowGeom_le W hu hv hvp)
  have hp' : 0 < sSup S := zero_lt_one.trans_le (one_le_dual_sup W)
  change Real.log (sSup S) / Real.log 2 ≤ witnessCost W v
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have hm := Real.log_le_log hp' hs
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hm
  simpa [mul_comm] using hm

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
