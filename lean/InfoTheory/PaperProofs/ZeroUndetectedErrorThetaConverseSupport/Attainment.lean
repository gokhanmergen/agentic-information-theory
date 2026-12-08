import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Geometry
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.WeakDuality
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Attainment via continuous geometric means on the closed theta bodies. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem continuous_rowGeom (W : DMC X Y) (x : X) : Continuous (fun u => rowGeom W u x) := by
  unfold rowGeom
  apply continuous_finsetProd
  intro y _
  have hc : Continuous (fun w : Supp W → ℝ => supportWeight W w x y) := by
    by_cases h : 0 < W.trans x y
    · simpa only [supportWeight, dif_pos h] using (continuous_apply (⟨(x, y), h⟩ : Supp W))
    · simp only [supportWeight, dif_neg h]
      exact continuous_const
  exact (Real.continuous_rpow_const (W.nonneg x y)).comp hc

theorem rowGeom_pos (W : DMC X Y) {w : Supp W → ℝ} (hw : ∀ p, 0 < w p) (x : X) :
    0 < rowGeom W w x :=
  Finset.prod_pos fun y _ => Real.rpow_pos_of_pos (supportWeight_pos hw _ _) _

/-- The geometric-mean dual maximum is attained on the closed theta body. -/
theorem thetaCircDual_attained (W : DMC X Y) [Nonempty X] :
    ∃ u : Supp W → ℝ, InThetaBody (compatGraph W) u ∧
      (∀ v, InThetaBody (compatGraph W) v → ∑ x, rowGeom W v x ≤ ∑ x, rowGeom W u x) ∧
      thetaCircDual W = log2 (∑ x, rowGeom W u x) := by
  classical
  let S := {u | InThetaBody (compatGraph W) u}
  obtain ⟨u, hu, hm⟩ := (thetaBody_isCompact (compatGraph W)).exists_isMaxOn
    (show S.Nonempty from ⟨_, thetaBody_indicator (fun _ => False) (by simp)⟩)
    (continuous_finsetSum _ (fun x _ => continuous_rowGeom W x)).continuousOn
  have hg (v : Supp W → ℝ) (hv : v ∈ S) : ∑ x, rowGeom W v x ≤ ∑ x, rowGeom W u x :=
    hm hv
  refine ⟨u, hu, hg, ?_⟩
  unfold thetaCircDual
  congr 1
  apply IsGreatest.csSup_eq
  exact ⟨⟨u, hu, rfl⟩, fun _ ⟨v, hv, he⟩ => he ▸ hg v hv⟩

private noncomputable def rowScale (W : DMC X Y) (x : X) : ℝ :=
  rowGeom W (fun p => W.trans p.val.1 p.val.2) x

private theorem rowScale_pos (W : DMC X Y) (x : X) : 0 < rowScale W x :=
  rowGeom_pos W (fun p => p.property) x

private noncomputable def score (W : DMC X Y) [Nonempty X] (w : Supp W → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun x => rowGeom W w x / rowScale W x)

private theorem score_le_row (W : DMC X Y) [Nonempty X] (w : Supp W → ℝ) (x : X) :
    score W w ≤ rowGeom W w x / rowScale W x := Finset.inf'_le (fun x => rowGeom W w x / rowScale W x) (Finset.mem_univ x)

private theorem rowGeom_mul_rpow_cost (W : DMC X Y) {w : Supp W → ℝ}
    (hw : ∀ p, 0 < w p) (x : X) :
    rowGeom W w x * (2 : ℝ)^rowCost W w x = rowScale W x := by
  classical
  rw [rpow_rowCost W hw]
  unfold rowGeom rowScale
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun y _ => ?_
  by_cases h : 0 < W.trans x y
  · rw [if_pos h, ← Real.mul_rpow (supportWeight_pos hw _ _).le
      (div_nonneg h.le (supportWeight_pos hw _ _).le), mul_div_cancel₀ _ (supportWeight_pos hw _ _).ne',
      supportWeight_of_pos _ h]
  · have hz := le_antisymm (le_of_not_gt h) (W.nonneg x y)
    simp [hz]

private theorem row_ratio_eq (W : DMC X Y) {w : Supp W → ℝ} (hw : ∀ p, 0 < w p) (x : X) :
    rowGeom W w x / rowScale W x = (2 : ℝ)^(-rowCost W w x) := by
  rw [← rowGeom_mul_rpow_cost W hw, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [(rowGeom_pos W hw x).ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne']

/-- The infimum in the primal problem is achieved by a strictly positive weight. -/
theorem thetaCirc_attained (W : DMC X Y) [Nonempty X] :
    ∃ w : Supp W → ℝ, InThetaBody (compatGraph W)ᶜ w ∧ (∀ p, 0 < w p) ∧
      witnessCost W w = thetaCirc W := by
  classical
  obtain ⟨z, hz, hzp⟩ := exists_positive_witness W
  have hc : Continuous (score W) := by
    unfold score
    exact Continuous.finset_inf'_apply _ (fun x _ => (continuous_rowGeom W x).div_const _)
  have hscore (v : Supp W → ℝ) (hv : ∀ p, 0 < v p) :
      score W v = (2 : ℝ)^(-witnessCost W v) := by
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (rowCost W v)
    have hmax : witnessCost W v = rowCost W v x := by
      apply IsGreatest.csSup_eq
      exact ⟨⟨x, rfl⟩, fun _ ⟨y, hy⟩ => hy ▸ (hx ▸ Finset.le_sup' (rowCost W v) (Finset.mem_univ y))⟩
    apply le_antisymm
    · exact (score_le_row W v x).trans_eq (by rw [row_ratio_eq W hv, hmax])
    · apply Finset.le_inf'
      intro y _
      rw [row_ratio_eq W hv]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (rowCost_le_witnessCost W v y))
  obtain ⟨w, hw, hmax⟩ := (thetaBody_isCompact (compatGraph W)ᶜ).exists_isMaxOn
    ⟨z, hz⟩ hc.continuousOn
  have hwscore : 0 < score W w := by
    have hh : score W z ≤ score W w := hmax hz
    rw [hscore z hzp] at hh
    exact (Real.rpow_pos_of_pos (by norm_num) _).trans_le hh
  have hwp (p : Supp W) : 0 < w p := by
    by_contra! hh
    have hz := le_antisymm hh (thetaBody_nonneg hw p)
    have hzero : rowGeom W w p.val.1 = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ p.val.2)
      rw [supportWeight_of_pos _ p.property, hz, Real.zero_rpow p.property.ne']
    have he := score_le_row W w p.val.1
    rw [hzero, zero_div] at he
    exact hwscore.not_ge he
  refine ⟨w, hw, hwp, le_antisymm ?_ (thetaCirc_le_witnessCost W hw hwp)⟩
  refine le_csInf ⟨_, z, hz, hzp, rfl⟩ ?_
  rintro _ ⟨v, hv, hvp, rfl⟩
  have hh : score W v ≤ score W w := hmax hv
  rw [hscore v hvp, hscore w hwp] at hh
  exact neg_le_neg_iff.mp ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hh)

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
