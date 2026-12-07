import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Merging

/-!
# Lower loss from columns with one zero

When a cell of equal-weight rows has a column with one zero and all
other entries bounded below, that column gives an explicit contribution.
-/

open scoped BigOperators
open Set

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

private theorem per_deficit_antitone :
    AntitoneOn (fun x : ℝ => (x + 1) * Real.log (1 + 1 / x)) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y : ℝ => (y + 1) * Real.log (1 + 1 / y))
        (Real.log (1 + 1 / x) - 1 / x) x := by
    have ha : HasDerivAt (fun y : ℝ => 1 + 1 / y) (-1 / x ^ 2) x := by
      have h := ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx.ne').const_add 1
      convert h using 1 <;> simp
    have hb := (Real.hasDerivAt_log (show 1 + 1 / x ≠ 0 by positivity)).comp x ha
    have hh := ((hasDerivAt_id x).add_const 1).mul hb
    convert hh using 1
    · rfl
    · simp only [Function.comp_apply, id_eq]
      field_simp [hx.ne']
      ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hx' : 0 < x := interior_subset hx
  rw [(hd x hx').deriv]
  have h := Real.log_le_sub_one_of_pos (show 0 < (1 : ℝ) + 1 / x by positivity)
  linarith

/-- A cell using fewer merges has at least as much loss per merge as the
coefficient for the total deficit. -/
theorem cConst_per_deficit_ge {u r : ℕ} (hu : 1 ≤ u) (hur : u ≤ r) :
    cConst r / (r : ℝ) ≤ cConst u / (u : ℝ) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h := per_deficit_antitone (show (u : ℝ) ∈ Ioi 0 from hu')
    (show (r : ℝ) ∈ Ioi 0 from hr') (by exact_mod_cast hur)
  unfold cConst
  push_cast
  rwa [mul_assoc, mul_div_cancel_left₀ _ hr'.ne', mul_assoc, mul_div_cancel_left₀ _ hu'.ne']

/-- Column-loss contribution in a cell with exactly one displayed zero. -/
theorem single_zero_column_loss {k : ℕ} (hk : 2 ≤ k)
    (X : Fin k → ℝ) (j : Fin k) {w : ℝ} (hw : 0 ≤ w)
    (hX : ∀ i, 0 ≤ X i) (hj : X j = 0) (hrest : ∀ i ≠ j, w ≤ X i) :
    ((k : ℝ) - 1) * w * Real.log ((k : ℝ) / ((k : ℝ) - 1)) ≤
      (∑ i, X i * Real.log (X i)) -
        (∑ i, X i) * Real.log ((∑ i, X i) / (k : ℝ)) := by
  classical
  let W (i : Fin k) : ℝ := if i = j then 0 else 1
  let A := ∑ i, X i
  let m := (k : ℝ) - 1
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hp : (0 : ℝ) < k := zero_lt_one.trans hk'
  have hm : 0 < m := sub_pos.mpr hk'
  have hW (i : Fin k) : 0 ≤ W i := by unfold W; split <;> norm_num
  have hsumW : ∑ i, W i = m := by
    have he : ∀ i, W i = 1 - (if i = j then (1 : ℝ) else 0) := by
      intro i
      unfold W
      split <;> simp_all
    simp [he, m, Finset.sum_sub_distrib]
  have hWX (f : ℝ → ℝ) (hf₀ : f 0 = 0) : ∑ i, W i * f (X i) = ∑ i, f (X i) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i = j
    · simp [W, h, hj, hf₀]
    · simp [W, h]
  have hWX_id : ∑ i, W i * X i = ∑ i, X i := hWX id rfl
  have hbound : m * w ≤ A := by
    rw [← hsumW, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : i = j
    · simpa [W, h] using hX i
    · simpa [W, h] using hrest i h
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => hX i
  have hlog : 0 ≤ Real.log ((k : ℝ) / m) :=
    Real.log_nonneg ((le_div_iff₀ hm).mpr (by dsimp [m]; linarith))
  change m * w * Real.log ((k : ℝ) / m) ≤
    (∑ i, X i * Real.log (X i)) - A * Real.log (A / (k : ℝ))
  rcases eq_or_lt_of_le hA with hA0 | hA0
  · have hx0 i : X i = 0 := le_antisymm ((Finset.single_le_sum
      (fun l (_ : l ∈ Finset.univ) => hX l) (Finset.mem_univ i)).trans hA0.symm.le) (hX i)
    simp only [hx0, zero_mul, Finset.sum_const_zero, hA0.symm, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (hbound.trans hA0.symm.le) hlog
  · let μ := A / m
    have hμ : 0 < μ := div_pos hA0 hm
    have hmean : ∑ i, W i * X i = m * μ := by
      rw [hWX_id]
      change A = m * (A / m)
      field_simp
    have hcen := weighted_kl_centroid W X hX hμ.le hμ hsumW hmean
    have hdiag : klKernel μ μ = 0 := by simp [klKernel, div_self hμ.ne']
    have hgap : 0 ≤ entropyMergeGap W X m μ := by
      rw [← hcen, hdiag, mul_zero, sub_zero]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hW i) (klKernel_nonnegative (hX i) hμ)
    unfold entropyMergeGap at hgap
    rw [hWX (fun x => x * Real.log x) (by simp), ← mul_assoc, ← hmean] at hgap
    change 0 ≤ (∑ i, X i * Real.log (X i)) -
      (∑ i, W i * X i) * Real.log μ at hgap
    rw [hWX_id] at hgap
    have hmarg : Real.log μ - Real.log (A / (k : ℝ)) = Real.log ((k : ℝ) / m) := by
      dsimp [μ]
      rw [Real.log_div hA0.ne' hm.ne', Real.log_div hA0.ne' hp.ne',
        Real.log_div hp.ne' hm.ne']
      ring
    have hmono := mul_le_mul_of_nonneg_right hbound hlog
    nlinarith only [hgap, hmono, congrArg (fun z => A * z) hmarg]

/-- The union of the extra rows' disjoint zero sets, paired with the regular
rows' singleton zero sets, gives at least one uniquely zero column per row. -/
theorem one_zero_columns_ge {ι : Type*} [DecidableEq ι] (R E : Finset ι)
    {r j : ℕ} (hE : E.card = (2 * r + 1) * j) (hs : R.card + j ≤ r + 1) :
    R.card + j ≤ ((R \ E) ∪ (E \ R)).card := by
  by_cases hj : j = 0
  · have hE₀ : E = ∅ := Finset.card_eq_zero.mp (by simp [hE, hj])
    simp [hE₀, hj]
  have hj' : 1 ≤ j := by omega
  have hR : R.card ≤ r := by omega
  have hi : (R ∩ E).card ≤ r := (Finset.card_mono Finset.inter_subset_left).trans hR
  have hd : Disjoint (R \ E) (E \ R) :=
    Finset.sdiff_disjoint.mono_right Finset.sdiff_subset
  rw [Finset.card_union_of_disjoint hd]
  have hR' := Finset.card_sdiff_add_card_inter R E
  have hE' := Finset.card_sdiff_add_card_inter E R
  rw [Finset.inter_comm E R] at hE'
  have hprod : 2 * r ≤ 2 * r * j := by
    simpa using Nat.mul_le_mul_left (2 * r) hj'
  rw [Nat.add_mul, one_mul] at hE
  omega

end InfoTheory.PaperProofs.EssentialMIFixedReduction
