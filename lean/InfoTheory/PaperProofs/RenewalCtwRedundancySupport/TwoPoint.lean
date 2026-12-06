import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.BlockLaw

/-! The two-point stationary renewal laws used in the worst-case converse. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped ENNReal

/-- Gap one has mass `1-p` and gap `length` has mass `p`. -/
noncomputable def twoPointGap (length : ℕ) (p : ℝ≥0∞) (hp : p ≤ 1) : PMF ℕ := by
  refine ⟨fun k => (if k = 0 then 1 - p else 0) + (if k = length - 1 then p else 0), ?_⟩
  apply CompleteLattice.summable.hasSum_iff.2
  rw [tsum_add]
  simp [tsub_add_cancel_of_le hp]

private theorem twoPointGap_apply (length k : ℕ) {p : ℝ≥0∞} (hp : p ≤ 1) :
    twoPointGap length p hp k =
      (if k = 0 then 1 - p else 0) + (if k = length - 1 then p else 0) := rfl

theorem twoPointGap_tail (length k : ℕ) {p : ℝ≥0∞} (hp : p ≤ 1) (hk : 1 ≤ k) :
    gapTail (twoPointGap length p hp) k = if k < length then p else 0 := by
  unfold gapTail
  simp only [twoPointGap_apply, show ∀ i : ℕ, i + k ≠ 0 from fun i => by omega,
    ite_false, zero_add]
  by_cases h : k < length
  · rw [ite_eq_left h]
    rw [tsum_eq_single (length - 1 - k)]
    · simp [show length - 1 - k + k = length - 1 by omega]
    · intro i hi
      exact ite_eq_right (by omega)
  · rw [ite_eq_right h]
    simp only [show ∀ i : ℕ, i + k ≠ length - 1 from fun i => by omega, ite_false, tsum_zero]

/-- The explicit two-gap family belongs to the required tail ball. -/
theorem twoPointGap_powerTail {β C : ℝ} (hβ : 1 < β) (hC : 0 < C)
    {length : ℕ} (hL : 1 ≤ length) :
    let p := ENNReal.ofReal (min C (1 / 2) * (length : ℝ) ^ (-β))
    ∃ hp : p ≤ 1, PowerTail β C (twoPointGap length p hp) := by
  dsimp only
  have hr : (length : ℝ) ^ (-β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hL) (by linarith)
  have hm : 0 ≤ min C (1 / 2 : ℝ) := le_min hC.le (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_of_le_one_right hm hr).trans ((min_le_right _ _).trans (by norm_num))
  · intro k hk
    rw [twoPointGap_tail _ _ _ hk]
    split
    · rename_i hkl
      apply ENNReal.ofReal_le_ofReal
      have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hkl' : (k : ℝ) ≤ length := by exact_mod_cast hkl.le
      exact mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_nonpos hk' hkl' (by linarith))
        (Real.rpow_nonneg (by positivity) _) hC.le
    · exact zero_le

end InfoTheory.PaperProofs.RenewalCtwRedundancy
