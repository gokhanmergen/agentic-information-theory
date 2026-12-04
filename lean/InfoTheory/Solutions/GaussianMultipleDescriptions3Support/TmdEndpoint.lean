import InfoTheory.Known.Certificates.GaussianMultipleDescriptions3

/-! Exact evaluation of the optimized remote-source converse at the separating triple. -/

namespace InfoTheory.GaussianMD3Converse

open scoped ENNReal
open InfoTheory.Known.Certificates.GaussianMultipleDescriptions3
open InfoTheory.Problems.GaussianMultipleDescriptions3

private lemma log2_sixteenth : log2 (1 / 16 : ℝ) = -4 := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold log2
  rw [show (1 / 16 : ℝ) = ((2 : ℝ)⁻¹) ^ (4 : ℕ) by norm_num,
    Real.log_pow, Real.log_inv]
  push_cast
  field_simp

theorem tmd_endpoint : tmdSymRateLowerBound (17 / 32) (1 / 16) (1 / 20) = 1 := by
  apply le_antisymm
  · unfold tmdSymRateLowerBound
    refine iSup_le fun a => iSup_le fun b => iSup_le fun h => ?_
    obtain ⟨hb, hba, ha⟩ := h
    have ha0 := hb.trans hba
    obtain ⟨ha₁, -, -⟩ :=
      md3_mix_bounds (D := (17 / 32 : ℝ)) (by norm_num) (by norm_num) ha0 ha
    obtain ⟨ha₂, -, -⟩ :=
      md3_mix_bounds (D := (1 / 16 : ℝ)) (by norm_num) (by norm_num) ha0 ha
    obtain ⟨hb₂, -, -⟩ :=
      md3_mix_bounds (D := (1 / 16 : ℝ)) (by norm_num) (by norm_num) hb (hba.trans ha)
    have hA : a + (1 / 16 : ℝ) * (1 - a) ≤ (a + (17 / 32 : ℝ) * (1 - a)) ^ 2 := by
      nlinarith [sq_nonneg (1 - (a + (1 / 16 : ℝ) * (1 - a)))]
    have hLogA := md3_log2_le ha₂ hA
    have hLogSq (x : ℝ) : log2 (x ^ 2) = 2 * log2 x := by
      unfold log2
      rw [Real.log_pow]
      push_cast
      ring
    rw [hLogSq] at hLogA
    have bpoly : (1 + 19 * b) ^ 2 ≤ (1 + 15 * b) ^ 3 := by
      nlinarith [sq_nonneg b, mul_nonneg hb (sq_nonneg b)]
    have hLogB := md3_log2_le (show 0 < (1 + 19 * b) ^ 2 by positivity) bpoly
    have hLogPow (x : ℝ) (k : ℕ) : log2 (x ^ k) = (k : ℝ) * log2 x := by
      unfold log2
      rw [Real.log_pow]
      ring
    rw [hLogPow, hLogPow] at hLogB
    norm_num only [Nat.cast_ofNat] at hLogB
    rw [show 1 + 19 * b = (b + (1 / 20 : ℝ) * (1 - b)) / (1 / 20) by ring,
      show 1 + 15 * b = (b + (1 / 16 : ℝ) * (1 - b)) / (1 / 16) by ring,
      md3_log2_div hb₂ (by norm_num), log2_sixteenth] at hLogB
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    unfold tmdBoundTerm
    rw [md3_log2_div one_pos ha₁, md3_log2_div ha₂ hb₂,
      md3_log2_one]
    linarith only [hLogA, hLogB]
  · have h := le_tmdSymRateLowerBound (D₁ := (17 / 32 : ℝ)) (D₂ := (1 / 16 : ℝ))
      (D₃ := (1 / 20 : ℝ)) (a := 1) (b := 0) le_rfl zero_le_one le_rfl
    convert h using 1
    rw [← ENNReal.ofReal_one]
    congr 1
    unfold tmdBoundTerm
    norm_num only [sub_self, mul_zero, add_zero, div_self, sub_zero, mul_one, zero_add]
    have log16 : log2 (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 1 / (1 / 16) by norm_num,
        md3_log2_div one_pos (by norm_num), md3_log2_one, log2_sixteenth]
      norm_num
    rw [md3_log2_one, log16]
    norm_num

theorem disproof_of_operational_bound
    (hOp : ∀ R : ℝ, IsGaussMD3SymAchievable (17 / 32) (1 / 16) (1 / 20) R →
      (1 + 1 / 512 : ℝ) ≤ R) : ¬ InfoTheory.Problems.GaussianMultipleDescriptions3.Statement := by
  intro h
  have hs := h (17 / 32) (1 / 16) (1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [tmd_endpoint] at hs
  have hLower : ENNReal.ofReal (1 + 1 / 512 : ℝ) ≤
      gaussMD3SymRate (17 / 32) (1 / 16) (1 / 20) := by
    apply le_sInf
    rintro r ⟨R, hR, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hOp R hR)
  rw [hs] at hLower
  have impossible := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).1
    (by simpa only [ENNReal.ofReal_one] using hLower)
  norm_num at impossible

end InfoTheory.GaussianMD3Converse
