import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.CellLower
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem one_sub_mul_le_pow (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    1 - n*p ≤ (1-p)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp₁)
    nlinarith only [h, mul_nonneg (Nat.cast_nonneg n) (sq_nonneg p)]

/-- A scaled family with m^d cells of mass c*m^(-(β+d)) yields the matching
minimax risk exponent. -/
theorem minimaxRisk_ge_of_scaledCells {F : Set (X → ℝ)} {β c : ℝ}
    (hβ : 0 < β) {d : ℕ} (hc : 0 < c) (hc₂ : c ≤ 1/2)
    (hCell : ∀ m : ℕ, 0 < m → ∃ H : DisjointCellFamily μ (m^d)
      (ENNReal.ofReal (c * (m : ℝ) ^ (-(β+d)))), ∀ b, H.f b ∈ F)
    {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (c * (2 : ℝ) ^ (-β) * (Real.log 2 / 2) *
      (n : ℝ) ^ (-(β/(β+d)))) ≤ minimaxForwardRisk μ F n := by
  have hs : 0 < β+d := add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  let x := (n : ℝ) ^ (β+d)⁻¹
  have hx : 1 ≤ x := Real.one_le_rpow hn1 (inv_nonneg.mpr hs.le)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  let m : ℕ := ⌈x⌉₊
  have hm : x ≤ m := Nat.le_ceil x
  have hmR : (0 : ℝ) < m := hx₀.trans_le hm
  have hm₀ : 0 < m := Nat.cast_pos.mp hmR
  have hm₂ : (m : ℝ) ≤ 2*x := (Nat.ceil_lt_add_one hx₀.le).le.trans (by linarith)
  let p := c * (m : ℝ) ^ (-(β+d))
  have hp : 0 ≤ p := mul_nonneg hc.le (Real.rpow_nonneg hmR.le _)
  have hxn : x ^ (β+d) = n := by
    dsimp [x]
    rw [← Real.rpow_mul hnR.le, inv_mul_cancel₀ hs.ne', Real.rpow_one]
  have hpn : (n : ℝ)*p ≤ c := by
    have hpow : (n : ℝ) ≤ (m : ℝ) ^ (β+d) := hxn ▸ Real.rpow_le_rpow hx₀.le hm hs.le
    have hmPow := Real.rpow_pos_of_pos hmR (β+d)
    dsimp [p]
    rw [Real.rpow_neg hmR.le]
    calc
      _ = c * ((n : ℝ) / (m : ℝ) ^ (β+d)) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left ((div_le_one hmPow).2 hpow) hc.le
      _ = c := mul_one c
  have hp₁ : p ≤ 1 := by
    linarith only [hc₂, hpn, le_mul_of_one_le_left hp hn1]
  have hBern : (1/2 : ℝ) ≤ (1-p)^n := by
    have h := one_sub_mul_le_pow n hp hp₁
    linarith
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpower : (2 : ℝ) ^ (-β) * (n : ℝ) ^ (-(β/(β+d))) ≤ (m : ℝ) ^ (-β) := by
    have hr := Real.rpow_le_rpow_of_nonpos hmR hm₂ (neg_nonpos.mpr hβ.le)
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hx₀.le] at hr
    dsimp [x] at hr
    rw [← Real.rpow_mul hnR.le] at hr
    convert hr using 3 <;> ring
  have hmass : ((m^d : ℕ) : ℝ)*p = c * (m : ℝ) ^ (-β) := by
    dsimp [p]
    rw [Nat.cast_pow, mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hmR]
    congr 2
    ring
  obtain ⟨H,hF⟩ := hCell m hm₀
  refine le_trans ?_ (minimaxRisk_ge_disjointCells H hF n)
  change ENNReal.ofReal _ ≤ ((m^d : ℕ) : ℝ≥0∞) *
    (ENNReal.ofReal p * ENNReal.ofReal (Real.log 2)) * (1-ENNReal.ofReal p)^n
  have hsub : 1 - ENNReal.ofReal p = ENNReal.ofReal (1-p) := by
    rw [ENNReal.ofReal_sub _ hp, ENNReal.ofReal_one]
  rw [hsub, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp₁), ← ENNReal.ofReal_mul hp,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hp hlog))]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc, hmass]
  calc
    _ = (c * ((2 : ℝ)^(-β) * (n : ℝ)^(-(β/(β+d)))) * Real.log 2) * (1/2) := by ring
    _ ≤ (c * (m : ℝ)^(-β) * Real.log 2) * (1/2) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hBern
      (mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hmR.le _)) hlog)

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
