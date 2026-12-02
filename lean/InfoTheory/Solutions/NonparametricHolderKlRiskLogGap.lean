import InfoTheory.Solutions.NonparametricHolderKlRiskLogGapSupport.KlComparison
import InfoTheory.Solutions.NonparametricHolderKlRiskLogGapSupport.Window

open MeasureTheory
open scoped ENNReal

namespace InfoTheory.Solutions.NonparametricHolderKlRiskLogGap

open InfoTheory.Problems.NonparametricHolderKlRiskLogGap

/-- The exact unit-Lipschitz model in the frozen statement has a stronger
KL-risk upper bound than the requested rate. -/
theorem minimaxKlRiskLipschitz_le_five_rpow {n : ℕ} (hn : 1 ≤ n) :
    minimaxKlRiskLipschitz n ≤ ENNReal.ofReal (5 * (n : ℝ) ^ (-(2 / 3 : ℝ))) := by
  have hnNat : 0 < n := hn
  have hnPos : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have hnOne : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let h := (n : ℝ) ^ (-(1 / 3 : ℝ))
  have hh : 0 < h := Real.rpow_pos_of_pos hnPos _
  have hhOne : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnOne (by norm_num)
  have hsq : h ^ 2 = (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
    change ((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = _
    rw [← Real.rpow_mul_natCast hnPos.le]
    congr 1
    norm_num
  have hnh : (n : ℝ) * h = (n : ℝ) ^ (2 / 3 : ℝ) := by
    calc
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hnPos]
        congr 1
        ring
  have hinv : 1 / ((n : ℝ) * h) = (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
    rw [hnh, Real.rpow_neg hnPos.le, one_div]
  have harr : 2 * (h ^ 2 + (3 / 2) / ((n : ℝ) * h)) =
      5 * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
    rw [hsq, show (3 / 2 : ℝ) / ((n : ℝ) * h) = (3 / 2) * (1 / ((n : ℝ) * h)) by ring,
      hinv]
    ring
  let raw := @windowEstimate n h
  have hraw : Measurable (Function.uncurry raw) := measurable_windowEstimate n h
  unfold minimaxKlRiskLipschitz
  refine iInf₂_le_of_le _ (normalizedClip_valid raw hraw) ?_
  refine iSup₂_le fun f hf => ?_
  letI : IsProbabilityMeasure (sampleLaw n f) := sampleLaw_isProbabilityMeasure n hf
  have heq : Set.EqOn (supportedDensity f) f (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    exact Set.indicator_of_mem ht f
  calc
    _ ≤ 2 * ENNReal.ofReal (h ^ 2 + (3 / 2) / ((n : ℝ) * h)) :=
      expectedKlRisk_normalizedClip_le hf hraw
        (windowEstimate_sq_integrableOn hnNat hh hf) (supportedDensity f)
        (measurable_supportedDensity hf) heq (sampleLaw n f) (sampleLaw_lintegral n hf)
        _ (fun t ht => windowEstimate_point_lintegral_le hnNat hh hhOne hf ht)
    _ = _ := by
      rw [← harr, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

theorem proof : InfoTheory.Problems.NonparametricHolderKlRiskLogGap.Statement := by
  refine ⟨5, by norm_num, fun n hn => ?_⟩
  have h1 : 1 ≤ n := by omega
  have hnOne : 1 ≤ (n : ℝ) := by exact_mod_cast h1
  refine (minimaxKlRiskLipschitz_le_five_rpow h1).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hnOne (by norm_num)) (by norm_num)

end InfoTheory.Solutions.NonparametricHolderKlRiskLogGap
