import InfoTheory.Known.Certificates.NonparametricHolderKlRiskLogGap

open MeasureTheory

namespace InfoTheory.Attempts.NonparametricHolderKlRiskLogGap

open InfoTheory.Problems.NonparametricHolderKlRiskLogGap
open InfoTheory.Known.Certificates.NonparametricHolderKlRiskLogGap

/-- Normalization and a unit Lipschitz bound give a uniform positive floor. -/
theorem one_half_le_lipschitzDensity {f : ℝ → ℝ} (hf : IsLipschitzDensity f)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 1 / 2 ≤ f x := by
  have h_reflect : IsLipschitzDensity (fun y => 2 - f y) := by
    refine ⟨fun y hy => ?_, fun y hy z hz => ?_, ?_⟩
    · linarith [lipschitzDensity_le_three_halves hf hy]
    · have h : (2 - f y) - (2 - f z) = f z - f y := by ring
      rw [h, abs_sub_comm y z]
      exact hf.2.1 z hz y hy
    · rw [integral_sub
        (integrableOn_const (measure_Icc_lt_top.ne) :
          IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Set.Icc 0 1) volume)
        (lipschitzDensity_integrableOn hf), hf.2.2]
      simp
      norm_num
  have h_upper := lipschitzDensity_le_three_halves h_reflect hx
  change 2 - f x ≤ 3 / 2 at h_upper
  linarith

#print axioms one_half_le_lipschitzDensity

end InfoTheory.Attempts.NonparametricHolderKlRiskLogGap
