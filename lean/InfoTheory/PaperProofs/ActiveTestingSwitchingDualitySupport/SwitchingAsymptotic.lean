module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroRootConverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

/-- The three-logarithm scale in the fixed-cost switching law. -/
noncomputable def switchingScale (α : ℝ) : ℝ :=
  Real.log (Real.log (Real.log (1/α)))

theorem switchingScale_tendsto_atTop :
    Tendsto switchingScale (𝓝[>] (0:ℝ)) atTop := by
  have hL : Tendsto (fun α => Real.log (1/α)) (𝓝[>] (0:ℝ)) atTop := by
    have h := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with α hα
    change 0 < α at hα
    rw [Function.comp_apply,Real.log_div one_ne_zero hα.ne',Real.log_one,zero_sub]
  exact Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hL)

/-- Matching cycle coefficients in the lower and upper excess costs
give the three-logarithm normalized limit, retaining the paper's
four-logarithm lower remainder and bounded upper remainder. -/
theorem switching_limit_of_matched_bounds (excess : ℝ → ℝ) (coefficient lowerErr upperErr : ℝ)
    (hLower : ∀ᶠ α : ℝ in 𝓝[>] (0:ℝ),
      coefficient*switchingScale α - lowerErr*Real.log (switchingScale α) ≤ excess α)
    (hUpper : ∀ᶠ α : ℝ in 𝓝[>] (0:ℝ),
      excess α ≤ coefficient*switchingScale α+upperErr) :
    Tendsto (fun α => excess α/switchingScale α) (𝓝[>] (0:ℝ)) (𝓝 coefficient) := by
  have hLog : Tendsto (fun α => Real.log (switchingScale α)/switchingScale α)
      (𝓝[>] (0:ℝ)) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp switchingScale_tendsto_atTop
  have hInv : Tendsto (fun α => 1/switchingScale α) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp switchingScale_tendsto_atTop
  have hc : Tendsto (fun _ : ℝ => coefficient) (𝓝[>] (0:ℝ)) (𝓝 coefficient) := tendsto_const_nhds
  have hl : Tendsto (fun α => coefficient-lowerErr*(Real.log (switchingScale α)/switchingScale α))
      (𝓝[>] (0:ℝ)) (𝓝 coefficient) := by
    simpa only [mul_zero,sub_zero] using hc.sub (hLog.const_mul lowerErr)
  have hu : Tendsto (fun α => coefficient+upperErr/switchingScale α) (𝓝[>] (0:ℝ)) (𝓝 coefficient) := by
    simpa only [mul_zero,add_zero,mul_one_div] using hc.add (hInv.const_mul upperErr)
  have hpos := switchingScale_tendsto_atTop.eventually (eventually_ge_atTop (1:ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hpos,hLower] with α ha h
    have hp : 0 < switchingScale α := zero_lt_one.trans_le ha
    apply (le_div_iff₀ hp).mpr
    have he : (coefficient-lowerErr*(Real.log (switchingScale α)/switchingScale α))*switchingScale α =
        coefficient*switchingScale α-lowerErr*Real.log (switchingScale α) := by
      field_simp [hp.ne']
    exact he ▸ h
  · filter_upwards [hpos,hUpper] with α ha h
    have hp : 0 < switchingScale α := zero_lt_one.trans_le ha
    apply (div_le_iff₀ hp).mpr
    have he : (coefficient+upperErr/switchingScale α)*switchingScale α =
        coefficient*switchingScale α+upperErr := by
      field_simp [hp.ne']
    exact h.trans_eq he.symm

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
