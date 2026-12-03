import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.UniformSpace.UniformApproximation

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

/-- The rescaled Gaussian MMSE as a function of log-SNR. -/
noncomputable def logSnrMmse (mmseReal : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.exp u * mmseReal (Real.exp u)

/-- Wu and Verdú, *MMSE Dimension*, IEEE Trans. Inf. Theory 57(8), 2011,
Theorem 16, (129)–(132), Appendix F, Lemma 9, and (127) with Theorem 4, specialized to unit Gaussian
noise and the equally likely digits 0 and M−1. The interval parameter in
Appendix F is scaled by 2 ln M. The labels of the lower and upper dimensions
follow their definitions (25)–(26) and the infimum/supremum, respectively. -/
def WuVerduGaussianProfile (M : ℕ) (mmseReal : ℝ → ℝ) (lower upper : ℝ≥0∞) (ψ : ℝ → ℝ) : Prop :=
  let period := 2 * Real.log (M : ℝ)
  Function.Periodic ψ period ∧ (∀ u, ψ u ∈ Icc (0 : ℝ) 1) ∧
    Tendsto (fun u => logSnrMmse mmseReal u - ψ u) atTop (𝓝 0) ∧
    TendstoUniformlyOn (fun (k : ℕ) u => logSnrMmse mmseReal ((k : ℝ) * period + u))
      ψ atTop (Icc 0 period) ∧
    lower = ENNReal.ofReal (sInf (ψ '' Icc 0 period)) ∧
    upper = ENNReal.ofReal (sSup (ψ '' Icc 0 period)) ∧
    (∫ u in 0..period, ψ u) / period = Real.log 2 / Real.log (M : ℝ)

/-- A continuous period profile with a point above its mean has infimum
strictly below the mean. This includes the case where that point is an endpoint. -/
theorem profile_inf_lt_mean {T d : ℝ} {ψ : ℝ → ℝ} (hT : 0 < T)
    (hcontinuous : ContinuousOn ψ (Icc 0 T))
    (hbound : ∀ u ∈ Icc 0 T, ψ u ∈ Icc (0 : ℝ) 1)
    (haverage : (∫ u in 0..T, ψ u) / T = d)
    (hupper : d < sSup (ψ '' Icc 0 T)) :
    sInf (ψ '' Icc 0 T) < d := by
  have hnonempty : (ψ '' Icc 0 T).Nonempty := ⟨ψ 0, mem_image_of_mem _ ⟨le_rfl, hT.le⟩⟩
  have hbddAbove : BddAbove (ψ '' Icc 0 T) :=
    ⟨1, by rintro _ ⟨u, hu, rfl⟩; exact (hbound u hu).2⟩
  have hbddBelow : BddBelow (ψ '' Icc 0 T) :=
    ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact (hbound u hu).1⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := (lt_csSup_iff hbddAbove hnonempty).mp hupper
  by_contra! hcontra
  have hle : ∀ u ∈ Ioc 0 T, d ≤ ψ u := fun u hu =>
    hcontra.trans (csInf_le hbddBelow (mem_image_of_mem _ (Ioc_subset_Icc_self hu)))
  have hstrict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hT continuousOn_const hcontinuous hle ⟨u, hu, hlt⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hstrict
  have hd := (div_eq_iff hT.ne').mp haverage
  linarith

/-- Strict lower half of the Cantor oscillation from the published log profile.
The continuity hypothesis is the positive-SNR continuity part of Guo, Wu,
Shamai and Verdú, *Estimation in Gaussian Noise*, IEEE Trans. Inf. Theory
57(4), 2011, Proposition 7 (indeed, the source gives smoothness). -/
theorem cantor_lower_lt_dimension_of_profile {M : ℕ} (hM : 3 ≤ M) {ψ mmseReal : ℝ → ℝ}
    {lower upper : ℝ≥0∞} (hprofile : WuVerduGaussianProfile M mmseReal lower upper ψ)
    (hcontinuous : ContinuousOn mmseReal (Ioi 0))
    (hupper : ENNReal.ofReal (Real.log 2 / Real.log (M : ℝ)) < upper) :
    lower < ENNReal.ofReal (Real.log 2 / Real.log (M : ℝ)) := by
  let T := 2 * Real.log (M : ℝ)
  have hMreal : (1 : ℝ) < M := Nat.one_lt_cast.mpr (lt_of_lt_of_le (by decide : 1 < 3) hM)
  have hT : 0 < T := mul_pos two_pos (Real.log_pos hMreal)
  have hdim : 0 < Real.log 2 / Real.log (M : ℝ) :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos hMreal)
  obtain ⟨_, hrange, _, huniform, hloEq, hhiEq, havg⟩ := hprofile
  have hcontLog : Continuous (logSnrMmse mmseReal) := by
    exact Real.continuous_exp.mul
      (continuous_iff_continuousAt.mpr fun u =>
        (hcontinuous.continuousAt (isOpen_Ioi.mem_nhds (Real.exp_pos u))).comp
          Real.continuous_exp.continuousAt)
  have hcontProfile : ContinuousOn ψ (Icc 0 T) := huniform.continuousOn
    (Frequently.of_forall fun k => (hcontLog.comp (continuous_const.add continuous_id)).continuousOn)
  rw [hhiEq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hdim.le] at hupper
  rw [hloEq, ENNReal.ofReal_lt_ofReal_iff hdim]
  exact profile_inf_lt_mean hT hcontProfile (fun u _ => hrange u) havg hupper

end InfoTheory.PaperProofs.CantorMmseMidpoint
