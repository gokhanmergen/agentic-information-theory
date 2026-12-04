import InfoTheory.Core.Entropy
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Rate conversion and the Wyner--Ziv limit

These scalar facts apply to the final bounds in the Gaussian operational
converse. The differential entropy is in nats and the charged rates are
in bits per source symbol.
-/

open InfoTheory Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- Convert the conditional entropy and distortion terms to the elementary
and the entropy-power-enhanced logarithmic rate bounds. -/
theorem cascade_gaussian_rate_of_entropy {v v₀ D R a : ℝ}
    (hv : 0 < v) (hv₀ : 0 < v₀) (hD : v₀ < D) (ha : 0 < a)
    (h : (1/2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * a) + Real.log v₀ -
      Real.log v - (1/2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (D - v₀)) ≤
      R * Real.log 2) :
    (1/2 : ℝ) * log2 (a * v₀^2 / (v^2 * (D - v₀))) ≤ R := by
  have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hδ : 0 < D-v₀ := sub_pos.mpr hD
  have heq : Real.log (a * v₀^2 / (v^2 * (D-v₀))) =
      Real.log a + 2 * Real.log v₀ - (2 * Real.log v + Real.log (D-v₀)) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul ha.ne' (by positivity),
      Real.log_mul (by positivity) hδ.ne', Real.log_pow, Real.log_pow]
    norm_num
  unfold log2
  rw [← mul_div_assoc, div_le_iff₀ (Real.log_pos (by norm_num : 1 < (2 : ℝ))), heq]
  rw [Real.log_mul hc.ne' ha.ne', Real.log_mul hc.ne' hδ.ne'] at h
  linarith

/-- The exact variance floor expressed as an exponential in the charged
rate in bits. -/
noncomputable def cascadeVarianceFloor (v R : ℝ) : ℝ :=
  (v / (1 + v)) * Real.exp (-(2 * R * Real.log 2))

/-- Approaching the Wyner--Ziv rate from above sends the positive
distortion slack to zero and the elementary rate lower bound to infinity. -/
theorem cascade_wyner_ziv_critical_limit {v D : ℝ} (hv : 0 < v) (hD : 0 < D) :
    let L := (1/2 : ℝ) * log2 ((v/(1+v)) / D)
    Tendsto (fun R => D - cascadeVarianceFloor v R) (𝓝[>] L) (𝓝[>] (0 : ℝ)) ∧
    Tendsto (fun R => (1/2 : ℝ) * log2 ((cascadeVarianceFloor v R)^2 /
      (v * (D - cascadeVarianceFloor v R)))) (𝓝[>] L) atTop := by
  intro L
  let s := v/(1+v)
  have hs : 0 < s := by dsimp [s]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfloor : cascadeVarianceFloor v L = D := by
    have hL : 2 * L * Real.log 2 = Real.log (s / D) := by
      change 2 * ((1/2) * (Real.log (s / D) / Real.log 2)) * Real.log 2 = _
      field_simp [hlog2.ne']
    change s * Real.exp (-(2*L*Real.log 2)) = D
    rw [hL, Real.exp_neg, Real.exp_log (div_pos hs hD)]
    field_simp [hs.ne', hD.ne']
  have hf : Continuous (cascadeVarianceFloor v) := by
    unfold cascadeVarianceFloor
    fun_prop
  have hmono : StrictAnti (cascadeVarianceFloor v) := by
    intro x y hxy
    apply mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hs
    nlinarith only [mul_lt_mul_of_pos_right hxy hlog2]
  have hslack : Continuous (fun R => D - cascadeVarianceFloor v R) := continuous_const.sub hf
  have hδ : Tendsto (fun R => D - cascadeVarianceFloor v R) (𝓝[>] L) (𝓝 (0 : ℝ)) := by
    simpa only [hfloor, sub_self] using (hslack.continuousAt.tendsto (x := L)).mono_left nhdsWithin_le_nhds
  have hδ₀ : ∀ᶠ R in 𝓝[>] L, 0 < D - cascadeVarianceFloor v R := by
    filter_upwards [@self_mem_nhdsWithin _ _ L (Ioi L)] with R hR
    exact sub_pos.mpr ((hmono (show L < R from hR)).trans_eq hfloor)
  have hδR : Tendsto (fun R => D - cascadeVarianceFloor v R) (𝓝[>] L) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hδ, hδ₀⟩
  refine ⟨hδR, ?_⟩
  have hn : Tendsto (fun R => (cascadeVarianceFloor v R)^2 / v) (𝓝[>] L) (𝓝 (D^2/v)) := by
    have hc : Continuous (fun R => (cascadeVarianceFloor v R)^2 / v) :=
      (hf.pow 2).div_const v
    simpa only [hfloor] using (hc.continuousAt.tendsto (x := L)).mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun R => (D - cascadeVarianceFloor v R)⁻¹) (𝓝[>] L) atTop :=
    tendsto_inv_nhdsGT_zero.comp hδR
  have hratio : Tendsto (fun R => (cascadeVarianceFloor v R)^2 /
      (v * (D - cascadeVarianceFloor v R))) (𝓝[>] L) atTop := by
    have h := hn.pos_mul_atTop (show 0 < D^2/v by positivity) hinv
    convert h using 1
    ext R
    simp [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
  have hlog := Real.tendsto_log_atTop.comp hratio
  have h := hlog.const_mul_atTop (show 0 < (1 / 2 : ℝ) / Real.log 2 by positivity)
  convert h using 1
  ext R
  simp only [log2, Function.comp_apply]
  ring

end InfoTheory.PaperProofs.CascadeRateDistortion
