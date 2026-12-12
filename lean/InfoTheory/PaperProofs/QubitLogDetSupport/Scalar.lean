import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Scalar estimates for a log-determinant entropy comparison
-/

open scoped BigOperators Topology
open Filter Set

namespace InfoTheory.PaperProofs.QubitLogDet

/-- A scaled integral formula for the cubic Taylor remainder of `-log (1 + x)`.
The change of variables to `[0,1]` makes its positivity valid for either sign of `x`. -/
theorem log_cubic_remainder_integral {x : ℝ} (hx : -1 < x) :
    -Real.log (1 + x) - (-x + x ^ 2 / 2 - x ^ 3 / 3) =
      ∫ s in (0 : ℝ)..1, x ^ 4 * s ^ 3 / (1 + x * s) := by
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 + x * s := by
    intro s hs
    rcases le_total 0 x with h | h
    · linarith [mul_nonneg h hs.1]
    · linarith [mul_le_mul_of_nonpos_left hs.2 h]
  have hne : ∀ s ∈ uIcc (0 : ℝ) 1, 1 + x * s ≠ 0 := by
    simpa only [uIcc_of_le zero_le_one] using fun s hs => (hpos s hs).ne'
  have hc : ContinuousOn (fun s : ℝ => x ^ 4 * s ^ 3 / (1 + x * s)) (uIcc 0 1) :=
    (by fun_prop : ContinuousOn (fun s : ℝ => x ^ 4 * s ^ 3) (uIcc 0 1)).div
      (by fun_prop) hne
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => -Real.log (1 + x * t) +
        (x * t) - (x * t) ^ 2 / 2 + (x * t) ^ 3 / 3)
        (x ^ 4 * s ^ 3 / (1 + x * s)) s := by
    intro s hs
    have hl := (hasDerivAt_const s x).mul (hasDerivAt_id s)
    have ha := (hasDerivAt_const s (1 : ℝ)).add hl
    convert ((((ha.log (hne s hs)).neg.add hl).sub ((hl.pow 2).div_const 2)).add
      ((hl.pow 3).div_const 3)) using 1
    · ext t
      simp [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]
    · simp only [Pi.add_apply, Pi.mul_apply, id, zero_mul, mul_one, zero_add]
      norm_num
      field_simp [hne s hs]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp
  ring

/-- Cubic Taylor lower and upper bounds on the entire domain `x > -1`.
The upper bound retains an explicit inverse, permitting eigenvalues close to `-1`. -/
theorem log_cubic_remainder_bounds {x : ℝ} (hx : -1 < x) :
    let r := -Real.log (1 + x) - (-x + x ^ 2 / 2 - x ^ 3 / 3)
    0 ≤ r ∧ r ≤ x ^ 4 * (1 + (1 + x)⁻¹) / 4 := by
  dsimp only
  rw [log_cubic_remainder_integral hx]
  have hpoint : ∀ s ∈ Icc (0 : ℝ) 1,
      0 < 1 + x * s ∧ (1 + x * s)⁻¹ ≤ 1 + (1 + x)⁻¹ := by
    intro s hs
    have h1x : 0 < 1 + x := by linarith
    rcases le_total 0 x with h | h
    · have hp : 1 ≤ 1 + x * s := by linarith [mul_nonneg h hs.1]
      refine ⟨by linarith, ?_⟩
      have hi := inv_le_inv₀ (show 0 < 1 + x * s by linarith) (show (0 : ℝ) < 1 by norm_num)
      simp only [inv_one] at hi
      linarith [hi.mpr hp, inv_nonneg.mpr h1x.le]
    · have hp : 1 + x ≤ 1 + x * s := by linarith [mul_le_mul_of_nonpos_left hs.2 h]
      exact ⟨h1x.trans_le hp,
        ((inv_le_inv₀ (h1x.trans_le hp) h1x).mpr hp).trans (by linarith)⟩
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun s hs =>
    div_nonneg (mul_nonneg (by positivity) (pow_nonneg hs.1 _)) (hpoint s hs).1.le, ?_⟩
  have hc : ContinuousOn (fun s : ℝ => x ^ 4 * s ^ 3 / (1 + x * s)) (uIcc 0 1) :=
    (by fun_prop : ContinuousOn (fun s : ℝ => x ^ 4 * s ^ 3) (uIcc 0 1)).div
      (by fun_prop) (by simpa only [uIcc_of_le zero_le_one] using
        fun s hs => (hpoint s hs).1.ne')
  calc
    _ ≤ ∫ s in (0 : ℝ)..1, (x ^ 4 * (1 + (1 + x)⁻¹)) * s ^ 3 := by
      apply intervalIntegral.integral_mono_on zero_le_one hc.intervalIntegrable
        ((by fun_prop : Continuous (fun s : ℝ => (x ^ 4 * (1 + (1 + x)⁻¹)) * s ^ 3)).intervalIntegrable 0 1)
      intro s hs
      rw [div_eq_mul_inv, mul_right_comm (x ^ 4)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpoint s hs).2 (by positivity)) (pow_nonneg hs.1 _)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      ring

private theorem intervalIntegrable_shifted_log (a T : ℝ) :
    IntervalIntegrable (fun t : ℝ => Real.log (t + a)) MeasureTheory.volume 0 T := by
  exact (IntervalIntegrable.comp_add_right_iff (c := a) (by finiteness)).mpr    intervalIntegral.intervalIntegrable_log'

private theorem integral_shifted_log (a T : ℝ) :
    (∫ t in (0 : ℝ)..T, Real.log (t + a)) =
      (T + a) * Real.log (T + a) - a * Real.log a - T := by
  rw [intervalIntegral.integral_comp_add_right, integral_log]
  simp
  ring

private theorem tendsto_log_correction (a : ℝ) :
    Tendsto (fun T : ℝ => (T + a) * Real.log (1 + a / T)) atTop (𝓝 a) := by
  have hratio : Tendsto (fun T : ℝ => 1 + a / T) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := a)).mul tendsto_inv_atTop_zero)
  have h := hratio.mul (Real.tendsto_mul_log_one_add_div_atTop a)
  apply (show Tendsto _ atTop (𝓝 a) from by simpa only [one_mul] using h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  field_simp [ne_of_gt hT]

private theorem endpoint_log_split (a T : ℝ) (ha : 0 ≤ a) (hT : 0 < T) :
    (T + a) * Real.log (T + a) =
      (T + a) * Real.log (1 + a / T) + (T + a) * Real.log T := by
  have hfac : T + a = T * (1 + a / T) := by field_simp
  have hfacpos : 0 < 1 + a / T := by positivity
  conv_lhs => rw [show Real.log (T + a) = _ from
    congrArg Real.log hfac]
  rw [Real.log_mul hT.ne' hfacpos.ne']
  ring

/-- For finite nonnegative spectra of equal total mass, the cutoff integrals
of the difference of shifted logs tend to the entropy difference in nats. -/
theorem tendsto_integral_sum_log_sub {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsum : ∑ i, a i = ∑ i, b i) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T,
      ((∑ i, Real.log (t + a i)) - ∑ i, Real.log (t + b i))) atTop
      (𝓝 ((∑ i, -(a i * Real.log (a i))) - ∑ i, -(b i * Real.log (b i)))) := by
  let correction (p : ι → ℝ) (T : ℝ) :=
    ∑ i, (T + p i) * Real.log (1 + p i / T)
  have hc (p : ι → ℝ) : Tendsto (correction p) atTop (𝓝 (∑ i, p i)) :=
    tendsto_finsetSum _ fun i _ => tendsto_log_correction (p i)
  let δ := (∑ i, -(a i * Real.log (a i))) - ∑ i, -(b i * Real.log (b i))
  have h : Tendsto (fun T => correction a T - correction b T + δ) atTop (𝓝 δ) := by
    simpa only [hsum, sub_self, zero_add] using (hc a).sub (hc b) |>.add_const δ
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hi (p : ι → ℝ) : IntervalIntegrable (fun t => ∑ i, Real.log (t + p i))
      MeasureTheory.volume 0 T :=
    by rw [show (fun t => ∑ i, Real.log (t + p i)) =
          ∑ i, fun t => Real.log (t + p i) by ext t; simp only [Finset.sum_apply]]
       exact IntervalIntegrable.sum Finset.univ fun i _ => intervalIntegrable_shifted_log (p i) T
  have heval (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
      (∫ t in (0 : ℝ)..T, ∑ i, Real.log (t + p i)) =
        correction p T + (∑ i, (T + p i)) * Real.log T -
          (∑ i, p i * Real.log (p i)) - (∑ _ : ι, T) := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => intervalIntegrable_shifted_log (p i) T)]
    simp_rw [integral_shifted_log]
    simp only [endpoint_log_split _ T (hp _) hT, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rw [← Finset.sum_mul, Finset.sum_add_distrib]
  rw [intervalIntegral.integral_sub (hi a) (hi b), heval a ha, heval b hb]
  simp only [Finset.sum_add_distrib, hsum, δ, Finset.sum_neg_distrib]
  ring

end InfoTheory.PaperProofs.QubitLogDet

run_cmd do
  for result in #[``InfoTheory.PaperProofs.QubitLogDet.log_cubic_remainder_integral,
      ``InfoTheory.PaperProofs.QubitLogDet.log_cubic_remainder_bounds,
      ``InfoTheory.PaperProofs.QubitLogDet.tendsto_integral_sum_log_sub] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
