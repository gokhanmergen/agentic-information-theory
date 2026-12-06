import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.FlashNormalMoments
import InfoTheory.Solutions.GaussianRelayChannelCapacitySupport.FlashTest

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

/-- Replacing the Gaussian standard deviation in a clipped affine
expectation costs at most the change in standard deviation. -/
theorem clipped_gaussian_lower {A u k : ℝ} (hA : 0 < A) :
    let C := A^2 / 2 + k*A
    let v := u^2 / 2
    let b := A^2 / 2 + v*A
    let d := Real.sqrt (A^2 + u^2*A)
    (A^2 / 2 + A * (v - normalExcess (k - v))) - u^2/2 ≤
      ∫ z, min C (b + d*z) ∂(gaussianReal 0 1) := by
  dsimp only
  let μ := gaussianReal 0 1
  let C := A^2 / 2 + k*A
  let v := u^2 / 2
  let b := A^2 / 2 + v*A
  let d := Real.sqrt (A^2 + u^2*A)
  have hS : 0 ≤ A^2 + u^2*A := by positivity
  have hD : A ≤ d := by
    dsimp [d]
    rw [Real.le_sqrt hA.le hS]
    exact le_add_of_nonneg_right (by positivity)
  have hd : d ≤ A + u^2/2 := by
    dsimp [d]
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by nlinarith only [sq_nonneg (u^2 / 2)]⟩
  have hId : Integrable (fun z : ℝ => z) μ :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  have hInt (c : ℝ) : Integrable (fun z : ℝ => min C (b+c*z)) μ :=
    (integrable_const _).inf ((integrable_const _).add (hId.const_mul _))
  have hp (z : ℝ) : min C (b + A*z) - (u^2/2) * |z| ≤ min C (b+d*z) := by
    have hterm : 0 ≤ (u^2/2) * |z| := mul_nonneg (by positivity) (abs_nonneg _)
    apply le_min
    · linarith only [min_le_left C (b+A*z), hterm]
    · have hdz : (A-d)*z ≤ (u^2/2) * |z| := by
        calc
          _ ≤ |(A-d)*z| := le_abs_self _
          _ = (d-A)*|z| := by rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hD), neg_sub]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hd]) (abs_nonneg _)
      linarith only [min_le_right C (b+A*z), hdz]
  have hm := integral_mono ((hInt A).sub (std_integrable_abs.const_mul (u^2 / 2))) (hInt d) hp
  change (∫ z, min C (b + A*z) - (u^2/2) * |z| ∂μ) ≤ _ at hm
  rw [integral_sub (hInt A) (std_integrable_abs.const_mul (u^2/2)), integral_const_mul] at hm
  have hp' (z : ℝ) : min C (b + A*z) =
      A^2 / 2 + A * (v + z - max 0 (z - (k-v))) := by
    by_cases hz : z ≤ k-v
    · have hen : b + A*z ≤ C := by
        dsimp [b,C]
        nlinarith [mul_le_mul_of_nonneg_left hz hA.le]
      rw [min_eq_right hen, max_eq_left (sub_nonpos.mpr hz)]
      dsimp [b]
      ring
    · have hz' : k-v ≤ z := le_of_not_ge hz
      have hen : C ≤ b + A*z := by
        dsimp [b,C]
        nlinarith [mul_le_mul_of_nonneg_left hz' hA.le]
      rw [min_eq_left hen, max_eq_right (sub_nonneg.mpr hz')]
      dsimp [C]
      ring
  have ht : (∫ z : ℝ, min C (b + A*z) ∂μ) = A^2/2 + A*(v-normalExcess (k-v)) := by
    simp_rw [hp']
    have hz : Integrable (fun z : ℝ => max 0 (z-(k-v))) μ :=
      (integrable_const _).sup (hId.sub (integrable_const _))
    have hsum : Integrable (fun z : ℝ => v+z-max 0 (z-(k-v))) μ :=
      ((integrable_const _).add hId).sub hz
    have hsum_eq : (∫ z : ℝ, v + z - max 0 (z - (k-v)) ∂μ) =
        (∫ z : ℝ, v + z ∂μ) - ∫ z : ℝ, max 0 (z - (k-v)) ∂μ :=
      integral_sub ((integrable_const _).add hId) hz
    have hc : (∫ z : ℝ, v + z ∂μ) = (∫ _ : ℝ, v ∂μ) + ∫ z : ℝ, z ∂μ :=
      integral_add (integrable_const _) hId
    have hzero : (∫ z : ℝ, z ∂μ) = 0 := integral_id_gaussianReal
    rw [integral_add (integrable_const _) (hsum.const_mul _), integral_const_mul,
      hsum_eq, hc, hzero, std_positive_excess, integral_const, integral_const]
    simp [μ, measureReal_def]
  rw [ht] at hm
  have hcost := mul_le_mul_of_nonneg_left std_abs_expectation_le (by positivity : 0 ≤ u^2/2)
  exact (by
    change A^2/2 + A*(v-normalExcess (k-v)) - u^2/2 ≤ ∫ z, min C (b+d*z) ∂μ
    linarith only [hm, hcost])

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
