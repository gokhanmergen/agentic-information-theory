import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.SobolevScore
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bounded regularization of the square-root score

The derivative of a bounded smooth logarithmic test approximates
`2 / u` away from zero. Multiplying by the square-root density makes
the derivative uniformly bounded, which controls the weighted error
near the zero set.
-/

open MeasureTheory Filter
open scoped ENNReal ContDiff Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

/-- Bounded logarithmic regularization on the square-root density axis. -/
def scorePrimitive (ε t : ℝ) : ℝ := Real.log (t ^ 2 + ε) - Real.log (1 + ε * t ^ 2)

/-- Derivative of the regularized logarithm. -/
def scorePrimitiveSlope (ε t : ℝ) : ℝ :=
  2 * t / (t ^ 2 + ε) - (2 * ε * t) / (1 + ε * t ^ 2)

theorem scorePrimitive_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (scorePrimitive ε) := by
  unfold scorePrimitive
  exact (((contDiff_id.pow 2).add contDiff_const).log (fun t => by positivity)).sub
    ((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).log (fun t => by positivity))

theorem scorePrimitive_hasDerivAt {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (scorePrimitive ε) (scorePrimitiveSlope ε t) t := by
  have h₁ : HasDerivAt (fun x : ℝ => x ^ 2 + ε) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).add_const ε
  have h₂ : HasDerivAt (fun x : ℝ => 1 + ε * x ^ 2) (2 * ε * t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul ε).const_add 1 using 1 <;> norm_num <;> ring
  exact (h₁.log (by positivity)).sub (h₂.log (by positivity))

theorem scorePrimitiveSlope_continuous {ε : ℝ} (hε : 0 < ε) :
    Continuous (scorePrimitiveSlope ε) := by
  unfold scorePrimitiveSlope
  exact ((continuous_const.mul continuous_id).div ((continuous_id.pow 2).add continuous_const)
    (fun t => (add_pos_of_nonneg_of_pos (sq_nonneg t) hε).ne')).sub
    (((continuous_const.mul continuous_const).mul continuous_id).div
      (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))
      (fun t => (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hε.le (sq_nonneg t))).ne'))

theorem scorePrimitive_bound {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (t : ℝ) :
    |scorePrimitive ε t| ≤ -Real.log ε := by
  have hnum : 0 < t ^ 2 + ε := by positivity
  have hden : 0 < 1 + ε * t ^ 2 := by positivity
  have hl : ε ≤ (t ^ 2 + ε) / (1 + ε * t ^ 2) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr (show ε ^ 2 ≤ 1 by nlinarith)) (sq_nonneg t)]
  have hu : (t ^ 2 + ε) / (1 + ε * t ^ 2) ≤ ε⁻¹ := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hden hε).mpr
    nlinarith only [hε, hε₁]
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [neg_neg, scorePrimitive, ← Real.log_div hnum.ne' hden.ne']
    exact Real.log_le_log hε hl
  · rw [scorePrimitive, ← Real.log_div hnum.ne' hden.ne', ← Real.log_inv]
    exact Real.log_le_log (div_pos hnum hden) hu

theorem scorePrimitiveSlope_bound {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (t : ℝ) :
    |scorePrimitiveSlope ε t| ≤ ε⁻¹ + 1 := by
  have ht : 2 * |t| ≤ t ^ 2 + 1 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have hl : |2 * t / (t ^ 2 + ε)| ≤ ε⁻¹ := by
    rw [abs_div, abs_of_pos (show 0 < t ^ 2 + ε by positivity), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity) hε).mpr
    nlinarith [mul_le_mul_of_nonneg_right hε₁ (sq_nonneg t),
      mul_le_mul_of_nonneg_left ht hε.le]
  have hu : |(2 * ε * t) / (1 + ε * t ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos (show 0 < 1 + ε * t ^ 2 by positivity), abs_mul,
      abs_of_pos (show 0 < 2 * ε by positivity)]
    apply (div_le_one (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left ht hε.le]
  exact (abs_sub _ _).trans (add_le_add hl hu)

theorem scorePrimitiveSlope_weight_bound {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |t * scorePrimitiveSlope ε t| ≤ 4 := by
  have h₁ : 0 ≤ (2 * t ^ 2) / (t ^ 2 + ε) := by positivity
  have h₂ : 0 ≤ (2 * ε * t ^ 2) / (1 + ε * t ^ 2) := by positivity
  have ha : (2 * t ^ 2) / (t ^ 2 + ε) ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hb : (2 * ε * t ^ 2) / (1 + ε * t ^ 2) ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    ring_nf
    linarith
  rw [scorePrimitiveSlope, mul_sub, ← mul_div_assoc, ← mul_div_assoc,
    show t * (2 * t) = 2 * t ^ 2 by ring,
    show t * (2 * ε * t) = 2 * ε * t ^ 2 by ring]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg h₁, abs_of_nonneg h₂]; linarith)

theorem tendsto_scorePrimitiveSlope_zero (t : ℝ) :
    Tendsto (fun ε => scorePrimitiveSlope ε t) (𝓝 (0 : ℝ)) (𝓝 (2 / t)) := by
  by_cases ht : t = 0
  · simp [ht, scorePrimitiveSlope]
  · have h : ContinuousAt (fun ε => scorePrimitiveSlope ε t) (0 : ℝ) := by
      unfold scorePrimitiveSlope
      apply ContinuousAt.sub
      · have hden : ContinuousAt (fun ε : ℝ => t ^ 2 + ε) 0 := continuousAt_const.add continuousAt_id
        exact continuousAt_const.div hden (show t ^ 2 + 0 ≠ 0 by simp [ht])
      · have hden : ContinuousAt (fun ε : ℝ => 1 + ε * t ^ 2) 0 :=
          continuousAt_const.add (continuousAt_id.mul continuousAt_const)
        exact ((continuousAt_const.mul continuousAt_id).mul continuousAt_const).div hden
          (show 1 + 0 * t ^ 2 ≠ 0 by simp)
    have he : scorePrimitiveSlope 0 t = 2 / t := by
      unfold scorePrimitiveSlope
      simp only [add_zero, mul_zero, zero_mul, zero_div, sub_zero]
      field_simp
    have hh := h.tendsto
    change Tendsto (fun ε => scorePrimitiveSlope ε t) (𝓝 0) (𝓝 (scorePrimitiveSlope 0 t)) at hh
    rwa [he] at hh

variable {ι : Type*} [Fintype ι]

/-- The regularized logarithmic derivative times the square-root gradient
converges in the weighted squared norm to the weak score. The bound is
against the Lebesgue-integrable gradient square, including at density zeros. -/
theorem regularized_score_weighted_sq_tendsto_zero (u g : (ι → ℝ) → ℝ)
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) :
    Tendsto (fun ε => ∫ x, (scorePrimitiveSlope ε (u x) * g x - 2 * g x / u x) ^ 2
       ∂volume.withDensity (fun x => ENNReal.ofReal (u x ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let ψ (ε : ℝ) (x : ι → ℝ) := u x * (scorePrimitiveSlope ε (u x) * g x - 2 * g x / u x)
  have hμ : AEMeasurable (fun x => ENNReal.ofReal (u x ^ 2)) volume :=
    (hu.aemeasurable.pow_const _).ennreal_ofReal
  have he (ε : ℝ) :
      (∫ x, (scorePrimitiveSlope ε (u x) * g x - 2 * g x / u x) ^ 2
       ∂volume.withDensity (fun x => ENNReal.ofReal (u x ^ 2))) =
        ∫ x, ψ ε x ^ 2 := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hμ (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1 with x
    simp [ψ, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_pow]
  have hd : Tendsto (fun ε => ∫ x, ψ ε x ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : ι → ℝ, (0 : ℝ))) := by
    have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => 36 * g x ^ 2) ?_ ?_ (hg.integrable_sq.const_mul 36) ?_
    · filter_upwards [hpos] with ε hε
      have hs : AEStronglyMeasurable (fun x => scorePrimitiveSlope ε (u x)) volume :=
        ((scorePrimitiveSlope_continuous hε).measurable.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable
      exact (hu.aestronglyMeasurable.mul
        ((hs.mul hg.aestronglyMeasurable).sub
          ((hg.aestronglyMeasurable.const_mul (2 : ℝ)).div₀ hu.aestronglyMeasurable))).pow 2
    · filter_upwards [hpos] with ε hε
      refine ae_of_all _ fun x => ?_
      have hs := scorePrimitiveSlope_weight_bound hε (u x)
      have h₁ : |u x * (scorePrimitiveSlope ε (u x) * g x)| ≤ 4 * |g x| := by
        rw [← mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      have h₂ : |u x * (2 * g x / u x)| ≤ 2 * |g x| := by
        by_cases hx : u x = 0
        · simp [hx, abs_nonneg]
        · rw [show u x * (2 * g x / u x) = 2 * g x by field_simp]
          simp [abs_mul]
      have hh : |ψ ε x| ≤ 6 * |g x| := calc
        _ ≤ |u x * (scorePrimitiveSlope ε (u x) * g x)| + |u x * (2 * g x / u x)| := by
          dsimp only [ψ]
          rw [mul_sub]
          exact abs_sub _ _
        _ ≤ _ := by linarith only [h₁, h₂]
      have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
      have hc : (6 * |g x|) ^ 2 = 36 * g x ^ 2 := by rw [mul_pow, sq_abs]; norm_num
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (ψ ε x), ← hc]
      exact hh'
    · refine ae_of_all _ fun x => ?_
      have hh : Tendsto (fun ε => scorePrimitiveSlope ε (u x)) (𝓝[>] (0 : ℝ)) (𝓝 (2 / u x)) :=
        (tendsto_scorePrimitiveSlope_zero (u x)).mono_left nhdsWithin_le_nhds
      have h0 : 2 / u x * g x - 2 * g x / u x = 0 := by ring
      have ht := ((hh.mul_const (g x)).sub_const (2 * g x / u x)).const_mul (u x)
      simpa [ψ, h0] using ht.pow 2
  simpa only [← he, integral_zero] using hd

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
