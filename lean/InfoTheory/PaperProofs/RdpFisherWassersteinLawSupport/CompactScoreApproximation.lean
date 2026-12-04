import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.PosteriorCompactTests
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ScoreRegularization
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Weighted compact gradient approximation

Bounded regularizations of the logarithm transfer the square-root
gradient to the score in the weighted norm. Spatial cutoffs allow the
Friedrichs approximation to be used with only a locally bounded density.
-/

open MeasureTheory Filter
open scoped BigOperators ENNReal ContDiff Topology

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev E (d : ℕ) := Fin d → ℝ

private def sqDensity (u : E d → ℝ) : Measure (E d) :=
  volume.withDensity (fun x => ENNReal.ofReal (u x ^ 2))

private theorem integral_sqDensity (u : E d → ℝ) (hu : MemLp u 2 volume) (f : E d → ℝ) :
    (∫ x, f x ∂(sqDensity u)) = ∫ x, u x ^ 2 * f x := by
  have h : AEMeasurable (fun x => ENNReal.ofReal (u x ^ 2)) volume :=
    (hu.aemeasurable.pow_const 2).ennreal_ofReal
  rw [sqDensity, integral_withDensity_eq_integral_toReal_smul₀ h
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

private theorem integrable_sqDensity_sq (u : E d → ℝ) (hu : MemLp u 2 volume)
    (f : E d → ℝ) (hf : AEStronglyMeasurable f volume)
    (h : Integrable (fun x => u x ^ 2 * f x ^ 2) volume) :
    Integrable (fun x => f x ^ 2) (sqDensity u) := by
  have hd : AEMeasurable (fun x => ENNReal.ofReal (u x ^ 2)) volume :=
    (hu.aemeasurable.pow_const 2).ennreal_ofReal
  apply (integrable_withDensity_iff_integrable_smul₀' hd
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (g := fun x => f x ^ 2)).2
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] using h

private theorem regularized_score_square_integrable (u g : E d → ℝ) (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => (scorePrimitiveSlope ε (u x) * g x) ^ 2) (sqDensity u) := by
  have hψ : AEStronglyMeasurable (fun x => scorePrimitiveSlope ε (u x)) volume :=
    ((scorePrimitiveSlope_continuous hε).measurable.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable
  apply integrable_sqDensity_sq u hu _ (hψ.mul hg.aestronglyMeasurable)
  refine (hg.integrable_sq.const_mul 16).mono' ((hu.aestronglyMeasurable.pow 2).mul
    ((hψ.mul hg.aestronglyMeasurable).pow 2)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    ← mul_pow]
  change (u x * (scorePrimitiveSlope ε (u x) * g x)) ^ 2 ≤ 16 * g x ^ 2
  rw [← mul_assoc]
  have h := pow_le_pow_left₀ (abs_nonneg _) (scorePrimitiveSlope_weight_bound hε (u x)) 2
  rw [sq_abs] at h
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num at h ⊢; exact h) (sq_nonneg _)

private theorem integral_sq_error_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a b c : Ω → ℝ) (h₁ : Integrable (fun x => (a x - b x) ^ 2) μ)
    (h₂ : Integrable (fun x => (b x - c x) ^ 2) μ) :
    (∫ x, (a x - c x) ^ 2 ∂μ) ≤
      2 * (∫ x, (a x - b x) ^ 2 ∂μ) + 2 * (∫ x, (b x - c x) ^ 2 ∂μ) := by
  have h := integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg (a x - c x))
    ((h₁.const_mul 2).add (h₂.const_mul 2))
    (ae_of_all _ fun x => by
      change (a x - c x) ^ 2 ≤ 2 * (a x - b x) ^ 2 + 2 * (b x - c x) ^ 2
      nlinarith [sq_nonneg (a x - b x - (b x - c x))])
  rw [integral_add' (h₁.const_mul 2) (h₂.const_mul 2), integral_const_mul, integral_const_mul] at h
  exact h

private theorem local_weighted_sq (u : E d → ℝ) (hu : MemLp u 2 volume)
    (K : Set (E d)) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hKu : ∀ᵐ x ∂volume, x ∈ K → u x ^ 2 ≤ B)
    (w v : E d → ℝ) (hw : AEStronglyMeasurable w volume) (hv : MemLp v 2 volume)
    (hst : ∀ x, x ∉ K → w x = 0) (hb : ∀ x, |w x| ≤ C) :
    Integrable (fun x => (w x * v x) ^ 2) (sqDensity u) ∧
      (∫ x, (w x * v x) ^ 2 ∂(sqDensity u)) ≤ (B * C ^ 2) * ∫ x, v x ^ 2 := by
  have hbound : ∀ᵐ x ∂volume, u x ^ 2 * (w x * v x) ^ 2 ≤ (B * C ^ 2) * v x ^ 2 := by
    filter_upwards [hKu] with x h
    by_cases hx : x ∈ K
    · have hw' := pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
      rw [sq_abs] at hw'
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (h hx) hw' (sq_nonneg _) hB) (sq_nonneg _)
    · simp only [hst x hx, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      exact mul_nonneg (mul_nonneg hB (sq_nonneg _)) (sq_nonneg _)
  have hini : Integrable (fun x => u x ^ 2 * (w x * v x) ^ 2) volume := by
    refine (hv.integrable_sq.const_mul (B * C ^ 2)).mono'
      ((hu.aestronglyMeasurable.pow 2).mul ((hw.mul hv.aestronglyMeasurable).pow 2)) ?_
    filter_upwards [hbound] with x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  refine ⟨integrable_sqDensity_sq u hu _ (hw.mul hv.aestronglyMeasurable) hini, ?_⟩
  rw [integral_sqDensity u hu]
  exact (integral_mono_ae hini (hv.integrable_sq.const_mul (B * C ^ 2)) hbound).trans_eq
    (integral_const_mul _ _)

private def cutoffScore (u : E d → ℝ) (g : E d → E d) (ε : ℝ) (R : ℕ) (x : E d) (i : Fin d) : ℝ :=
  scoreCutoff (Fin d) R x * (scorePrimitiveSlope ε (u x) * g x i) +
    fderiv ℝ (scoreCutoff (Fin d) R : E d → ℝ) x (Pi.single i 1) * scorePrimitive ε (u x)

set_option maxHeartbeats 600000 in
private theorem cutoff_score_sq_tendsto (u : E d → ℝ) (g : E d → E d) (hu : MemLp u 2 volume)
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume) [IsProbabilityMeasure (sqDensity u)]
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (i : Fin d) :
    Tendsto (fun R : ℕ => ∫ x, (cutoffScore u g ε R x i -
        scorePrimitiveSlope ε (u x) * g x i) ^ 2 ∂(sqDensity u)) atTop (𝓝 0) := by
  let U (x : E d) := scorePrimitiveSlope ε (u x) * g x i
  let W (x : E d) := scorePrimitive ε (u x)
  let χ (R : ℕ) := (scoreCutoff (Fin d) R : E d → ℝ)
  let C (R : ℕ) (x : E d) := fderiv ℝ (χ R) x (Pi.single i 1)
  have hac : sqDensity u ≪ volume := withDensity_absolutelyContinuous _ _
  have hUm : AEStronglyMeasurable U (sqDensity u) := by
    apply AEStronglyMeasurable.mono_ac hac
    exact (((scorePrimitiveSlope_continuous hε).measurable.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable.mul (hg i).aestronglyMeasurable)
  have hWm : AEStronglyMeasurable W (sqDensity u) := by
    apply AEStronglyMeasurable.mono_ac hac
    exact (((scorePrimitive_contDiff hε).continuous.measurable.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable)
  have hUi : Integrable (fun x => U x ^ 2) (sqDensity u) :=
    regularized_score_square_integrable u _ hu (hg i) hε
  obtain ⟨B, hB, hCb⟩ := scoreCutoff_derivative_bound (ι := Fin d) i
  have hC (R : ℕ) : Continuous (C R) :=
    (((scoreCutoff (Fin d) R).contDiff (n := 1)).continuous_fderiv (by simp)).clm_apply continuous_const
  let M := -Real.log ε
  have hM : 0 ≤ M := (abs_nonneg _).trans (scorePrimitive_bound hε hε₁ 0)
  have hTb (R : ℕ) (x : E d) :
      ‖(cutoffScore u g ε R x i - U x)^2‖ ≤ 2 * U x ^ 2 + 2 * (B * M)^2 := by
    have hχ0 := (scoreCutoff (Fin d) R).nonneg (x := x)
    have hχ1 := (scoreCutoff (Fin d) R).le_one (x := x)
    have hχ : |χ R x - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₁ : |(χ R x - 1) * U x| ≤ |U x| := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hχ (abs_nonneg (U x))
    have h₂ : |C R x * W x| ≤ B * M := by
      rw [abs_mul]
      exact mul_le_mul (by exact Real.norm_eq_abs _ ▸ hCb R x)
        (scorePrimitive_bound hε hε₁ (u x)) (abs_nonneg _) hB
    have h₁' := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    have h₂' := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    simp only [sq_abs] at h₁' h₂'
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hab : cutoffScore u g ε R x i - U x = (χ R x - 1) * U x + C R x * W x := by
      dsimp only [cutoffScore, χ, C, U, W]
      ring
    rw [hab]
    nlinarith only [h₁', h₂', sq_nonneg ((χ R x - 1) * U x - C R x * W x)]
  have hh : Tendsto (fun R : ℕ => ∫ x, (cutoffScore u g ε R x i - U x)^2 ∂(sqDensity u)) atTop
      (𝓝 (∫ _ : E d, (0 : ℝ) ∂(sqDensity u))) := by
    have hi : Integrable (fun x => 2 * U x ^ 2 + 2 * (B * M)^2) (sqDensity u) :=
      (hUi.const_mul 2).add (integrable_const _)
    refine tendsto_integral_of_dominated_convergence (fun x => 2 * U x ^ 2 + 2 * (B * M)^2)
      (fun R => ?_) hi (fun R => ae_of_all _ (hTb R)) ?_
    · exact ((((scoreCutoff (Fin d) R).continuous.aestronglyMeasurable.mul hUm).add
        ((hC R).aestronglyMeasurable.mul hWm)).sub hUm).pow 2
    · refine ae_of_all _ fun x => ?_
      exact tendsto_const_nhds.congr' ((scoreCutoff_eventually (ι := Fin d) x).mono fun R hR => by
        change (0 : ℝ) = (cutoffScore u g ε R x i - U x)^2
        simp [cutoffScore, U, hR.1, hR.2])
  simpa [U] using hh

private def smoothCutoffLog (v : E d → ℝ) (ε : ℝ) (R : ℕ) (x : E d) : ℝ :=
  scoreCutoff (Fin d) R x * scorePrimitive ε (v x)

private theorem gradient_smoothCutoffLog (v : E d → ℝ) (hv : ContDiff ℝ ∞ v)
    {ε : ℝ} (hε : 0 < ε) (R : ℕ) (x : E d) (i : Fin d) :
    posteriorTestGradient (smoothCutoffLog v ε R) x i =
      cutoffScore v (posteriorTestGradient v) ε R x i := by
  let χ := (scoreCutoff (Fin d) R : E d → ℝ)
  have hχ : DifferentiableAt ℝ χ x := ((scoreCutoff (Fin d) R).contDiff (n := 1)).differentiable (by simp) x
  have hp := (scorePrimitive_hasDerivAt hε (v x)).comp_hasFDerivAt x
    ((hv.differentiable (by simp) x).hasFDerivAt)
  unfold posteriorTestGradient cutoffScore smoothCutoffLog
  change fderiv ℝ (fun z => χ z * (scorePrimitive ε ∘ v) z) x (Pi.single i 1) = _
  rw [fderiv_fun_mul hχ hp.differentiableAt, hp.fderiv]
  simp [χ, smul_eq_mul]
  ring

private theorem smoothCutoffLog_smooth (v : E d → ℝ) (hv : ContDiff ℝ ∞ v)
    {ε : ℝ} (hε : 0 < ε) (R : ℕ) : ContDiff ℝ ∞ (smoothCutoffLog v ε R) :=
  (scoreCutoff (Fin d) R).contDiff.mul ((scorePrimitive_contDiff hε).comp hv)

private theorem regularized_score_memLp (u g : E d → ℝ) (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun x => scorePrimitiveSlope ε (u x) * g x) 2 (sqDensity u) := by
  apply (memLp_two_iff_integrable_sq ?_).2 (regularized_score_square_integrable u g hu hg hε)
  exact AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
    (((scorePrimitiveSlope_continuous hε).measurable.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable.mul hg.aestronglyMeasurable)

private theorem cutoff_score_memLp (u : E d → ℝ) (g : E d → E d)
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (fun x => g x i) 2 volume)
    [IsProbabilityMeasure (sqDensity u)] {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (R : ℕ) (i : Fin d) :
    MemLp (fun x => cutoffScore u g ε R x i) 2 (sqDensity u) := by
  let χ := (scoreCutoff (Fin d) R : E d → ℝ)
  let B (x : E d) := fderiv ℝ χ x (Pi.single i 1)
  let W (x : E d) := scorePrimitive ε (u x)
  let U (x : E d) := scorePrimitiveSlope ε (u x) * g x i
  have hU : MemLp U 2 (sqDensity u) := regularized_score_memLp u _ hu (hg i) hε
  have hχ : ∀ x, |χ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg ((scoreCutoff (Fin d) R).nonneg)]
    exact (scoreCutoff (Fin d) R).le_one
  have huχ : MemLp (fun x => χ x * U x) 2 (sqDensity u) := by
    refine hU.of_le ((scoreCutoff (Fin d) R).continuous.aestronglyMeasurable.mul
      hU.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    change |χ x| * |U x| ≤ ‖U x‖
    rw [Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ x) (abs_nonneg (U x))
  obtain ⟨C, hC, hCb⟩ := scoreCutoff_derivative_bound (ι := Fin d) i
  have hb : Continuous B :=
    (((scoreCutoff (Fin d) R).contDiff (n := 1)).continuous_fderiv (by simp)).clm_apply continuous_const
  have hW : AEStronglyMeasurable W (sqDensity u) :=
    AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
      (((scorePrimitive_contDiff hε).continuous.measurable.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable)
  have hbW : MemLp (fun x => B x * W x) 2 (sqDensity u) := by
    refine MemLp.of_bound (hb.aestronglyMeasurable.mul hW) (C * (-Real.log ε)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (by exact Real.norm_eq_abs _ ▸ hCb R x)
      (scorePrimitive_bound hε hε₁ (u x)) (abs_nonneg _) hC
  exact huχ.add hbW

private theorem tendsto_integral_sq_sub_toLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hconv : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g))) :
    Tendsto (fun n => ∫ x, (f n x - g x)^2 ∂μ) atTop (𝓝 0) := by
  have hh := (hconv.sub_const (hg.toLp g)).norm.pow 2
  simp only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  rw [← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ((hf n).sub hg).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]

set_option maxHeartbeats 650000 in
private theorem smooth_cutoff_sq_tendsto (u : E d → ℝ) (g : E d → E d)
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (fun x => g x i) 2 volume)
    [IsProbabilityMeasure (sqDensity u)]
    (hloc : ∀ K : Set (E d), IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ x ∂volume, x ∈ K → u x ^ 2 ≤ B)
    (v : ℕ → E d → ℝ) (hv : ∀ n, ContDiff ℝ ∞ (v n))
    (hvg : ∀ n i, MemLp (fun x => posteriorTestGradient (v n) x i) 2 volume)
    (hcv : ∀ᵐ x ∂volume, Tendsto (fun n => v n x) atTop (𝓝 (u x)))
    (hcg : ∀ i, Tendsto (fun n => ∫ x, (posteriorTestGradient (v n) x i - g x i)^2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (R : ℕ) (i : Fin d) :
    Tendsto (fun n => ∫ x, (posteriorTestGradient (smoothCutoffLog (v n) ε R) x i -
      cutoffScore u g ε R x i)^2 ∂(sqDensity u)) atTop (𝓝 0) := by
  let χ := (scoreCutoff (Fin d) R : E d → ℝ)
  let C (x : E d) := fderiv ℝ χ x (Pi.single i 1)
  let U n x := χ x * scorePrimitiveSlope ε (v n x)
  let V n x := χ x * (scorePrimitiveSlope ε (v n x) - scorePrimitiveSlope ε (u x))
  let G n x := posteriorTestGradient (v n) x i
  let A n x := U n x * (G n x - g x i)
  let B n x := V n x * g x i
  let H n x := C x * (scorePrimitive ε (v n x) - scorePrimitive ε (u x))
  have hχ := (scoreCutoff (Fin d) R).continuous
  have hχa (x : E d) : |χ x| ≤ 1 := by
    rw [abs_of_nonneg ((scoreCutoff (Fin d) R).nonneg)]
    exact (scoreCutoff (Fin d) R).le_one
  have hχs : HasCompactSupport χ := (scoreCutoff (Fin d) R).hasCompactSupport
  obtain ⟨L, hL, hloc'⟩ := hloc (tsupport χ) hχs
  have hχz : ∀ x, x ∉ tsupport χ → χ x = 0 := fun x h => image_eq_zero_of_notMem_tsupport h
  let K := ε⁻¹ + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hup (n : ℕ) (x : E d) : |U n x| ≤ K := by
    rw [show U n x = χ x * scorePrimitiveSlope ε (v n x) from rfl, abs_mul]
    simpa only [one_mul] using mul_le_mul (hχa x)
      (scorePrimitiveSlope_bound hε hε₁ (v n x)) (abs_nonneg _) zero_le_one
  have hA := fun n => local_weighted_sq u hu (tsupport χ) hL hK hloc' (U n)
    (fun x => G n x - g x i) ((hχ.mul ((scorePrimitiveSlope_continuous hε).comp (hv n).continuous)).aestronglyMeasurable) ((hvg n i).sub (hg i))
    (fun x hx => by simp [U, hχz x hx]) (hup n)
  have hAt : Tendsto (fun n => ∫ x, A n x ^ 2 ∂(sqDensity u)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _)
      (fun n => (hA n).2) ?_
    simpa only [mul_zero] using (hcg i).const_mul (L * K ^ 2)
  let ζ := sqDensity u
  have hac : ζ ≪ volume := withDensity_absolutelyContinuous _ _
  have hcv' : ∀ᵐ x ∂ζ, Tendsto (fun n => v n x) atTop (𝓝 (u x)) := hac hcv
  have hmm : AEStronglyMeasurable u ζ := AEStronglyMeasurable.mono_ac hac hu.aestronglyMeasurable
  have hmG : AEStronglyMeasurable (fun x => g x i) ζ :=
    AEStronglyMeasurable.mono_ac hac (hg i).aestronglyMeasurable
  have hmB (n : ℕ) : AEStronglyMeasurable (B n) ζ :=
    (hχ.aestronglyMeasurable.mul ((((scorePrimitiveSlope_continuous hε).comp (hv n).continuous).aestronglyMeasurable).sub (((scorePrimitiveSlope_continuous hε).measurable.comp_aemeasurable hmm.aemeasurable).aestronglyMeasurable))).mul hmG
  have hboundB (n : ℕ) (x : E d) : ‖B n x ^ 2‖ ≤ (2 * K)^2 * (χ x * g x i)^2 := by
    have h : |scorePrimitiveSlope ε (v n x) - scorePrimitiveSlope ε (u x)| ≤ 2 * K :=
      (abs_sub _ _).trans (by linarith [scorePrimitiveSlope_bound hε hε₁ (v n x),
        scorePrimitiveSlope_bound hε hε₁ (u x)])
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hh
    rw [Real.norm_of_nonneg (sq_nonneg _), show B n x ^ 2 =
      (scorePrimitiveSlope ε (v n x) - scorePrimitiveSlope ε (u x))^2 * (χ x * g x i)^2 by
        dsimp only [B, V]; ring]
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  have hBboundI : Integrable (fun x => (2 * K)^2 * (χ x * g x i)^2) ζ :=
    ((local_weighted_sq u hu _ hL zero_le_one hloc' χ (fun x => g x i)
      hχ.aestronglyMeasurable (hg i) hχz hχa).1).const_mul _
  have hBt : Tendsto (fun n => ∫ x, B n x ^ 2 ∂ζ) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (f := fun _ => 0) (fun x => (2 * K)^2 * (χ x * g x i)^2)
      (fun n => (hmB n).pow 2) hBboundI (fun n => ae_of_all _ (hboundB n)) ?_
    · simpa using ht
    · filter_upwards [hcv'] with x hx
      have hh := (scorePrimitiveSlope_continuous hε).continuousAt.tendsto.comp hx
      have hsub := (hh.sub_const (scorePrimitiveSlope ε (u x))).const_mul (χ x)
      simpa [B, V] using (hsub.mul_const (g x i)).pow 2
  have hCc : Continuous C :=
    (((scoreCutoff (Fin d) R).contDiff (n := 1)).continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨L', hL', hCb⟩ := scoreCutoff_derivative_bound (ι := Fin d) i
  let J := -Real.log ε
  have hJ0 : 0 ≤ J := (abs_nonneg _).trans (scorePrimitive_bound hε hε₁ 0)
  have hboundH (n : ℕ) (x : E d) : ‖H n x ^ 2‖ ≤ (L' * (2 * J)) ^ 2 := by
    have h : |H n x| ≤ L' * (2 * J) := by
      rw [show H n x = C x * (scorePrimitive ε (v n x) - scorePrimitive ε (u x)) from rfl, abs_mul]
      exact mul_le_mul (by exact Real.norm_eq_abs _ ▸ hCb R x) ((abs_sub _ _).trans (by
        linarith [scorePrimitive_bound hε hε₁ (v n x), scorePrimitive_bound hε hε₁ (u x)]))
        (abs_nonneg _) hL'
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [Real.norm_of_nonneg (sq_nonneg (H n x))]
    simpa only [sq_abs] using hh
  have hmH (n : ℕ) : AEStronglyMeasurable (H n) ζ := hCc.aestronglyMeasurable.mul
    ((((scorePrimitive_contDiff hε).continuous.comp (hv n).continuous).aestronglyMeasurable).sub
      (((scorePrimitive_contDiff hε).continuous.measurable.comp_aemeasurable hmm.aemeasurable).aestronglyMeasurable))
  have hHt : Tendsto (fun n => ∫ x, H n x ^ 2 ∂ζ) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (μ := ζ) (f := fun _ => 0)
      (fun _ => (L' * (2 * J)) ^ 2) (fun n => (hmH n).pow 2)
      (integrable_const _) (fun n => ae_of_all _ (hboundH n)) ?_
    · simpa using ht
    · filter_upwards [hcv'] with x hx
      have hh := (scorePrimitive_contDiff hε).continuous.continuousAt.tendsto.comp hx
      simpa [H] using ((hh.sub_const (scorePrimitive ε (u x))).const_mul (C x )).pow 2
  have hsum (n : ℕ) :
      (∫ x, (posteriorTestGradient (smoothCutoffLog (v n) ε R) x i - cutoffScore u g ε R x i)^2 ∂ζ) ≤
        3 * ((∫ x, A n x ^ 2 ∂ζ) + (∫ x, B n x ^ 2 ∂ζ) + ∫ x, H n x ^ 2 ∂ζ) := by
    have ia : Integrable (fun x => A n x ^ 2) ζ := (hA n).1
    have ib : Integrable (fun x => B n x ^ 2) ζ := hBboundI.mono' ((hmB n).pow 2)
      (ae_of_all _ (hboundB n))
    have ih : Integrable (fun x => H n x ^ 2) ζ := (integrable_const _).mono' ((hmH n).pow 2)
      (ae_of_all _ (hboundH n))
    have hh := integral_mono_of_nonneg (ae_of_all _ fun x =>
      sq_nonneg (posteriorTestGradient (smoothCutoffLog (v n) ε R) x i - cutoffScore u g ε R x i))
      (((ia.add ib).add ih).const_mul 3)
      (ae_of_all _ fun x => by
        have he : posteriorTestGradient (smoothCutoffLog (v n) ε R) x i - cutoffScore u g ε R x i =
            A n x + B n x + H n x := by
          rw [gradient_smoothCutoffLog (v n) (hv n) hε]
          dsimp only [cutoffScore, A, B, H, U, V, G, χ, C]
          ring
        change (posteriorTestGradient (smoothCutoffLog (v n) ε R) x i - cutoffScore u g ε R x i)^2
          ≤ 3 * (A n x ^ 2 + B n x ^ 2 + H n x ^ 2)
        rw [he]
        nlinarith [sq_nonneg (A n x - B n x), sq_nonneg (A n x - H n x), sq_nonneg (B n x - H n x)])
    have hsplit₂ : (∫ x, A n x ^ 2 + B n x ^ 2 + H n x ^ 2 ∂ζ) =
        (∫ x, A n x ^ 2 ∂ζ) + (∫ x, B n x ^ 2 ∂ζ) + ∫ x, H n x ^ 2 ∂ζ := by
      have hiab : Integrable (fun x => A n x ^ 2 + B n x ^ 2) ζ := ia.add ib
      rw [integral_add hiab ih, integral_add ia ib]
    have hsplit : (∫ x, 3 * (A n x ^ 2 + B n x ^ 2 + H n x ^ 2) ∂ζ) =
        3 * ((∫ x, A n x ^ 2 ∂ζ) + (∫ x, B n x ^ 2 ∂ζ) + ∫ x, H n x ^ 2 ∂ζ) := by
      rw [integral_const_mul, hsplit₂]
    exact hh.trans_eq hsplit
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) hsum ?_
  simpa only [add_zero, mul_zero] using ((hAt.add hBt).add hHt).const_mul 3


set_option maxHeartbeats 650000 in
/-- Compact smooth gradients approximate the square-root score in the
actual source L² norm when the density is locally essentially bounded.
This is Lemma 4, under the paper's Sobolev and local density hypotheses. -/
theorem compact_score_gradient_approximation [Nonempty (Fin d)]
    (hF : FriedrichsApproximationL2 (Fin d))
    (u : E d → ℝ) (g : E d → E d) (hu : MemLp u 2 volume)
    (hg : ∀ i, MemLp (fun x => g x i) 2 volume) (hweak : HasWeakGradient u g)
    [hprob : IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (u x ^ 2)))]
    (hloc : ∀ K : Set (E d), IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ x ∂volume, x ∈ K → u x ^ 2 ≤ B) (η : ℝ) (hη : 0 < η) :
    ∃ φ : E d → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x, squaredError (posteriorTestGradient φ x) (fun i => 2 * g x i / u x)
        ∂volume.withDensity (fun x => ENNReal.ofReal (u x ^ 2))) < η := by
  let ζ := sqDensity u
  letI : IsProbabilityMeasure ζ := hprob
  let S (x : E d) (i : Fin d) := 2 * g x i / u x
  let U (ε : ℝ) (x : E d) (i : Fin d) := scorePrimitiveSlope ε (u x) * g x i
  have hS : ∀ i, MemLp (fun x => S x i) 2 ζ := square_root_score_memLp u g hu hg
  have hεt : Tendsto (fun ε => ∑ i : Fin d, ∫ x, (U ε x i - S x i)^2 ∂ζ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin d))
      (fun i _ => regularized_score_weighted_sq_tendsto_zero u (fun x => g x i) hu (hg i))
    simpa only [Finset.sum_const_zero, U, S, ζ, sqDensity] using h
  have hεpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hεle : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1 :=
    ((tendsto_order.1 (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds)).2 1 zero_lt_one).mono fun _ h => h.le
  obtain ⟨ε, hε, hε₁, hεerr⟩ := (hεpos.and (hεle.and
    ((tendsto_order.1 hεt).2 (η / 16) (by positivity)))).exists
  have hU : ∀ i, MemLp (fun x => U ε x i) 2 ζ := fun i =>
    regularized_score_memLp u (fun x => g x i) hu (hg i) hε
  have hRt : Tendsto (fun R : ℕ => ∑ i : Fin d,
      ∫ x, (cutoffScore u g ε R x i - U ε x i)^2 ∂ζ) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ
      (fun i _ => cutoff_score_sq_tendsto u g hu hg hε hε₁ i))
  obtain ⟨R, hRerr⟩ := ((tendsto_order.1 hRt).2 (η / 16) (by positivity)).exists
  have hT : ∀ i, MemLp (fun x => cutoffScore u g ε R x i) 2 ζ :=
    fun i => cutoff_score_memLp u g hu hg hε hε₁ R i
  obtain ⟨v, hv0, hv1, hv, hv0t, hv1t⟩ := hF u g hu hg hweak
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨k, hk, hkv⟩ := (tendstoInMeasure_of_tendsto_Lp hv0t).exists_seq_tendsto_ae
  have hkv' : ∀ᵐ x ∂volume, Tendsto (fun n => v (k n) x) atTop (𝓝 (u x)) := by
    have heq : ∀ᵐ x ∂volume, ∀ n, (hv0 (k n)).toLp (v (k n)) x = v (k n) x :=
      ae_all_iff.mpr fun n => (hv0 (k n)).coeFn_toLp
    filter_upwards [hkv, heq, hu.coeFn_toLp] with x hx hxeq hxu
    simpa only [hxeq, hxu] using hx
  have hvg (i : Fin d) : Tendsto (fun n =>
      ∫ x, (posteriorTestGradient (v (k n)) x i - g x i)^2) atTop (𝓝 0) :=
    tendsto_integral_sq_sub_toLp _ _ (fun n => hv1 i (k n)) (hg i)
      ((hv1t i).comp hk.tendsto_atTop)
  have hvt : Tendsto (fun n : ℕ => ∑ i : Fin d,
      ∫ x, (posteriorTestGradient (smoothCutoffLog (v (k n)) ε R) x i -
        cutoffScore u g ε R x i)^2 ∂ζ) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
      smooth_cutoff_sq_tendsto u g hu hg hloc (fun n => v (k n))
        (fun n => (hv (k n)).1) (fun n i => hv1 i (k n)) hkv' hvg hε hε₁ R i)
  obtain ⟨n, hnerr⟩ := ((tendsto_order.1 hvt).2 (η / 16) (by positivity)).exists
  let φ := smoothCutoffLog (v (k n)) ε R
  have hφ : ContDiff ℝ ∞ φ := smoothCutoffLog_smooth _ (hv (k n)).1 hε R
  have hφc : HasCompactSupport φ := (scoreCutoff (Fin d) R).hasCompactSupport.mul_right
  let A (x : E d) (i : Fin d) := posteriorTestGradient φ x i
  let T (x : E d) (i : Fin d) := cutoffScore u g ε R x i
  have hA (i : Fin d) : MemLp (fun x => A x i) 2 ζ := by
    have hcont := (posteriorTestGradient_contDiff φ hφ i).continuous
    obtain ⟨B, hB⟩ := (posteriorTestGradient_hasCompactSupport φ hφc i).exists_bound_of_continuous hcont
    exact MemLp.of_bound hcont.aestronglyMeasurable B (ae_of_all _ hB)
  have hcost (i : Fin d) :
      (∫ x, (A x i - S x i)^2 ∂ζ) ≤
        2 * (∫ x, (A x i - T x i)^2 ∂ζ) +
          4 * (∫ x, (T x i - U ε x i)^2 ∂ζ) + 4 * (∫ x, (U ε x i - S x i)^2 ∂ζ) := by
    have h₁ := integral_sq_error_two (fun x => A x i) (fun x => T x i) (fun x => S x i)
      ((hA i).sub (hT i)).integrable_sq ((hT i).sub (hS i)).integrable_sq
    have h₂ := integral_sq_error_two (fun x => T x i) (fun x => U ε x i) (fun x => S x i)
      ((hT i).sub (hU i)).integrable_sq ((hU i).sub (hS i)).integrable_sq
    linarith only [h₁,h₂]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcost i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hεerr' : (∑ i : Fin d, ∫ x, (U ε x i - S x i)^2 ∂ζ) < η / 16 := hεerr
  have hRerr' : (∑ i : Fin d, ∫ x, (T x i - U ε x i)^2 ∂ζ) < η / 16 := hRerr
  have hnerr' : (∑ i : Fin d, ∫ x, (A x i - T x i)^2 ∂ζ) < η / 16 := hnerr
  refine ⟨φ, hφ, hφc, ?_⟩
  change (∫ x, ∑ i : Fin d, (A x i - S x i)^2 ∂ζ) < η
  have hi (i : Fin d) : Integrable (fun x => (A x i - S x i)^2) ζ :=
    ((hA i).sub (hS i)).integrable_sq
  rw [integral_finsetSum _ fun i _ => hi i]
  linarith only [hs, hεerr', hRerr', hnerr', hη]


end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
