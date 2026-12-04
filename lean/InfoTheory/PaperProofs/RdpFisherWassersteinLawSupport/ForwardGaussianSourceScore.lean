import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianBayes
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.WeakScore

/-!
# Smoothing the actual weak score

The translated heat kernel can be used in the compact-test weak score
identity by smooth cutoffs and dominated convergence. The resulting
pointwise convolution is the conditional average of the source score.
-/

open MeasureTheory InformationTheory Filter
open scoped ContDiff Topology ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

theorem heatKernel_contDiff (t : ℝ) : ContDiff ℝ ∞ (heatKernel (d := d) t) := by
  simp only [funext (heatKernel_eq_exp (d := d) t), squaredError, Pi.zero_apply, sub_zero]
  fun_prop

theorem heatKernel_x_fderiv_coordinate {t : ℝ} (ht : 0 < t)
    (y x : Coordinates d) (i : Fin d) :
    fderiv ℝ (fun z => heatKernel t (y - z)) x (Pi.single i 1) =
      (y i - x i) / t * heatKernel t (y - x) := by
  let k (z : Coordinates d) := heatKernel t (y-z)
  have hK : ContDiff ℝ ∞ k := (heatKernel_contDiff t).comp (contDiff_const.sub contDiff_id)
  have hL : HasDerivAt (fun a : ℝ => x + a • (Pi.single i 1)) (Pi.single i 1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x)
  have hd : HasDerivAt (fun a : ℝ => k (x + a • Pi.single i 1))
      (fderiv ℝ k x (Pi.single i 1)) 0 :=
    (hK.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hL (by simp)
  have he : (fun a : ℝ => k (x + a • Pi.single i 1)) =
      (fun a : ℝ => heatKernel t (heatCoordinateShift (y - x) i (-a))) := by
    funext a
    change heatKernel t (y - (x + a • Pi.single i 1)) = _
    apply congrArg (heatKernel t)
    ext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heatCoordinateShift,
      Pi.single_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm] <;> ring
  have hN := (heatKernel_deriv_coordinate ht (y - x) i 0).comp_of_eq
    (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) (by simp)
  rw [he] at hd
  have hn : HasDerivAt (fun a => heatKernel t (heatCoordinateShift (y - x) i (-a)))
      ((y i - x i) / t * heatKernel t (y - x)) 0 := by
    have hv : (-((y - x) i + 0) / t * heatKernel t (heatCoordinateShift (y - x) i 0) * -1)
        = (y i - x i) / t * heatKernel t (y - x) := by
      simp only [heatCoordinateShift_zero, Pi.sub_apply]
      ring
    rw [hv] at hN
    exact hN
  exact hd.unique hn

private theorem weak_score_test_heatKernel (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (s : Coordinates d → Coordinates d) (hweak : HasWeakScore ξ s)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ) {t : ℝ} (ht : 0 < t)
    (y : Coordinates d) (i : Fin d) :
    (∫ x, s x i * heatKernel t (y-x) ∂ξ) =
      ∫ x, -(y i - x i) / t * heatKernel t (y-x) ∂ξ := by
  let k (x : Coordinates d) := heatKernel t (y-x)
  let l (x : Coordinates d) := (y i - x i) / t * k x
  let χ (n : ℕ) := (scoreCutoff (Fin d) n : Coordinates d → ℝ)
  let φ (n : ℕ) := fun x => χ n x * k x
  have hk : ContDiff ℝ ∞ k := (heatKernel_contDiff t).comp (contDiff_const.sub contDiff_id)
  have hφ (n : ℕ) : ContDiff ℝ ∞ (φ n) := ((scoreCutoff (Fin d) n).contDiff).mul hk
  have hφc (n : ℕ) : HasCompactSupport (φ n) := (scoreCutoff (Fin d) n).hasCompactSupport.mul_right
  have hsI := (hs i).integrable (by norm_num)
  let B := (1 / Real.sqrt (2 * Real.pi * t)) ^ d
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb (x : Coordinates d) : ‖k x‖ ≤ B := by
    rw [Real.norm_of_nonneg (heatKernel_pos ht _).le]
    exact heatKernel_le_scale ht _
  have hχ0 (n : ℕ) (x : Coordinates d) : ‖χ n x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (scoreCutoff (Fin d) n).nonneg]
    exact (scoreCutoff (Fin d) n).le_one
  have hleft : Tendsto (fun n => ∫ x, s x i * φ n x ∂ξ) atTop (𝓝 (∫ x, s x i * k x ∂ξ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖s x i‖ * B)
      (fun n => hsI.aestronglyMeasurable.mul (hφ n).continuous.aestronglyMeasurable)
      (hsI.norm.mul_const B) (fun n => ae_of_all _ fun x => ?_) ?_
    · change ‖s x i * (χ n x * k x)‖ ≤ ‖s x i‖ * B
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (hχ0 n x) (norm_nonneg _)).trans (by simpa only [one_mul] using hb x))
        (norm_nonneg _)
    · exact ae_of_all _ fun x => tendsto_const_nhds.congr' ((scoreCutoff_eventually x).mono fun n hn => by
        change s x i * k x = s x i * φ n x
        rw [show φ n x = k x by simp [φ, χ, hn.1]])
  obtain ⟨C, hC, hc⟩ := scoreCutoff_derivative_bound (ι := Fin d) i
  let L := B * (1 + 2 * t) / t
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hl (x : Coordinates d) : ‖l x‖ ≤ L := by
    rw [Real.norm_eq_abs, ← abs_neg]
    simpa only [l, k, L, neg_mul, neg_div, Pi.sub_apply] using heatKernel_deriv_bound ht (y-x) i
  let e : Coordinates d := Pi.single i (1 : ℝ)
  have hEq (n : ℕ) (x : Coordinates d) : fderiv ℝ (φ n) x e =
      χ n x * l x + fderiv ℝ (χ n) x e * k x := by
    have hχ : DifferentiableAt ℝ (χ n) x :=
      ((scoreCutoff (Fin d) n).contDiff (n := 1)).differentiable (by simp) x
    have hkd := (hk.differentiable (by simp) x)
    change fderiv ℝ (fun x => χ n x * k x) x e = _
    rw [fderiv_fun_mul hχ hkd]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have he : (fderiv ℝ k x) e = l x := heatKernel_x_fderiv_coordinate ht y x i
    rw [he, mul_comm (k x)]
  have hright : Tendsto (fun n => ∫ x, fderiv ℝ (φ n) x e ∂ξ) atTop (𝓝 (∫ x, l x ∂ξ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => L + C * B)
      (fun n => (((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun x => ?_) ?_
    · rw [hEq]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul]
      apply add_le_add
      · exact (mul_le_of_le_one_left (norm_nonneg _) (hχ0 n x)).trans (hl x)
      · exact mul_le_mul (hc n x) (hb x) (norm_nonneg _) hC
    · exact ae_of_all _ fun x => tendsto_const_nhds.congr' ((scoreCutoff_eventually x).mono fun n hn => by
        change l x = fderiv ℝ (φ n) x e
        rw [hEq, show χ n x = 1 from hn.1, show fderiv ℝ (χ n) x = 0 from hn.2]
        simp)
  have hH := tendsto_nhds_unique hleft (hright.neg.congr' (Eventually.of_forall fun n =>
    (hweak i (φ n) (hφ n) (hφc n)).symm))
  rw [← integral_neg] at hH
  simpa only [k, l, neg_mul, neg_div] using hH

/-- The smoothed score is the posterior average of the original weak score.
The weak identity only requires the compact-test integration by parts. -/
theorem forwardGaussianScore_eq_bayes_weakScore (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (s : Coordinates d → Coordinates d) (hweak : HasWeakScore ξ s)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ) {t : ℝ} (ht : 0 < t)
    (y : Coordinates d) (i : Fin d) :
    forwardGaussianScore ξ t y i = forwardGaussianBayes ξ t (fun x => s x i) y := by
  have hlog := (forwardGaussianDensity_deriv_coordinate ξ ht y i).log
    (by simpa only [heatCoordinateShift_zero] using (forwardGaussianDensity_pos ξ ht y).ne')
  rw [forwardGaussianScore, hlog.deriv, heatCoordinateShift_zero, forwardGaussianBayes, heatNumerator]
  congr 1
  rw [← weak_score_test_heatKernel ξ s hweak hs ht y i]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

/-- The Bayes formula also applies to a source statistic defined only up to
source-almost-everywhere equality. -/
theorem forwardGaussianBayes_ae_condExp_of_aemeasurable
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ] {t : ℝ} (ht : 0 < t)
    {f : Coordinates d → ℝ} (hfi : Integrable f ξ) :
    (fun p : Coordinates d × Coordinates d => forwardGaussianBayes ξ t f p.2) =ᵐ[forwardGaussianJoint ξ t]
      (forwardGaussianJoint ξ t)[(fun p : Coordinates d × Coordinates d => f p.1) |
        MeasurableSpace.comap Prod.snd inferInstance] := by
  let μ := forwardGaussianJoint ξ t
  let g := hfi.aemeasurable.mk f
  have hfg : f =ᵐ[ξ] g := hfi.aemeasurable.ae_eq_mk
  have hg : Measurable g := hfi.aemeasurable.measurable_mk
  have he (y : Coordinates d) :
      forwardGaussianBayes ξ t f y = forwardGaussianBayes ξ t g y := by
    unfold forwardGaussianBayes heatNumerator
    congr 1
    exact integral_congr_ae (hfg.mono fun x h => congrArg (fun v => heatKernel t (y-x) * v) h)
  have hp : MeasurePreserving Prod.fst μ ξ := ⟨measurable_fst, forwardGaussianJoint_fst ξ t⟩
  have hc := condExp_congr_ae (μ := μ)
    (m := MeasurableSpace.comap Prod.snd inferInstance) (hp.quasiMeasurePreserving.ae_eq_comp hfg)
  have ha : (fun p : Coordinates d × Coordinates d => forwardGaussianBayes ξ t f p.2)
      =ᵐ[μ] (fun p => forwardGaussianBayes ξ t g p.2) := ae_of_all _ (fun p => he p.2)
  exact ha.trans
    ((forwardGaussianBayes_ae_condExp ξ ht hg (hfi.congr hfg)).trans hc.symm)

theorem forwardGaussianScore_ae_condExp (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (s : Coordinates d → Coordinates d) (hweak : HasWeakScore ξ s)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ) {t : ℝ} (ht : 0 < t) (i : Fin d) :
    (fun p : Coordinates d × Coordinates d => forwardGaussianScore ξ t p.2 i)
      =ᵐ[forwardGaussianJoint ξ t]
      (forwardGaussianJoint ξ t)[(fun p : Coordinates d × Coordinates d => s p.1 i) |
        MeasurableSpace.comap Prod.snd inferInstance] := by
  simp_rw [forwardGaussianScore_eq_bayes_weakScore ξ s hweak hs ht]
  exact forwardGaussianBayes_ae_condExp_of_aemeasurable ξ ht ((hs i).integrable (by norm_num))

private theorem squared_error_integral_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → Coordinates d} (hu : ∀ i, MemLp (fun p => U p i) 2 μ)
    (hv : ∀ i, MemLp (fun p => V p i) 2 μ) :
    (∫ p, squaredError (U p) (V p) ∂μ) = ∑ i, ∫ p, (U p i - V p i)^2 ∂μ :=
  integral_finsetSum _ fun i _ => ((hu i).sub (hv i)).integrable_sq

/-- The conditional weak score minimizes quadratic prediction error over
every measurable square-integrable statistic of the observation. -/
theorem forwardGaussianScore_projection (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (s : Coordinates d → Coordinates d) (hweak : HasWeakScore ξ s)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ) {t : ℝ} (ht : 0 < t)
    {f : Coordinates d → Coordinates d} (hf : Measurable f)
    (hf₂ : ∀ i, MemLp (fun y => f y i) 2 (forwardGaussianLaw ξ t)) :
    let μ := forwardGaussianJoint ξ t
    (∫ p, squaredError (s p.1) (f p.2) ∂μ) =
      (∫ p, squaredError (s p.1) (forwardGaussianScore ξ t p.2) ∂μ) +
        ∫ p, squaredError (forwardGaussianScore ξ t p.2) (f p.2) ∂μ := by
  let μ := forwardGaussianJoint ξ t
  let U (p : Coordinates d × Coordinates d) := s p.1
  let V (p : Coordinates d × Coordinates d) := f p.2
  let C (p : Coordinates d × Coordinates d) := reconstructionPosteriorMean μ U Prod.snd p
  let S (p : Coordinates d × Coordinates d) := forwardGaussianScore ξ t p.2
  have hp : MeasurePreserving Prod.fst μ ξ := ⟨measurable_fst, forwardGaussianJoint_fst ξ t⟩
  have hu (i : Fin d) : MemLp (fun p => U p i) 2 μ := (hs i).comp_measurePreserving hp
  have hv (i : Fin d) : MemLp (fun p => V p i) 2 μ := (hf₂ i).comp_of_map measurable_snd.aemeasurable
  have hc (i : Fin d) : MemLp (fun p => C p i) 2 μ := (hu i).condExp (by norm_num)
  have hfm (i : Fin d) : AEStronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance]
      (fun p => V p i) μ :=
    (((measurable_pi_apply i).comp hf).comp (comap_measurable Prod.snd)).aestronglyMeasurable
  have he (i : Fin d) : (fun p => S p i) =ᵐ[μ] (fun p => C p i) :=
    forwardGaussianScore_ae_condExp ξ s hweak hs ht i
  have hSC : S =ᵐ[μ] C := by
    filter_upwards [ae_all_iff.mpr he] with p hp using funext hp
  have h₁ : (∫ p, squaredError (U p) (S p) ∂μ) = ∫ p, squaredError (U p) (C p) ∂μ :=
    integral_congr_ae (hSC.mono fun p h => congrArg (squaredError (U p)) h)
  have h₂ : (∫ p, squaredError (S p) (V p) ∂μ) = ∫ p, squaredError (C p) (V p) ∂μ :=
    integral_congr_ae (hSC.mono fun p h => congrArg (fun v => squaredError v (V p)) h)
  change (∫ p, squaredError (U p) (V p) ∂μ) = _ + _
  rw [h₁, h₂, squared_error_integral_sum hu hv, squared_error_integral_sum hu hc,
    squared_error_integral_sum hc hv]
  exact conditional_distortion_decomposition measurable_snd.comap_le μ U V hu hv hfm

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
