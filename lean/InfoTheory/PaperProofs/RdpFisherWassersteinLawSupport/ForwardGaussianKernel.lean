import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ResidualStability
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Forward Gaussian kernel in information-theoretic coordinates

This module works with an arbitrary source probability measure on the
coordinate vector space and an independent isotropic Gaussian. The heat
density is the actual density of their sum.
-/

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

/-- The centered noise law with common coordinate variance `t`. -/
def heatNoise (d : ℕ) (t : ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 t.toNNReal)

instance heatNoise_isProbabilityMeasure (d : ℕ) (t : ℝ) : IsProbabilityMeasure (heatNoise d t) := by
  unfold heatNoise
  infer_instance

/-- Isotropic Gaussian density with respect to coordinate Lebesgue measure. -/
def heatKernel (t : ℝ) (z : Fin d → ℝ) : ℝ := ∏ i, gaussianPdf1D t (z i)

theorem heatKernel_eq_exp (t : ℝ) (z : Fin d → ℝ) :
    heatKernel t z = (1 / Real.sqrt (2 * Real.pi * t)) ^ d *
      Real.exp (-(squaredError z 0) / (2 * t)) := by
  unfold heatKernel gaussianPdf1D
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 1
  · simp
  · simp [squaredError, Finset.sum_div, ← Finset.sum_neg_distrib]

theorem heatKernel_pos {t : ℝ} (ht : 0 < t) (z : Fin d → ℝ) : 0 < heatKernel t z := by
  exact Finset.prod_pos fun i _ => Bridge.gaussianPdf1D_pos ht (z i)

theorem heatKernel_le_scale {t : ℝ} (ht : 0 < t) (z : Fin d → ℝ) :
    heatKernel t z ≤ (1 / Real.sqrt (2 * Real.pi * t)) ^ d := by
  rw [heatKernel_eq_exp]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (by positivity)

theorem heatKernel_continuous (t : ℝ) : Continuous (heatKernel (d := d) t) := by
  simp only [funext (heatKernel_eq_exp (d := d) t), squaredError, Pi.zero_apply, sub_zero]
  fun_prop

private theorem heatKernel_measurable_sub (t : ℝ) :
    Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => heatKernel t (p.2 - p.1)) :=
  (heatKernel_continuous t).measurable.comp (measurable_snd.sub measurable_fst)

theorem heatNoise_eq_density {t : ℝ} (ht : 0 < t) :
    heatNoise d t = volume.withDensity (fun z => ENNReal.ofReal (heatKernel t z)) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  have hS : MeasurableSet (Set.univ.pi s) := (measurableSet_pi Set.countable_univ).mpr
    (Or.inl fun i _ => hs i)
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  have he (z : Fin d → ℝ) : (Set.univ.pi s).indicator
      (fun w => ENNReal.ofReal (heatKernel t w)) z =
      ∏ i : Fin d, (s i).indicator (gaussianPDF 0 t.toNNReal) (z i) := by
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz, heatKernel,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => (Bridge.gaussianPdf1D_pos ht (z i)).le)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (Set.mem_univ_pi.mp hz i), gaussianPDF,
        Bridge.gaussianPdf1D_eq_gaussianPDFReal ht.le]
      rw [show (⟨t, ht.le⟩ : ℝ≥0) = t.toNNReal by
        ext
        exact (Real.coe_toNNReal _ ht.le).symm]
    · rw [Set.indicator_of_notMem hz]
      have hn : ¬ ∀ i : Fin d, z i ∈ s i := fun h => hz (Set.mem_univ_pi.mpr h)
      push Not at hn
      obtain ⟨i, hi⟩ := hn
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [he]
  rw [lintegral_volume_coordinate_prod _ (fun i => (measurable_gaussianPDF 0 t.toNNReal).indicator (hs i))]
  have ht0 : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_of_var_ne_zero 0 ht0, withDensity_apply _ (hs i), lintegral_indicator (hs i)]

/-- Every coordinate of the noise is square integrable. -/
theorem heatNoise_memLp (t : ℝ) (i : Fin d) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun z : Fin d → ℝ => z i) p (heatNoise d t) := by
  exact (memLp_id_gaussianReal' p hp).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 t.toNNReal) i)

theorem heatNoise_secondMoment {t : ℝ} (ht : 0 < t) :
    (∫ z, squaredError z 0 ∂heatNoise d t) = (d : ℝ) * t := by
  simp only [squaredError, Pi.zero_apply, sub_zero]
  rw [integral_finsetSum _ (fun i _ => (heatNoise_memLp t i 2 (by norm_num)).integrable_sq)]
  have hm (i : Fin d) : (∫ z : Fin d → ℝ, z i ^ 2 ∂heatNoise d t) = t := by
    change (∫ z : Fin d → ℝ, z i ^ 2 ∂Measure.pi (fun _ : Fin d => gaussianReal 0 t.toNNReal)) = t
    have h := integral_comp_eval (X := fun _ : Fin d => ℝ)
      (μ := fun _ : Fin d => gaussianReal 0 t.toNNReal) (i := i)
      (f := fun z : ℝ => z ^ 2) (by fun_prop)
    rw [h]
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := t.toNNReal)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa [Real.coe_toNNReal _ ht.le] using hv
  simp [hm]

/-- The independent source/noise pair. -/
def forwardGaussianInput (ξ : Measure (Fin d → ℝ)) (t : ℝ) :
    Measure ((Fin d → ℝ) × (Fin d → ℝ)) := ξ.prod (heatNoise d t)

/-- The forward joint law, in source/observation order. -/
def forwardGaussianJoint (ξ : Measure (Fin d → ℝ)) (t : ℝ) :
    Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  (forwardGaussianInput ξ t).map (fun p => (p.1, p.1 + p.2))

/-- The law of the actual forward observation. -/
def forwardGaussianLaw (ξ : Measure (Fin d → ℝ)) (t : ℝ) : Measure (Fin d → ℝ) :=
  (forwardGaussianJoint ξ t).map Prod.snd

/-- Gaussian convolution density for a probability source, including singular sources. -/
def forwardGaussianDensity (ξ : Measure (Fin d → ℝ)) (t : ℝ) (y : Fin d → ℝ) : ℝ :=
  ∫ x, heatKernel t (y - x) ∂ξ

theorem integrable_heatKernel_sub (ξ : Measure (Fin d → ℝ)) [IsFiniteMeasure ξ] {t : ℝ}
    (ht : 0 < t) (y : Fin d → ℝ) : Integrable (fun x => heatKernel t (y - x)) ξ := by
  apply (integrable_const ((1 / Real.sqrt (2 * Real.pi * t)) ^ d)).mono'
  · exact ((heatKernel_continuous t).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (heatKernel_pos ht (y - x)).le]
      exact heatKernel_le_scale ht _

theorem forwardGaussianDensity_pos (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ] {t : ℝ}
    (ht : 0 < t) (y : Fin d → ℝ) : 0 < forwardGaussianDensity ξ t y := by
  have hi := integrable_heatKernel_sub ξ ht y
  rw [forwardGaussianDensity, integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x => (heatKernel_pos ht (y - x)).le) hi]
  rw [show Function.support (fun x => heatKernel t (y - x)) = Set.univ by
    ext x; simp [(heatKernel_pos ht (y - x)).ne']]
  simp

theorem forwardGaussianJoint_fst (ξ : Measure (Fin d → ℝ)) (t : ℝ) :
    (forwardGaussianJoint ξ t).map Prod.fst = ξ := by
  unfold forwardGaussianJoint forwardGaussianInput
  rw [Measure.map_map measurable_fst (by fun_prop), show
    Prod.fst ∘ (fun p : (Fin d → ℝ) × (Fin d → ℝ) => (p.1, p.1 + p.2)) = Prod.fst from rfl,
    Measure.map_fst_prod, measure_univ, one_smul]

instance forwardGaussianJoint_isProbabilityMeasure (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ]
    (t : ℝ) : IsProbabilityMeasure (forwardGaussianJoint ξ t) := by
  unfold forwardGaussianJoint forwardGaussianInput
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

instance forwardGaussianLaw_isProbabilityMeasure (ξ : Measure (Fin d → ℝ)) [IsProbabilityMeasure ξ]
    (t : ℝ) : IsProbabilityMeasure (forwardGaussianLaw ξ t) :=
  (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance

private theorem lintegral_shear_at (K : (Fin d → ℝ) → ℝ≥0∞)
    (g : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞) (hK : Measurable K) (hg : Measurable g)
    (x : Fin d → ℝ) :
    (∫⁻ y, K (y - x) * g (x, y)) = ∫⁻ z, K z * g (x, x + z) := by
  let φ (y : Fin d → ℝ) := K (y - x) * g (x, y)
  have hx : Measurable (fun y : Fin d → ℝ => (x, y)) := measurable_const.prodMk measurable_id
  have hsub : Measurable (fun y : Fin d → ℝ => y - x) := measurable_id.sub_const x
  have hφ : Measurable φ := (hK.comp hsub).mul (hg.comp hx)
  have hh := (measurePreserving_add_left (volume : Measure (Fin d → ℝ)) x).lintegral_comp hφ
  exact hh.symm.trans (lintegral_congr fun z => by simp [φ])

set_option maxHeartbeats 600000 in
/-- The shear to the observation has conditional Lebesgue density given by the
translated heat kernel. -/
theorem forwardGaussianJoint_eq_density (ξ : Measure (Fin d → ℝ)) [IsFiniteMeasure ξ]
    {t : ℝ} (ht : 0 < t) :
    forwardGaussianJoint ξ t = (ξ.prod volume).withDensity
      (fun p => ENNReal.ofReal (heatKernel t (p.2 - p.1))) := by
  let F := fun p : (Fin d → ℝ) × (Fin d → ℝ) => (p.1, p.1 + p.2)
  have hF : Measurable F := by fun_prop
  have hK : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
    ENNReal.ofReal (heatKernel t (p.2 - p.1))) := ENNReal.measurable_ofReal.comp (heatKernel_measurable_sub t)
  have hK0 : Measurable (fun z : Fin d → ℝ => ENNReal.ofReal (heatKernel t z)) :=
    ENNReal.measurable_ofReal.comp (heatKernel_continuous t).measurable
  symm
  apply Measure.ext fun s hs => ?_
  let g : (Fin d → ℝ) × (Fin d → ℝ) → ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_const.indicator hs
  have he (μ : Measure ((Fin d → ℝ) × (Fin d → ℝ))) : (∫⁻ p, g p ∂μ) = μ s :=
    lintegral_indicator_one hs
  rw [← he ((ξ.prod volume).withDensity (fun p => ENNReal.ofReal (heatKernel t (p.2 - p.1)))),
    ← he (forwardGaussianJoint ξ t), lintegral_withDensity_eq_lintegral_mul _ hK hg,
    forwardGaussianJoint, forwardGaussianInput, lintegral_map hg hF]
  have hgF : Measurable (fun p => g (F p)) := hg.comp hF
  rw [lintegral_prod _ (hK.mul hg).aemeasurable, lintegral_prod _ hgF.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hprod : Measurable (fun z : Fin d → ℝ => (x, x + z)) :=
    measurable_const.prodMk (measurable_const.add measurable_id)
  have hx : Measurable (fun z => g (x, x + z)) := hg.comp hprod
  change (∫⁻ y, ENNReal.ofReal (heatKernel t (y - x)) * g (x, y)) =
    ∫⁻ z, g (x, x + z) ∂heatNoise d t
  rw [heatNoise_eq_density ht, lintegral_withDensity_eq_lintegral_mul _ hK0 hx]
  exact lintegral_shear_at _ g hK0 hg x

theorem forwardGaussianDensity_measurable (ξ : Measure (Fin d → ℝ)) [IsFiniteMeasure ξ]
    (t : ℝ) : Measurable (forwardGaussianDensity ξ t) :=
  (heatKernel_measurable_sub t).stronglyMeasurable.integral_prod_left'.measurable

private theorem lintegral_density_mul_const {μ : Measure (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ}
    (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f) (c : ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal (f x) * c ∂μ) = ENNReal.ofReal (∫ x, f x ∂μ) * c := by
  rw [lintegral_mul_const'' _ hf.aemeasurable.ennreal_ofReal, ofReal_integral_eq_lintegral_ofReal hf hf0]

set_option maxHeartbeats 600000 in
/-- The actual observation marginal, by Tonelli. -/
theorem forwardGaussianLaw_eq_density (ξ : Measure (Fin d → ℝ)) [IsFiniteMeasure ξ]
    {t : ℝ} (ht : 0 < t) :
    forwardGaussianLaw ξ t = volume.withDensity (fun y => ENNReal.ofReal (forwardGaussianDensity ξ t y)) := by
  have hK : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
    ENNReal.ofReal (heatKernel t (p.2 - p.1))) := ENNReal.measurable_ofReal.comp (heatKernel_measurable_sub t)
  have hm : Measurable (fun y => ENNReal.ofReal (forwardGaussianDensity ξ t y)) :=
    ENNReal.measurable_ofReal.comp (forwardGaussianDensity_measurable ξ t)
  apply Measure.ext fun s hs => ?_
  let g : (Fin d → ℝ) → ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_const.indicator hs
  have hgS : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => g p.2) :=
    hg.comp measurable_snd
  have he (μ : Measure (Fin d → ℝ)) : (∫⁻ p, g p ∂μ) = μ s := lintegral_indicator_one hs
  rw [← he (forwardGaussianLaw ξ t),
    ← he ((volume : Measure (Fin d → ℝ)).withDensity
      (fun y => ENNReal.ofReal (forwardGaussianDensity ξ t y))),
    forwardGaussianLaw, forwardGaussianJoint_eq_density ξ ht, lintegral_map hg measurable_snd,
    lintegral_withDensity_eq_lintegral_mul _ hK hgS,
    lintegral_prod_symm' _ (hK.mul hgS),
    lintegral_withDensity_eq_lintegral_mul _ hm hg]
  refine lintegral_congr fun y => ?_
  change (∫⁻ x, ENNReal.ofReal (heatKernel t (y-x)) * g y ∂ξ) =
    ENNReal.ofReal (forwardGaussianDensity ξ t y) * g y
  exact lintegral_density_mul_const (integrable_heatKernel_sub ξ ht y)
    (ae_of_all _ fun x => (heatKernel_pos ht (y - x)).le) (g y)

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
