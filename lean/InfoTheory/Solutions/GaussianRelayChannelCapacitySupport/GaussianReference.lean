import InfoTheory.Bridge.GaussianConverse
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianScalarKL

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.Solutions.GaussianRelayChannelCapacitySupport

open Bridge (prod_withDensity_eq map_withDensity_of_measurePreserving toNNReal_ne_zero_of_pos'
  gaussianPDF_eq_ofReal_gaussianPdf1D log_gaussianPdf1D gaussianPdf1D_pos)

noncomputable def vectorGaussian {n : ℕ} (m v : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => gaussianReal (m i) (v i).toNNReal

instance {n : ℕ} (m v : Fin n → ℝ) : IsProbabilityMeasure (vectorGaussian m v) := by
  unfold vectorGaussian
  infer_instance

private theorem vectorGaussian_density : ∀ {n : ℕ} (m v : Fin n → ℝ) (hv : ∀ i, 0 < v i),
    vectorGaussian m v = volume.withDensity
      (fun y : Fin n → ℝ => ∏ i, gaussianPDF (m i) (v i).toNNReal (y i))
  | 0, m, v, _ => by
    unfold vectorGaussian
    have h1 : (fun z : Fin 0 → ℝ => ∏ i : Fin 0, gaussianPDF (m i) (v i).toNNReal (z i)) = 1 := by
      funext z
      simp
    rw [h1, withDensity_one]
    ext s _
    change Measure.pi (fun i : Fin 0 => gaussianReal (m i) (v i).toNNReal) s =
      Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) s
    by_cases hs : (Fin.elim0 : Fin 0 → ℝ) ∈ s
    · have hsu : s = Set.univ := by ext x; simp [Subsingleton.elim x Fin.elim0, hs]
      rw [hsu]
      simp
    · have hse : s = ∅ := by ext x; simp [Subsingleton.elim x Fin.elim0, hs]
      rw [hse]
      simp
  | n + 1, m, v, hv => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let m' := fun i : Fin n => m i.succ
    let v' := fun i : Fin n => v i.succ
    have h1 : MeasurePreserving e (vectorGaussian m v)
        ((gaussianReal (m 0) (v 0).toNNReal).prod (vectorGaussian m' v')) :=
      measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) => gaussianReal (m i) (v i).toNNReal) 0
    have h2 : MeasurePreserving e (volume : Measure (Fin (n + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hih := vectorGaussian_density m' v' (fun i => hv i.succ)
    have hg := gaussianReal_of_var_ne_zero (m 0) (toNNReal_ne_zero_of_pos' (hv 0))
    have hf : Measurable (gaussianPDF (m 0) (v 0).toNNReal) := measurable_gaussianPDF _ _
    have hg' : Measurable (fun z : Fin n → ℝ => ∏ i, gaussianPDF (m' i) (v' i).toNNReal (z i)) :=
      Finset.measurable_prod _ (fun i _ => (measurable_gaussianPDF _ _).comp (measurable_pi_apply i))
    haveI : SigmaFinite (volume.withDensity (gaussianPDF (m 0) (v 0).toNNReal)) :=
      hg ▸ inferInstance
    haveI : SigmaFinite (volume.withDensity
        (fun z : Fin n → ℝ => ∏ i, gaussianPDF (m' i) (v' i).toNNReal (z i))) :=
      hih ▸ inferInstance
    have hprod : (gaussianReal (m 0) (v 0).toNNReal).prod (vectorGaussian m' v') =
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))).withDensity
          (fun p => gaussianPDF (m 0) (v 0).toNNReal p.1 *
            ∏ i, gaussianPDF (m' i) (v' i).toNNReal (p.2 i)) := by
      rw [hg, hih]
      exact prod_withDensity_eq volume volume hf hg'
    have hpush := map_withDensity_of_measurePreserving e.symm h2.symm
      (f := fun p : ℝ × (Fin n → ℝ) => gaussianPDF (m 0) (v 0).toNNReal p.1 *
        ∏ i, gaussianPDF (m' i) (v' i).toNNReal (p.2 i))
      ((hf.comp measurable_fst).mul (hg'.comp measurable_snd))
    rw [← hprod, ← h1.map_eq, Measure.map_map e.symm.measurable e.measurable] at hpush
    simp only [MeasurableEquiv.symm_comp_self, Measure.map_id] at hpush
    rw [hpush]
    congr 1
    funext z
    rw [Fin.prod_univ_succ]
    simp [e, m', v', Fin.insertNthEquiv, Fin.tail]

theorem vectorGaussian_unit_shift {n : ℕ} (m : Fin n → ℝ) :
    (awgnNoise n 1).map (fun z => m + z) = vectorGaussian m (fun _ => 1) := by
  unfold awgnNoise vectorGaussian
  simp only [Real.toNNReal_one]
  have h (i : Fin n) :
      (gaussianReal 0 1).map (fun z => m i + z) = gaussianReal (m i) 1 := by
    rw [gaussianReal_map_const_add, zero_add]
  haveI (i : Fin n) : SigmaFinite ((gaussianReal 0 1).map (fun z => m i + z)) :=
    (h i).symm ▸ inferInstance
  change (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun z i => m i + z i) = _
  rw [Measure.pi_map_pi (f := fun i z => m i + z) (fun i => (by fun_prop : Measurable _).aemeasurable)]
  simp only [h]

noncomputable def vectorReferenceLLR {n : ℕ} (m v y : Fin n → ℝ) : ℝ :=
  ∑ i, ((1 / 2) * Real.log (v i) - (y i - m i)^2 / 2 + (y i)^2 / (2 * v i))

theorem measurable_vectorReferenceLLR {n : ℕ} (m v : Fin n → ℝ) :
    Measurable (vectorReferenceLLR m v) := by
  unfold vectorReferenceLLR
  fun_prop

theorem vectorReference_withDensity {n : ℕ} (m v : Fin n → ℝ) (hv : ∀ i, 0 < v i) :
    vectorGaussian 0 v = (vectorGaussian m (fun _ => 1)).withDensity
      (fun y => ENNReal.ofReal (Real.exp (-vectorReferenceLLR m v y))) := by
  rw [vectorGaussian_density m _ (fun _ => zero_lt_one), vectorGaussian_density 0 v hv,
    ← withDensity_mul volume
      (f := fun y : Fin n → ℝ => ∏ i, gaussianPDF (m i) (Real.toNNReal 1) (y i))
      (g := fun y => ENNReal.ofReal (Real.exp (-vectorReferenceLLR m v y)))
      (Finset.measurable_prod _ fun i _ => (measurable_gaussianPDF _ _).comp (measurable_pi_apply i))
      (by
        exact (measurable_vectorReferenceLLR m v).neg.exp.ennreal_ofReal)]
  congr 1
  funext y
  simp only [Pi.mul_apply, vectorReferenceLLR, ← Finset.sum_neg_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.zero_apply, Real.toNNReal_one]
  rw [gaussianPDF_eq_ofReal_gaussianPdf1D (hv i).le]
  have hpdf : gaussianPDF (m i) 1 (y i) = ENNReal.ofReal (gaussianPDFReal 0 1 (y i - m i)) := by
    unfold gaussianPDF
    rw [gaussianPDFReal_sub, zero_add]
  rw [hpdf, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  apply congrArg ENNReal.ofReal
  have h1 : 0 < gaussianPDFReal 0 1 (y i - m i) := gaussianPDFReal_pos _ _ _ one_ne_zero
  have h2 : 0 < gaussianPdf1D (v i) (y i) := gaussianPdf1D_pos (hv i) _
  have hd : gaussianPDFReal 0 1 (y i - m i) = gaussianPdf1D 1 (y i - m i) := by
    unfold gaussianPdf1D
    simp [gaussianPDFReal_def, div_eq_inv_mul]
  apply Real.log_injOn_pos h2 (mul_pos h1 (Real.exp_pos _))
  change Real.log (gaussianPdf1D (v i) (y i)) =
    Real.log (gaussianPDFReal 0 1 (y i - m i) *
      Real.exp (-((1 / 2) * Real.log (v i) - (y i - m i)^2 / 2 + (y i)^2 / (2 * v i))))
  rw [Real.log_mul h1.ne' (Real.exp_pos _).ne', hd, Real.log_exp,
    log_gaussianPdf1D (hv i), log_gaussianPdf1D zero_lt_one, Real.log_mul (by positivity) (hv i).ne']
  simp <;> ring

theorem vectorReference_integral {n : ℕ} (m v : Fin n → ℝ) (hv : ∀ i, 0 < v i) :
    Integrable (vectorReferenceLLR m v) (vectorGaussian m (fun _ => 1)) ∧
      (∫ y, vectorReferenceLLR m v y ∂(vectorGaussian m (fun _ => 1))) =
        ∑ i, ((1 / 2) * Real.log (v i) - 1 / 2 + (1 + (m i)^2) / (2 * v i)) := by
  let μ := vectorGaussian m (fun _ => 1)
  have hi (i : Fin n) (c : ℝ) : Integrable (fun y : Fin n → ℝ => (y i - c)^2) μ :=
    integrable_comp_eval (μ := fun i => gaussianReal (m i) 1)
      (InfoTheory.PaperProofs.CascadeRateDistortion.cascade_gaussian_scalar_second_moment (m i) c 1).1
  have hI (i : Fin n) (c : ℝ) : (∫ y : Fin n → ℝ, (y i - c)^2 ∂μ) = 1 + (m i - c)^2 := by
    show (∫ y : Fin n → ℝ, (y i - c)^2 ∂(Measure.pi fun i => gaussianReal (m i) 1)) = _
    rw [integral_comp_eval (μ := fun i => gaussianReal (m i) 1)
      (f := fun x => (x - c)^2) (by fun_prop)]
    exact (InfoTheory.PaperProofs.CascadeRateDistortion.cascade_gaussian_scalar_second_moment
      (m i) c 1).2
  have hs (i : Fin n) : Integrable (fun y : Fin n → ℝ =>
      ((1 / 2) * Real.log (v i) - (y i - m i)^2 / 2 + (y i)^2 / (2 * v i))) μ := by
    refine ((integrable_const _).sub ((hi i (m i)).div_const 2)).add ?_
    simpa only [sub_zero] using (hi i 0).div_const (2 * v i)
  refine ⟨integrable_finsetSum _ fun i _ => hs i, ?_⟩
  change (∫ y, vectorReferenceLLR m v y ∂μ) = _
  unfold vectorReferenceLLR
  rw [integral_finsetSum _ (fun i _ => hs i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz : Integrable (fun y : Fin n → ℝ => (y i)^2 / (2 * v i)) μ := by
    simpa only [sub_zero] using (hi i 0).div_const (2 * v i)
  let L : ℝ := (1 / 2) * Real.log (v i)
  have hsub : (∫ y : Fin n → ℝ, L - (y i - m i)^2 / 2 ∂μ) =
      (∫ _ : Fin n → ℝ, L ∂μ) - ∫ y : Fin n → ℝ, (y i - m i)^2 / 2 ∂μ :=
    integral_sub (integrable_const _) ((hi i (m i)).div_const 2)
  have hIsub : Integrable (fun y : Fin n → ℝ => L - (y i - m i)^2 / 2) μ :=
    (integrable_const _).sub ((hi i (m i)).div_const 2)
  change (∫ y, L - (y i - m i)^2 / 2 + (y i)^2 / (2 * v i) ∂μ) = _
  rw [integral_add hIsub hz, hsub, integral_const, integral_div, integral_div, hI i (m i)]
  have h0 := hI i 0
  simp only [sub_zero] at h0
  rw [h0]
  simp [L, measureReal_def]

end InfoTheory.Solutions.GaussianRelayChannelCapacitySupport
