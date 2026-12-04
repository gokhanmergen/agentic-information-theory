import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianEntropyBounds

/-!
# Entropy bound for any finite reconstruction codebook

A uniform mixture of isotropic Gaussian reference densities at the
reconstruction points bounds the source entropy. The argument applies to
an arbitrary coupling of the source and its reconstruction index.
-/

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

set_option maxHeartbeats 1000000 in
/-- A finite codebook costs at most the log of its cardinality in the
Gaussian entropy bound, even if the reconstruction is only coupled to the
source. All logarithms are natural. -/
theorem cascade_finite_output_entropy_bound {n : ℕ} {C : Type*} [Fintype C] [Nonempty C]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → EuclideanSpace ℝ (Fin n)) (hT : Measurable T)
    (sel : Ω → C) (g : C → EuclideanSpace ℝ (Fin n)) {v : ℝ} (hv : 0 < v)
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (hp : Measurable p) (hp₀ : ∀ x, 0 ≤ p x)
    (hLaw : μ.map T = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (hLog : Integrable (fun x => Real.log (p x)) (μ.map T))
    (hMom : Integrable (fun ω => ‖T ω - g (sel ω)‖ ^ 2) μ)
    (hVar : (∫ ω, ‖T ω - g (sel ω)‖ ^ 2 ∂μ) ≤ (n : ℝ) * v) :
    -(∫ x, Real.log (p x) ∂(μ.map T)) ≤
      Real.log (Fintype.card C) + (n : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1 * v) := by
  let E := EuclideanSpace ℝ (Fin n)
  let K : ℝ := Fintype.card C
  have hK : 0 < K := by
    change (0 : ℝ) < (Fintype.card C : ℝ)
    exact_mod_cast Fintype.card_pos (α := C)
  let G (c : C) (x : E) := gaussianBlockDensity v (x - g c)
  have hG (c : C) : Measurable (G c) :=
    (continuous_gaussianBlockDensity v).measurable.comp (measurable_id.sub_const (g c))
  have hG₀ (c : C) (x : E) : 0 < G c x := by unfold G gaussianBlockDensity; positivity
  have hGprob (c : C) : IsProbabilityMeasure
      (volume.withDensity fun x => ENNReal.ofReal (G c x)) := cascade_isotropic_reference_prob hv _
  let q : E → ℝ := fun x => (∑ c, G c x) / K
  have hq : Measurable q := (Finset.measurable_sum _ fun c _ => hG c).div_const K
  have hterm (c : C) (x : E) : G c x / K ≤ q x := by
    dsimp [q]
    exact div_le_div_of_nonneg_right (Finset.single_le_sum
      (f := fun c => G c x) (fun c _ => (hG₀ c x).le) (Finset.mem_univ c)) hK.le
  have hq₀ (x : E) : 0 < q x := by
    obtain ⟨c⟩ := ‹Nonempty C›
    exact (div_pos (hG₀ c x) hK).trans_le (hterm c x)
  have hqprob : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (q x)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, restrict_univ]
    have hr (x : E) : ENNReal.ofReal (q x) = ∑ c, ENNReal.ofReal (G c x) / ENNReal.ofReal K := by
      rw [show q x = ∑ c, G c x / K by simp [q, Finset.sum_div], ENNReal.ofReal_sum_of_nonneg]
      · exact Finset.sum_congr rfl (fun c _ => ENNReal.ofReal_div_of_pos hK)
      · exact fun c _ => div_nonneg (hG₀ c x).le hK.le
    simp_rw [hr]
    rw [lintegral_finsetSum]
    · have hGI (c : C) : ∫⁻ x, ENNReal.ofReal (G c x) = 1 := by
        have h := (hGprob c).measure_univ
        rwa [withDensity_apply _ MeasurableSet.univ, restrict_univ] at h
      simp_rw [div_eq_mul_inv, lintegral_mul_const _ (hG _).ennreal_ofReal, hGI, one_mul]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
      exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hK).ne' ENNReal.ofReal_ne_top
    · exact fun c _ => (hG c).ennreal_ofReal.div_const _
  let A := -((n : ℝ) / 2 * Real.log (2 * Real.pi * v))
  let B := Real.log K - A
  have hUpper (ω : Ω) : -Real.log (q (T ω)) ≤ B + ‖T ω - g (sel ω)‖ ^ 2 / (2*v) := by
    have h := Real.log_le_log (div_pos (hG₀ (sel ω) (T ω)) hK) (hterm (sel ω) (T ω))
    rw [Real.log_div (hG₀ _ _).ne' hK.ne'] at h
    change Real.log (gaussianBlockDensity v (T ω - g (sel ω))) - _ ≤ _ at h
    rw [cascade_gaussian_density_log hv] at h
    dsimp [B, A]
    linarith
  have hLower (x : E) : -A ≤ -Real.log (q x) := by
    have hb (c : C) : G c x ≤ Real.exp A := by
      rw [← Real.exp_log (hG₀ c x)]
      apply Real.exp_le_exp.2
      change Real.log (gaussianBlockDensity v (x - g c)) ≤ _
      rw [cascade_gaussian_density_log hv]
      exact sub_le_self _ (by positivity)
    have hqA : q x ≤ Real.exp A := by
      rw [show q x = (∑ c, G c x) / K by rfl, div_le_iff₀ hK]
      calc
        _ ≤ ∑ _ : C, Real.exp A := Finset.sum_le_sum fun c _ => hb c
        _ = _ := by simp [K, mul_comm]
    have h := Real.log_le_log (hq₀ x) hqA
    rw [Real.log_exp] at h
    linarith
  have hLogQpre : Integrable (fun ω => Real.log (q (T ω))) μ := by
    refine ((integrable_const (|A| + |B|)).add (hMom.div_const (2*v))).mono'
      (hq.log.comp hT).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h := hUpper ω
      dsimp only [Pi.add_apply]
      linarith only [h, abs_nonneg A, le_abs_self B]
    · have h := hLower (T ω)
      dsimp only [Pi.add_apply]
      linarith only [h, le_abs_self A, abs_nonneg B, div_nonneg (sq_nonneg ‖T ω - g (sel ω)‖)
        (by positivity : 0 ≤ 2*v)]
  have hLogQ : Integrable (fun x => Real.log (q x)) (μ.map T) :=
    (integrable_map_measure hq.log.aestronglyMeasurable hT.aemeasurable).2 hLogQpre
  have hM : IsProbabilityMeasure
      (volume.withDensity (fun x => ENNReal.ofReal (p x))) := hLaw ▸
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hCross := cascade_entropy_le_cross_entropy volume p q hp hq hp₀ hq₀ hM hqprob
    (hLaw ▸ hLog) (hLaw ▸ hLogQ)
  rw [← hLaw] at hCross
  refine hCross.trans ?_
  rw [integral_map hT.aemeasurable hq.log.aestronglyMeasurable, ← integral_neg]
  have hUpperInt := integral_mono hLogQpre.neg
    ((integrable_const B).add (hMom.div_const (2*v))) hUpper
  simp only [Pi.add_apply, Pi.neg_apply] at hUpperInt
  rw [integral_add (integrable_const B) (hMom.div_const (2*v)),
    integral_const, probReal_univ, one_smul, integral_div] at hUpperInt
  have hVar' : (∫ ω, ‖T ω - g (sel ω)‖ ^ 2 ∂μ) / (2*v) ≤ (n : ℝ)/2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2*v)]
    convert hVar using 1 <;> ring
  have hL : Real.log (2 * Real.pi * Real.exp 1 * v) = Real.log (2 * Real.pi * v) + 1 := by
    rw [show 2 * Real.pi * Real.exp 1 * v = (2 * Real.pi * v) * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  rw [hL]
  dsimp [A, B] at hUpperInt
  change (∫ ω, -Real.log (q (T ω)) ∂μ) ≤ _
  linarith

end InfoTheory.PaperProofs.CascadeRateDistortion
