import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianEntropyBounds
import InfoTheory.Bridge.ContinuousIT

/-!
# Entropy comparison in orthonormal coordinates

A product Gaussian in an orthonormal basis is a probability density in the
original coordinates. Comparing to it yields the entropy bound as a sum of
the logarithms of the individual second-moment bounds.
-/

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CascadeRateDistortion

set_option maxHeartbeats 1200000 in
/-- A Gaussian reference with separate variances in each orthonormal direction
bounds the entropy of any source satisfying the given coordinate second moments. -/
theorem cascade_axis_entropy_bound {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, 0 < v i)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) (hp : Measurable p) (hp₀ : ∀ x, 0 ≤ p x)
    (hprob : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (p x)))
    (hLog : Integrable (fun x => Real.log (p x)) (volume.withDensity fun x => ENNReal.ofReal (p x)))
    (hMom : ∀ i, Integrable (fun x => (b.repr (x-c) i)^2)
      (volume.withDensity fun x => ENNReal.ofReal (p x)))
    (hVar : ∀ i, (∫ x, (b.repr (x-c) i)^2
      ∂(volume.withDensity fun x => ENNReal.ofReal (p x))) ≤ v i) :
    -(∫ x, Real.log (p x) ∂(volume.withDensity fun x => ENNReal.ofReal (p x))) ≤
      (1/2 : ℝ) * ∑ i, Real.log (2 * Real.pi * Real.exp 1 * v i) := by
  let E := EuclideanSpace ℝ (Fin n)
  let shift : E ≃ᵐ E :=
    ⟨⟨fun x => x-c, fun x => x+c, fun x => sub_add_cancel x c, fun x => add_sub_cancel_right x c⟩,
      measurable_id.sub_const c, measurable_id.add_const c⟩
  let φ : E ≃ᵐ (Fin n → ℝ) := shift.trans
    (b.repr.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm)
  have hφ : MeasurePreserving φ volume volume :=
    ((PiLp.volume_preserving_ofLp (Fin n)).comp b.measurePreserving_repr).comp
      (measurePreserving_sub_right volume c)
  let G := gaussianProductDensity v hv
  let q : E → ℝ := G.pdf ∘ φ
  have hqpoint (x : E) : q x = ∏ i, gaussianPdf1D (v i) (b.repr (x-c) i) := rfl
  have hq₀ (x : E) : 0 < q x := by
    rw [hqpoint]
    exact Finset.prod_pos fun i _ => gaussianPdf1D_pos (hv i) _
  have hGmeas : Measurable G.pdf := by
    change Measurable (fun x : Fin n → ℝ => ∏ i, gaussianPdf1D (v i) (x i))
    apply Finset.measurable_prod _
    intro i _
    unfold gaussianPdf1D
    fun_prop
  have hq : Measurable q := hGmeas.comp φ.measurable
  have hqint : Integrable q volume := hφ.integrable_comp_of_integrable G.integrable
  have hqone : (∫ x, q x ∂volume) = 1 :=
    (hφ.integral_comp' G.pdf).trans G.integral_one
  have hqprob : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (q x)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hqint (Filter.Eventually.of_forall fun x => (hq₀ x).le),
      hqone, ENNReal.ofReal_one]
  let μ := volume.withDensity (fun x => ENNReal.ofReal (p x))
  letI : IsProbabilityMeasure μ := hprob
  let terms : Fin n → E → ℝ := fun i x =>
    -(1/2 : ℝ) * Real.log (2 * Real.pi * v i) - (b.repr (x-c) i)^2 / (2 * v i)
  have hlog (x : E) : Real.log (q x) = ∑ i, terms i x := by
    rw [hqpoint, Real.log_prod (fun i _ => (gaussianPdf1D_pos (hv i) _).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [log_gaussianPdf1D (hv i)]
    dsimp [terms]
    ring
  have ht (i : Fin n) : Integrable (terms i) μ :=
    (integrable_const _).sub ((hMom i).div_const _)
  have hqi : Integrable (fun x => Real.log (q x)) μ := by
    simp_rw [hlog]
    exact integrable_finsetSum _ (fun i _ => ht i)
  refine (cascade_entropy_le_cross_entropy volume p q hp hq hp₀ hq₀ hprob hqprob hLog hqi).trans ?_
  change -(∫ x, Real.log (q x) ∂μ) ≤ _
  simp_rw [hlog]
  rw [integral_finsetSum _ (fun i _ => ht i), ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hvi := hv i
  have hv2 : 0 < 2 * v i := by positivity
  have hMo : (∫ x, (b.repr (x-c) i)^2 ∂μ) / (2 * v i) ≤ (1/2 : ℝ) := by
    rw [div_le_iff₀ hv2]
    convert hVar i using 1 <;> ring
  have hL : Real.log (2*Real.pi*Real.exp 1*v i) = Real.log (2*Real.pi*v i) + 1 := by
    rw [show 2*Real.pi*Real.exp 1*v i = (2*Real.pi*v i)*Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  dsimp only [terms]
  rw [integral_sub (integrable_const _) ((hMom i).div_const _),
    integral_const, probReal_univ, one_smul, integral_div,hL]
  linarith

end InfoTheory.PaperProofs.CascadeRateDistortion
