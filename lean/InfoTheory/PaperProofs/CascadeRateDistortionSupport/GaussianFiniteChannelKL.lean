import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianScalarKL
import InfoTheory.Bridge.UniversalCoding

/-!
# Quantized Gaussian channels compared with a Gaussian reference

A measurable finite-output map lowers KL divergence. Averaging this
inequality under the input prior and using Bayes compensation gives
the scalar Gaussian rate bound directly for the finite output.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open InfoTheory.Bridge InformationTheory
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- The actual probability masses of a measure on a finite alphabet. -/
noncomputable def cascadeFiniteLaw {A : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure A) [IsProbabilityMeasure μ] : ProbDist A where
  pmf x := (μ {x}).toReal
  nonneg _ := ENNReal.toReal_nonneg
  sum_one := by
    rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), sum_measure_singleton]
    simp

theorem cascade_toMeasure_finiteLaw {A : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure A) [IsProbabilityMeasure μ] : toMeasure (cascadeFiniteLaw μ) = μ := by
  apply Measure.ext_of_singleton
  intro x
  rw [toMeasure_singleton]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- The output law of an arbitrary measurable quantizer applied to a
scalar Gaussian. -/
noncomputable def cascadeGaussianQuantizedOutput {A : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (q : ℝ → A) (hq : Measurable q) (m : ℝ) (v : ℝ≥0) : ProbDist A :=
  letI : IsProbabilityMeasure ((gaussianReal m v).map q) :=
    (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  cascadeFiniteLaw ((gaussianReal m v).map q)

theorem cascade_toMeasure_gaussianQuantizedOutput {A : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (q : ℝ → A) (hq : Measurable q) (m : ℝ) (v : ℝ≥0) :
    toMeasure (cascadeGaussianQuantizedOutput q hq m v) = (gaussianReal m v).map q := by
  unfold cascadeGaussianQuantizedOutput
  exact cascade_toMeasure_finiteLaw _

/-- The KL divergence between two Gaussian densities does not increase
under a common finite quantizer, in bits at the output. -/
theorem cascade_gaussian_quantized_kl {A : Type*} [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (q : ℝ → A) (hq : Measurable q) (m c : ℝ)
    {v w : ℝ≥0} (hv : 0 < v) (hw : 0 < w) :
    let P := cascadeGaussianQuantizedOutput q hq m v
    let Q := cascadeGaussianQuantizedOutput q hq c w
    AbsCont P Q ∧
      klDivergence P Q ≤ ((1/2 : ℝ)/Real.log 2) *
        (Real.log ((w : ℝ)/v) + ((v : ℝ)+(m-c)^2)/w - 1) := by
  intro P Q
  have hμν := (gaussianReal_absolutelyContinuous m hv.ne').trans
    (gaussianReal_absolutelyContinuous' c hw.ne')
  have hP : toMeasure P = (gaussianReal m v).map q :=
    cascade_toMeasure_gaussianQuantizedOutput q hq m v
  have hQ : toMeasure Q = (gaussianReal c w).map q :=
    cascade_toMeasure_gaussianQuantizedOutput q hq c w
  have hAC : AbsCont P Q := (toMeasure_absCont_iff P Q).1 (by rw [hP,hQ]; exact hμν.map hq)
  refine ⟨hAC,?_⟩
  have h := InformationTheory.klDiv_map_le (gaussianReal m v) (gaussianReal c w) hq
  rw [← hP,← hQ,cascade_gaussian_scalar_kl m c hv hw] at h
  let b := (1/2 : ℝ)*(Real.log ((w : ℝ)/v) + ((v : ℝ)+(m-c)^2)/w - 1)
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hb : 0 ≤ b := by
    have hl := Real.log_le_sub_one_of_pos (div_pos hv' hw')
    rw [Real.log_div hv'.ne' hw'.ne'] at hl
    unfold b
    rw [Real.log_div hw'.ne' hv'.ne',add_div]
    have h₀ : 0 ≤ (m-c)^2/(w : ℝ) := by positivity
    linarith
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [← klDivergence_eq_toReal_klDiv P Q hAC, ENNReal.toReal_ofReal hb] at ht
  have heq : b / Real.log 2 = ((1/2 : ℝ)/Real.log 2) *
      (Real.log ((w : ℝ)/v) + ((v : ℝ)+(m-c)^2)/w - 1) := by unfold b; ring
  rw [← heq, le_div_iff₀ hL, mul_comm]
  exact ht

/-- Averaging the exact scalar Gaussian reference divergence depends
only on the second moment of the differences of the means. -/
theorem cascade_gaussian_reference_average {X : Type*} [Fintype X] (P : ProbDist X)
    (m : X → ℝ) (v w : ℝ) :
    (∑ x, P.pmf x * (((1/2 : ℝ)/Real.log 2) *
        (Real.log (w/v) + (v+(m x)^2)/w - 1))) =
      ((1/2 : ℝ)/Real.log 2) *
        (Real.log (w/v) + (v+∑ x, P.pmf x*(m x)^2)/w - 1) := by
  let C := (1/2 : ℝ)/Real.log 2
  calc
    _ = ∑ x, (P.pmf x * (C*(Real.log (w/v)+v/w-1)) + (C/w)*(P.pmf x*(m x)^2)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold C
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_one,one_mul, ← Finset.mul_sum]
      unfold C
      ring

/-- Bayes compensation and the Gaussian quantized KL bound yield a
single-letter information upper bound. The supplied second-moment
upper bound may be larger than the true one. -/
theorem cascade_gaussian_quantized_information_bound {X A : Type*} [Fintype X] [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (P : ProbDist X)
    (m : X → ℝ) (c : ℝ) (q : ℝ → A) (hq : Measurable q)
    {v : ℝ≥0} (hv : 0 < v) {S : ℝ} (hS : 0 ≤ S)
    (hMom : ∑ x, P.pmf x*(m x-c)^2 ≤ S) :
    mutualInfo (jointPrior P (fun x => cascadeGaussianQuantizedOutput q hq (m x) v)) ≤
      (1/2 : ℝ)*log2 (1+S/(v : ℝ)) := by
  let W := fun x => cascadeGaussianQuantizedOutput q hq (m x) v
  let w : ℝ≥0 := ⟨(v : ℝ)+S,add_nonneg v.coe_nonneg hS⟩
  let Q := cascadeGaussianQuantizedOutput q hq c w
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hw' : 0 < (w : ℝ) := add_pos_of_pos_of_nonneg hv' hS
  have hw : 0 < w := by exact_mod_cast hw'
  have hBound (x : X) := cascade_gaussian_quantized_kl q hq (m x) c hv hw
  have hAC (x : X) : AbsCont (W x) Q := (hBound x).1
  have hBayes : mutualInfo (jointPrior P W) ≤ ∑ x, P.pmf x*klDivergence (W x) Q := by
    have he := bayes_kl_decomposition P W Q (fun x _ => hAC x)
    rw [he]
    exact le_add_of_nonneg_right (klDivergence_nonneg _ _ (fun y hy => by
      have hall : ∀ x, (W x).pmf y = 0 := fun x => hAC x y hy
      simp [bayesMixture,ProbDist.snd,jointPrior,hall]))
  refine hBayes.trans ?_
  have hsum : (∑ x, P.pmf x*klDivergence (W x) Q) ≤
      ∑ x, P.pmf x * (((1/2 : ℝ)/Real.log 2) *
        (Real.log ((w : ℝ)/v) + ((v : ℝ)+(m x-c)^2)/w - 1)) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hBound x).2 (P.nonneg x)
  refine hsum.trans ?_
  calc
    _ = ((1/2 : ℝ)/Real.log 2) * (Real.log ((w : ℝ)/v) +
          ((v : ℝ)+(∑ x, P.pmf x*(m x-c)^2))/w - 1) :=
      cascade_gaussian_reference_average P (fun x => m x-c) v w
    _ ≤ ((1/2 : ℝ)/Real.log 2) * (Real.log ((w : ℝ)/v) + ((v : ℝ)+S)/w - 1) := by
      gcongr
    _ = _ := by
      have hratio : ((w : ℝ)/v) = 1 + S/(v : ℝ) := by
        change ((v : ℝ)+S)/(v : ℝ) = _
        rw [add_div,div_self hv'.ne']
      rw [hratio,show ((v : ℝ)+S)/(w : ℝ) = 1 from div_self hw'.ne',add_sub_cancel_right, log2]
      ring

end InfoTheory.PaperProofs.CascadeRateDistortion
