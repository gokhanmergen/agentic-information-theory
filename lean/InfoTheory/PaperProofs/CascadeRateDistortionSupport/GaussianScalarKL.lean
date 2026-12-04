import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Scalar Gaussian relative entropy

The explicit KL expression provides a Gaussian reference for the
quantized witness rates.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- Gaussian variance about its mean and integrability of every shifted
square. -/
theorem cascade_gaussian_scalar_second_moment (m c : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => (x-c)^2) (gaussianReal m v) ∧
      (∫ x : ℝ, (x-c)^2 ∂(gaussianReal m v)) = (v : ℝ)+(m-c)^2 := by
  let μ := gaussianReal m v
  have h₂ : MemLp (fun x : ℝ => x) 2 μ := memLp_id_gaussianReal 2
  have hm (a : ℝ) : Integrable (fun x : ℝ => (x-a)^2) μ :=
    (memLp_two_iff_integrable_sq
      ((measurable_id.sub_const a).aestronglyMeasurable (μ := μ))).1 (h₂.sub (memLp_const a))
  have hE : (∫ x : ℝ, (x-m)^2 ∂μ) = (v : ℝ) := by
    have h := (variance_fun_id_gaussianReal (μ := m) (v := v))
    rw [variance_eq_integral (measurable_id' : Measurable (fun x : ℝ => x)).aemeasurable,integral_id_gaussianReal] at h
    exact h
  have hC : Integrable (fun x : ℝ => x-m) μ :=
    (memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)).sub (integrable_const _)
  have hM : ∫ x : ℝ, (x-m) ∂μ = 0 := by
    have h₁ : Integrable (fun x : ℝ => x) μ :=
      memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
    rw [integral_sub h₁ (integrable_const _)]
    simp [μ]
  have hEq (x : ℝ) : (x-c)^2 = (x-m)^2 + (2*(m-c))*(x-m) + (m-c)^2 := by ring
  refine ⟨hm c,?_⟩
  conv_lhs => arg 2; ext x; rw [hEq]
  have hInt := integral_add ((hm m).add (hC.const_mul (2*(m-c)))) (integrable_const ((m-c)^2))
  simp only [Pi.add_apply] at hInt
  have hInt' := integral_add (hm m) (hC.const_mul (2*(m-c)))
  change (∫ x : ℝ, (x-m)^2+2*(m-c)*(x-m)+(m-c)^2 ∂μ) = _
  rw [hInt,hInt',integral_const_mul,hE,hM,integral_const]
  simp [μ]

private theorem gaussian_scalar_log_density (m : ℝ) {v : ℝ≥0} (hv : 0 < v) (x : ℝ) :
    Real.log (gaussianPDFReal m v x) =
      -(1/2 : ℝ)*Real.log (2*Real.pi*v) - (x-m)^2/(2*v) := by
  have hp : 0 < 2*Real.pi*(v : ℝ) := by positivity
  rw [gaussianPDFReal_def, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp,Real.log_inv,Real.log_sqrt hp.le]
  ring

/-- Exact relative entropy in nats between Gaussians with specified means
and positive variances, including the different-variance correction. -/
theorem cascade_gaussian_scalar_kl (m c : ℝ) {v w : ℝ≥0} (hv : 0 < v) (hw : 0 < w) :
    klDiv (gaussianReal m v) (gaussianReal c w) =
      ENNReal.ofReal ((1/2 : ℝ)*(Real.log ((w : ℝ)/v) + ((v : ℝ)+(m-c)^2)/w - 1)) := by
  let μ := gaussianReal m v
  let ν := gaussianReal c w
  have hμ : μ ≪ (volume : Measure ℝ) := gaussianReal_absolutelyContinuous m hv.ne'
  have hν : (volume : Measure ℝ) ≪ ν := gaussianReal_absolutelyContinuous' c hw.ne'
  have hμν := hμ.trans hν
  have hρ : llr μ ν =ᵐ[μ] fun x => Real.log (gaussianPDFReal m v x)-Real.log (gaussianPDFReal c w x) := by
    filter_upwards [hμ.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := (volume : Measure ℝ)) hμν),
      hμ.ae_le (rnDeriv_gaussianReal m v),hμ.ae_le (rnDeriv_gaussianReal c w)] with x hx hfx hgx
    change μ.rnDeriv ν x * ν.rnDeriv volume x = μ.rnDeriv volume x at hx
    rw [hfx,hgx] at hx
    have hp := gaussianPDFReal_pos m v x hv.ne'
    have hq := gaussianPDFReal_pos c w x hw.ne'
    have ht := congrArg ENNReal.toReal hx
    rw [ENNReal.toReal_mul] at ht
    change (μ.rnDeriv ν x).toReal * (ENNReal.ofReal (gaussianPDFReal c w x)).toReal =
      (ENNReal.ofReal (gaussianPDFReal m v x)).toReal at ht
    rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hq.le] at ht
    rw [llr, (eq_div_iff hq.ne').2 ht,Real.log_div hp.ne' hq.ne']
  let C : ℝ := (1/2 : ℝ)*Real.log ((w : ℝ)/v)
  have hfun (x : ℝ) :
      Real.log (gaussianPDFReal m v x)-Real.log (gaussianPDFReal c w x) =
        C-(x-m)^2/(2*v)+(x-c)^2/(2*w) := by
    rw [gaussian_scalar_log_density m hv,gaussian_scalar_log_density c hw]
    have hK : 0 < 2*Real.pi := by positivity
    have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
    have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
    rw [show C = (1/2 : ℝ)*(Real.log (w : ℝ)-Real.log (v : ℝ)) by
        unfold C; rw [Real.log_div hw'.ne' hv'.ne'],
      Real.log_mul hK.ne' hv'.ne',Real.log_mul hK.ne' hw'.ne']
    ring
  simp_rw [hfun] at hρ
  obtain ⟨hm,hmi⟩ := cascade_gaussian_scalar_second_moment m m v
  obtain ⟨hc,hci⟩ := cascade_gaussian_scalar_second_moment m c v
  have hI : Integrable (fun x : ℝ => C-(x-m)^2/(2*v)+(x-c)^2/(2*w)) μ :=
    ((integrable_const _).sub (hm.div_const _)).add (hc.div_const _)
  have hInt := integral_add ((integrable_const (μ := μ) C).sub (hm.div_const (2*v)))
    (hc.div_const (2*w))
  simp only [Pi.sub_apply,Pi.add_apply] at hInt
  rw [klDiv_of_ac_of_integrable hμν (hI.congr hρ.symm),integral_congr_ae hρ,hInt,
    integral_sub (integrable_const (μ := μ) C) (hm.div_const (2*v)),integral_div,integral_div,
    integral_const,probReal_univ,one_smul,hmi,hci]
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  congr 1
  simp only [probReal_univ,add_sub_cancel_right,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero]
  unfold C
  field_simp
  ring

end InfoTheory.PaperProofs.CascadeRateDistortion
