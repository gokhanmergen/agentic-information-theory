import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.ExponentialBlock
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Exponential service density and block concentration

The rate-one product density agrees pointwise with the frozen density;
exponential tilting gives quantitative one-sided block bounds for any positive rate.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace InfoTheory.Solutions.TimingChannelGeneralQueueSupport

/-- The independent rate-one product density is exactly the frozen integrand. -/
theorem exponentialDensity_one_prod {n : ℕ} (s : Fin n → ℝ) :
    (∏ i, exponentialDensity 1 (s i)) =
      ENNReal.ofReal (∏ i, unitExponentialService.pdf (s i)) := by
  simp only [exponentialDensity, one_mul]
  symm
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => unitExponentialService.nonneg (s i))

private theorem exponentialDensity_mul_exp {a t : ℝ} (ha : 0 < a) (ht : t < a) (x : ℝ) :
    ENNReal.ofReal (Real.exp (t*x)) * exponentialDensity a x =
      ENNReal.ofReal (a/(a-t)) * exponentialDensity (a-t) x := by
  have hb : 0 < a-t := sub_pos.mpr ht
  unfold exponentialDensity unitExponentialPdf
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show a*x ∈ Ioi 0 from mul_pos ha hx),
      indicator_of_mem (show (a-t)*x ∈ Ioi 0 from mul_pos hb hx),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (div_nonneg ha.le hb.le)]
    congr 1
    have hExp : Real.exp (t*x) * Real.exp (-(a*x)) = Real.exp (-((a-t)*x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = a * (Real.exp (t*x) * Real.exp (-(a*x))) := by ring
      _ = _ := by rw [hExp]; field_simp
  · have hx' : x ≤ 0 := le_of_not_gt hx
    rw [indicator_of_notMem (show a*x ∉ Ioi 0 from
      not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le hx')),
      indicator_of_notMem (show (a-t)*x ∉ Ioi 0 from
      not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hb.le hx'))]
    simp

private theorem expMeasure_mgf_lintegral {a t : ℝ} (ha : 0 < a) (ht : t < a) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂expMeasure a) = ENNReal.ofReal (a/(a-t)) := by
  have hMeas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (t*x))) := by fun_prop
  rw [expMeasure, lintegral_withDensity_eq_lintegral_mul _ (exponentialDensity_measurable a) hMeas]
  change (∫⁻ x, exponentialDensity a x * ENNReal.ofReal (Real.exp (t*x))) = _
  simp_rw [mul_comm (exponentialDensity a _), exponentialDensity_mul_exp ha ht]
  rw [lintegral_const_mul _ (exponentialDensity_measurable _),
    exponentialDensity_lintegral _ (sub_pos.mpr ht), mul_one]

private theorem expMeasure_mgf_integrable {a t : ℝ} (ha : 0 < a) (ht : t < a) :
    Integrable (fun x : ℝ => Real.exp (t*x)) (expMeasure a) := by
  refine ⟨(by fun_prop : Measurable fun x : ℝ => Real.exp (t*x)).aestronglyMeasurable, ?_⟩
  have hpos : 0 ≤ᵐ[expMeasure a] fun x : ℝ => Real.exp (t*x) :=
    Eventually.of_forall fun _ => Real.exp_nonneg _
  rw [hasFiniteIntegral_iff_ofReal hpos, expMeasure_mgf_lintegral ha ht]
  exact ENNReal.ofReal_lt_top

private theorem expMeasure_mgf_real {a t : ℝ} (ha : 0 < a) (ht : t < a) :
    (∫ x, Real.exp (t*x) ∂expMeasure a) = a/(a-t) := by
  have hpos : 0 ≤ᵐ[expMeasure a] fun x : ℝ => Real.exp (t*x) :=
    Eventually.of_forall fun _ => Real.exp_nonneg _
  have h := ofReal_integral_eq_lintegral_ofReal (expMeasure_mgf_integrable ha ht) hpos
  rw [expMeasure_mgf_lintegral ha ht] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg_of_ae hpos) (div_nonneg ha.le (sub_nonneg.mpr ht.le))).mp h

/-- The exponential moment of a finite block of iid exponential variables. -/
theorem expVectorMeasure_mgf {a t : ℝ} (ha : 0 < a) (ht : t < a) (n : ℕ) :
    (∫⁻ s : Fin n → ℝ, ENNReal.ofReal (Real.exp (t * ∑ i, s i)) ∂expVectorMeasure a n) =
      ENNReal.ofReal ((a/(a-t))^n) := by
  let hProb := expMeasure_isProbabilityMeasure a ha
  have hExp (s : Fin n → ℝ) : Real.exp (t*∑ i, s i) = ∏ i, Real.exp (t*s i) := by
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hExp]
  unfold expVectorMeasure
  have hInt : Integrable (fun s : Fin n → ℝ => ∏ i, Real.exp (t*s i))
      (Measure.pi (fun _ : Fin n => expMeasure a)) :=
    Integrable.fintype_prod (f := fun (_ : Fin n) (x : ℝ) => Real.exp (t*x))
      (μ := fun _ => expMeasure a) (fun _ => expMeasure_mgf_integrable ha ht)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun s =>
    Finset.prod_nonneg fun i _ => Real.exp_nonneg _),
    integral_fintype_prod_eq_pow (ι := Fin n) (μ := expMeasure a)
      (fun x : ℝ => Real.exp (t*x)), Fintype.card_fin, expMeasure_mgf_real ha ht]

/-- Markov's inequality after exponential tilting. The signed parameter
allows either tail of the normalized sum. -/
theorem expVectorMeasure_signed_tail_le {a t u : ℝ} (ha : 0 < a) (ht : t < 1) (n : ℕ) :
    expVectorMeasure a n {s | t*u*(n : ℝ) ≤ (t*a) * ∑ i, s i} ≤
      ENNReal.ofReal (((1/(1-t))*Real.exp (-(t*u)))^n) := by
  let score (s : Fin n → ℝ) := ENNReal.ofReal (Real.exp ((t*a) * ∑ i, s i))
  let c := ENNReal.ofReal (Real.exp (t*u*(n : ℝ)))
  have hc₀ : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  have hcT : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : Measurable score := by unfold score; fun_prop
  have hta : t*a < a := by nlinarith only [mul_pos (sub_pos.mpr ht) ha]
  have hBase : (a/(a-t*a)) / Real.exp (t*u) =
      (1/(1-t))*Real.exp (-(t*u)) := by
    have h := sub_ne_zero.mpr ht.ne'
    have heq : a/(a-t*a) = 1/(1-t) := by field_simp
    rw [heq, Real.exp_neg, div_eq_mul_inv]
  calc
    _ ≤ expVectorMeasure a n {s | c ≤ score s} := by
      exact measure_mono (fun s hs => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hs))
    _ ≤ (∫⁻ s, score s ∂expVectorMeasure a n) / c :=
      meas_ge_le_lintegral_div hm.aemeasurable hc₀ hcT
    _ = _ := by
      dsimp [score, c]
      rw [expVectorMeasure_mgf ha hta n, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _),
        mul_comm (t*u) (n : ℝ), Real.exp_nat_mul, ← div_pow, hBase]

private theorem tendsto_zero_of_geometric_bound {f : ℕ → ℝ≥0∞} {q : ℝ}
    (hq₀ : 0 ≤ q) (hq : q < 1) (h : ∀ n, f n ≤ ENNReal.ofReal (q^n)) :
    Tendsto f atTop (𝓝 0) := by
  have hpow := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq))
  have hh : Tendsto (fun n : ℕ => ENNReal.ofReal (q^n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hpow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le) h

/-- An iid exponential block exceeds its mean by any fixed relative
positive amount with probability tending to zero. -/
theorem expVectorMeasure_sum_upper_tendsto {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ =>
      expVectorMeasure a n {s | (1+δ)*(n : ℝ) < a * ∑ i, s i}) atTop (𝓝 0) := by
  let t := δ/(2*(1+δ))
  have ht₀ : 0 < t := by dsimp [t]; positivity
  have ht₁ : t < 1 := by
    dsimp [t]
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  let q := (1/(1-t))*Real.exp (-(t*(1+δ)))
  have hden : 0 < 1-t := sub_pos.mpr ht₁
  have hR : 0 < (1:ℝ)/(1-t) := by positivity
  have hratio : (1:ℝ)/(1-t) < 1+δ := by
    rw [div_lt_iff₀ hden]
    have ht_eq : (1+δ)*t = δ/2 := by dsimp [t]; field_simp
    nlinarith only [ht_eq, hδ]
  have hlog : Real.log (1/(1-t)) ≤ t/(1-t) := by
    have h := Real.log_le_sub_one_of_pos hR
    have heq : 1/(1-t)-1 = t/(1-t) := by field_simp; ring
    rwa [heq] at h
  have hlog_lt : Real.log (1/(1-t)) < t*(1+δ) :=
    hlog.trans_lt (by simpa only [mul_one_div] using mul_lt_mul_of_pos_left hratio ht₀)
  have hq : q < 1 := by
    dsimp [q]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).2 ((Real.log_lt_iff_lt_exp hR).1 hlog_lt)
  refine tendsto_zero_of_geometric_bound
    (mul_nonneg hR.le (Real.exp_nonneg _)) hq fun n => ?_
  refine (measure_mono ?_).trans (expVectorMeasure_signed_tail_le (u := 1+δ) ha ht₁ n)
  intro s hs
  change (1+δ)*(n : ℝ) < a * ∑ i, s i at hs
  change t*(1+δ)*(n : ℝ) ≤ (t*a) * ∑ i, s i
  have h := mul_le_mul_of_nonneg_left hs.le ht₀.le
  nlinarith only [h]

/-- An iid exponential block falls short of its mean by any fixed
relative amount in (0,1) with probability tending to zero. -/
theorem expVectorMeasure_sum_lower_tendsto {a δ : ℝ} (ha : 0 < a)
    (hδ : 0 < δ) (_hδ' : δ < 1) :
    Tendsto (fun n : ℕ =>
      expVectorMeasure a n {s | a * ∑ i, s i < (1-δ)*(n : ℝ)}) atTop (𝓝 0) := by
  let t := δ/2
  have ht : 0 < t := by dsimp [t]; positivity
  have hDen : 0 < 1+t := by linarith
  let q := (1/(1+t))*Real.exp (t*(1-δ))
  have hratio : 1-δ < (1:ℝ)/(1+t) := by
    rw [lt_div_iff₀ hDen]
    dsimp [t]
    nlinarith only [hδ, sq_nonneg δ]
  have hlog : t/(1+t) ≤ Real.log (1+t) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hDen)
    rw [Real.log_inv] at h
    have hEq : 1-(1+t)⁻¹ = t/(1+t) := by field_simp; ring
    linarith only [h, hEq]
  have hmul : t*(1-δ) < t/(1+t) := by
    simpa only [mul_one_div] using mul_lt_mul_of_pos_left hratio ht
  have hlog_lt : t*(1-δ) < Real.log (1+t) := hmul.trans_le hlog
  have hq : q < 1 := by
    dsimp [q]
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact (div_lt_one hDen).2 ((Real.lt_log_iff_exp_lt hDen).1 hlog_lt)
  refine tendsto_zero_of_geometric_bound
    (mul_nonneg (by positivity) (Real.exp_nonneg _)) hq fun n => ?_
  have ht₁ : -t < 1 := by linarith
  have hs_sub : {s : Fin n → ℝ | a * ∑ i, s i < (1-δ)*(n : ℝ)} ⊆
      {s | (-t)*(1-δ)*(n : ℝ) ≤ ((-t)*a) * ∑ i, s i} := by
    intro s hs
    change a * ∑ i, s i < (1-δ)*(n : ℝ) at hs
    change (-t)*(1-δ)*(n : ℝ) ≤ ((-t)*a) * ∑ i, s i
    have h := mul_le_mul_of_nonpos_left hs.le (neg_nonpos.mpr ht.le)
    nlinarith only [h]
  refine (measure_mono hs_sub).trans ?_
  · simpa only [sub_neg_eq_add, neg_mul, neg_neg, q] using
      expVectorMeasure_signed_tail_le (u := 1-δ) ha ht₁ n

end InfoTheory.Solutions.TimingChannelGeneralQueueSupport
