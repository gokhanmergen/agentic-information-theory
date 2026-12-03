module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- Cappé, Garivier, Maillard, Munos, and Stoltz, Ann. Statist. 41 (2013),
Example 4, specialized to variance one and expressed in nats. -/
def GaussianKLFormula : Prop :=
  ∀ m n : ℝ, klDiv (gaussianReal m 1) (gaussianReal n 1) =
    ENNReal.ofReal ((m - n) ^ 2 / 2)

/-- Cappé, Garivier, Maillard, Munos, and Stoltz, Ann. Statist. 41 (2013),
Example 5, at shape one. Their means are the reciprocals of the rates used here. -/
def ExponentialKLFormula : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    klDiv (expMeasure a) (expMeasure b) =
      ENNReal.ofReal (b / a - 1 - Real.log (b / a))


private theorem llr_of_densities {μ ν base : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [SigmaFinite base] {f g : ℝ → ℝ}
    (hμν : μ ≪ ν) (hμbase : μ ≪ base)
    (hf : μ.rnDeriv base =ᵐ[base] fun x => ENNReal.ofReal (f x))
    (hg : ν.rnDeriv base =ᵐ[base] fun x => ENNReal.ofReal (g x))
    (hfp : ∀ᵐ x ∂μ, 0 < f x) (hgp : ∀ᵐ x ∂μ, 0 < g x) :
    llr μ ν =ᵐ[μ] fun x => Real.log (f x) - Real.log (g x) := by
  filter_upwards [hμbase.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := base) hμν),
    hμbase.ae_le hf, hμbase.ae_le hg, hfp, hgp] with x hx hfx hgx hfp' hgp'
  change μ.rnDeriv ν x * ν.rnDeriv base x = μ.rnDeriv base x at hx
  rw [hfx, hgx] at hx
  have he := congrArg ENNReal.toReal hx
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hfp'.le,
    ENNReal.toReal_ofReal hgp'.le] at he
  have hratio : (μ.rnDeriv ν x).toReal = f x / g x :=
    (eq_div_iff hgp'.ne').2 he
  rw [llr, hratio, Real.log_div hfp'.ne' hgp'.ne']

private theorem klDiv_of_affine_llr {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμν : μ ≪ ν) (hint : Integrable (fun x : ℝ => x) μ)
    {a b : ℝ} (hllr : llr μ ν =ᵐ[μ] fun x => a * x + b) :
    klDiv μ ν = ENNReal.ofReal (a * (∫ x, x ∂μ) + b) := by
  have hmul := hint.const_mul a
  have haff := hmul.add (integrable_const b)
  rw [klDiv_of_ac_of_integrable hμν (haff.congr hllr.symm),
    integral_congr_ae hllr, integral_add hmul (integrable_const b), integral_const_mul]
  simp

/-- Cappé, Garivier, Maillard, Munos, and Stoltz, Ann. Statist. 41 (2013),
Example 4. The variance-one Gaussian formula follows by integrating the affine
log-density ratio against the Gaussian with mean `m`. -/
theorem gaussian_kl_formula : GaussianKLFormula := by
  intro m n
  have hμ := gaussianReal_absolutelyContinuous m (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hν := gaussianReal_absolutelyContinuous' n (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hρ := llr_of_densities (hμ.trans hν) hμ (rnDeriv_gaussianReal m 1)
    (rnDeriv_gaussianReal n 1)
    (ae_of_all _ fun x => gaussianPDFReal_pos m 1 x one_ne_zero)
    (ae_of_all _ fun x => gaussianPDFReal_pos n 1 x one_ne_zero)
  have hratio : llr (gaussianReal m 1) (gaussianReal n 1) =ᵐ[gaussianReal m 1]
      fun x => (m - n) * x + (n ^ 2 - m ^ 2) / 2 := by
    filter_upwards [hρ] with x hx
    rw [hx]
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
    have hp : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
    rw [Real.log_mul hp (Real.exp_pos _).ne', Real.log_mul hp (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp]
    ring
  have hI : Integrable (fun x : ℝ => x) (gaussianReal m 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  rw [klDiv_of_affine_llr (hμ.trans hν) hI hratio, integral_id_gaussianReal]
  congr 1
  ring

private theorem expMeasure_density (a : ℝ) :
    expMeasure a = (volume.restrict (Set.Ici 0)).withDensity
      (fun x => ENNReal.ofReal (a * Real.exp (-(a * x)))) := by
  rw [expMeasure, gammaMeasure, ← withDensity_indicator measurableSet_Ici]
  congr 1
  funext x
  change exponentialPDF a x = _
  by_cases hx : 0 ≤ x
  · simp [exponentialPDF_of_nonneg hx, Set.indicator_of_mem (Set.mem_Ici.mpr hx)]
  · simp [exponentialPDF_of_neg (lt_of_not_ge hx), Set.indicator_of_notMem (fun h => hx (Set.mem_Ici.mp h))]

private theorem expMeasure_ae_nonneg (a : ℝ) : ∀ᵐ x ∂expMeasure a, 0 ≤ x := by
  rw [expMeasure_density]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ici)

private theorem expMeasure_first_moment_lintegral {a : ℝ} (ha : 0 < a) :
    (∫⁻ x, ENNReal.ofReal x ∂expMeasure a) = ENNReal.ofReal (1 / a) := by
  have hf (k : ℝ) : Measurable (gammaPDF k a) := (measurable_gammaPDFReal k a).ennreal_ofReal
  rw [expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ (hf 1) (by fun_prop)]
  have hpoint (x : ℝ) : gammaPDF 1 a x * ENNReal.ofReal x =
      ENNReal.ofReal (1 / a) * gammaPDF 2 a x := by
    by_cases hx : 0 ≤ x
    · change exponentialPDF a x * ENNReal.ofReal x = _
      rw [exponentialPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      have hGamma : Real.Gamma 2 = 1 := by
        norm_num [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [hGamma, Real.rpow_natCast]
      congr 1
      field_simp
    · simp [gammaPDF_of_neg (lt_of_not_ge hx)]
  simp_rw [Pi.mul_apply, hpoint]
  rw [lintegral_const_mul _ (hf 2), lintegral_gammaPDF_eq_one (by norm_num) ha, mul_one]

private theorem expMeasure_integrable_id {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => x) (expMeasure a) := by
  have h := integrable_toReal_of_lintegral_ne_top
    (μ := expMeasure a) (f := fun x => ENNReal.ofReal x) (by fun_prop) (by
      rw [expMeasure_first_moment_lintegral ha]
      exact ENNReal.ofReal_ne_top)
  refine h.congr ?_
  filter_upwards [expMeasure_ae_nonneg a] with x hx using ENNReal.toReal_ofReal hx

/-- Cappé, Garivier, Maillard, Munos, and Stoltz, Ann. Statist. 41 (2013),
Example 5 at shape one. The exponential law has first moment the reciprocal
of its rate, and its log-density ratio is affine on its common support. -/
theorem exponential_kl_formula : ExponentialKLFormula := by
  intro a b ha hb
  have := isProbabilityMeasure_expMeasure ha
  have := isProbabilityMeasure_expMeasure hb
  let base : Measure ℝ := volume.restrict (Set.Ici 0)
  let f : ℝ → ℝ := fun x => a * Real.exp (-(a * x))
  let g : ℝ → ℝ := fun x => b * Real.exp (-(b * x))
  have hf : expMeasure a = base.withDensity (fun x => ENNReal.ofReal (f x)) :=
    expMeasure_density a
  have hg : expMeasure b = base.withDensity (fun x => ENNReal.ofReal (g x)) :=
    expMeasure_density b
  have hμ : expMeasure a ≪ base := by
    rw [hf]
    exact withDensity_absolutelyContinuous _ _
  have hν : base ≪ expMeasure b := by
    rw [hg]
    exact withDensity_absolutelyContinuous' (by dsimp [g]; fun_prop)
      (ae_of_all _ fun x => ENNReal.ofReal_ne_zero_iff.mpr (by dsimp [g]; positivity))
  have hρ := llr_of_densities (hμ.trans hν) hμ
    (hf ▸ Measure.rnDeriv_withDensity base (f := fun x => ENNReal.ofReal (f x))
      (by dsimp [f]; fun_prop))
    (hg ▸ Measure.rnDeriv_withDensity base (f := fun x => ENNReal.ofReal (g x))
      (by dsimp [g]; fun_prop))
    (ae_of_all _ fun x => show 0 < f x by dsimp [f]; positivity)
    (ae_of_all _ fun x => show 0 < g x by dsimp [g]; positivity)
  have hratio : llr (expMeasure a) (expMeasure b) =ᵐ[expMeasure a]
      fun x => (b - a) * x + (Real.log a - Real.log b) := by
    filter_upwards [hρ] with x hx
    rw [hx]
    dsimp [f, g]
    rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_mul hb.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp]
    ring
  have hm : (∫ x, x ∂expMeasure a) = 1 / a := by
    rw [integral_eq_lintegral_of_nonneg_ae (expMeasure_ae_nonneg a) (by fun_prop),
      expMeasure_first_moment_lintegral ha, ENNReal.toReal_ofReal (by positivity)]
  rw [klDiv_of_affine_llr (hμ.trans hν) (expMeasure_integrable_id ha) hratio, hm,
    Real.log_div hb.ne' ha.ne']
  congr 1
  field_simp
  ring

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
