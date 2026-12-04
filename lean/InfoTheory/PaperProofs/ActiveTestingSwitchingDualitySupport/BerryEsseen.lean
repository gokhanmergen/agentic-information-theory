module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

private theorem real_Ico_eq_left_cdf_sub (P : Measure ℝ) [IsProbabilityMeasure P]
    {x y : ℝ} (hxy : x ≤ y) : P.real (Set.Ico x y) = P.real (Set.Iio y) - P.real (Set.Iio x) := by
  rw [← Set.Iio_sdiff_Iio]
  exact measureReal_sdiff (Set.Iio_subset_Iio hxy) measurableSet_Iio

/-- A uniform bound on left-continuous CDF errors bounds each half-open
interval error by twice that bound. The endpoint convention allows atoms. -/
theorem interval_error_of_left_cdf_error (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {ε : ℝ}
    (h : ∀ t : ℝ, |P.real (Set.Iio t) - Q.real (Set.Iio t)| ≤ ε)
    {x y : ℝ} (hxy : x ≤ y) :
    |P.real (Set.Ico x y) - Q.real (Set.Ico x y)| ≤ 2 * ε := by
  rw [real_Ico_eq_left_cdf_sub P hxy, real_Ico_eq_left_cdf_sub Q hxy]
  have hx := abs_le.mp (h x)
  have hy := abs_le.mp (h y)
  rw [abs_le]
  constructor <;> linarith

universe u

/-- Partial sums over the first n increments. -/
def epochWalk {Ω : Type u} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, X k ω

/-- I. Shevtsova, arXiv:1111.6554v1 (2011), Corollary 1, p. 3,
with the strict, left-continuous CDF convention and normalization of
Eq. (1), p. 1. Independent identically distributed real increments have
mean zero, variance one and a finite third absolute moment. The bound
holds at every real threshold for every positive integer sample size. -/
def ShevtsovaBerryEsseen : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ), (∀ k, Measurable (X k)) → iIndepFun X μ →
    (∀ k, IdentDistrib (X k) (X 0) μ μ) → (∫ ω, X 0 ω ∂μ) = 0 →
    (∫ ω, (X 0 ω)^2 ∂μ) = 1 → Integrable (fun ω => |X 0 ω|^3) μ →
    ∀ n : ℕ, 0 < n → ∀ x : ℝ,
      |μ.real {ω | epochWalk X n ω / Real.sqrt n < x} -
        (gaussianReal 0 1).real (Set.Iio x)| ≤
        (0.4748 : ℝ) * (∫ ω, |X 0 ω|^3 ∂μ) / Real.sqrt n

private theorem standard_gaussian_pdf_le (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity))

/-- A standard Gaussian half-open interval has mass at most its length
times the supremum of the density. -/
theorem standard_gaussian_Ico_le {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Ico a b) ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (b-a) := by
  let c := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have h : gaussianReal 0 1 (Set.Ico a b) ≤ ENNReal.ofReal (c * (b-a)) := by
    rw [gaussianReal_apply 0 one_ne_zero]
    calc
      _ ≤ ∫⁻ _ in Set.Ico a b, ENNReal.ofReal c ∂volume := by
        apply lintegral_mono
        intro x
        exact ENNReal.ofReal_le_ofReal (standard_gaussian_pdf_le x)
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico,
          ENNReal.ofReal_mul hc]
  simpa only [measureReal_def, ENNReal.toReal_ofReal (mul_nonneg hc (sub_nonneg.mpr hab))] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- A uniform error on the strict CDF bounds even closed intervals,
including atoms at their endpoints. The Gaussian density bound
supplies the interval-length term. -/
theorem closed_interval_le_of_left_cdf_error (P : Measure ℝ) [IsProbabilityMeasure P]
    {ε a b : ℝ} (hab : a ≤ b)
    (h : ∀ t : ℝ, |P.real (Set.Iio t) - (gaussianReal 0 1).real (Set.Iio t)| ≤ ε) :
    P.real (Set.Icc a b) ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (b-a) + 2*ε := by
  let c := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  apply le_of_forall_pos_le_add
  intro δ hδ
  let u := δ / (1+c)
  have hdenom : 0 < 1+c := by positivity
  have hu : 0 < u := div_pos hδ hdenom
  have hbu : b ≤ b+u := by linarith
  have habu : a ≤ b+u := hab.trans hbu
  have hs : Set.Icc a b ⊆ Set.Ico a (b+u) :=
    fun _ hx => ⟨hx.1, hx.2.trans_lt (lt_add_of_pos_right _ hu)⟩
  have hErr := (abs_le.mp (interval_error_of_left_cdf_error P (gaussianReal 0 1) h habu)).2
  have hG := standard_gaussian_Ico_le habu
  change (gaussianReal 0 1).real (Set.Ico a (b+u)) ≤ c*(b+u-a) at hG
  have hcu : c*u ≤ δ := by
    have := (div_mul_cancel₀ δ hdenom.ne')
    change u * (1+c) = δ at this
    nlinarith only [this,hu]
  have hbnd : P.real (Set.Icc a b) ≤ P.real (Set.Ico a (b+u)) := measureReal_mono hs
  change P.real (Set.Icc a b) ≤ c*(b-a)+2*ε+δ
  nlinarith only [hbnd,hErr,hG,hcu]

/-- Exact application of the cited strict CDF bound to the closed
interval in the positive-drift time window. The bounds are in units of
the normalized sum, so no continuity assumption on the observation law
is required. -/
theorem shevtsova_closed_interval {Ω : Type u} [MeasurableSpace Ω]
    (hBE : ShevtsovaBerryEsseen.{u}) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X μ)
    (hid : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hmean : (∫ ω, X 0 ω ∂μ) = 0) (hvar : (∫ ω, (X 0 ω)^2 ∂μ) = 1)
    (hthird : Integrable (fun ω => |X 0 ω|^3) μ)
    {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a ≤ b) :
    μ.real {ω | epochWalk X n ω / Real.sqrt n ∈ Set.Icc a b} ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (b-a) +
        2 * ((0.4748 : ℝ) * (∫ ω, |X 0 ω|^3 ∂μ) / Real.sqrt n) := by
  let S (ω : Ω) := epochWalk X n ω / Real.sqrt n
  have hS : Measurable S := (Finset.measurable_fun_sum (Finset.range n) (fun k _ => hX k)).div_const _
  let P := μ.map S
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (μ.map S))
  have hcdf t : P.real (Set.Iio t) = μ.real {ω | epochWalk X n ω / Real.sqrt n < t} := by
    simp only [P, measureReal_def, Measure.map_apply hS measurableSet_Iio]
    rfl
  have h := closed_interval_le_of_left_cdf_error P hab
    (fun t => by rw [hcdf]; exact hBE μ X hX hind hid hmean hvar hthird n hn t)
  change μ.real (S ⁻¹' Set.Icc a b) ≤ _
  rw [← show P.real (Set.Icc a b) = μ.real (S ⁻¹' Set.Icc a b) by
    simp only [P, measureReal_def, Measure.map_apply hS measurableSet_Icc]]
  exact h

/-- The transverse small-ball estimate in observation units, uniform
over translations. The positive standard deviation is removed before
invoking the normalized Berry--Esseen statement. -/
theorem shevtsova_shifted_walk_smallball {Ω : Type u} [MeasurableSpace Ω]
    (hBE : ShevtsovaBerryEsseen.{u}) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X μ)
    (hid : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hmean : (∫ ω, X 0 ω ∂μ) = 0)
    {σ : ℝ} (hσ : 0 < σ) (hvar : (∫ ω, (X 0 ω)^2 ∂μ) = σ^2)
    (hthird : Integrable (fun ω => |X 0 ω|^3) μ)
    {n : ℕ} (hn : 0 < n) (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    μ.real {ω | |x+epochWalk X n ω| ≤ h} ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (2*h/(σ*Real.sqrt n)) +
        2 * ((0.4748 : ℝ) * (∫ ω, |X 0 ω|^3 ∂μ) / (σ^3 * Real.sqrt n)) := by
  let Y k ω := X k ω / σ
  let c := σ*Real.sqrt n
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc : 0 < c := mul_pos hσ (Real.sqrt_pos.mpr hnR)
  have hY k : Measurable (Y k) := (hX k).div_const _
  have hiY : iIndepFun Y μ := hind.comp (fun _ r => r/σ) (fun _ => measurable_id.div_const _)
  have hdY k : IdentDistrib (Y k) (Y 0) μ μ := (hid k).comp (measurable_id.div_const _)
  have hmY : (∫ ω, Y 0 ω ∂μ) = 0 := by
    dsimp only [Y]
    rw [integral_div, hmean, zero_div]
  have hvY : (∫ ω, (Y 0 ω)^2 ∂μ) = 1 := by
    simp_rw [Y, div_pow, integral_div, hvar]
    exact div_self (pow_ne_zero _ hσ.ne')
  have hYρ (ω : Ω) : |Y 0 ω|^3 = |X 0 ω|^3/σ^3 := by
    simp only [Y, abs_div, abs_of_pos hσ, div_pow]
  have htY : Integrable (fun ω => |Y 0 ω|^3) μ := by
    simp_rw [hYρ]
    exact hthird.div_const _
  have hI : (-h-x)/c ≤ (h-x)/c :=
    div_le_div_of_nonneg_right (by linarith) hc.le
  have hbound := shevtsova_closed_interval hBE μ Y hY hiY hdY hmY hvY htY hn hI
  have hwalk (ω : Ω) : epochWalk Y n ω / Real.sqrt n = epochWalk X n ω / c := by
    simp only [epochWalk, Y, ← Finset.sum_div, div_div, c]
  have hEvt : {ω | epochWalk Y n ω / Real.sqrt n ∈ Set.Icc ((-h-x)/c) ((h-x)/c)} =
      {ω | |x+epochWalk X n ω| ≤ h} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, hwalk, div_le_div_iff_of_pos_right hc, abs_le]
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  rw [hEvt] at hbound
  have hwidth : (h-x)/c - (-h-x)/c = 2*h/c := by rw [← sub_div]; ring
  rw [hwidth] at hbound
  simp_rw [hYρ] at hbound
  rw [integral_div] at hbound
  simpa only [mul_div_assoc, div_div] using hbound

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
