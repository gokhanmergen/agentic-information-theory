module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

universe u

noncomputable section

/-- Shevtsova, arXiv:1111.6554v1 (28 November 2011), Corollary 1, p. 3
and equation (1), p. 1. The left-continuous CDF uses a strictly sublevel
event. The normalization is by the square root of the positive sample size,
with unit variance and finite third absolute moment. -/
def ShevtsovaBerryEsseen : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ), (∀ k, Measurable (X k)) →
    iIndepFun X μ → (∀ k, IdentDistrib (X k) (X 0) μ μ) →
    (∫ ω, X 0 ω ∂μ) = 0 → (∫ ω, (X 0 ω) ^ 2 ∂μ) = 1 →
    Integrable (fun ω => |X 0 ω| ^ 3) μ →
    ∀ (n : ℕ), 1 ≤ n → ∀ x : ℝ,
      |μ.real {ω | (∑ k ∈ Finset.range n, X k ω) < x * Real.sqrt n} -
        (gaussianReal 0 1).real (Set.Iio x)| ≤
          (4748 / 10000 : ℝ) * (∫ ω, |X 0 ω| ^ 3 ∂μ) / Real.sqrt n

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

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
