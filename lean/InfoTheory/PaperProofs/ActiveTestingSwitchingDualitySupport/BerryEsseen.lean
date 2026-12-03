module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory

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

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
