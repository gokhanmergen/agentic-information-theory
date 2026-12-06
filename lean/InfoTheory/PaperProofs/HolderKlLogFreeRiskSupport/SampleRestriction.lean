import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.Redundancy

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

variable {X : Type*} [MeasurableSpace X]

/-- The event that every observation in a word belongs to the indicated set. -/
def allIn (A : Set X) : (n : ℕ) → Set (Word X n)
  | 0 => univ
  | n+1 => allIn A n ×ˢ A

theorem measurableSet_allIn {A : Set X} (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (allIn A n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih => exact ih.prod hA

instance iid_isFiniteMeasure (μ : Measure X) [IsFiniteMeasure μ] (n : ℕ) :
    IsFiniteMeasure (iid μ n) := by
  induction n with
  | zero => exact inferInstanceAs (IsFiniteMeasure (Measure.dirac PUnit.unit))
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (IsFiniteMeasure ((iid μ n).prod μ))

theorem restrict_iid (μ : Measure X) [IsFiniteMeasure μ] (A : Set X) (n : ℕ) :
    (iid μ n).restrict (allIn A n) = iid (μ.restrict A) n := by
  induction n with
  | zero => exact Measure.restrict_univ
  | succ n ih =>
    change ((iid μ n).prod μ).restrict ((allIn A n) ×ˢ A) =
      (iid (μ.restrict A) n).prod (μ.restrict A)
    rw [← Measure.prod_restrict, ih]

theorem iid_allIn (μ : Measure X) [IsFiniteMeasure μ] (A : Set X) (n : ℕ) :
    (iid μ n) (allIn A n) = (μ A)^n := by
  induction n with
  | zero => simp only [allIn, iid, pow_zero]; exact Measure.dirac_apply_of_mem (mem_univ _)
  | succ n ih =>
    change ((iid μ n).prod μ) ((allIn A n) ×ˢ A) = _
    rw [Measure.prod_prod, ih, pow_succ]

theorem restrict_densityMeasure_eq_of_eqOn {μ : Measure X} {f g : X → ℝ}
    {A : Set X} (hA : MeasurableSet A) (h : EqOn f g A) :
    (densityMeasure μ f).restrict A = (densityMeasure μ g).restrict A := by
  simp only [densityMeasure, restrict_withDensity hA]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hA] with x hx
  rw [h hx]

theorem restricted_samples_eq_of_eqOn {μ : Measure X} {f g : X → ℝ}
    (hf : IsDensity μ f) (hg : IsDensity μ g) {A : Set X} (hA : MeasurableSet A)
    (h : EqOn f g A) (n : ℕ) :
    (iid (densityMeasure μ f) n).restrict (allIn A n) =
      (iid (densityMeasure μ g) n).restrict (allIn A n) := by
  letI := densityMeasure_isProbability hf
  letI := densityMeasure_isProbability hg
  rw [restrict_iid, restrict_iid, restrict_densityMeasure_eq_of_eqOn hA h]

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
