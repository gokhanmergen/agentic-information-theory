import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.ExponentialLikelihood
import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.RateBound

open scoped BigOperators ENNReal Classical

namespace InfoTheory.Solutions.TimingChannelGeneralQueueSupport

open MeasureTheory

private theorem fifoUnitWeight_eq_vectorDensity {n : ℕ} (s : Fin n → ℝ) :
    fifoUnitWeight s = exponentialVectorDensity 1 s := by
  unfold fifoUnitWeight exponentialVectorDensity
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => unitExponentialService.nonneg (s i))]
  simp [exponentialDensity, unitExponentialService]

/-- The exact output-gap transport gives bounded-time comparison to the
unit-exponential reference measure, uniformly over the arrival vector. -/
theorem fifoGapEarlyDomination : FifoEarlyDomination := by
  intro n x T A hA hT
  let F (y : Fin n → ℝ) : ℝ≥0∞ := if y ∈ A then 1 else 0
  have hF : Measurable F := measurable_const.ite hA measurable_const
  have hrun : Measurable (fun s : Fin n → ℝ => (fifoGapRun n 0 x s).1) :=
    ((fifoGapRun_measurable n).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).fst
  have ht := fifoGapDensity_lintegral n 0 x F hF
  rw [exponentialVectorDensity_lintegral 1 zero_lt_one n
    (fun s => F (fifoGapRun n 0 x s).1) (hF.comp hrun)] at ht
  have hleft : (∫⁻ s, fifoSelectedWeight A (fifoGapRun n 0 x s).1 s) =
      ∫⁻ y, fifoGapDensity 0 x y * F y := by
    refine (lintegral_congr fun s => ?_).trans ht
    rw [← fifoUnitWeight_eq_vectorDensity]
    by_cases hs : (fifoGapRun n 0 x s).1 ∈ A <;> simp [F, fifoSelectedWeight, hs]
  have hselected : Measurable (fun y => fifoSelectedWeight A y y) :=
    (fifoUnitWeight_measurable n).ite hA measurable_const
  rw [hleft, ← lintegral_const_mul _ hselected]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ A
  · simp only [F, fifoSelectedWeight, hy, ite_true, mul_one]
    have he : fifoGapDensity 0 x y = fifoUnitWeight (fifoResidual 0 x y) := by
      rw [fifoUnitWeight_eq_vectorDensity]
      rfl
    rw [he]
    exact fifoUnitWeight_le_reference (fun i => sub_le_self _ (le_max_right _ _)) (hT y hy)
  · simp [F, fifoSelectedWeight, hy]

run_cmd do
  let axioms ← Lean.collectAxioms `fifoGapEarlyDomination
  unless axioms.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
    throwError "Nonstandard axioms in fifoGapEarlyDomination: {axioms}"

end InfoTheory.Solutions.TimingChannelGeneralQueueSupport
