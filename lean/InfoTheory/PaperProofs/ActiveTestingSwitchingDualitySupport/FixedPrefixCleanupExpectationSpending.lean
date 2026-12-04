module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PredictableSpending

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

noncomputable section

universe u

variable {Ω A : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace R] [MeasurableSpace Y]

private theorem cleanup_lintegral_occupancy (μ : Measure Ω) {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) :
    (∑' n : ℕ, μ (E n)) =
      ∫⁻ ω, ∑' n : ℕ, (E n).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
  rw [lintegral_tsum (fun n => (measurable_const.indicator (hE n)).aemeasurable)]
  exact tsum_congr (fun n => by rw [lintegral_indicator_const (hE n),one_mul])

/-- The expected absolute variation spent on predictable increments is
bounded by the first absolute moment times expected occupation. -/
theorem selectedAbsoluteReward_lintegral_le_expected_occupancy (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hLaw : tr.HasCausalLaw μ policy P)
    {Z : A → Y → ℝ} (hZ : Measurable (Function.uncurry Z)) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hMom : ∀ a, (∫⁻ y, ‖Z a y‖ₑ ∂P a) ≤ B)
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet[tr.historySigma n] (E n)) :
    (∫⁻ ω, tr.selectedAbsoluteReward policy Z E ω ∂μ) ≤
      B * ∫⁻ ω, ∑' n : ℕ, (E n).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
  have hEm (n : ℕ) : MeasurableSet (E n) := tr.historySigma_le n _ (hE n)
  have hMeas (n : ℕ) : Measurable (fun ω => ‖tr.sampledReward policy Z n ω‖ₑ) := by
    have hg : Measurable (fun h : CausalHistory R Y n × Y => Z (policy.next n h.1) h.2) :=
      hZ.comp (((policy.next_measurable n).comp measurable_fst).prodMk measurable_snd)
    exact (hg.comp (tr.measurable_atTime (n+1))).eNorm
  unfold selectedAbsoluteReward
  rw [lintegral_tsum (fun n => ((hMeas n).indicator (hEm n)).aemeasurable)]
  calc
    _ = ∑' n : ℕ, ∫⁻ ω in E n, ‖tr.sampledReward policy Z n ω‖ₑ ∂μ :=
      tsum_congr fun n => by rw [lintegral_indicator (hEm n)]
    _ ≤ ∑' n : ℕ, B*μ (E n) := tsum_le_tsum fun n =>
      (tr.causal_step_on_event policy P hLaw hZ hB hMom n (hE n)).1
    _ = _ := by rw [ENNReal.tsum_mul_left, cleanup_lintegral_occupancy μ hEm]

private theorem cleanup_sum_indicator_interval (start finish : Ω → ℕ) (ω : Ω)
    (f : ℕ → Ω → ℝ≥0∞) :
    (∑' n : ℕ, {s | start s ≤ n ∧ n < finish s}.indicator (f n) ω) =
      ∑ n ∈ Finset.Ico (start ω) (finish ω), f n ω := by
  rw [tsum_eq_sum (s := Finset.Ico (start ω) (finish ω))]
  · exact Finset.sum_congr rfl fun _ hn => indicator_of_mem (Finset.mem_Ico.mp hn) _
  · intro n hn
    exact indicator_of_notMem (fun h => hn (Finset.mem_Ico.mpr h)) _

/-- For a predictable random interval the total absolute reward is bounded
in expectation by its expected length times the first absolute moment. -/
theorem stopped_interval_absoluteReward_lintegral_le (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hLaw : tr.HasCausalLaw μ policy P)
    {Z : A → Y → ℝ} (hZ : Measurable (Function.uncurry Z)) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hMom : ∀ a, (∫⁻ y, ‖Z a y‖ₑ ∂P a) ≤ B)
    {start finish : Ω → ℕ}
    (hLive : ∀ n, MeasurableSet[tr.historySigma n] {ω | start ω ≤ n ∧ n < finish ω}) :
    (∫⁻ ω, ∑ n ∈ Finset.Ico (start ω) (finish ω), ‖tr.sampledReward policy Z n ω‖ₑ ∂μ) ≤
      B * ∫⁻ ω, ((finish ω-start ω : ℕ) : ℝ≥0∞) ∂μ := by
  have h := tr.selectedAbsoluteReward_lintegral_le_expected_occupancy policy P hLaw hZ hB hMom hLive
  unfold selectedAbsoluteReward at h
  simp_rw [cleanup_sum_indicator_interval start finish] at h
  simpa only [Finset.sum_const, Nat.card_Ico, nsmul_one] using h

/-- At the end of a stopped interval the expected coordinate magnitude is
at most its entry magnitude plus the expected absolute variation. -/
theorem stopped_interval_terminal_magnitude_le (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hLaw : tr.HasCausalLaw μ policy P)
    {Z : A → Y → ℝ} (hZ : Measurable (Function.uncurry Z)) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hMom : ∀ a, (∫⁻ y, ‖Z a y‖ₑ ∂P a) ≤ B)
    {start finish : Ω → ℕ}
    (hLive : ∀ n, MeasurableSet[tr.historySigma n] {ω | start ω ≤ n ∧ n < finish ω})
    {x y : Ω → ℝ} (hx : Measurable x)
    (hScore : ∀ ω, y ω = x ω +
      ∑ n ∈ Finset.Ico (start ω) (finish ω), tr.sampledReward policy Z n ω) :
    (∫⁻ ω, ‖y ω‖ₑ ∂μ) ≤ (∫⁻ ω, ‖x ω‖ₑ ∂μ) +
      B*(∫⁻ ω, ((finish ω-start ω : ℕ) : ℝ≥0∞) ∂μ) := by
  have hAdd (ω : Ω) : ‖y ω‖ₑ ≤ ‖x ω‖ₑ +
      ∑ n ∈ Finset.Ico (start ω) (finish ω), ‖tr.sampledReward policy Z n ω‖ₑ := by
    rw [hScore]
    exact (eNorm_add_le _ _).trans (add_le_add_right (eNorm_sum_le _ _) _)
  calc
    _ ≤ ∫⁻ ω, ‖x ω‖ₑ +
        (∑ n ∈ Finset.Ico (start ω) (finish ω), ‖tr.sampledReward policy Z n ω‖ₑ) ∂μ :=
      lintegral_mono hAdd
    _ = (∫⁻ ω, ‖x ω‖ₑ ∂μ) +
        (∫⁻ ω, ∑ n ∈ Finset.Ico (start ω) (finish ω), ‖tr.sampledReward policy Z n ω‖ₑ ∂μ) :=
      lintegral_add_left hx.eNorm _
    _ ≤ _ := add_le_add_right (tr.stopped_interval_absoluteReward_lintegral_le policy P hLaw hZ hB hMom hLive) _

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

open Lean Elab Command

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.selectedAbsoluteReward_lintegral_le_expected_occupancy,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.stopped_interval_absoluteReward_lintegral_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.stopped_interval_terminal_magnitude_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
