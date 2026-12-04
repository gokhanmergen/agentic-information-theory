module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedMean
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

noncomputable section

universe u

variable {Ω A : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace R] [MeasurableSpace Y]

/-- Count only selected increments, where the selections are known
before each observation is drawn. -/
def selectedAbsoluteReward (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (Z : A → Y → ℝ) (E : ℕ → Set Ω) (ω : Ω) : ℝ≥0∞ :=
  ∑' n, (E n).indicator (fun ω => ‖tr.sampledReward policy Z n ω‖ₑ) ω

theorem measurable_selectedAbsoluteReward (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) {Z : A → Y → ℝ} (hZ : Measurable (Function.uncurry Z))
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet[tr.historySigma n] (E n)) :
    Measurable (tr.selectedAbsoluteReward policy Z E) := by
  refine Measurable.tsum fun n => ?_
  have hg : Measurable (fun h : CausalHistory R Y n × Y => Z (policy.next n h.1) h.2) :=
    hZ.comp (((policy.next_measurable n).comp measurable_fst).prodMk measurable_snd)
  exact (hg.comp (tr.measurable_atTime (n+1))).eNorm.indicator (tr.historySigma_le n _ (hE n))

/-- The expected absolute cost of a predictable sample budget is at
most the budget times the uniform first absolute moment. -/
theorem selectedAbsoluteReward_lintegral_le (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hLaw : tr.HasCausalLaw μ policy P)
    {Z : A → Y → ℝ} (hZ : Measurable (Function.uncurry Z)) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hMom : ∀ a, (∫⁻ y, ‖Z a y‖ₑ ∂(P a)) ≤ B)
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet[tr.historySigma n] (E n))
    (K : ℕ) (hCap : ∀ ω, (∑' n, (E n).indicator (fun _ => (1:ℝ≥0∞)) ω) ≤ K) :
    ∫⁻ ω, tr.selectedAbsoluteReward policy Z E ω ∂μ ≤ B*K := by
  have hEm (n : ℕ) : MeasurableSet (E n) := tr.historySigma_le n _ (hE n)
  have hMeas (n : ℕ) : Measurable (fun ω => ‖tr.sampledReward policy Z n ω‖ₑ) := by
    have hg : Measurable (fun h : CausalHistory R Y n × Y => Z (policy.next n h.1) h.2) :=
      hZ.comp (((policy.next_measurable n).comp measurable_fst).prodMk measurable_snd)
    exact (hg.comp (tr.measurable_atTime (n+1))).eNorm
  have hSum : (∑' n, μ (E n)) ≤ K := by
    calc
      _ = ∑' n, ∫⁻ ω, (E n).indicator (fun _ => (1:ℝ≥0∞)) ω ∂μ := by
        apply tsum_congr
        intro n
        simp [lintegral_indicator (hEm n)]
      _ = ∫⁻ ω, ∑' n, (E n).indicator (fun _ => (1:ℝ≥0∞)) ω ∂μ := by
        rw [lintegral_tsum (fun n => (measurable_const.indicator (hEm n)).aemeasurable)]
      _ ≤ ∫⁻ _ω, (K:ℝ≥0∞) ∂μ := lintegral_mono hCap
      _ = _ := by simp
  unfold selectedAbsoluteReward
  rw [lintegral_tsum (fun n => ((hMeas n).indicator (hEm n)).aemeasurable)]
  calc
    _ = ∑' n, ∫⁻ ω in E n, ‖tr.sampledReward policy Z n ω‖ₑ ∂μ := by
      apply tsum_congr
      intro n
      rw [lintegral_indicator (hEm n)]
    _ ≤ ∑' n, B*μ (E n) := ENNReal.tsum_le_tsum fun n =>
      (tr.causal_step_on_event policy P hLaw hZ hB hMom n (hE n)).1
    _ = B*(∑' n, μ (E n)) := ENNReal.tsum_mul_left
    _ ≤ _ := by gcongr

theorem selectedAbsoluteReward_tail_le (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hLaw : tr.HasCausalLaw μ policy P)
    {Z : A → Y → ℝ} (hZ : Measurable (Function.uncurry Z)) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hMom : ∀ a, (∫⁻ y, ‖Z a y‖ₑ ∂(P a)) ≤ B)
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet[tr.historySigma n] (E n))
    (K : ℕ) (hCap : ∀ ω, (∑' n, (E n).indicator (fun _ => (1:ℝ≥0∞)) ω) ≤ K)
    {h : ℝ≥0∞} (hp : h ≠ 0) (hf : h ≠ ⊤) :
    μ {ω | h ≤ tr.selectedAbsoluteReward policy Z E ω} ≤ B*K/h :=
  (meas_ge_le_lintegral_div
    (tr.measurable_selectedAbsoluteReward policy hZ hE).aemeasurable hp hf).trans
      (ENNReal.div_le_div_right (tr.selectedAbsoluteReward_lintegral_le policy P hLaw hZ hB hMom hE K hCap) _)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
