module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CausalTrace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The sum of the increments of an integer-time stopped process. Increment
`n` is the observation taken after the first `n` samples. -/
noncomputable def stoppedSum (τ : Ω → ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range (τ ω), X n ω

theorem measurable_stoppedSum {τ : Ω → ℕ} (hτ : Measurable τ)
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) :
    Measurable (stoppedSum τ X) := by
  intro s hs
  have hset : stoppedSum τ X ⁻¹' s =
      ⋃ n, {ω | τ ω = n} ∩ (fun ω => ∑ j ∈ Finset.range n, X j ω) ⁻¹' s := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨τ ω, rfl, h⟩
    · rintro ⟨n, hn, h⟩
      simpa [stoppedSum, hn] using h
  rw [hset]
  apply MeasurableSet.iUnion
  intro n
  exact (hτ (measurableSet_singleton n)).inter ((Finset.measurable_sum _ fun j _ => hX j) hs)

private theorem measure_tail_tsum (μ : Measure Ω) {τ : Ω → ℕ} (hτ : Measurable τ) :
    (∑' n, μ {ω | n < τ ω}) = ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ := by
  let f (n : ℕ) : Ω → ℝ≥0∞ := Set.indicator {ω | n < τ ω} (fun _ => 1)
  have hz (n : ℕ) : MeasurableSet {ω | n < τ ω} := measurableSet_lt measurable_const hτ
  have hf (n : ℕ) : Measurable (f n) := measurable_const.indicator (hz n)
  calc
    _ = ∑' n, ∫⁻ ω, f n ω ∂μ := tsum_congr fun n =>
      (by simp [f, lintegral_indicator (hz n)])
    _ = ∫⁻ ω, ∑' n, f n ω ∂μ := (lintegral_tsum fun n => (hf n).aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro ω
      rw [tsum_eq_sum (s := Finset.range (τ ω))]
      · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))]
        · simp
        · intro n hn
          exact Set.indicator_of_mem (Finset.mem_range.mp hn) _
      · intro n hn
        exact Set.indicator_of_notMem (fun h => hn (Finset.mem_range.mpr h)) _

/-- Exchange expectation with a stopped sum using an integrable sample count
and a uniform bound on the absolute increment integrated on each predictable
survival event. This proves integrability as well as the exact sum identity. -/
theorem integral_stoppedSum (μ : Measure Ω) {τ : Ω → ℕ} (hτ : Measurable τ)
    (hτfinite : (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ) ≠ ∞) (X : ℕ → Ω → ℝ)
    (hX : ∀ n, Measurable (X n)) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hAbs : ∀ n, (∫⁻ ω in {ω | n < τ ω}, ‖X n ω‖ₑ ∂μ) ≤ B * μ {ω | n < τ ω}) :
    Integrable (stoppedSum τ X) μ ∧
      ∫ ω, stoppedSum τ X ω ∂μ = ∑' n, ∫ ω in {ω | n < τ ω}, X n ω ∂μ := by
  let f (n : ℕ) : Ω → ℝ := Set.indicator {ω | n < τ ω} (X n)
  have hE (n : ℕ) : MeasurableSet {ω | n < τ ω} := measurableSet_lt measurable_const hτ
  have hf (n : ℕ) : Measurable (f n) := (hX n).indicator (hE n)
  have hnorm_lintegral (n : ℕ) : (∫⁻ ω, ‖f n ω‖ₑ ∂μ) =
      ∫⁻ ω in {ω | n < τ ω}, ‖X n ω‖ₑ ∂μ := by
    rw [← lintegral_indicator (hE n)]
    apply lintegral_congr
    intro ω
    by_cases h : ω ∈ {ω | n < τ ω} <;> simp [f, h]
  have hfinite : (∑' n, ∫⁻ ω, ‖f n ω‖ₑ ∂μ) < ∞ := by
    calc
      _ ≤ ∑' n, B * μ {ω | n < τ ω} :=
        tsum_le_tsum fun n => (hnorm_lintegral n).trans_le (hAbs n)
      _ = B * ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ := by
        rw [ENNReal.tsum_mul_left, measure_tail_tsum μ hτ]
      _ < ∞ := ENNReal.mul_lt_top hB.lt_top hτfinite.lt_top
  have hsum (ω : Ω) : stoppedSum τ X ω = ∑' n, f n ω := by
    rw [tsum_eq_sum (s := Finset.range (τ ω))]
    · apply Finset.sum_congr rfl
      intro n hn
      exact (Set.indicator_of_mem (Finset.mem_range.mp hn) _).symm
    · intro n hn
      exact Set.indicator_of_notMem (fun h => hn (Finset.mem_range.mpr h)) _
  refine ⟨⟨(measurable_stoppedSum hτ hX).aestronglyMeasurable, ?_⟩, ?_⟩
  · apply lt_of_le_of_lt (b := ∫⁻ ω, ∑' n, ‖f n ω‖ₑ ∂μ)
    · apply lintegral_mono
      intro ω
      change ‖stoppedSum τ X ω‖ₑ ≤ ∑' n, ‖f n ω‖ₑ
      rw [hsum]
      exact eNorm_tsum_le_tsum_eNorm
    · rw [lintegral_tsum (fun n => (hf n).eNorm.aemeasurable)]
      exact hfinite
  · simp_rw [hsum]
    rw [integral_tsum (fun n => (hf n).aestronglyMeasurable) hfinite.ne]
    exact tsum_congr fun n => integral_indicator (hE n)

namespace CausalTrace

universe u

noncomputable section

variable {R Y : Type u} {A : Type*} [MeasurableSpace R] [MeasurableSpace Y]
  [MeasurableSpace A]

/-- A reward on the sample just produced by the chosen action. -/
def sampledReward (trace : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (Z : A → Y → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  let h := trace.atTime (n + 1) ω
  Z (policy.next n h.1) h.2

/-- The predictable conditional mean of the reward. -/
def meanReward (trace : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (P : Kernel A Y) (Z : A → Y → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∫ y, Z (policy.next n (trace.atTime n ω)) y ∂(P (policy.next n (trace.atTime n ω)))

private theorem measurable_reward_on_history (policy : CausalPolicy R Y A)
    {Z : A → Y → ℝ} (hZ : Measurable (Function.uncurry Z)) (n : ℕ) :
    Measurable (fun h : CausalHistory R Y n × Y => Z (policy.next n h.1) h.2) :=
  hZ.comp (((policy.next_measurable n).comp measurable_fst).prodMk measurable_snd)

/-- Integrate a sample reward over any event known before the sample,
using its action kernel and the same event under the trace law. -/
theorem causal_step_on_event (trace : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (P : Kernel A Y) [IsMarkovKernel P] {μ : Measure Ω}
    (hμ : trace.HasCausalLaw μ policy P) {Z : A → Y → ℝ} (hZ : Measurable (Function.uncurry Z))
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hZabs : ∀ a, (∫⁻ y, ‖Z a y‖ₑ ∂(P a)) ≤ B)
    (n : ℕ) {E : Set Ω} (hE : MeasurableSet[trace.historySigma n] E) :
    (∫⁻ ω in E, ‖trace.sampledReward policy Z n ω‖ₑ ∂μ) ≤ B * μ E ∧
    ∫ ω in E, trace.sampledReward policy Z n ω ∂μ =
      ∫ ω in E, trace.meanReward policy P Z n ω ∂μ := by
  obtain ⟨T, hT, hTE⟩ := MeasurableSpace.measurableSet_comap.mp hE
  let μn := μ.map (trace.atTime n)
  let κ := P.comap (policy.next n) (policy.next_measurable n)
  have : IsProbabilityMeasure μn := by
    change IsProbabilityMeasure (μ.map (trace.atTime n))
    rw [hμ.map_atTime n]
    infer_instance
  let Zₙ (h : CausalHistory R Y n × Y) := Z (policy.next n h.1) h.2
  have hg : Measurable Zₙ := measurable_reward_on_history policy hZ n
  have hmean : Measurable (fun h : CausalHistory R Y n => ∫ y, Zₙ (h,y) ∂(κ h)) :=
    Measurable.stronglyMeasurable hg |>.integral_kernel_prod_right' (κ := κ) |>.measurable
  have hprod : MeasurableSet (T ×ˢ (Set.univ : Set Y)) := hT.prod MeasurableSet.univ
  let g : Ω → CausalHistory R Y n × Y := trace.atTime (n + 1)
  have hgm : Measurable g := trace.measurable_atTime (n + 1)
  have hmap : μ.map g = μn ⊗ₘ κ := hμ.step_law n
  have hpre : g ⁻¹' (T ×ˢ (Set.univ : Set Y)) = E := by
    ext ω
    change (g ω).1 ∈ T ∧ (g ω).2 ∈ (Set.univ : Set Y) ↔ ω ∈ E
    have heq : (g ω).1 = trace.atTime n ω := trace.coherent n ω
    simp only [heq, ← hTE, Set.mem_preimage, Set.mem_univ, and_true]
  have hnorm :
      (∫⁻ h in T ×ˢ (Set.univ : Set Y), ‖Zₙ h‖ₑ ∂(μn ⊗ₘ κ)) ≤ B * μ E := by
    rw [Measure.setLIntegral_compProd hg.eNorm hT MeasurableSet.univ]
    calc
      _ ≤ ∫⁻ _ in T, B ∂μn := lintegral_mono fun h => by
        rw [Measure.restrict_univ]
        exact hZabs (policy.next n h)
      _ = _ := by simp [lintegral_const, μn, Measure.map_apply (trace.measurable_atTime n) hT, hTE]
  have hfinite :
      IntegrableOn Zₙ (T ×ˢ (Set.univ : Set Y)) (μn ⊗ₘ κ) := by
    refine ⟨hg.aestronglyMeasurable, hnorm.trans_lt ?_⟩
    rw [← hTE, ← Measure.map_apply (trace.measurable_atTime n) hT]
    exact ENNReal.mul_lt_top hB.lt_top (measure_lt_top μn T)
  constructor
  · change (∫⁻ ω in E, ‖Zₙ (g ω)‖ₑ ∂μ) ≤ B * μ E
    conv_lhs => rw [← hpre, ← setLIntegral_map hprod hg.eNorm hgm, hmap]
    exact hnorm
  · calc
      _ = ∫ h in T ×ˢ (Set.univ : Set Y), Zₙ h ∂(μn ⊗ₘ κ) := by
        change (∫ ω in E, Zₙ (g ω) ∂μ) = _
        rw [← hmap, setIntegral_map hprod hg.aestronglyMeasurable hgm.aemeasurable, hpre]
      _ = ∫ h in T, ∫ y, Zₙ (h,y) ∂(κ h) ∂μn := by
        rw [Measure.setIntegral_compProd hT MeasurableSet.univ hfinite]
        simp only [Measure.restrict_univ]
      _ = _ := by
        rw [setIntegral_map hT hmean.aestronglyMeasurable
          (trace.measurable_atTime n).aemeasurable, hTE]
        rfl

/-- The exact stopped-expectation identity for a causal sampling policy.
Finite expected sample count and a uniform single-action first moment suffice. -/
theorem stopped_causal_reward_mean (trace : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (P : Kernel A Y) [IsMarkovKernel P] {μ : Measure Ω}
    (hμ : trace.HasCausalLaw μ policy P) {τ : Ω → ℕ} (hτ : Measurable τ)
    (hτfinite : (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ) ≠ ∞)
    (hτpredictable : ∀ n, MeasurableSet[trace.historySigma n] {ω | n < τ ω})
    (Z : A → Y → ℝ) (hZ : Measurable (Function.uncurry Z))
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hZabs : ∀ a, (∫⁻ y, ‖Z a y‖ₑ ∂(P a)) ≤ B) :
    Integrable (stoppedSum τ (trace.sampledReward policy Z)) μ ∧
    Integrable (stoppedSum τ (trace.meanReward policy P Z)) μ ∧
    ∫ ω, stoppedSum τ (trace.sampledReward policy Z) ω ∂μ =
      ∫ ω, stoppedSum τ (trace.meanReward policy P Z) ω ∂μ := by
  have hX n : Measurable (trace.sampledReward policy Z n) :=
    (measurable_reward_on_history policy hZ n).comp (trace.measurable_atTime (n + 1))
  have hmean : Measurable (fun a => ∫ y, Z a y ∂(P a)) :=
    hZ.stronglyMeasurable.integral_kernel_prod_right' (κ := P) |>.measurable
  have hY n : Measurable (trace.meanReward policy P Z n) :=
    hmean.comp ((policy.next_measurable n).comp (trace.measurable_atTime n))
  have hstep (n : ℕ) := causal_step_on_event trace policy P hμ hZ hB hZabs n (hτpredictable n)
  have hmean_abs (n : ℕ) :
      (∫⁻ ω in {ω | n < τ ω}, ‖trace.meanReward policy P Z n ω‖ₑ ∂μ) ≤
        B * μ {ω | n < τ ω} := by
    calc
      _ ≤ ∫⁻ _ in {ω | n < τ ω}, B ∂μ := lintegral_mono fun ω =>
        (eNorm_integral_le_lintegral_eNorm _).trans (hZabs (policy.next n (trace.atTime n ω)))
      _ = _ := by simp
  obtain ⟨hXi, hXeq⟩ := integral_stoppedSum μ hτ hτfinite _ hX hB (fun n => (hstep n).1)
  obtain ⟨hYi, hYeq⟩ := integral_stoppedSum μ hτ hτfinite _ hY hB hmean_abs
  refine ⟨hXi, hYi, ?_⟩
  rw [hXeq, hYeq]
  exact tsum_congr (fun n => (hstep n).2)

end

end CausalTrace

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
