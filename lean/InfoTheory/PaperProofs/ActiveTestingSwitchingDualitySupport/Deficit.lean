module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedMean

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The per-rival LLR deficit under a probability law, given the exact
change-of-measure bounds on the successful-decision and full events. -/
theorem expected_llr_deficit (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E : Set Ω} (hE : MeasurableSet E) {S : Ω → ℝ} (hS : Integrable S μ)
    (hX : Integrable (fun ω => Real.exp (-S ω)) μ) {α : ℝ}
    (hα : 0 < α) (hα' : α < Real.exp (-1))
    (herror : μ.real Eᶜ ≤ α) (haltError : (∫ ω in E, Real.exp (-S ω) ∂μ) ≤ α)
    (haltTotal : (∫ ω, Real.exp (-S ω) ∂μ) ≤ 1) :
    let L := -Real.log α
    (∫ ω in E, |L - S ω| ∂μ) - (1 + 3 * α * L) ≤ ∫ ω, S ω - L ∂μ := by
  let L := -Real.log α
  change (∫ ω in E, |L - S ω| ∂μ) - (1 + 3 * α * L) ≤ ∫ ω, S ω - L ∂μ
  have hL : 1 < L := by
    have h := Real.strictMonoOn_log (Set.mem_Ioi.mpr hα)
      (Set.mem_Ioi.mpr (Real.exp_pos (-1))) hα'
    rw [Real.log_exp] at h
    dsimp [L]
    linarith
  have hshort : Integrable (fun ω => |L - S ω|) μ :=
    (integrable_const L |>.sub hS).abs
  have hSL : Integrable (fun ω => S ω - L) μ := hS.sub (integrable_const _)
  have hsuccess :
      (∫ ω in E, |L - S ω| ∂μ) - 1 ≤ ∫ ω in E, S ω - L ∂μ := by
    have hbound (ω : Ω) : |L - S ω| - α⁻¹ * Real.exp (-S ω) ≤ S ω - L := by
      have h := (exponential_deficit_bound (L - S ω)).2
      rw [sub_eq_add_neg L, Real.exp_add, show Real.exp L = α⁻¹ by
        simp only [L, Real.exp_neg, Real.exp_log hα]] at h
      rw [← sub_eq_add_neg] at h
      linarith only [h]
    have h := setIntegral_mono_on
      (hshort.sub (hX.const_mul α⁻¹)).integrableOn hSL.integrableOn hE
      (fun ω _ => hbound ω)
    change (∫ ω in E, |L - S ω| - α⁻¹ * Real.exp (-S ω) ∂μ) ≤ _ at h
    rw [integral_sub hshort.integrableOn (hX.const_mul α⁻¹).integrableOn,
      integral_const_mul] at h
    have hscaled := mul_le_mul_of_nonneg_left haltError (inv_nonneg.mpr hα.le)
    rw [inv_mul_cancel₀ hα.ne'] at hscaled
    linarith
  have hcomplement : -(2 * α * L) ≤ ∫ ω in Eᶜ, S ω - L ∂μ := by
    have hbound (ω : Ω) : (1 - 2 * L) - α * Real.exp (-S ω) ≤ S ω - L := by
      have h := Real.add_one_le_exp (Real.log α + -S ω)
      rw [Real.exp_add, Real.exp_log hα] at h
      dsimp [L]
      linarith
    have hc : Integrable (fun _ : Ω => 1 - 2 * L) μ := integrable_const _
    have h := setIntegral_mono_on
      (hc.sub (hX.const_mul α)).integrableOn hSL.integrableOn hE.compl
      (fun ω _ => hbound ω)
    change (∫ ω in Eᶜ, (1 - 2 * L) - α * Real.exp (-S ω) ∂μ) ≤ _ at h
    rw [integral_sub hc.integrableOn (hX.const_mul α).integrableOn,
      setIntegral_const, smul_eq_mul, integral_const_mul] at h
    have hmass := mul_le_mul_of_nonpos_right herror (by linarith : 1 - 2 * L ≤ 0)
    have htotal := (setIntegral_le_integral (s := Eᶜ) hX
      (Filter.Eventually.of_forall fun ω => (Real.exp_pos (-S ω)).le)).trans haltTotal
    have hscaled := mul_le_mul_of_nonneg_left htotal hα.le
    linarith
  rw [← integral_add_compl hE hSL]
  have : 0 ≤ α * L := mul_nonneg hα.le (by linarith)
  linarith

namespace CausalTrace

universe u

variable {A : Type*} {R Y : Type u} [MeasurableSpace R] [MeasurableSpace Y]
  [MeasurableSpace A]

private theorem HasCausalLaw.isProbabilityMeasure {trace : CausalTrace Ω R Y} {μ : Measure Ω}
    {policy : CausalPolicy R Y A} {P : Kernel A Y} (h : trace.HasCausalLaw μ policy P) :
    IsProbabilityMeasure μ := by
  constructor
  rw [← Set.preimage_univ (f := trace.atTime 0),
    ← Measure.map_apply (trace.measurable_atTime 0) MeasurableSet.univ, h.seed_law]
  exact policy.seed_probability.measure_univ

/-- The finite-history LLR is the sum of the sampled single-action LLRs. -/
theorem logLikelihood_eq_sum [Countable A] (trace : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q] (n : ℕ) (ω : Ω) :
    policy.logLikelihood P Q n (trace.atTime n ω) =
      ∑ j ∈ Finset.range n, trace.sampledReward policy (CausalPolicy.actionLogRatio P Q) j ω := by
  induction n with
  | zero => simp [CausalPolicy.logLikelihood]
  | succ n ih =>
    change policy.logLikelihood P Q n (trace.atTime (n + 1) ω).1 +
      trace.sampledReward policy (CausalPolicy.actionLogRatio P Q) n ω = _
    rw [trace.coherent n ω, ih, Finset.sum_range_succ]

private theorem stopping_slices (trace : CausalTrace Ω R Y) {τ : Ω → ℕ}
    (hτpredictable : ∀ n, MeasurableSet[trace.historySigma n] {ω | n < τ ω}) :
    ∀ n, MeasurableSet[trace.historySigma n] {ω | τ ω = n}
  | 0 => by
    convert (hτpredictable 0).compl using 1
    ext ω
    change τ ω = 0 ↔ ¬ 0 < τ ω
    omega
  | n + 1 => by
    convert (trace.historySigma_succ n _ (hτpredictable n)).inter (hτpredictable (n + 1)).compl
      using 1
    ext ω
    change τ ω = n + 1 ↔ n < τ ω ∧ ¬ n + 1 < τ ω
    omega

/-- Per-rival form of the paper's deficit estimate for the actual stopped
causal LLR. The successful-decision event has error at most `α` under both
hypotheses in their respective directions. -/
theorem stopped_causal_llr_deficit [Fintype A] (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hPQ : ∀ a, P a ≪ Q a) (hQP : ∀ a, Q a ≪ P a)
    {μ ν : Measure Ω} (hμ : trace.HasCausalLaw μ policy P) (hν : trace.HasCausalLaw ν policy Q)
    {τ : Ω → ℕ} (hτ : Measurable τ)
    (hτfinite : (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ) ≠ ∞)
    (hτpredictable : ∀ n, MeasurableSet[trace.historySigma n] {ω | n < τ ω})
    {E : Set Ω} (hE : ∀ n, MeasurableSet[trace.historySigma n] (E ∩ {ω | τ ω = n}))
    {α : ℝ} (hα : 0 < α) (hα' : α < Real.exp (-1))
    (herror : μ.real Eᶜ ≤ α) (haltError : ν.real E ≤ α)
    (hmoment : ∀ a, Integrable (CausalPolicy.actionLogRatio P Q a) (P a)) :
    let L := -Real.log α
    let S ω := policy.logLikelihood P Q (τ ω) (trace.atTime (τ ω) ω)
    (∫ ω in E, |L - S ω| ∂μ) - (1 + 3 * α * L) ≤ ∫ ω, S ω - L ∂μ := by
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let L := -Real.log α
  let S ω := policy.logLikelihood P Q (τ ω) (trace.atTime (τ ω) ω)
  change (∫ ω in E, |L - S ω| ∂μ) - (1 + 3 * α * L) ≤ ∫ ω, S ω - L ∂μ
  have hS : Integrable S μ := by
    let f a := ∫⁻ y, ‖CausalPolicy.actionLogRatio P Q a y‖ₑ ∂(P a)
    have hB : (∑ a, f a) ≠ ∞ :=
      (ENNReal.sum_lt_top.mpr (fun a _ => (hmoment a).2)).ne
    have hBound (a : A) : f a ≤ ∑ b, f b :=
      Finset.single_le_sum (f := f) (fun b _ => bot_le) (Finset.mem_univ a)
    have h := trace.stopped_causal_reward_mean policy P hμ hτ hτfinite hτpredictable
      (CausalPolicy.actionLogRatio P Q) (CausalPolicy.measurable_actionLogRatio P Q) hB hBound
    have hEq : S = stoppedSum τ
        (trace.sampledReward policy (CausalPolicy.actionLogRatio P Q)) :=
      funext fun ω => trace.logLikelihood_eq_sum policy P Q (τ ω) ω
    rw [hEq]
    exact h.1
  have hXeq (m : Set Ω)
      (hm : ∀ n, MeasurableSet[trace.historySigma n] (m ∩ {ω | τ ω = n})) :
      (∫⁻ ω in m, ENNReal.ofReal (Real.exp (-S ω)) ∂μ) = ν m :=
    (trace.stopped_causal_likelihood policy P Q hPQ hQP hμ hν τ m hm).symm
  have hXtop : (∫⁻ ω, ENNReal.ofReal (Real.exp (-S ω)) ∂μ) = 1 := by
    have h := hXeq Set.univ (fun n => by simpa only [Set.univ_inter] using stopping_slices trace hτpredictable n)
    rwa [Measure.restrict_univ, measure_univ] at h
  have hXmeas : AEStronglyMeasurable (fun ω => Real.exp (-S ω)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable hS.aestronglyMeasurable.neg
  have hXi : Integrable (fun ω => Real.exp (-S ω)) μ := by
    have h := integrable_toReal_of_lintegral_ne_top hXmeas.aemeasurable.ennreal_ofReal
      (hXtop.trans_ne ENNReal.one_ne_top)
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  have hEm : MeasurableSet E := by
    have heq : E = ⋃ n, E ∩ {ω | τ ω = n} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨τ ω, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun n => trace.historySigma_le n _ (hE n)
  apply expected_llr_deficit μ hEm hS hXi hα hα' herror
  · rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => (Real.exp_pos (-S ω)).le)
      hXmeas.restrict, hXeq E hE]
    exact haltError
  · simp only [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => (Real.exp_pos (-S ω)).le) hXmeas, hXtop,
      ENNReal.toReal_one, le_refl]

end CausalTrace

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
