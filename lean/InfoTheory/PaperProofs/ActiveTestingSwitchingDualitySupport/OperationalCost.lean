module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroModel

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {Ω R Y H A : Type u}
  [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y]
  [MeasurableSpace A] [Fintype H] [Fintype A] [MeasurableSingletonClass A]

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y)
    (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A) (d : StoppedPolicy tr)
    (a : A) (L : ℝ)

/-- Cost of the stopped strategy divided by (L). -/
def normalizedCost (ω : Ω) : ℝ :=
  tr.policyCost policy M.sampling (M.price L) a d.time ω / L

/-- Adapted dwell and transition cost up to the exit of the initial run,
divided by (L). -/
def normalizedPrefix (ω : Ω) : ℝ :=
  let σ := tr.initialRunExit policy d.time a ω
  CausalTrace.firstRunCharge policy d.announcedRule M.sampling (M.price L) a σ
    (tr.atTime σ ω) / L

/-- Markov-kernel integration of the remaining cost divided by (L).
On each restarted law this excludes the switch already paid at entry. -/
def expectedTail (i : H) (ω : Ω) : ℝ≥0∞ :=
  tr.continuationExpectation policy (M.law i) (tr.initialRunExit policy d.time a)
    (fun n y => ENNReal.ofReal (d.announcedRule.trajectoryTailCost policy M.sampling
      (M.price L) n y / L)) ω

omit [Fintype A] [MeasurableSingletonClass A] in
theorem normalizedCost_nonneg (hL : 0 ≤ L) (ω : Ω) :
    0 ≤ M.normalizedCost tr policy d a L ω :=
  div_nonneg (CausalTrace.actionCost_nonneg M.sampling (M.price L) _ _ _
    (fun b => (M.samplingPositive b).le) (M.price_nonneg hL)) hL

omit [Fintype A] [MeasurableSingletonClass A] in
theorem normalizedPrefix_nonneg (hL : 0 ≤ L) (ω : Ω) :
    0 ≤ M.normalizedPrefix tr policy d a L ω :=
  div_nonneg (CausalTrace.firstRunCharge_nonneg policy d.announcedRule M.sampling
    (M.price L) _ _ _ (fun b => (M.samplingPositive b).le) (M.price_nonneg hL)) hL

theorem measurable_normalizedPrefix :
    Measurable (M.normalizedPrefix tr policy d a L) :=
  (CausalTrace.measurable_indexed _ (tr.measurable_initialRunExit policy d.time a d.time_slice)
    _ fun n => (CausalTrace.measurable_firstRunCharge policy d.announcedRule M.sampling
      (M.price L) a (measurable_of_countable _) n).comp (tr.measurable_atTime n)).div_const L

theorem measurable_expectedTail (i : H) :
    Measurable (M.expectedTail tr policy d a L i) :=
  tr.measurable_continuationExpectation policy (M.law i) _
    (tr.measurable_initialRunExit policy d.time a d.time_slice) _ fun n =>
      ((d.announcedRule.measurable_trajectoryTailCost policy M.sampling (M.price L)
        (measurable_of_countable _) (measurable_of_countable _) n).div_const L).ennreal_ofReal

theorem normalizedCost_integral_eq_prefix_tail (hL : 0 < L)
    {ref i : H} (ha : M.law ref a = M.law i a) {ν μ : Measure Ω}
    [IsFiniteMeasure μ]
    (hν : tr.HasCausalLaw ν policy (M.law ref)) (hμ : tr.HasCausalLaw μ policy (M.law i))
    (hCost : Integrable (M.normalizedCost tr policy d a L) μ) :
    Integrable (M.normalizedPrefix tr policy d a L) ν ∧
    Integrable (fun ω => (M.expectedTail tr policy d a L i ω).toReal) ν ∧
    (∀ᵐ ω ∂ν, M.expectedTail tr policy d a L i ω < ⊤) ∧
    (∫ ω, M.normalizedCost tr policy d a L ω ∂μ) =
      (∫ ω, M.normalizedPrefix tr policy d a L ω ∂ν) +
        ∫ ω, (M.expectedTail tr policy d a L i ω).toReal ∂ν := by
  let cost := M.normalizedCost tr policy d a L
  let prefixCharge := M.normalizedPrefix tr policy d a L
  let tail := M.expectedTail tr policy d a L i
  have hpreMeas := M.measurable_normalizedPrefix tr policy d a L
  have htailMeas := M.measurable_expectedTail tr policy d a L i
  have hpos ω := M.normalizedPrefix_nonneg tr policy d a L hL.le ω
  have hsplit : (∫⁻ ω, ENNReal.ofReal (cost ω) ∂μ) =
      (∫⁻ ω, ENNReal.ofReal (prefixCharge ω) ∂ν) + ∫⁻ ω, tail ω ∂ν :=
    tr.normalizedPolicyCost_lintegral_eq_common_prefix policy
      (M.law ref) (M.law i) hν hμ d a ha M.sampling (M.price L)
      (measurable_of_countable _) (measurable_of_countable _)
      (fun b => (M.samplingPositive b).le) (M.price_nonneg hL.le) (M.price_diagonal L) hL
  have hfin : (∫⁻ ω, ENNReal.ofReal (prefixCharge ω) ∂ν) + (∫⁻ ω, tail ω ∂ν) < ⊤ := by
    rw [← hsplit]
    exact (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ (M.normalizedCost_nonneg tr policy d a L hL.le))).mp hCost.2
  have hpfin := lt_of_le_of_lt le_self_add hfin
  have htfin := lt_of_le_of_lt le_add_self hfin
  have hpI : Integrable prefixCharge ν := ⟨hpreMeas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hpos)).mpr hpfin⟩
  refine ⟨hpI,integrable_toReal_of_lintegral_ne_top htailMeas.aemeasurable htfin.ne,
    ae_lt_top htailMeas htfin.ne,?_⟩
  rw [integral_toReal htailMeas.aemeasurable (ae_lt_top htailMeas htfin.ne),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hpos) hpreMeas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (M.normalizedCost_nonneg tr policy d a L hL.le)) hCost.aestronglyMeasurable,
    hsplit, ENNReal.toReal_add hpfin.ne htfin.ne]

/-- The terminal report probabilities and cost measured on a real
policy under a common initial-law class. -/
def bayesianCost {I : Type*} [Fintype I] (hyp : I → H) (μ : H → Measure Ω) : ℝ :=
  ∑ i, M.prior (hyp i) * ∫ ω, M.normalizedCost tr policy d a L ω ∂μ (hyp i)

theorem bayesianCost_nonneg {I : Type*} [Fintype I] (hyp : I → H) (μ : H → Measure Ω)
    (hL : 0 ≤ L) : 0 ≤ M.bayesianCost tr policy d a L hyp μ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (M.priorPositive _).le <|
    integral_nonneg (M.normalizedCost_nonneg tr policy d a L hL)


/-- All terms of the Bayesian cost share the same stopped-prefix
expectation, with each continuation averaged under its own law. -/
theorem bayesianCost_eq_integral {I : Type*} [Fintype I] (hyp : I → H)
    (ref : H) (ha : ∀ i, M.law ref a = M.law (hyp i) a)
    (μ : H → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (hLaw : ∀ i, tr.HasCausalLaw (μ i) policy (M.law i))
    (hL : 0 < L) (hCost : ∀ i, Integrable (M.normalizedCost tr policy d a L) (μ (hyp i)))
    (i₀ : I) :
    let full (ω : Ω) :=
      (∑ i, M.prior (hyp i)) * M.normalizedPrefix tr policy d a L ω +
        ∑ i, M.prior (hyp i) * (M.expectedTail tr policy d a L (hyp i) ω).toReal
    Integrable full (μ ref) ∧
      (∀ᵐ ω ∂μ ref, ∀ i, M.expectedTail tr policy d a L (hyp i) ω < ⊤) ∧
      (∫ ω, full ω ∂μ ref) = M.bayesianCost tr policy d a L hyp μ := by
  dsimp only
  have h (i : I) := M.normalizedCost_integral_eq_prefix_tail tr policy d a L hL
    (ha i) (hLaw ref) (hLaw (hyp i)) (hCost i)
  have hp := (h i₀).1
  have hi (i : I) := (h i).2.1.const_mul (M.prior (hyp i))
  have hb : Integrable (fun ω => ∑ i, M.prior (hyp i) *
      (M.expectedTail tr policy d a L (hyp i) ω).toReal) (μ ref) :=
    integrable_finsetSum _ fun i _ => hi i
  refine ⟨(hp.const_mul _).add hb, ae_all_iff.mpr (fun i => (h i).2.2.1),?_⟩
  rw [integral_add (hp.const_mul _) hb, integral_const_mul, integral_finsetSum _ (fun i _ => hi i),
    Finset.sum_mul, ← Finset.sum_add_distrib]
  unfold bayesianCost
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, (h i).2.2.2, mul_add]

omit [Fintype A] [MeasurableSingletonClass A] in
/-- The public prior on injectively indexed routes has mass at most one. -/
theorem priorSum_le_one {I : Type*} [Fintype I] (hyp : I → H) (hinj : Function.Injective hyp) :
    (∑ i, M.prior (hyp i)) ≤ 1 := by
  classical
  rw [← M.priorSum, ← Finset.sum_image (fun _ _ _ _ h => hinj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
    (M.priorPositive i).le

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
