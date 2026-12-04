module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.OperationalCost
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroGoodHistory

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal BigOperators ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {Ω R Y H A I : Type u}
  [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y]
  [MeasurableSpace A] [Fintype H] [Fintype I] [Fintype A] [MeasurableSingletonClass A]

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y) (tr : CausalTrace Ω R Y)
  (policy : CausalPolicy R Y A) (d : StoppedPolicy tr) (a : A)

def continuedError (label : H → ℕ) (i : H) (ω : Ω) : ℝ≥0∞ :=
  let n := tr.initialRunExit policy d.time a ω
  (policy.trajectoryRestart (M.law i) n (tr.atTime n ω))
    (d.announcedRule.trajectoryReports n (label i))ᶜ

def continuedReport (label : H → ℕ) (i j : H) (ω : Ω) : ℝ≥0∞ :=
  let n := tr.initialRunExit policy d.time a ω
  (policy.trajectoryRestart (M.law j) n (tr.atTime n ω))
    (d.announcedRule.trajectoryReports n (label i))

def exitScore (i j : H) (ω : Ω) : ℝ :=
  let n := tr.initialRunExit policy d.time a ω
  policy.logLikelihood (M.law i) (M.law j) n (tr.atTime n ω)

def exitFluctuation (i j : H) (ω : Ω) : ℝ :=
  M.exitScore tr policy d a i j ω -
    (tr.initialRunExit policy d.time a ω : ℝ) * M.divergence a i j

def goodSwitches (hyp : I → H) (label : H → ℕ) (μ : H → Measure Ω)
    (ε B η δ L : ℝ) : Set Ω :=
  macroscopicGoodHistories (tr.switching policy d.time a)
    (fun i ω => (M.continuedError tr policy d a label (hyp i) ω).toReal)
    (fun ω => (∑ i, ENNReal.ofReal (M.prior (hyp i)) *
      M.expectedTail tr policy d a L (hyp i) ω).toReal)
    (fun (j : I × H) ω =>
      (ENNReal.ofReal (Real.exp (-M.exitScore tr policy d a (hyp j.1) j.2 ω)) *
        M.continuedReport tr policy d a label (hyp j.1) j.2 ω).toReal)
    (fun (j : I × H) ω => M.exitFluctuation tr policy d a (hyp j.1) j.2 ω)
    (fun j => (μ j.2).real {ω | d.report ω = label (hyp j.1)})
    ε B η δ L

omit [MeasurableSingletonClass A] in
theorem goodSwitches_subset (hyp : I → H) (label : H → ℕ) (μ : H → Measure Ω)
    (ε B η δ L : ℝ) :
    M.goodSwitches tr policy d a hyp label μ ε B η δ L ⊆ tr.switching policy d.time a :=
  fun _ h => h.1

omit [Fintype A] in
theorem measurable_continuedError (label : H → ℕ) (i : H) :
    Measurable (M.continuedError tr policy d a label i) :=
  CausalTrace.measurable_indexed _ (tr.measurable_initialRunExit policy d.time a d.time_slice) _
    fun n => (Kernel.measurable_coe _ (d.announcedRule.measurableSet_trajectoryReports n _).compl).comp
      (tr.measurable_atTime n)

omit [Fintype A] in
theorem measurable_continuedReport (label : H → ℕ) (i j : H) :
    Measurable (M.continuedReport tr policy d a label i j) :=
  CausalTrace.measurable_indexed _ (tr.measurable_initialRunExit policy d.time a d.time_slice) _
    fun n => (Kernel.measurable_coe _ (d.announcedRule.measurableSet_trajectoryReports n _)).comp
      (tr.measurable_atTime n)

theorem measurable_exitScore (i j : H) :
    Measurable (M.exitScore tr policy d a i j) :=
  CausalTrace.measurable_indexed _ (tr.measurable_initialRunExit policy d.time a d.time_slice) _
    fun n => (policy.measurable_logLikelihood _ _ n).comp (tr.measurable_atTime n)

set_option maxHeartbeats 850000 in
theorem measurableSet_goodSwitches (hyp : I → H) (label : H → ℕ) (μ : H → Measure Ω)
    (ε B η δ L : ℝ) : MeasurableSet (M.goodSwitches tr policy d a hyp label μ ε B η δ L) := by
  unfold goodSwitches
  refine measurableSet_macroscopicGoodHistories
    (tr.measurableSet_switching policy d a) _ ε B η δ L
    (fun i => (M.measurable_continuedError tr policy d a label (hyp i)).ennreal_toReal) ?_ ?_ ?_
  · exact (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
      (M.measurable_expectedTail tr policy d a L (hyp i))).ennreal_toReal
  · intro j
    exact (((M.measurable_exitScore tr policy d a (hyp j.1) j.2).neg.exp.ennreal_ofReal).mul
      (M.measurable_continuedReport tr policy d a label (hyp j.1) j.2)).ennreal_toReal
  · intro j
    exact (M.measurable_exitScore tr policy d a (hyp j.1) j.2).sub
      (((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
        (tr.measurable_initialRunExit policy d.time a d.time_slice)).mul measurable_const)

/-- Evaluate the four good-history tests using the actual policy's
score, report and cost. Only the original class error and cost
budgets are assumed. -/
theorem operational_bad_history_bound
    (hyp : I → H) (hinj : Function.Injective hyp) (label : H → ℕ)
    (ref : H) (ha : ∀ i, M.law ref a = M.law (hyp i) a)
    (μ : H → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (hLaw : ∀ i, tr.HasCausalLaw (μ i) policy (M.law i))
    {ε B η δ L σmax πmin smin : ℝ}
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (hη : 0 < η) (hδ : 0 < δ) (hL : 0 < L)
    (hπ : 0 < πmin) (hs : 0 < smin) (hπmin : ∀ i, πmin ≤ M.prior (hyp i))
    (hsmin : ∀ b, smin ≤ M.sampling b)
    (hVar : ∀ i j b, variance (llr (M.law i b) (M.law j b)) (M.law i b) ≤ σmax^2)
    (hCost : ∀ i, Integrable (M.normalizedCost tr policy d a L) (μ (hyp i)))
    (hBudget : M.bayesianCost tr policy d a L hyp μ ≤ B)
    (hError : ∀ i, (μ (hyp i)).real {ω | d.report ω ≠ label (hyp i)} ≤ ε) :
    let m := (Fintype.card H : ℝ)
    (μ ref).real (tr.switching policy d.time a \
        M.goodSwitches tr policy d a hyp label μ ε B η δ L) ≤
      m*Real.sqrt ε + η + m^2*η + m^2*σmax^2*B/(πmin*smin*δ^2*L) := by
  classical
  dsimp only
  let σ := tr.initialRunExit policy d.time a
  let S := tr.switching policy d.time a
  let err (i : I) n :=
    ((d.announcedRule.trajectoryReports n (label (hyp i)))ᶜ).indicator (fun _ => (1:ℝ≥0∞))
  let rep (i : I) n :=
    (d.announcedRule.trajectoryReports n (label (hyp i))).indicator (fun _ => (1:ℝ≥0∞))
  let tail (_ : I) n y :=
    ENNReal.ofReal (d.announcedRule.trajectoryTailCost policy M.sampling (M.price L) n y / L)
  have hmerr i n : Measurable (err i n) :=
    measurable_const.indicator (d.announcedRule.measurableSet_trajectoryReports n _).compl
  have hmrep i n : Measurable (rep i n) :=
    measurable_const.indicator (d.announcedRule.measurableSet_trajectoryReports n _)
  have hmcost i n : Measurable (tail i n) :=
    ((d.announcedRule.measurable_trajectoryTailCost policy M.sampling (M.price L)
      (measurable_of_countable _) (measurable_of_countable _) n).div_const L).ennreal_ofReal
  have hCostPhysical (i : I) :
      Integrable (tr.policyCost policy M.sampling (M.price L) a d.time) (μ (hyp i)) := by
    have h := (hCost i).mul_const L
    simpa only [normalizedCost, div_mul_cancel₀ _ hL.ne'] using h
  have hCostPhysicalB :
      (∑ i, M.prior (hyp i) *
        (∫ ω, tr.policyCost policy M.sampling (M.price L) a d.time ω ∂μ (hyp i))/L) ≤ B := by
    simpa only [bayesianCost, normalizedCost, integral_div, mul_div_assoc] using hBudget
  have hDuration (i : I) := tr.expected_policy_duration_le policy M.sampling (M.price L) a d.time
    d.measurable_time (M.prior ∘ hyp) (μ ∘ hyp) hs hπ hsmin (M.price_nonneg hL.le)
    hπmin hL hCostPhysical hCostPhysicalB i
  have hreal (i : I) (ω : Ω) :
      tr.trajectory ω ∈ d.announcedRule.trajectoryReports (σ ω) (label (hyp i)) ↔
        d.report ω = label (hyp i) :=
    d.announcedRule.mem_trajectoryReports_of_realized tr d.time d.report d.announce_eq _ _ _
      (tr.initialRunExit_le_stop policy d.time a ω)
  have hErrBudget (i : I) :
      (∫⁻ ω in S, err i (σ ω) (tr.trajectory ω) ∂μ (hyp i)) ≤ ENNReal.ofReal ε := by
    let E := {ω | d.report ω ≠ label (hyp i)}
    have hE : MeasurableSet E := (d.measurable_report (measurableSet_singleton _)).compl
    have he (ω : Ω) : err i (σ ω) (tr.trajectory ω) =
        E.indicator (fun _ => (1:ℝ≥0∞)) ω := by
      dsimp only [err,E]
      by_cases h : d.report ω = label (hyp i) <;> simp [Set.indicator, hreal i ω, h]
    simp_rw [he]
    rw [lintegral_indicator hE, lintegral_one, Measure.restrict_apply_univ, Measure.restrict_apply hE]
    exact (measure_mono Set.inter_subset_left).trans (by
      have h := ENNReal.ofReal_le_ofReal (hError i)
      rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h)
  have hRepBudget (j : I × H) :
      (∫⁻ ω in S, rep j.1 (σ ω) (tr.trajectory ω) ∂μ j.2) ≤
        ENNReal.ofReal ((μ j.2).real {ω | d.report ω = label (hyp j.1)}) := by
    let E := {ω | d.report ω = label (hyp j.1)}
    have hE : MeasurableSet E := d.measurable_report (measurableSet_singleton _)
    have he (ω : Ω) : rep j.1 (σ ω) (tr.trajectory ω) =
        E.indicator (fun _ => (1:ℝ≥0∞)) ω := by
      dsimp only [rep,E]
      by_cases h : d.report ω = label (hyp j.1) <;> simp [Set.indicator, hreal j.1 ω, h]
    simp_rw [he]
    rw [lintegral_indicator hE, lintegral_one, Measure.restrict_apply_univ,
      Measure.restrict_apply hE, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact measure_mono Set.inter_subset_left
  have hCostBudget :
      (∑ i, ENNReal.ofReal (M.prior (hyp i)) *
        ∫⁻ ω in S, tail i (σ ω) (tr.trajectory ω) ∂μ (hyp i)) ≤ ENNReal.ofReal B := by
    have hi (i : I) :
        (∫⁻ ω in S, tail i (σ ω) (tr.trajectory ω) ∂μ (hyp i)) ≤
          ENNReal.ofReal (∫ ω, M.normalizedCost tr policy d a L ω ∂μ (hyp i)) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hCost i)
        (ae_of_all _ (M.normalizedCost_nonneg tr policy d a L hL.le))]
      refine (setLIntegral_le_lintegral S _).trans (lintegral_mono fun ω => ?_)
      apply ENNReal.ofReal_le_ofReal
      dsimp only [tail, normalizedCost]
      rw [tr.policyCost_eq_firstRunCharge_add_tail policy d M.sampling (M.price L)
        (M.price_diagonal L) a]
      apply div_le_div_of_nonneg_right _ hL.le
      exact le_add_of_nonneg_left (CausalTrace.firstRunCharge_nonneg _ _ _ _ _ _ _
        (fun b => (M.samplingPositive b).le) (M.price_nonneg hL.le))
    refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hi i) bot_le)).trans ?_
    simp_rw [← ENNReal.ofReal_mul (M.priorPositive _).le]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (M.priorPositive _).le
      (integral_nonneg (M.normalizedCost_nonneg tr policy d a L hL.le)))]
    exact ENNReal.ofReal_le_ofReal hBudget
  have hb := tr.initialRunExit_bad_history_bound policy M.law μ hLaw hyp ref (M.prior ∘ hyp)
    d.time d.time_slice a ha (tr.measurableSet_switching policy d a)
    (tr.measurableSet_switching_slice policy d a)
    err tail rep hmerr hmcost hmrep (fun j => (μ j.2).real {ω | d.report ω = label (hyp j.1)})
    (Fintype.card_le_of_injective hyp hinj) le_rfl hε hB hη hδ hL hπ hs
    (fun _ => measureReal_nonneg) M.absolutelyContinuous M.logRatioL2 hVar
    (fun i => (hDuration i).1) (fun i => (hDuration i).2) hErrBudget hCostBudget hRepBudget
  have heJoin i ω :
      tr.continuationExpectation policy (M.law (hyp i)) (tr.initialRunExit policy d.time a) (err i) ω =
        M.continuedError tr policy d a label (hyp i) ω := by
    unfold CausalTrace.continuationExpectation err continuedError
    rw [lintegral_indicator (d.announcedRule.measurableSet_trajectoryReports _ _).compl,
      lintegral_one, Measure.restrict_apply_univ]
  have hrJoin i j ω :
      tr.continuationExpectation policy (M.law j) (tr.initialRunExit policy d.time a) (rep i) ω =
        M.continuedReport tr policy d a label (hyp i) j ω := by
    unfold CausalTrace.continuationExpectation rep continuedReport
    rw [lintegral_indicator (d.announcedRule.measurableSet_trajectoryReports _ _),
      lintegral_one, Measure.restrict_apply_univ]
  simpa only [goodSwitches, Function.comp_apply, heJoin, hrJoin, expectedTail, tail,
    exitScore, exitFluctuation, divergence] using hb

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
