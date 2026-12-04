module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.OperationalGood

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {Ω R Y H A : Type u}
  [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y]
  [MeasurableSpace A] [Fintype H] [Fintype A] [MeasurableSingletonClass A]

namespace CausalDecisionRule

def futurePaths (r : CausalDecisionRule R Y) (n : ℕ) :
    Set ((k : ℕ) → CausalHistory R Y k) :=
  (r.restartAt n).terminates (CausalTrace.restartTrace n)

def futureTrace (r : CausalDecisionRule R Y) (n : ℕ) :
    CausalTrace (r.futurePaths n) (CausalHistory R Y n) Y :=
  (CausalTrace.restartTrace n).restrictPaths (r.futurePaths n)

def futureDecision (r : CausalDecisionRule R Y) (n : ℕ) : StoppedPolicy (r.futureTrace n) :=
  CausalTrace.StoppedPolicyRestart r

/-- The law on the trajectories on which the restarted rule eventually
announces its result. -/
def futureLaw (r : CausalDecisionRule R Y) (n : ℕ)
    (ν : Measure ((k : ℕ) → CausalHistory R Y k)) : Measure (r.futurePaths n) :=
  ν.comap Subtype.val

theorem futureLaw_map (r : CausalDecisionRule R Y) (n : ℕ)
    (ν : Measure ((k : ℕ) → CausalHistory R Y k)) (hFull : ν (r.futurePaths n)ᶜ = 0) :
    (r.futureLaw n ν).map Subtype.val = ν := by
  have hE : MeasurableSet (r.futurePaths n) := (r.restartAt n).measurableSet_terminates _
  rw [futureLaw, map_comap_subtype_coe hE,
    Measure.restrict_eq_self_of_ae_mem]
  exact ae_iff.mpr hFull

theorem futureLaw_isProbability (r : CausalDecisionRule R Y) (n : ℕ)
    (ν : Measure ((k : ℕ) → CausalHistory R Y k)) [IsProbabilityMeasure ν]
    (hFull : ν (r.futurePaths n)ᶜ = 0) : IsProbabilityMeasure (r.futureLaw n ν) := by
  constructor
  have hm := congrArg (fun μ : Measure ((k : ℕ) → CausalHistory R Y k) => μ univ)
    (r.futureLaw_map n ν hFull)
  simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    measure_univ] using hm

theorem futureLaw_error (r : CausalDecisionRule R Y) (n i : ℕ)
    (ν : Measure ((k : ℕ) → CausalHistory R Y k))
    (hFull : ν (r.futurePaths n)ᶜ = 0) :
    (r.futureLaw n ν) {y | (r.futureDecision n).report y ≠ i} =
      ν (r.trajectoryReports n i)ᶜ := by
  conv_rhs => rw [← r.futureLaw_map n ν hFull,
    Measure.map_apply measurable_subtype_coe (r.measurableSet_trajectoryReports n i).compl]
  congr 1
  ext y
  exact not_congr (r.mem_trajectoryReports_iff n i y).symm

theorem futureLaw_reports (r : CausalDecisionRule R Y) (n i : ℕ)
    (ν : Measure ((k : ℕ) → CausalHistory R Y k))
    (hFull : ν (r.futurePaths n)ᶜ = 0) :
    (r.futureLaw n ν) {y | (r.futureDecision n).report y = i} = ν (r.trajectoryReports n i) :=
  (r.trajectoryReports_measure_eq n i ν hFull).symm

end CausalDecisionRule

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y) (tr : CausalTrace Ω R Y)
  (policy : CausalPolicy R Y A) (d : StoppedPolicy tr) (a : A)

/-- The continuation test is the actual normalized cost integral
of the restarted policy on the terminating path space. -/
theorem expectedTail_eq_futureCost (ω : Ω) (i : H) {L : ℝ} (hL : 0 < L)
    (hFull : let n := tr.initialRunExit policy d.time a ω
      (policy.trajectoryRestart (M.law i) n (tr.atTime n ω)) (d.announcedRule.futurePaths n)ᶜ = 0) :
    let n := tr.initialRunExit policy d.time a ω
    let x := tr.atTime n ω
    let r := d.announcedRule
    let μ := r.futureLaw n (policy.trajectoryRestart (M.law i) n x)
    M.expectedTail tr policy d a L i ω = ∫⁻ y, ENNReal.ofReal
      (M.normalizedCost (r.futureTrace n) (policy.restartAt n x) (r.futureDecision n)
        (tr.exitAction policy d.time a ω) L y) ∂μ := by
  dsimp only
  let n := tr.initialRunExit policy d.time a ω
  let x := tr.atTime n ω
  let r := d.announcedRule
  let ν := policy.trajectoryRestart (M.law i) n x
  let μ := r.futureLaw n ν
  let charge := r.trajectoryTailCost policy M.sampling (M.price L) n
  let paid := (r.futureTrace n).policyCost (policy.restartAt n x)
    M.sampling (M.price L) (policy.next n x) (r.futureDecision n).time
  have hc : (∫⁻ y, ENNReal.ofReal (charge y) ∂ν) = ∫⁻ y, ENNReal.ofReal (paid y) ∂μ :=
    r.trajectoryTailCost_lintegral_eq_policyCost policy (M.law i) n x M.sampling (M.price L)
      (measurable_of_countable _) (measurable_of_countable _) hFull
  have hn (t : ℝ) : ENNReal.ofReal (t/L) = ENNReal.ofReal L⁻¹ * ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le), div_eq_mul_inv, mul_comm]
  change (∫⁻ y, ENNReal.ofReal (charge y/L) ∂ν) = ∫⁻ y, ENNReal.ofReal (paid y/L) ∂μ
  simp_rw [hn]
  rw [lintegral_const_mul _ (r.measurable_trajectoryTailCost policy M.sampling (M.price L)
    (measurable_of_countable _) (measurable_of_countable _) n).ennreal_ofReal,
    lintegral_const_mul _ ((r.futureTrace n).measurable_policyCost _ _ _ _ _
      (r.futureDecision n).measurable_time (measurable_of_countable _) (measurable_of_countable _)).ennreal_ofReal, hc]

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
