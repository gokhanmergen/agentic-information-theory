module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.OperationalResume
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.OperationalStop
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.BellmanAggregation

@[expose] public section

open MeasureTheory ProbabilityTheory Set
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

set_option maxHeartbeats 850000 in
/-- On a good switching history the actual restarted policy satisfies
the next-step cost and risk budgets for every rival, with shifted
requirements and the confidence slack from the stopped likelihood. -/
theorem goodSwitch_future_budgets
    (hyp : I → H) (label : H → ℕ) (μ : H → Measure Ω)
    (g : I → H → ℝ) {ε B η δ L ζ : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hδ : 0 ≤ δ) (hL : 0 < L) (hζ : 0 ≤ ζ)
    (hBudget : ∀ i j, hyp i ≠ j →
      (μ j).real {ω | d.report ω = label (hyp i)} ≤ Real.exp (-g i j*L+ζ))
    {ω : Ω} (hω : ω ∈ M.goodSwitches tr policy d a hyp label μ ε B η δ L)
    (hFull : ∀ i, let n := tr.initialRunExit policy d.time a ω
      (policy.trajectoryRestart (M.law i) n (tr.atTime n ω)) (d.announcedRule.futurePaths n)ᶜ = 0)
    (hFinite : ∀ i, M.expectedTail tr policy d a L (hyp i) ω < ⊤) :
    let n := tr.initialRunExit policy d.time a ω
    let x := tr.atTime n ω
    let r := d.announcedRule
    let p := policy.restartAt n x
    let t := r.futureTrace n
    let stop := r.futureDecision n
    let b := tr.exitAction policy d.time a ω
    let ν := fun i => policy.trajectoryRestart (M.law i) n x
    let μ' := fun i => r.futureLaw n (ν i)
    let g' := fun i j => max (g i j - ((n:ℝ)/L)*M.divergence a (hyp i) j - 2*δ) 0
    (∀ i, t.HasCausalLaw (μ' i) p (M.law i)) ∧
    (∀ i, IsProbabilityMeasure (μ' i)) ∧
    (∀ i, Integrable (M.normalizedCost t p stop b L) (μ' (hyp i))) ∧
    M.bayesianCost t p stop b L hyp μ' =
      (∑ i, ENNReal.ofReal (M.prior (hyp i)) * M.expectedTail tr policy d a L (hyp i) ω).toReal ∧
    M.bayesianCost t p stop b L hyp μ' ≤ B/η ∧
    (∀ i, (μ' (hyp i)).real {y | stop.report y ≠ label (hyp i)} ≤ Real.sqrt ε) ∧
    (∀ i j, hyp i ≠ j →
      (μ' j).real {y | stop.report y = label (hyp i)} ≤ Real.exp (-g' i j * L + (ζ+Real.log (1/η)))) := by
  dsimp only
  let n := tr.initialRunExit policy d.time a ω
  let x := tr.atTime n ω
  let r := d.announcedRule
  let p := policy.restartAt n x
  let t := r.futureTrace n
  let stop := r.futureDecision n
  let b := tr.exitAction policy d.time a ω
  let ν := fun i => policy.trajectoryRestart (M.law i) n x
  let μ' := fun i => r.futureLaw n (ν i)
  let g' := fun i j => max (g i j - ((n:ℝ)/L)*M.divergence a (hyp i) j - 2*δ) 0
  have hLaw (i : H) : t.HasCausalLaw (μ' i) p (M.law i) :=
    (policy.restartAt_hasCausalLaw (M.law i) n x).restrictPaths
      ((r.restartAt n).measurableSet_terminates _) (hFull i)
  haveI hprob (i : H) : IsProbabilityMeasure (μ' i) :=
    r.futureLaw_isProbability n (ν i) (hFull i)
  let C := M.normalizedCost t p stop b L
  have hCm : Measurable C := (t.measurable_policyCost p M.sampling (M.price L)
    b stop.time stop.measurable_time (measurable_of_countable _) (measurable_of_countable _)).div_const _
  have hCn := M.normalizedCost_nonneg t p stop b L hL.le
  have hEq (i : I) : M.expectedTail tr policy d a L (hyp i) ω =
      ∫⁻ y, ENNReal.ofReal (C y) ∂μ' (hyp i) :=
    M.expectedTail_eq_futureCost tr policy d a ω (hyp i) hL (hFull (hyp i))
  have hCi (i : I) : Integrable C (μ' (hyp i)) := by
    refine ⟨hCm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hCn)).mpr ?_⟩
    exact (hEq i) ▸ hFinite i
  have hSum :
      M.bayesianCost t p stop b L hyp μ' =
        (∑ i, ENNReal.ofReal (M.prior (hyp i)) * M.expectedTail tr policy d a L (hyp i) ω).toReal := by
    rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hFinite i).ne)]
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (M.priorPositive (hyp i)).le, hEq i,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hCn) (hCi i).aestronglyMeasurable]
  have hError (i : I) :
      (μ' (hyp i)).real {y | stop.report y ≠ label (hyp i)} =
        (M.continuedError tr policy d a label (hyp i) ω).toReal :=
    congrArg ENNReal.toReal (r.futureLaw_error n (label (hyp i)) (ν (hyp i)) (hFull (hyp i)))
  have hReport (i : I) (j : H) :
      (μ' j).real {y | stop.report y = label (hyp i)} =
        (M.continuedReport tr policy d a label (hyp i) j ω).toReal :=
    congrArg ENNReal.toReal (r.futureLaw_reports n (label (hyp i)) (ν j) (hFull j))
  refine ⟨hLaw,hprob,hCi,hSum,hSum.trans_le hω.2.2.1,
    fun i => (hError i).trans_le (hω.2.1 i),?_⟩
  intro i j hne
  have hweight := hω.2.2.2.1 (i,j)
  have hfluct := hω.2.2.2.2 (i,j)
  let score := M.exitScore tr policy d a (hyp i) j ω
  let q := (μ' j).real {y | stop.report y = label (hyp i)}
  have hweight' : Real.exp (-score)*q ≤ (μ j).real {ω | d.report ω = label (hyp i)}/η := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ← hReport i j] using hweight
  have hprefix : score ≤ ((n:ℝ)/L)*M.divergence a (hyp i) j*L+δ*L := by
    change score - (n:ℝ)*M.divergence a (hyp i) j ≤ δ*L at hfluct
    have hId : ((n:ℝ)/L)*M.divergence a (hyp i) j*L = (n:ℝ)*M.divergence a (hyp i) j := by
      field_simp
    linarith only [hfluct,hId]
  have hq : q ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])
  have hq' := continuation_error_exponent hη hη₁ hζ hq (hBudget i j hne) hweight' hprefix
  apply hq'.trans
  rw [Real.exp_le_exp]
  have hg' : g' i j ≤ max (g i j - ((n:ℝ)/L)*M.divergence a (hyp i) j - δ) 0 :=
    max_le_max_right 0 (by linarith only [hδ])
  linarith only [mul_le_mul_of_nonneg_right hg' hL.le]

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
