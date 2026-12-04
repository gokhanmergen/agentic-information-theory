module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.OperationalCost
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroStopBranch
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.BellmanAggregation

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal BigOperators ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {Ω R Y H A I : Type u}
  [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y]
  [MeasurableSpace A] [Fintype H] [Fintype I] [Fintype A] [MeasurableSingletonClass A]

/-- A uniform upper bound on the loss in the normalized KL requirements
for a retained stopping branch of probability at least `η`. -/
def stoppedDwellSlack (ε η L ζ V : ℝ) : ℝ :=
  ε/η + (ζ + Real.log (2/η))/L + Real.sqrt V/(η*L)

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y) (tr : CausalTrace Ω R Y)
  (policy : CausalPolicy R Y A) (d : StoppedPolicy tr) (a : A)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem normalizedPrefix_eq (ω : Ω) {L : ℝ} (hL : 0 < L) :
    let σ := tr.initialRunExit policy d.time a ω
    M.normalizedPrefix tr policy d a L ω = M.sampling a * ((σ : ℝ)/L) +
      if σ < d.time ω then M.κ*M.transition a (tr.exitAction policy d.time a ω)
      else 0 := by
  classical
  dsimp only
  let σ := tr.initialRunExit policy d.time a ω
  change CausalTrace.firstRunCharge policy d.announcedRule M.sampling (M.price L) a σ
    (tr.atTime σ ω) / L = M.sampling a * ((σ : ℝ)/L) +
      if σ < d.time ω then M.κ*M.transition a (policy.next σ (tr.atTime σ ω)) else 0
  rw [CausalTrace.firstRunCharge, d.announce_eq]
  have hle : σ ≤ d.time ω := tr.initialRunExit_le_stop policy d.time a ω
  rcases hle.lt_or_eq with h | h
  · rw [ite_eq_right h.ne', ite_eq_left rfl, ite_eq_left h, add_div, price,
      mul_div_cancel_right₀ _ hL.ne']
    ring
  · simp only [h, ite_true, Nat.add_one_ne_zero, ite_false, add_zero, lt_self_iff_false]
    ring

omit [Fintype I] in
/-- Under the retained stop event, the mean normalized time is feasible
for all the relaxed KL constraints, including every rival outside the
current observational class. -/
theorem meanDwell_feasible_of_retained_stop
    (hyp : I → H) (label : H → ℕ) (g : I → H → ℝ)
    (hg : ∀ i j, 0 ≤ g i j ∧ g i j ≤ 1)
    (ref : H) (ha : ∀ i, M.law ref a = M.law (hyp i) a)
    (μ : H → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (hLaw : ∀ i, tr.HasCausalLaw (μ i) policy (M.law i))
    {ε η L ζ δ σmax V : ℝ}
    (hε : 0 ≤ ε) (hεη : ε ≤ η/2) (hη : 0 < η) (hL : 0 < L) (hζ : 0 ≤ ζ)
    (hVar : ∀ i j b, variance (llr (M.law i b) (M.law j b)) (M.law i b) ≤ σmax^2)
    (hTime : ∀ i, Integrable (fun ω => (d.time ω : ℝ)) (μ (hyp i)))
    (hMoment : ∀ i, σmax^2 *
      (∫ ω, (tr.initialRunExit policy d.time a ω : ℝ) ∂μ (hyp i)) ≤ V)
    (hBudget : ∀ i j, hyp i ≠ j →
      (μ j).real {ω | d.report ω = label (hyp i)} ≤ Real.exp (-g i j*L+ζ))
    (hError : ∀ i, (μ (hyp i)).real {ω | d.report ω ≠ label (hyp i)} ≤ ε)
    (hSlack : stoppedDwellSlack ε η L ζ V ≤ 2*δ)
    (hRetain : η ≤ (μ ref).real (tr.switching policy d.time a)ᶜ) :
    let E := (tr.switching policy d.time a)ᶜ
    let t := (∫ ω in E, (tr.initialRunExit policy d.time a ω : ℝ) ∂μ ref) /
      ((μ ref).real E * L)
    0 ≤ t ∧ ∀ i j, hyp i ≠ j → max (g i j-2*δ) 0 ≤ t * M.divergence a (hyp i) j := by
  dsimp only
  let E := (tr.switching policy d.time a)ᶜ
  let p := (μ ref).real E
  let σ := tr.initialRunExit policy d.time a
  let t := (∫ ω in E, (σ ω : ℝ) ∂μ ref) / (p*L)
  have hp₀ : 0 < p := hη.trans_le hRetain
  have ht₀ : 0 ≤ t := div_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) (mul_nonneg hp₀.le hL.le)
  refine ⟨ht₀,fun i j hne => max_le ?_ (mul_nonneg ht₀ (M.divergence_nonneg a (hyp i) j))⟩
  let correct := E ∩ {ω | d.report ω = label (hyp i)}
  have hErrorSub : E \ correct ⊆ {ω | d.report ω ≠ label (hyp i)} := by
    intro ω h h'
    exact h.2 ⟨h.1,h'⟩
  have hS := tr.initialRunExit_terminal_dwell policy (M.law ref) (M.law (hyp i)) (M.law j)
    (hLaw ref) (hLaw (hyp i)) (hLaw j) (M.absolutelyContinuous _ _) (M.absolutelyContinuous _ _)
    (M.logRatioL2 _ _) (sq_nonneg σmax) (hVar _ _) d.time d.time_slice (hTime i) a (ha i)
    (E := E) (E_correct := correct) Set.inter_subset_left
    (tr.measurableSet_stop_slice policy d a) (fun n => tr.measurableSet_stopReport_slice policy d a n _)
    hη hRetain hε hεη
    ((measureReal_mono hErrorSub).trans (hError i))
    (hg i j).1 (hg i j).2 hL hζ
    ((measureReal_mono Set.inter_subset_right).trans (hBudget i j hne))
    (hMoment i)
  have hp₁ : p ≤ 1 :=
    (measureReal_mono (Set.subset_univ E)).trans_eq (by simp [measureReal_def])
  have hTail : (Real.sqrt p * Real.sqrt V)/(p*L) ≤ Real.sqrt V/(η*L) := by
    apply (div_le_div_iff₀ (mul_pos hp₀ hL) (mul_pos hη hL)).mpr
    have hroot : Real.sqrt p ≤ 1 := by simpa using Real.sqrt_le_sqrt hp₁
    have hScale : Real.sqrt p * η ≤ p :=
      (mul_le_of_le_one_left hη.le hroot).trans hRetain
    have he := mul_le_mul_of_nonneg_right hScale (mul_nonneg (Real.sqrt_nonneg V) hL.le)
    calc
      _ = (Real.sqrt p*η)*(Real.sqrt V*L) := by ring
      _ ≤ p*(Real.sqrt V*L) := he
      _ = _ := by ring
  have hεp := div_le_div_of_nonneg_left hε hη hRetain
  change g i j - ε/p - (ζ+Real.log (2/η))/L -
    (Real.sqrt p*Real.sqrt V)/(p*L) ≤ t*M.divergence a (hyp i) j at hS
  unfold stoppedDwellSlack at hSlack
  linarith only [hS,hεp,hTail,hSlack]


/-- The stopping contribution to the capped Bellman inequality.
The retained stop event alone pays its probability times the
tree value for the relaxed requirements. -/
theorem retained_stop_prefix_value_le
    (hyp : I → H) (label : H → ℕ) (g : I → H → ℝ)
    (hg : ∀ i j, 0 ≤ g i j ∧ g i j ≤ 1)
    (ref : H) (ha : ∀ i, M.law ref a = M.law (hyp i) a)
    (μ : H → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (hLaw : ∀ i, tr.HasCausalLaw (μ i) policy (M.law i))
    {ε η L ζ δ σmax V cap : ℝ}
    (hε : 0 ≤ ε) (hεη : ε ≤ η/2) (hη : 0 < η) (hL : 0 < L) (hζ : 0 ≤ ζ) (hδ : 0 ≤ δ)
    (hVar : ∀ i j b, variance (llr (M.law i b) (M.law j b)) (M.law i b) ≤ σmax^2)
    (hTime : ∀ i, Integrable (fun ω => (d.time ω : ℝ)) (μ (hyp i)))
    (hMoment : ∀ i, σmax^2 *
      (∫ ω, (tr.initialRunExit policy d.time a ω : ℝ) ∂μ (hyp i)) ≤ V)
    (hBudget : ∀ i j, hyp i ≠ j →
      (μ j).real {ω | d.report ω = label (hyp i)} ≤ Real.exp (-g i j*L+ζ))
    (hError : ∀ i, (μ (hyp i)).real {ω | d.report ω ≠ label (hyp i)} ≤ ε)
    (hSlack : stoppedDwellSlack ε η L ζ V ≤ 2*δ) (hcap : 0 ≤ cap)
    (k : ℕ) (hk : 1 ≤ k) :
    let E := retainedStopHistories (μ ref) (tr.switching policy d.time a)ᶜ η
    (μ ref).real E * cappedRequiredTreeValue M.prior M.sampling M.transition M.κ
      hyp M.divergence a (fun i j => max (g i j - 2*(k:ℝ)*δ) 0) cap ≤
      ∫ ω in E, (∑ i, M.prior (hyp i)) * M.normalizedPrefix tr policy d a L ω ∂μ ref := by
  classical
  dsimp only
  let S := tr.switching policy d.time a
  let q := (μ ref).real Sᶜ
  let F := cappedRequiredTreeValue M.prior M.sampling M.transition M.κ hyp M.divergence a
    (fun i j => max (g i j - 2*(k:ℝ)*δ) 0) cap
  change (μ ref).real (retainedStopHistories (μ ref) Sᶜ η) * F ≤
    ∫ ω in retainedStopHistories (μ ref) Sᶜ η,
      (∑ i, M.prior (hyp i)) * M.normalizedPrefix tr policy d a L ω ∂μ ref
  by_cases hq : η < q
  · simp only [retainedStopHistories, show η < (μ ref).real Sᶜ from hq, ite_true]
    let σ := tr.initialRunExit policy d.time a
    let t := (∫ ω in Sᶜ, (σ ω : ℝ) ∂μ ref)/(q*L)
    obtain ⟨ht,hfeas⟩ := M.meanDwell_feasible_of_retained_stop tr policy d a hyp label
      g hg ref ha μ hLaw hε hεη hη hL hζ hVar hTime hMoment hBudget hError hSlack hq.le
    let req (i : I) (j : H) := max (g i j - 2*(k:ℝ)*δ) 0
    have hcast : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hmul := mul_nonneg (sub_nonneg.mpr hcast) hδ
    have hreq (i : I) j : req i j ≤ max (g i j-2*δ) 0 :=
      max_le_max_right 0 (by
        change g i j - 2*(k:ℝ)*δ ≤ g i j - 2*δ
        nlinarith only [hmul])
    have hne := M.exists_requiredTree hyp a req fun i j =>
      (hreq i j).trans (max_le ((sub_le_self _ (by positivity)).trans (hg i j).2) zero_le_one)
    have hle := (cappedRequiredTreeValue_le_value M.prior M.sampling M.transition M.κ
      (fun i => (M.priorPositive i).le) (fun b => (M.samplingPositive b).le)
      M.transition_nonneg M.κPositive.le hcap hne).trans
      (requiredTreeValue_le_stop M.prior M.sampling M.transition M.κ
        (fun i => (M.priorPositive i).le) (fun b => (M.samplingPositive b).le)
        M.transition_nonneg M.κPositive.le ht (M.transitionZero a)
        (fun i j h => (hreq i j).trans (hfeas i j h)))
    have hEq : (∫ ω in Sᶜ, (∑ i, M.prior (hyp i)) *
        M.normalizedPrefix tr policy d a L ω ∂μ ref) =
        q * ((∑ i, M.prior (hyp i)) * M.sampling a * t) := by
      have hep : MeasurableSet Sᶜ := (tr.measurableSet_switching policy d a).compl
      have hh : (∫ ω in Sᶜ, (∑ i, M.prior (hyp i)) *
          M.normalizedPrefix tr policy d a L ω ∂μ ref) =
          ∫ ω in Sᶜ, (∑ i, M.prior (hyp i)) * M.sampling a * ((σ ω : ℝ)/L) ∂μ ref := by
        apply setIntegral_congr_fun hep
        intro ω hω
        have hw : ¬ σ ω < d.time ω := hω
        change (∑ i, M.prior (hyp i)) * M.normalizedPrefix tr policy d a L ω =
          (∑ i, M.prior (hyp i)) * M.sampling a * ((σ ω : ℝ)/L)
        rw [M.normalizedPrefix_eq tr policy d a ω hL, ite_eq_right hw, add_zero, mul_assoc]
      rw [hh, integral_const_mul, integral_div]
      dsimp only [t]
      field_simp [(hη.trans hq).ne', hL.ne']
    exact (mul_le_mul_of_nonneg_left hle (hη.trans hq).le).trans_eq hEq.symm
  · simp [retainedStopHistories, show ¬η < (μ ref).real Sᶜ from hq]


end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
