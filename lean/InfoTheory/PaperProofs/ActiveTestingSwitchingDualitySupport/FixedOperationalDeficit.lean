module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedCostOptimum
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedCyclicPenalty

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H}

namespace FixedChernoffBasis

variable (B : FixedChernoffBasis M i)

theorem support_nonempty : Nonempty B.support := by
  rw [← Fintype.card_pos_iff,Fintype.card_coe]
  have := B.size
  omega

theorem active_nonempty : Nonempty B.active := by
  rw [← Fintype.card_pos_iff,Fintype.card_coe,← B.square]
  have := B.size
  omega

def terminalDeficitCoeff : ℝ :=
  letI := B.active_nonempty
  canonicalDeficitCoeff B.inverse B.dual

theorem terminalDeficitCoeff_pos : 0 < B.terminalDeficitCoeff := by
  letI := B.active_nonempty
  letI := B.support_nonempty
  have hB : 0 < actionTimeOperatorNorm B.inverse := by
    apply actionTimeOperatorNorm_pos_of_nonzero
    obtain ⟨a⟩ := (inferInstance : Nonempty B.support)
    by_contra! hz
    simpa [hz] using B.inverse_left a a
  apply div_pos _ hB
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty B.dual
  rw [hj]
  exact B.dual_positive j

def dualSlack (a : A) : ℝ :=
  M.sampling a - ∑ j : B.active, M.divergence a i j.val.val * B.dual j

theorem dualSlack_eq (a : A) :
    CausalTrace.actionDualSlack (M.law i) (fun j : B.active => M.law j.val.val)
      M.sampling B.dual a = B.dualSlack a := by
  unfold CausalTrace.actionDualSlack dualSlack
  simp_rw [CausalTrace.actionExpectedLogRatio_eq_klDiv _ _ _ (M.absolutelyContinuous i _ a),
    MacroscopicExperiment.divergence,mul_comm (B.dual _)]

/-- If there are no outside actions any positive coefficient multiplies
zero. Otherwise this value is the minimum of the strict dual slacks. -/
def outsideDeficitCoeff : ℝ :=
  if (Finset.univ \ B.support).Nonempty then CausalTrace.outsideSlackFloor B.dualSlack B.support else 1

theorem outsideDeficitCoeff_pos : 0 < B.outsideDeficitCoeff := by
  unfold outsideDeficitCoeff CausalTrace.outsideSlackFloor
  split
  next h =>
    obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_inf' h B.dualSlack
    rw [he]
    exact sub_pos.mpr (B.dual_slack a (Finset.mem_sdiff.mp ha).2)
  next => exact zero_lt_one

theorem outsideDeficitCoeff_mul_count {Ω R : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
    (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A) (τ : Ω → ℕ) (ω : Ω) :
    B.outsideDeficitCoeff * tr.stoppedOutsideCount policy B.support τ ω =
      CausalTrace.outsideSlackFloor
        (CausalTrace.actionDualSlack (M.law i) (fun j : B.active => M.law j.val.val)
          M.sampling B.dual) B.support * tr.stoppedOutsideCount policy B.support τ ω := by
  have he : CausalTrace.actionDualSlack (M.law i) (fun j : B.active => M.law j.val.val)
      M.sampling B.dual = B.dualSlack := funext B.dualSlack_eq
  rw [he]
  by_cases h : (Finset.univ \ B.support).Nonempty
  · simp only [outsideDeficitCoeff,if_pos h]
  · have hs (a : A) : a ∈ B.support := by
      by_contra hn
      exact h ⟨a,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩⟩
    unfold CausalTrace.stoppedOutsideCount stoppedSum
    simp [hs]

theorem rate_pos : 0 < B.rate := by
  rw [B.rate_eq_dual]
  have h := B.active_nonempty
  exact one_div_pos.mpr (Finset.sum_pos (fun j _ => B.dual_positive j) Finset.univ_nonempty)

/-- Apply the weighted-deficit inequality to the paper's actual
transition charges and the same canonical coordinate trajectory used by
the stopped core analysis. -/
theorem fixed_operational_deficit (T : M.OperationalTest) (a₀ : A) (label : H → ℕ)
    (hLabel : Function.Injective label) (L : ℝ) (hL : 1 < L)
    (hRel : T.reliable label (Real.exp (-L))) (hCost : T.integrableFixedCost M a₀ i) :
    let E := {ω | T.stopped.report ω = label i}
    Integrable (B.cyclicPenalty T.trace T.policy a₀ L B.outsideDeficitCoeff
      B.terminalDeficitCoeff T.stopped.time E) (T.law i) ∧
    (∫ ω, B.cyclicPenalty T.trace T.policy a₀ L B.outsideDeficitCoeff
      B.terminalDeficitCoeff T.stopped.time E ω ∂T.law i) - 4/B.rate ≤
      T.fixedTransitionCost M a₀ i-L/B.rate := by
  let tr := T.trace
  let p := T.policy
  let τ := T.stopped.time
  let μ := T.law i
  let E := {ω | T.stopped.report ω = label i}
  letI := B.support_nonempty
  letI := B.active_nonempty
  letI := B.rival_nonempty
  letI : Nonempty A := ⟨(Classical.choice (inferInstance : Nonempty B.support)).val⟩
  have hτ := T.stopped.measurable_time
  have hCostRaw : Integrable (tr.policyCost p M.sampling M.transition a₀ τ) μ := hCost
  let smin := Finset.univ.inf' Finset.univ_nonempty M.sampling
  have hsmin : 0 < smin := by
    obtain ⟨a,_,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty M.sampling
    simpa only [smin,← he] using M.samplingPositive a
  obtain ⟨hDur,_⟩ := tr.expected_policy_duration_le p M.sampling M.transition a₀ τ hτ
    (fun _ : Unit => (1:ℝ)) (fun _ => μ)
    hsmin (show (0:ℝ) < 1 by norm_num)
    (fun a => Finset.inf'_le M.sampling (Finset.mem_univ a)) M.transition_nonneg
    (fun _ => le_rfl) (show (0:ℝ) < 1 by norm_num)
    (fun _ => hCostRaw) (B := ∫ ω, tr.policyCost p M.sampling M.transition a₀ τ ω ∂μ)
    (by simp) ()
  have hFin : (∫⁻ ω, (τ ω:ℝ≥0∞) ∂μ) ≠ ∞ := by
    have hf := (hasFiniteIntegral_iff_ofReal (ae_of_all μ fun ω =>
      Nat.cast_nonneg (α := ℝ) (τ ω))).mp hDur.2
    simpa only [ENNReal.ofReal_natCast] using hf.ne
  have hpredict (n : ℕ) : MeasurableSet[tr.historySigma n] {ω | n < τ ω} := by
    simpa only [Set.compl_setOf,not_le] using (tr.measurableSet_time_le_of_slices T.stopped.time_slice n).compl
  have hE : MeasurableSet E := T.stopped.measurable_report (measurableSet_singleton (label i))
  have hEs (n : ℕ) : MeasurableSet[tr.historySigma n] (E ∩ {ω | τ ω = n}) := by
    have he : E ∩ {ω | τ ω = n} = {ω | T.stopped.time ω = n ∧ T.stopped.report ω = label i} := by
      ext ω
      simp [E,τ,and_comm]
    rw [he]
    exact T.stopped.report_slice n (label i)
  have hErr : μ.real Eᶜ ≤ Real.exp (-L) := hRel i
  have hRival (j : Rival i) : (T.law j.val).real E ≤ Real.exp (-L) := by
    have hSub : E ⊆ {ω | T.stopped.report ω ≠ label j.val} := by
      intro ω hw hEq
      exact j.property (hLabel (hEq.symm.trans hw))
    exact (measureReal_mono hSub).trans (hRel j.val)
  let Q (j : Rival i) := M.law j.val
  have hMom (j : Rival i) (a : A) :
      Integrable (CausalPolicy.actionLogRatio (M.law i) (Q j) a) (M.law i a) := by
    refine Integrable.congr ((M.logRatioL2 i j.val a).integrable (by norm_num)) ?_
    exact (CausalPolicy.actionLogRatio_eq_llr _ _ _ (M.absolutelyContinuous i j.val a)).symm
  have hδ := tr.stopped_causal_basic_support_deficit p (M.law i) Q
    (fun j a => M.absolutelyContinuous i j.val a) (fun j a => M.absolutelyContinuous j.val i a)
    (T.causal i) (fun j => T.causal j.val) hτ hFin hpredict hEs (Real.exp_pos _)
    (Real.exp_lt_exp.mpr (by linarith)) hErr hRival hMom M.sampling M.samplingPositive
    B.support B.active B.count B.dual B.dual_positive B.primal_feasible B.count_zero B.tight
    (fun a => by
      by_cases h : a ∈ B.support
      · exact (B.dual_tight a h).le
      · exact (B.dual_slack a h).le)
    B.dual_tight B.inverse B.inverse_left a₀ M.transition
  have hW := tr.integrable_stoppedSwitchCost p a₀ M.transition hτ hFin
  have hCount := tr.integrable_stopped_action_cost p (M.law i) (T.causal i) hτ hFin hpredict
    (fun a => if a ∈ B.support then 0 else 1)
  have hScore := (tr.stopped_causal_weighted_cost_identity p (M.law i)
    (fun j : B.active => Q j.val) (T.causal i) hτ hFin hpredict M.sampling B.dual L
    (fun j => hMom j.val)).1
  have hCoords (a : B.support) : Integrable (fun ω =>
      |p.coordinateHistory B.fullReward (fun a => L*B.count a) (τ ω) (tr.atTime (τ ω) ω) a.val|) μ := by
    simp_rw [B.coordinateHistory_eq_actual p L a.val a.property]
    apply Integrable.abs
    unfold coordinate
    exact integrable_finsetSum _ fun j _ => ((integrable_const L).sub (hScore j)).const_mul _
  have hIntegral : Integrable (B.cyclicPenalty tr p a₀ L B.outsideDeficitCoeff B.terminalDeficitCoeff τ E) μ :=
    (hW.add (hCount.const_mul _)).add (((integrable_finsetSum _ fun a _ => hCoords a).const_mul _).indicator hE)
  refine ⟨hIntegral,?_⟩
  have hPoint : (fun ω => tr.policyCost p M.sampling M.transition a₀ τ ω) =
      fun ω => stoppedSum τ (fun n ω => M.sampling (tr.sampleAction p n ω)) ω +
        tr.stoppedSwitchCost p a₀ M.transition τ ω := by
    funext ω
    simp [CausalTrace.policyCost,actionCost,stepCost,
      CausalTrace.sampleAction,CausalTrace.stoppedSwitchCost,stoppedSum,Finset.sum_add_distrib]
  have hδ' := hδ.2
  simp only [Real.log_exp,neg_neg] at hδ'
  have hPenalty :
      (∫ ω, B.cyclicPenalty tr p a₀ L B.outsideDeficitCoeff B.terminalDeficitCoeff τ E ω ∂μ) -
          (1+3*Real.exp (-L)*L)/B.rate ≤ T.fixedTransitionCost M a₀ i-L/B.rate := by
    unfold MacroscopicExperiment.OperationalTest.fixedTransitionCost
    change _ ≤ (∫ ω, tr.policyCost p M.sampling M.transition a₀ τ ω ∂μ)-L/B.rate
    rw [hPoint]
    unfold cyclicPenalty
    have hCE (a : B.support) (ω : T.Outcomes) :=
      B.coordinateHistory_eq_actual p L a.val a.property (τ ω) (tr.atTime (τ ω) ω)
    simp_rw [B.outsideDeficitCoeff_mul_count tr p τ,hCE]
    exact hδ'
  have hExp : Real.exp (-L)*L ≤ 1 := by
    rw [Real.exp_neg,inv_mul_eq_div]
    exact (div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp L])
  have hFour : (1+3*Real.exp (-L)*L)/B.rate ≤ 4/B.rate :=
    div_le_div_of_nonneg_right (by linarith only [hExp]) B.rate_pos.le
  exact (sub_le_sub_left hFour _).trans hPenalty

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
