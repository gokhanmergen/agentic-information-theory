module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackSplicePrefixLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Function

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

namespace FiniteController

variable {R Y A S U : Type u} {Ω : Type*} [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace S]
  [MeasurableSpace U] [MeasurableSpace Ω]

variable (p : FiniteController R Y S A) (f : A → FiniteController PUnit.{u+1} Y U A)
  (a₀ : A) (target : ℕ) (tr : CausalTrace Ω R Y)
  (seed : Measure R) [IsProbabilityMeasure seed]
  (P : Kernel A Y) [IsMarkovKernel P] {μ ν : Measure Ω}
  (hμ : tr.HasCausalLaw μ ((p.spliceFallback f a₀ target).policy seed) P)
  (hν : tr.HasCausalLaw ν (p.policy seed) P)

private theorem splice_timeSlice_eq (n : ℕ) :
    {ω | (p.stopped tr).time ω = n} =
      tr.atTime n ⁻¹' (p.spliceWaiting n ∩ {x | p.announcement (p.replay n x) ≠ 0}) := by
  ext ω
  simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_inter_iff,spliceWaiting,tr.truncateTo_atTime]
  let t := (p.stopped tr).time ω
  have hzero (k : ℕ) (hk : k < t) := p.announcement_before_stop tr ω k hk
  have hpos : p.announcement (p.replay t (tr.atTime t ω)) ≠ 0 := by
    rw [p.announcement_at_stop tr ω]
    exact Nat.succ_ne_zero _
  constructor
  · intro hn
    have htn : t = n := hn
    refine ⟨fun k hk => hzero k (by omega),fun h => hpos ?_⟩
    exact (congrArg (fun m => p.announcement (p.replay m (tr.atTime m ω))) htn).trans h
  · rintro ⟨hWait,hAnn⟩
    rcases lt_trichotomy t n with h | h | h
    · exact (hpos (hWait _ h)).elim
    · exact h
    · exact (hAnn (hzero _ h)).elim

include hμ hν in
/-- Any nonnegative measurable cost of the first prefix stopping history
has the same distribution integral after the fresh continuation is appended. -/
theorem splice_lintegral_prefix_eq
    (G : (n : ℕ) → CausalHistory R Y n → ℝ≥0∞) (hG : ∀ n, Measurable (G n)) :
    (∫⁻ ω, G ((p.stopped tr).time ω) (tr.atTime ((p.stopped tr).time ω) ω) ∂μ) =
      ∫⁻ ω, G ((p.stopped tr).time ω) (tr.atTime ((p.stopped tr).time ω) ω) ∂ν := by
  let σ := (p.stopped tr).time
  let E (n : ℕ) := {ω | σ ω = n}
  let C (n : ℕ) := {x : CausalHistory R Y n | p.announcement (p.replay n x) ≠ 0}
  let g := fun ω => G (σ ω) (tr.atTime (σ ω) ω)
  have hE (n : ℕ) : MeasurableSet (E n) :=
    (p.stopped tr).measurable_time (measurableSet_singleton n)
  have hd : Pairwise (Disjoint on E) := by
    intro n k hnk
    apply Set.disjoint_left.mpr
    exact fun ω hn hk => hnk (hn.symm.trans hk)
  have hU : (⋃ n, E n) = Set.univ := by ext ω; simp [E]
  change ∫⁻ ω, g ω ∂μ = ∫⁻ ω, g ω ∂ν
  have hSlice (ξ : Measure Ω) (n : ℕ) :
      ∫⁻ ω in E n, g ω ∂ξ = ∫⁻ ω in E n, G n (tr.atTime n ω) ∂ξ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (hE n) (μ := ξ)] with ω h
    change σ ω = n at h
    change G (σ ω) (tr.atTime (σ ω) ω) = _
    rw [h]
  have hDecompose (ξ : Measure Ω) :
      ∫⁻ ω, g ω ∂ξ = ∑' n, ∫⁻ ω in E n, g ω ∂ξ := by
    rw [← lintegral_iUnion hE hd g,hU,Measure.restrict_univ]
  rw [hDecompose μ,hDecompose ν]
  congr 1
  funext n
  rw [hSlice,hSlice]
  have hC : MeasurableSet (C n) :=
    ((p.announcement_measurable.comp (p.measurable_replay n)) (measurableSet_singleton 0)).compl
  have hW := p.measurableSet_spliceWaiting n
  change ∫⁻ ω in {ω | (p.stopped tr).time ω = n}, G n (tr.atTime n ω) ∂μ =
    ∫⁻ ω in {ω | (p.stopped tr).time ω = n}, G n (tr.atTime n ω) ∂ν
  rw [p.splice_timeSlice_eq tr n, ← setLIntegral_map (hW.inter hC) (hG n) (tr.measurable_atTime n),
    ← setLIntegral_map (hW.inter hC) (hG n) (tr.measurable_atTime n), hμ.map_atTime, hν.map_atTime]
  rw [Set.inter_comm (p.spliceWaiting n) (C n),
    ← Measure.restrict_restrict hC, ← Measure.restrict_restrict hC,
    p.splice_historyLaw_waiting f a₀ target seed P n]

include hμ hν in
/-- Adding the continuation leaves the original prefix acceptance
probability unchanged. -/
theorem splice_prefix_acceptance_eq :
    μ {ω | (p.stopped tr).report ω ≠ 1} = ν {ω | (p.stopped tr).report ω ≠ 1} := by
  let G (n : ℕ) : CausalHistory R Y n → ℝ≥0∞ :=
    {x | p.announcement (p.replay n x) ≠ 2}.indicator fun _ => 1
  have hG (n : ℕ) : Measurable (G n) :=
    measurable_const.indicator (((p.announcement_measurable.comp (p.measurable_replay n))
      (measurableSet_singleton 2)).compl)
  have he := p.splice_lintegral_prefix_eq f a₀ target tr seed P hμ hν G hG
  have hG' : (fun ω => G ((p.stopped tr).time ω) (tr.atTime ((p.stopped tr).time ω) ω)) =
      {ω | (p.stopped tr).report ω ≠ 1}.indicator (fun _ => (1:ℝ≥0∞)) := by
    funext ω
    have he : p.announcement (p.replay ((p.stopped tr).time ω) (tr.atTime ((p.stopped tr).time ω) ω)) ≠ 2 ↔
        (p.stopped tr).report ω ≠ 1 := by
      rw [p.announcement_at_stop tr ω]
      omega
    simp only [G,Set.indicator_apply,Set.mem_ofPred_eq,he]
  rw [hG'] at he
  have hm : MeasurableSet {ω | (p.stopped tr).report ω ≠ 1} :=
    ((p.stopped tr).measurable_report (measurableSet_singleton 1)).compl
  simpa only [lintegral_indicator_const hm,one_mul] using he

private def prefixHistoryCost (s : A → ℝ) (w : A → A → ℝ) (n : ℕ) (x : CausalHistory R Y n) : ℝ :=
  actionCost s w a₀ (fun k => if hk : k ≤ n then
    p.action (p.replay k (CausalHistory.truncateTo hk x)) else a₀) n

private theorem measurable_prefixHistoryCost (s : A → ℝ) (w : A → A → ℝ) (n : ℕ) :
    Measurable (p.prefixHistoryCost a₀ s w n) := by
  let act (k : ℕ) (x : CausalHistory R Y n) := if hk : k ≤ n then
    p.action (p.replay k (CausalHistory.truncateTo hk x)) else a₀
  have ha (k : ℕ) : Measurable (act k) := by
    unfold act
    by_cases hk : k ≤ n
    · simp only [dite_eq_left hk]
      let j : Finset.Iic n := ⟨k,Finset.mem_Iic.mpr hk⟩
      exact p.action_measurable.comp ((p.measurable_replay k).comp
        ((measurable_pi_apply j).comp (CausalHistory.measurable_toTrajectoryPrefix n)))
    · simp only [dite_eq_right hk]
      exact measurable_const
  change Measurable (fun x => ∑ k ∈ Finset.range n, stepCost s w a₀ (fun l => act l x) k)
  apply Finset.measurable_sum
  intro k _
  have hPrev : Measurable (fun x => if k = 0 then a₀ else act (k-1) x) := by
    by_cases hk : k = 0 <;> simp [hk,ha,measurable_const]
  exact ((measurable_of_countable s).comp (ha k)).add ((measurable_of_countable
    (Function.uncurry w)).comp (hPrev.prodMk (ha k)))

include hμ hν in
/-- The prefix cost is preserved by appending the continuation, even for
prefixes whose stopping time depends on the observations. -/
theorem splice_prefix_cost_lintegral_eq (s : A → ℝ) (w : A → A → ℝ) :
    (∫⁻ ω, ENNReal.ofReal (tr.policyCost (p.policy seed) s w a₀ (p.stopped tr).time ω) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (tr.policyCost (p.policy seed) s w a₀ (p.stopped tr).time ω) ∂ν := by
  let G (n : ℕ) := ENNReal.ofReal ∘ p.prefixHistoryCost a₀ s w n
  have he := p.splice_lintegral_prefix_eq f a₀ target tr seed P hμ hν G (fun n =>
    ENNReal.measurable_ofReal.comp (p.measurable_prefixHistoryCost a₀ s w n))
  have hG : (fun ω => G ((p.stopped tr).time ω) (tr.atTime ((p.stopped tr).time ω) ω)) =
      fun ω => ENNReal.ofReal (tr.policyCost (p.policy seed) s w a₀ (p.stopped tr).time ω) := by
    funext ω
    let n := (p.stopped tr).time ω
    change ENNReal.ofReal (p.prefixHistoryCost a₀ s w n (tr.atTime n ω)) = _
    congr 1
    unfold prefixHistoryCost CausalTrace.policyCost
    apply actionCost_congr_before
    intro k hk
    rw [dite_eq_left hk.le,tr.truncateTo_atTime]
    rfl
  rwa [hG] at he

end FiniteController

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
