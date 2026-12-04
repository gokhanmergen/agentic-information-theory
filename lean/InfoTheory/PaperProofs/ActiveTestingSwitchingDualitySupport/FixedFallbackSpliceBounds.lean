module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackSplicePrefixCost
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackSpliceMixture
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackSpliceCosts

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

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
  (P : Kernel A Y) [IsMarkovKernel P] {μ ν : Measure Ω} [IsFiniteMeasure μ]
  (hμ : tr.HasCausalLaw μ ((p.spliceFallback f a₀ target).policy seed) P)
  (hν : tr.HasCausalLaw ν (p.policy seed) P)

include hμ hν in
/-- The combined error consists of prefix false acceptance and the
conditional error averaged over the restart paths. -/
theorem splice_report_error_le (correct : ℕ) (ε : ℝ≥0∞)
    (herror : ∀ (j : ℕ×A) (x : CausalHistory R Y j.1), x ∈ p.spliceEntry a₀ j.1 2 j.2 →
      let restart := ((p.spliceFallback f a₀ target).policy seed).trajectoryRestart P j.1 x
      restart {z | ((f j.2).stopped (CausalTrace.spliceTail j.1)).report z ≠ correct} ≤ ε) :
    μ {ω | ((p.spliceFallback f a₀ target).stopped tr).report ω ≠ correct} ≤
      (if target = correct then 0 else ν {ω | (p.stopped tr).report ω ≠ 1}) +
        ε*μ {ω | (p.stopped tr).report ω = 1} := by
  let c := p.spliceFallback f a₀ target
  let E := {ω | (p.stopped tr).report ω = 1}
  let F := {ω | (c.stopped tr).report ω ≠ correct}
  let Bad (j : ℕ × A) := {z : (m : ℕ) → CausalHistory R Y m |
    ((f j.2).stopped (CausalTrace.spliceTail j.1)).report z ≠ correct}
  let G (j : ℕ×A) := (Bad j).indicator fun _ => (1:ℝ≥0∞)
  have hB (j : ℕ×A) : MeasurableSet (Bad j) :=
    (((f j.2).stopped _).measurable_report (measurableSet_singleton correct)).compl
  have hF : MeasurableSet F :=
    ((c.stopped tr).measurable_report (measurableSet_singleton correct)).compl
  have hE : MeasurableSet E := (p.stopped tr).measurable_report (measurableSet_singleton 1)
  have hGB (j : ℕ×A) (x : CausalHistory R Y j.1) (hx : x ∈ p.spliceEntry a₀ j.1 2 j.2) :
      let restart := (c.policy seed).trajectoryRestart P j.1 x
      0 ≤ ∫⁻ z, G j z ∂restart ∧ ∫⁻ z, G j z ∂restart ≤ ε := by
    exact ⟨zero_le,by simpa only [G,lintegral_indicator_const (hB j),one_mul] using herror j x hx⟩
  have hTail := (p.splice_lintegral_restart_bounds a₀ tr f target seed P hμ
    G (fun j => measurable_const.indicator (hB j)) 0 ε hGB).2
  have hTail' : (∫⁻ ω in E, G (p.spliceRestartIndex a₀ tr ω) (tr.trajectory ω) ∂μ) ≤ ε*μ E := hTail
  have h' : μ (E ∩ F) ≤ ε*μ E := by
    calc
      _ = ∫⁻ ω in E, F.indicator (fun _ => (1:ℝ≥0∞)) ω ∂μ := by
        rw [lintegral_indicator_const hF,one_mul,Measure.restrict_apply hF,Set.inter_comm]
      _ = ∫⁻ ω in E, G (p.spliceRestartIndex a₀ tr ω) (tr.trajectory ω) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hE (μ := μ)] with ω hω
        have hSame := (p.splice_stopped_restart f a₀ target tr ω hω).2
        have hMembership : ω ∈ F ↔ tr.trajectory ω ∈ Bad (p.spliceRestartIndex a₀ tr ω) := by
          change (c.stopped tr).report ω ≠ correct ↔ _
          rw [hSame]
          rfl
        simp only [G,Set.indicator_apply,hMembership]
      _ ≤ _ := hTail'
  change μ F ≤ _
  by_cases hTarget : target = correct
  · have hSub : F ⊆ E ∩ F := by
      intro ω hω
      refine ⟨?_,hω⟩
      by_contra hNo
      exact hω ((p.splice_stopped_accept f a₀ target tr ω hNo).2.trans hTarget)
    simpa only [hTarget,ite_true,zero_add] using (measure_mono hSub).trans h'
  · have hSub : F ⊆ Eᶜ ∪ (E ∩ F) := by
      intro ω hω
      by_cases hr : ω ∈ E
      · exact Or.inr ⟨hr,hω⟩
      · exact Or.inl hr
    rw [ite_eq_right hTarget,← p.splice_prefix_acceptance_eq f a₀ target tr seed P hμ hν]
    exact (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add le_rfl h'))

set_option maxHeartbeats 800000 in
include hμ hν in
/-- Average conditional suffix cost bounds over the restart paths and
retain the exact expected cost of the standalone prefix. -/
theorem splice_cost_lintegral_bounds (s : A → ℝ) (w : A → A → ℝ)
    (hs : ∀ a, 0 ≤ s a) (hw : ∀ a b, 0 ≤ w a b) (lo hi : ℝ≥0∞)
    (hcost : ∀ (j : ℕ×A) (x : CausalHistory R Y j.1), x ∈ p.spliceEntry a₀ j.1 2 j.2 →
      let restart := ((p.spliceFallback f a₀ target).policy seed).trajectoryRestart P j.1 x
      let cost := ∫⁻ z, ENNReal.ofReal (spliceTailCost f s w j.1 j.2 z) ∂restart
      lo ≤ cost ∧ cost ≤ hi) :
    let E := {ω | (p.stopped tr).report ω = 1}
    let pre := ∫⁻ ω, ENNReal.ofReal (tr.policyCost (p.policy seed) s w a₀ (p.stopped tr).time ω) ∂ν
    let full := ∫⁻ ω, ENNReal.ofReal
      (tr.policyCost ((p.spliceFallback f a₀ target).policy seed) s w a₀
        ((p.spliceFallback f a₀ target).stopped tr).time ω) ∂μ
    pre+lo*μ E ≤ full ∧ full ≤ pre+hi*μ E := by
  let E := {ω | (p.stopped tr).report ω = 1}
  let c := p.spliceFallback f a₀ target
  let G (j : ℕ×A) := ENNReal.ofReal ∘ spliceTailCost (R := R) f s w j.1 j.2
  have hG (j : ℕ×A) : Measurable (G j) :=
    ENNReal.measurable_ofReal.comp (measurable_spliceTailCost f s w _ _)
  let Z := fun ω => G (p.spliceRestartIndex a₀ tr ω) (tr.trajectory ω)
  have hmZ : Measurable Z :=
    (measurable_from_prod_countable_right (f := Function.uncurry G) hG).comp
      ((p.measurable_spliceRestartIndex a₀ tr).prodMk tr.measurable_trajectory)
  have hE : MeasurableSet E := (p.stopped tr).measurable_report (measurableSet_singleton 1)
  have hTail := p.splice_lintegral_restart_bounds a₀ tr f target seed P hμ G hG lo hi hcost
  have hOfReal (ω : Ω) : ENNReal.ofReal (tr.policyCost (c.policy seed) s w a₀ (c.stopped tr).time ω) =
      ENNReal.ofReal (tr.policyCost (p.policy seed) s w a₀ (p.stopped tr).time ω) +
        E.indicator Z ω := by
    rw [p.splice_policyCost_eq f a₀ target tr seed s w ω]
    by_cases hω : ω ∈ E
    · have hn : 0 ≤ spliceTailCost (R := R) f s w (p.spliceRestartIndex a₀ tr ω).1
          (p.spliceRestartIndex a₀ tr ω).2 (tr.trajectory ω) :=
        CausalTrace.actionCost_nonneg _ _ _ _ _ hs hw
      have he : (p.stopped tr).report ω = 1 := hω
      rw [ite_eq_left he,Set.indicator_of_mem hω]
      exact ENNReal.ofReal_add (CausalTrace.actionCost_nonneg _ _ _ _ _ hs hw) hn
    · have he : (p.stopped tr).report ω ≠ 1 := hω
      rw [ite_eq_right he,Set.indicator_of_notMem hω,add_zero,add_zero]
  let F := ∫⁻ ω, ENNReal.ofReal (tr.policyCost (c.policy seed) s w a₀ (c.stopped tr).time ω) ∂μ
  let prep := fun ω => ENNReal.ofReal (tr.policyCost (p.policy seed) s w a₀ (p.stopped tr).time ω)
  let pre := ∫⁻ ω, prep ω ∂ν
  have hEq : F = pre + ∫⁻ ω in E, Z ω ∂μ := calc
    _ = ∫⁻ ω, prep ω + E.indicator Z ω ∂μ := lintegral_congr hOfReal
    _ = _ := by
      rw [lintegral_add_right _ (hmZ.indicator hE), lintegral_indicator hE]
      congr 1
      exact p.splice_prefix_cost_lintegral_eq f a₀ target tr seed P hμ hν s w
  change pre+lo*μ E ≤ F ∧ F ≤ pre+hi*μ E
  rw [hEq]
  exact ⟨add_le_add le_rfl hTail.1, add_le_add le_rfl hTail.2⟩

end FiniteController

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
