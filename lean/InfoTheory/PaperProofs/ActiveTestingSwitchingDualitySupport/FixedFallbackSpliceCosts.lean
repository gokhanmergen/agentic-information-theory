module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackSplicePath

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

/-- Cost of the suffix with the real preceding action charged exactly
once, including when the initial restart is at time zero. -/
def spliceTailCost (s : A → ℝ) (w : A → A → ℝ) (n : ℕ) (a : A)
    (z : (m : ℕ) → CausalHistory R Y m) : ℝ :=
  let tail := CausalTrace.spliceTail (R := R) (Y := Y) n
  let d := (f a).stopped tail
  tail.policyCost ((f a).policy (Measure.dirac PUnit.unit)) s w a d.time z

theorem measurable_spliceTailCost (s : A → ℝ) (w : A → A → ℝ) (n : ℕ) (a : A) :
    Measurable (spliceTailCost (R := R) f s w n a) := by
  apply CausalTrace.measurable_policyCost
  · exact ((f a).stopped _).measurable_time
  · exact measurable_of_countable _
  · exact measurable_of_countable _

/-- For any causal trace the actual charged cost is the original prefix
cost plus the restart cost on exactly the restart paths. -/
theorem splice_policyCost_eq (s : A → ℝ) (w : A → A → ℝ) (ω : Ω) :
    let d := p.stopped tr
    let n := d.time ω
    let a := p.splicePredecessor a₀ n (tr.atTime n ω)
    let combined := p.spliceFallback f a₀ target
    tr.policyCost (combined.policy seed) s w a₀ (combined.stopped tr).time ω =
      tr.policyCost (p.policy seed) s w a₀ d.time ω +
      if d.report ω = 1 then spliceTailCost f s w n a (tr.trajectory ω) else 0 := by
  dsimp only
  let d := p.stopped tr
  let n := d.time ω
  let a := p.splicePredecessor a₀ n (tr.atTime n ω)
  let c := p.spliceFallback f a₀ target
  let first := fun l => (p.policy seed).next l (tr.atTime l ω)
  let stream := fun l => (c.policy seed).next l (tr.atTime l ω)
  have hEq : actionCost s w a₀ stream n = actionCost s w a₀ first n :=
    actionCost_congr_before s w a₀ (fun k hk => p.splice_actions_before_stop f a₀ target tr ω seed hk)
  change actionCost s w a₀ stream ((c.stopped tr).time ω) =
    actionCost s w a₀ first n + if d.report ω = 1 then _ else 0
  by_cases h : d.report ω = 1
  · rw [ite_eq_left h]
    let tail := CausalTrace.spliceTail (R := R) (Y := Y) n
    let dist := (f a).stopped tail
    let z := tr.trajectory ω
    have htime : (c.stopped tr).time ω = n+dist.time z :=
      (p.splice_stopped_restart f a₀ target tr ω h).1
    rw [htime,actionCost_append_actual_predecessor,hEq]
    have hprev : (if n = 0 then a₀ else stream (n-1)) = a := by
      change _ = p.splicePredecessor a₀ n (tr.atTime n ω)
      rw [p.splicePredecessor_atTime a₀ tr ω seed]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn,ite_false]
        exact p.splice_actions_before_stop f a₀ target tr ω seed (by
          have hP : 0 < n := Nat.pos_of_ne_zero hn
          exact Nat.sub_lt hP (by decide))
    rw [hprev]
    congr 1
    apply actionCost_congr_before
    intro l _
    exact p.splice_actions_after_restart f a₀ target tr ω h seed l
  · rw [ite_eq_right h,add_zero,(p.splice_stopped_accept f a₀ target tr ω h).1]
    exact hEq

end FiniteController

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
