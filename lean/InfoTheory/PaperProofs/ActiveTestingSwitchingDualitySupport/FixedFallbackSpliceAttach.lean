module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackSplicePrefixLaw
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackSpliceCosts

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

namespace MacroscopicExperiment

variable {H A R Y S : Type u} [Fintype H] [Fintype A] [DecidableEq H]
  [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace Y] [MeasurableSpace R] [MeasurableSpace S]

variable (M : MacroscopicExperiment H A Y) (trees : (a : A) → AdaptiveTree M.divergence a)
  (q : ℝ≥0∞) (initial : H) (label : H → ℕ) (L : ℝ)

/-- Use the same fresh test as the conditional fallback theorem, with a
unit seed that omits the discarded prefix. -/
def fixedFallbackSuffix (a : A) :
    FiniteController PUnit.{u+1} Y (TreePhase H × TreeScore H) A :=
  (M.fixedFallbackPlan (trees a) q initial L).controller M.law initial label

variable (p : FiniteController R Y S A) (a₀ : A) (target : ℕ)

local notation "f" => M.fixedFallbackSuffix trees q initial label L
local notation "c" => FiniteController.spliceFallback p f a₀ target

/-- Condition the spliced test on its genuine restart event and actual
predecessor. Its ensuing observation law agrees with the standalone
fresh-pasting kernel used in the first-order fallback theorem. -/
theorem fixedFallbackSplice_trajectoryRestart (seed : Measure R) [IsProbabilityMeasure seed]
    (i : H) (n : ℕ) (a : A) {x : CausalHistory R Y n} (hx : x ∈ p.spliceEntry a₀ n 2 a) :
    ((c).policy seed).trajectoryRestart (M.law i) n x =
      (M.attachFixedFallback (trees a) q initial label L (p.policy seed) n).trajectoryRestart
        (M.law i) n x := by
  apply CausalPolicy.trajectoryRestart_eq_on_prefix _ _ _ n
    (p.measurableSet_spliceEntry a₀ n 2 a) _ hx
  intro k y hy
  let T := M.fixedFallbackPlan (trees a) q initial L
  let e := CausalHistory.extendEquiv (R := R) (Y := Y) n k
  let tail := e.symm y
  let unit := CausalHistory.mapRestartSeed (fun _ => (PUnit.unit : PUnit.{u+1})) k tail
  have hstate := p.splice_replay_restart f a₀ target n k y hy.1.1 hy.1.2
  dsimp only at hstate
  rw [hy.2] at hstate
  change (c).action ((c).replay (n+k) y) =
    (M.attachFixedFallback (trees a) q initial label L (p.policy seed) n).next (n+k) y
  rw [hstate]
  have hAttach := congrArg (fun r : CausalPolicy (CausalHistory R Y n) Y A =>
    r.next k tail) (M.restartAt_attachFixedFallback (trees a) q initial label L (p.policy seed) n x)
  have hreplay : (T.controller M.law initial label).replay k unit =
      (T.controller M.law initial label).replay k tail :=
    T.replay_mapRestartSeed M.law initial label _ k tail
  change (M.attachFixedFallback (trees a) q initial label L (p.policy seed) n).next (n+k) (e tail) =
    (T.controller (R := CausalHistory R Y n) M.law initial label).action
      ((T.controller M.law initial label).replay k tail) at hAttach
  rw [show e tail = y from e.apply_symm_apply y] at hAttach
  rw [hAttach]
  change (T.controller (R := PUnit.{u+1}) M.law initial label).action
    ((T.controller M.law initial label).replay k unit) = _
  rw [hreplay]
  rfl

/-- On an arbitrary future trajectory, erasing the seed for the
deterministic suffix preserves its time and its reported hypothesis. -/
theorem fixedFallbackSuffix_outcome (n : ℕ) (a : A) (z : (m : ℕ) → CausalHistory R Y m) :
    let T := M.fixedFallbackPlan (trees a) q initial L
    let tail := CausalTrace.restartTrace (R := R) (Y := Y) n
    let d := (T.controller M.law initial label).stopped tail
    let d' := ((f) a).stopped (CausalTrace.spliceTail n)
    d'.time z = d.time z ∧ d'.report z = d.report z := by
  dsimp only
  let T := M.fixedFallbackPlan (trees a) q initial L
  let tr := CausalTrace.restartTrace (R := R) (Y := Y) n
  let tr' := CausalTrace.spliceTail (R := R) (Y := Y) n
  let d := (T.controller M.law initial label).stopped tr
  let fl := (f) a
  apply (fl.stopped_outcome_iff tr' z (d.time z) (d.report z)).mpr
  have hAnn (k : ℕ) :
      fl.announcement (fl.replay k (tr'.atTime k z)) =
        (T.controller (R := CausalHistory R Y n) M.law initial label).announcement
          ((T.controller M.law initial label).replay k (tr.atTime k z)) := by
    change T.announcement label ((T.controller M.law initial label).replay k
      (CausalHistory.mapRestartSeed (fun _ => (PUnit.unit : PUnit.{u+1})) k (tr.atTime k z))) = _
    rw [T.replay_mapRestartSeed M.law initial label _ k (tr.atTime k z)]
    rfl
  refine ⟨?_,Set.mem_iInter.mpr fun k => ?_⟩
  · change fl.announcement (fl.replay _ _) = _
    rw [hAnn]
    exact (T.controller M.law initial label).announcement_at_stop tr z
  · change fl.announcement (fl.replay k (tr'.atTime k z)) = _
    rw [hAnn]
    exact (T.controller M.law initial label).announcement_before_stop tr z k k.isLt

theorem fixedFallbackSuffix_cost (n : ℕ) (a : A) (x : CausalHistory R Y n)
    (z : (m : ℕ) → CausalHistory R Y m) :
    let T := M.fixedFallbackPlan (trees a) q initial L
    let tail := CausalTrace.restartTrace (R := R) (Y := Y) n
    FiniteController.spliceTailCost f M.sampling (M.price 1) n a z =
      M.normalizedCost tail ((T.controller M.law initial label).policy (Measure.dirac x))
        ((T.controller M.law initial label).stopped tail) a 1 z := by
  dsimp only
  let T := M.fixedFallbackPlan (trees a) q initial L
  let tr := CausalTrace.restartTrace (R := R) (Y := Y) n
  let tr' := CausalTrace.spliceTail (R := R) (Y := Y) n
  change actionCost _ _ a _ ((((f) a).stopped tr').time z) =
    actionCost _ _ a _ (((T.controller M.law initial label).stopped tr).time z) / 1
  rw [div_one,(M.fixedFallbackSuffix_outcome trees q initial label L n a z).1]
  apply actionCost_congr_before
  intro k _
  change T.phaseAction ((T.controller M.law initial label).replay k
    (CausalHistory.mapRestartSeed (fun _ => (PUnit.unit : PUnit.{u+1})) k (tr.atTime k z))).1 = _
  rw [T.replay_mapRestartSeed M.law initial label _ k (tr.atTime k z)]
  rfl

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
