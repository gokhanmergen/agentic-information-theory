module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageBounds

@[expose] public section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {Ω H : Type*} {A R Y : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace H]
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [DecidableEq A] [Countable H]
    (T : FixedPrefixPlan H A) (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))

private theorem afterProbe_firstStage_probeEntry (score : FixedPrefixScore H)
    (h : T.afterProbe score = .stage 0 0 0) : T.probeEntry score := by
  classical
  by_contra hEntry
  have hNot : T.enterCleanup score ≠ .stage 0 0 0 := T.enterCleanup_ne_stage score 0 0 0
  by_cases hp : T.probePasses score <;> by_cases hn : T.stages=0 <;>
    simp [afterProbe,hp,hn,hEntry,hNot] at h

/-- The first stage exists only after the actual controller has checked
the post-probe entry interval. The result is pathwise. -/
theorem actual_firstStage_entry (ω : Ω) (hr : 0 < T.core.length)
    (hLive : ω ∈ T.epochReached tr gain hGain 0 0) :
    ∀ c ∈ T.core,
      T.entryLower ≤ T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain 0 0 ω) ω ∧
      T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain 0 0 ω) ω ≤ T.entryUpper := by
  let e := T.epochEntry tr gain hGain 0 0 ω
  have hMode : (T.observedState tr gain hGain e ω).1 = .stage 0 0 0 :=
    T.observedState_at_epochEntry tr gain hGain 0 0 ω hLive
  change T.probeEntry (T.observedState tr gain hGain e ω).2.2.1
  cases he : e with
  | zero =>
    rw [he] at hMode
    change T.initialMode = .stage 0 0 0 at hMode
    unfold initialMode at hMode
    split at hMode
    · exact T.afterProbe_firstStage_probeEntry _ hMode
    · simp at hMode
  | succ n =>
    rw [he] at hMode
    have hRank := (T.phaseAPosition_observedMode tr gain hGain hr ω n).2 0 0 hMode
    rw [hMode] at hRank
    have hRank' : T.phaseAPosition (T.observedState tr gain hGain n ω).1 = 0 := by
      exact Nat.lt_one_iff.mp (by
        simpa only [phaseAPosition,Nat.zero_mul,Nat.add_zero] using hRank)
    have hProbe : ∃ m, (T.observedState tr gain hGain n ω).1 = .probe m := by
      generalize h : (T.observedState tr gain hGain n ω).1 = mode at hRank' ⊢
      cases mode <;> simp [phaseAPosition] at hRank' ⊢ <;> omega
    obtain ⟨m,hm⟩ := hProbe
    rw [T.observedState_succ tr gain hGain n ω] at hMode ⊢
    let s := (T.observedState tr gain hGain n ω,(tr.atTime (n+1) ω).2)
    have h : T.advanceMode s.1.1 s.1.2.2.2 (T.stepScore gain s) = .stage 0 0 0 := hMode
    rw [show s.1.1 = .probe m from hm] at h
    by_cases hh : m+1<T.probeActions.length
    · simp [advanceMode,hh] at h
    · change T.probeEntry (T.stepScore gain s)
      exact T.afterProbe_firstStage_probeEntry _ (by simpa only [advanceMode,if_neg hh] using h)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
