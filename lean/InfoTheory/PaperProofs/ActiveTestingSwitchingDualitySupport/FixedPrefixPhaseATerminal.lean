module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixPhaseAExit
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageInitial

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

/-- If the phase ends below the global cap, a valid final monitor
implies a complete schedule and landings inside the fixed cutoff.
Otherwise the terminal vector is the exit vector of the reached
stage in which a real monitor violation occurred. -/
theorem phaseA_exit_cutoff_or_monitor_bad (ω : Ω) (u l : ℕ → ℝ) (cutoff : ℝ)
    (hr : 0<T.core.length) (hUnique : T.core.Nodup)
    (hLive : ω ∈ T.epochReached tr gain hGain 0 0)
    (hFirst : l 0 = T.entryLower ∧ u 0 = T.entryUpper)
    (hScales : ∀ k<T.stages, 4 ≤ T.target k ∧ T.target k ≤ l k/4 ∧
      T.radius k = T.target k/(16*(T.core.length:ℝ)) ∧ 2*u k ≤ (T.localCap k:ℝ))
    (hNext : ∀ k, l (k+1) ≤ T.target k/2 ∧ 2*T.target k ≤ u (k+1))
    (hCut : u T.stages ≤ cutoff)
    (hCap : T.phaseAExit tr gain hGain ω < T.globalCap) :
    (∀ c ∈ T.core, |T.observedCoordinate tr gain hGain c (T.phaseAExit tr gain hGain ω) ω| ≤ cutoff) ∨
    ∃ k<T.stages, (ω ∈ T.epochReached tr gain hGain k 0) ∧
      T.stageExit tr gain hGain k ω = T.phaseAExit tr gain hGain ω ∧
      ∃ j<T.core.length, (ω ∈ T.epochReached tr gain hGain k j) ∧
        ¬T.epochMonitorGood tr gain hGain ω k j := by
  let f := T.phaseAExit tr gain hGain ω
  obtain ⟨k,hk,hReach,hStageExit,j,hj,hLiveJ,hLast⟩ :=
    T.phaseAExit_eq_last_stage tr gain hGain ω hr hLive hCap
  by_cases hGood : ∀ j<T.core.length, ω ∈ T.epochReached tr gain hGain k j →
    T.epochMonitorGood tr gain hGain ω k j
  · obtain ⟨hG,hMargin,hRadius,hLocal⟩ := hScales k hk
    have hInitial (h : ω ∈ T.epochReached tr gain hGain 0 0) :
        ∀ c ∈ T.core, l 0 ≤ T.observedCoordinate tr gain hGain c
          (T.epochEntry tr gain hGain 0 0 ω) ω ∧
          T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain 0 0 ω) ω ≤ u 0 := by
      rw [hFirst.1,hFirst.2]
      exact T.actual_firstStage_entry tr gain hGain ω hr h
    have hStart := T.actual_stageStart_interval tr gain hGain ω k hr hUnique l u hInitial hScales hNext hReach
    have hLocalCap (j : ℕ) (h : ω ∈ T.epochReached tr gain hGain k j) :
        T.epochExit tr gain hGain k j ω < T.globalCap :=
      (T.epochExit_le_phaseAExit tr gain hGain ω k j hr hLive h hCap).trans_lt hCap
    have hMargins := T.epoch_start_margins tr gain hGain ω k j (l k) (u k) hr hUnique
      hG hMargin hRadius hLocal hLiveJ hStart
    have hLand := T.actual_epoch_landing_interval tr gain hGain k j ω hLiveJ (hLocalCap j hLiveJ)
      (T.stageAction_mem_core k j hr) hMargins.1 hMargins.2 (hGood j hj hLiveJ)
    let e := T.epochEntry tr gain hGain k j ω
    let g := T.epochExit tr gain hGain k j ω
    have hFinalGood (c : A) (hc : c ∈ T.core) :
        |T.observedCoordinate tr gain hGain c g ω - T.observedCoordinate tr gain hGain c e ω +
          (if c=T.stageAction k j then ((g-e:ℕ):ℝ) else 0)| ≤ T.radius k := by
      have hE : e+(g-e)=g := Nat.add_sub_of_le (T.epochEntry_lt_exit tr gain hGain k j ω hLiveJ).le
      have h := hGood j hj hLiveJ (g-e) hE.le c hc
      change |T.observedCoordinate tr gain hGain c (e+(g-e)) ω -
        T.observedCoordinate tr gain hGain c e ω+
        (if c=T.stageAction k j then ((g-e:ℕ):ℝ) else 0)| ≤ _ at h
      rwa [hE] at h
    have hMode := T.observedMode_at_good_epochExit tr gain hGain ω k j hLiveJ hLand.2.1 hFinalGood
    have hNot := T.mode_not_stage_at_phaseAExit tr gain hGain ω hCap
    have hJ : ¬ j+1<T.core.length := by
      intro h
      exact hNot ⟨k,j+1,0,by simpa only [if_pos h,hLast] using hMode⟩
    have hK : ¬ k+1<T.stages := by
      intro h
      exact hNot ⟨k+1,0,0,by simpa only [if_neg hJ,if_pos h,hLast] using hMode⟩
    have hJE : T.core.length-1=j := by omega
    have hKE : k+1=T.stages := by omega
    have hAll := T.actual_stage_landing tr gain hGain ω k (l k) (u k) hr hUnique hG hMargin
      hRadius hLocal hReach hStart (fun j _ h => hLocalCap j h) hGood
    left
    intro c hc
    have h := hAll.2.1 c hc
    rw [hJE,hLast] at h
    rw [abs_of_nonneg ((by linarith only [hG] : 0≤T.target k/2).trans h.1)]
    exact h.2.trans ((hNext k).2.trans (hKE ▸ hCut))
  · right
    push Not at hGood
    exact ⟨k,hk,hReach,hStageExit,hGood⟩

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
