module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageInvariant
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PhaseAScales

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

/-- Every reached stage inherits its stated positive entry interval:
the first from the post-probe check, and each subsequent stage from
the actual good exits of the preceding stage. -/
theorem actual_stageStart_interval (ω : Ω) (k : ℕ)
    (hr : 0 < T.core.length) (hUnique : T.core.Nodup)
    (l u : ℕ → ℝ)
    (hFirst : ω ∈ T.epochReached tr gain hGain 0 0 → ∀ c ∈ T.core,
      l 0 ≤ T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain 0 0 ω) ω ∧
        T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain 0 0 ω) ω ≤ u 0)
    (hScales : ∀ k<T.stages, 4 ≤ T.target k ∧ T.target k ≤ l k/4 ∧
      T.radius k = T.target k/(16*(T.core.length:ℝ)) ∧ 2*u k ≤ (T.localCap k:ℝ))
    (hNext : ∀ k, l (k+1) ≤ T.target k/2 ∧ 2*T.target k ≤ u (k+1))
    (hLive : ω ∈ T.epochReached tr gain hGain k 0) :
    ∀ c ∈ T.core, l k ≤ T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain k 0 ω) ω ∧
      T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain k 0 ω) ω ≤ u k := by
  induction k with
  | zero => exact hFirst hLive
  | succ k ih =>
    have hMode := T.observedState_at_epochEntry tr gain hGain (k+1) 0 ω hLive
    have hv := T.phaseAValid_observedMode tr gain hGain hr ω (T.epochEntry tr gain hGain (k+1) 0 ω)
    rw [hMode] at hv
    have hk := (Nat.lt_succ_self k).trans hv.1
    obtain ⟨hG,hMargin,hRad,hCap⟩ := hScales k hk
    have hr₀ : 0 ≤ T.radius k := by rw [hRad]; positivity
    obtain ⟨hEnd,hPrev⟩ := T.previous_stage_end tr gain hGain ω k hr hr₀ hLive
    have hReach := (hPrev 0 hr).1
    have hStage := T.actual_stage_landing tr gain hGain ω k (l k) (u k) hr hUnique hG hMargin hRad hCap
      hReach (ih hReach) (fun j hj _ => (hPrev j hj).2.1) (fun j hj _ => (hPrev j hj).2.2)
    intro c hc
    have hLand := hStage.2.1 c hc
    rw [hEnd] at hLand
    exact ⟨(hNext k).1.trans hLand.1,hLand.2.trans (hNext k).2⟩

/-- A sample in a live stage is taken with its own coordinate
strictly above the positive target. This includes the first sample
of each actual epoch and does not assume that the global cap is avoided. -/
theorem observedStage_active_above_target (ω : Ω) (n k j s : ℕ)
    (hr : 0 < T.core.length) (hUnique : T.core.Nodup)
    (hLive : n < ((T.controller gain hGain).stopped tr).time ω)
    (hMode : (T.observedState tr gain hGain n ω).1 = .stage k j s)
    (l u : ℝ)
    (hScales : 4 ≤ T.target k ∧ T.target k ≤ l/4 ∧
      T.radius k = T.target k/(16*(T.core.length:ℝ)) ∧ 2*u ≤ (T.localCap k:ℝ))
    (hStart : ω ∈ T.epochReached tr gain hGain k 0 → ∀ c ∈ T.core,
      l ≤ T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain k 0 ω) ω ∧
        T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain k 0 ω) ω ≤ u) :
    T.target k < T.observedCoordinate tr gain hGain (T.stageAction k j) n ω := by
  obtain ⟨he,hInside⟩ := T.observedStage_time_inside_epoch tr gain hGain ω n k j s hr hLive hMode
  have hReach : ω ∈ T.epochReached tr gain hGain k j := by
    change T.epochEntry tr gain hGain k j ω < _
    exact (show T.epochEntry tr gain hGain k j ω ≤ n by omega).trans_lt hLive
  cases s with
  | zero =>
    have h0 : ω ∈ T.epochReached tr gain hGain k 0 := by
      by_cases hj : j=0
      · simpa only [hj] using hReach
      · have hg : 0 ≤ T.target k := by linarith only [hScales.1]
        have hd : 0≤T.radius k := by rw [hScales.2.2.1]; positivity
        exact (T.earlier_epochs_in_stage tr gain hGain ω k j hr hd hReach 0 (Nat.pos_of_ne_zero hj)).1
    have h := (T.epoch_start_margins tr gain hGain ω k j l u hr hUnique hScales.1 hScales.2.1
      hScales.2.2.1 hScales.2.2.2 hReach (hStart h0)).1
    simpa only [← he,Nat.add_zero] using h
  | succ s =>
    have h : T.epochEntry tr gain hGain k j ω+(s+1) < T.epochExit tr gain hGain k j ω := by
      simpa only [he] using hInside
    have hh := (T.inside_epoch_positive_bounds tr gain hGain k j ω s h).2
    change _ < T.observedCoordinate tr gain hGain _ (T.epochEntry tr gain hGain k j ω+(s+1)) ω at hh
    simpa only [he] using hh

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
