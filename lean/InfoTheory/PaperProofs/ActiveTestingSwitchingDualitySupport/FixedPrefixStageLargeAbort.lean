module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixLaunchStageBounds
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageAbortBound

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {Ω H : Type*} {A R Y : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace H]
    [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [DecidableEq A] [Countable H]
    (T : FixedPrefixPlan H A) (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))

/-- On a good live epoch each actual observation passes the deviation
check, and the last allowed local sample crosses if the epoch is still
running. The bound holds through a possible global cap hit. -/
theorem stage_monitor_and_localCap_of_good (ω : Ω) (n k j s : ℕ)
    (hr : 0 < T.core.length) (hUnique : T.core.Nodup)
    (hLive : n < ((T.controller gain hGain).stopped tr).time ω)
    (hMode : (T.observedState tr gain hGain n ω).1 = .stage k j s)
    (l u : ℝ)
    (hScales : 4 ≤ T.target k ∧ T.target k ≤ l/4 ∧
      T.radius k = T.target k/(16*(T.core.length:ℝ)) ∧ 2*u ≤ (T.localCap k:ℝ))
    (hFirst : ω ∈ T.epochReached tr gain hGain k 0 → ∀ c ∈ T.core,
      l ≤ T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain k 0 ω) ω ∧
        T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain k 0 ω) ω ≤ u)
    (hMonitor : ω ∈ T.epochReached tr gain hGain k j → T.epochMonitorGood tr gain hGain ω k j) :
    let st := T.observedState tr gain hGain n ω
    let st' := T.observedState tr gain hGain (n+1) ω
    ¬ T.stageDeviation k j (s+1) st.2.2.2 st'.2.2.1 ∧
      (T.coordinate st'.2.2.1 (T.stageAction k j) ≤ T.target k ∨ s+1<T.localCap k) := by
  obtain ⟨he,hInside⟩ := T.observedStage_time_inside_epoch tr gain hGain ω n k j s hr hLive hMode
  let e := T.epochEntry tr gain hGain k j ω
  let f := T.epochExit tr gain hGain k j ω
  have hE : e+s=n := he
  have hReach : ω ∈ T.epochReached tr gain hGain k j :=
    (show e ≤ n by omega).trans_lt hLive
  have hRad : 0≤T.radius k := by
    have hg : 0≤T.target k := by linarith only [hScales.1]
    rw [hScales.2.2.1]
    positivity
  have h₀ : ω ∈ T.epochReached tr gain hGain k 0 := by
    by_cases hj : j=0
    · simpa only [hj] using hReach
    · exact (T.earlier_epochs_in_stage tr gain hGain ω k j hr hRad hReach 0 (Nat.pos_of_ne_zero hj)).1
  have hEntry := (T.epoch_start_margins tr gain hGain ω k j l u hr hUnique hScales.1
    hScales.2.1 hScales.2.2.1 hScales.2.2.2 hReach (hFirst h₀)).2
  have hScore := (T.observedState_inside_epoch tr gain hGain k j ω s
    (by simpa only [he] using hInside)).2
  change (T.observedState tr gain hGain (e+s) ω).2.2.2 =
    T.coordinate (T.observedState tr gain hGain e ω).2.2.1 at hScore
  rw [hE] at hScore
  have hLimit : e+(s+1)≤f := by change n<f at hInside; omega
  have hAt (c : A) (hc : c ∈ T.core) :=
    hMonitor hReach (s+1) hLimit c hc
  have hAt' (c : A) (hc : c ∈ T.core) :
      |T.observedCoordinate tr gain hGain c (n+1) ω-T.observedCoordinate tr gain hGain c e ω+
        (if c=T.stageAction k j then ((s+1:ℕ):ℝ) else 0)| ≤ T.radius k := by
    have h := hAt c hc
    change |T.observedCoordinate tr gain hGain c (e+(s+1)) ω-
      T.observedCoordinate tr gain hGain c e ω+
      (if c=T.stageAction k j then ((s+1:ℕ):ℝ) else 0)| ≤ _ at h
    rwa [← Nat.add_assoc,hE] at h
  dsimp only
  refine ⟨?_,?_⟩
  · rintro ⟨c,hc,hBad⟩
    rw [hScore] at hBad
    exact (hAt' c hc).not_gt hBad
  · let a := T.stageAction k j
    by_cases hCross : T.observedCoordinate tr gain hGain a (n+1) ω ≤ T.target k
    · exact Or.inl hCross
    · refine Or.inr ?_
      have hBound := (abs_le.mp (hAt' a (T.stageAction_mem_core k j hr))).2
      change T.observedCoordinate tr gain hGain a (n+1) ω-
        T.observedCoordinate tr gain hGain a e ω+
        (if a=a then ((s+1:ℕ):ℝ) else 0) ≤ _ at hBound
      rw [if_pos rfl] at hBound
      change T.observedCoordinate tr gain hGain a e ω+T.radius k-(T.localCap k:ℝ) ≤ T.target k at hEntry
      exact_mod_cast (show ((s+1:ℕ):ℝ)<(T.localCap k:ℝ) by
        linarith only [lt_of_not_ge hCross,hBound,hEntry])

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
