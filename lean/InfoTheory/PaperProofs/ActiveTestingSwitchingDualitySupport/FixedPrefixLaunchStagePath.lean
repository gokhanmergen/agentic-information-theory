module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageLargeAbort
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentTerminalBudget

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
    {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

variable (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

local notation "T" => B.fixedPrefixLaunch start st q L
local notation "tr" => launchTrace (Y := Y)
local notation "gain" => B.deploymentGain
local notation "hG" => B.deploymentGain_measurable

theorem epochMonitorGood_of_not_stageBad (ω : LaunchOutcomes Y) (k j : ℕ) (hj : j < st.core.length)
    (hLive : ω ∈ (T).epochReached tr gain hG k j) (hNot : ω ∉ B.launchStageBad start st q L k) :
    (T).epochMonitorGood tr gain hG ω k j := by
  intro s hs c hc
  apply le_of_not_gt
  intro hBad
  exact hNot ⟨j,hj,hLive,c,hc,s,hs,hBad⟩

/-- The realized stage conditions needed for reliable completion hold
on the simultaneous good event outside the first-stage monitor event. -/
theorem launch_stage_route_conditions (u l : ℕ → ℝ) (ε d : ℝ) (ω : LaunchOutcomes Y)
    (hr : 0 < st.core.length) (hUnique : st.core.Nodup)
    (hCore : ∀ a ∈ st.core, a ∈ B.support) (hNoncore : ∀ a ∈ st.noncore, a ∈ B.support)
    (hFirst : l 0 = st.entryLower ∧ u 0 = st.entryUpper)
    (hScales : ∀ k<st.stages, 4 ≤ st.target k ∧ st.target k ≤ l k/4 ∧
      st.radius k = st.target k/(16*(st.core.length:ℝ)) ∧ 2*u k ≤ (st.localCap k:ℝ))
    (hNext : ∀ k, l (k+1) ≤ st.target k/2 ∧ 2*st.target k ≤ u (k+1))
    (hStages : 2 ≤ st.stages) (hLarge : st.largeStage 0 = true)
    (hSmall : ∀ k<st.stages, 0 < k → u k ≤ d*L)
    (hOther : ∀ k<st.stages, st.largeStage k = true → k=0)
    (hProbe : ∀ a : B.support, a.val ∈ st.core →
      st.entryLower ≤ B.launchCoordinate start st q L a (B.launchProbeActions q L).length ω ∧
      B.launchCoordinate start st q L a (B.launchProbeActions q L).length ω ≤ st.entryUpper)
    (hGood : ω ∈ B.launchGoodEvent start st q L ε) (hFail : ω ∉ B.launchStageBad start st q L 0) :
    let σ := (((T).controller gain hG).stopped tr).time
    let S := B.launchReplay start st q L
    (st.stages ≠ 0 → (T).probeEntry ((S (B.launchProbeActions q L).length ω).2.2.1)) ∧
    (∀ t < σ ω, ∀ k j n, (S t ω).1 = .stage k j n → st.largeStage k = true →
      ¬ (T).stageDeviation k j (n+1) (S t ω).2.2.2 (S (t+1) ω).2.2.1 ∧
        ((T).coordinate (S (t+1) ω).2.2.1 ((T).stageAction k j) ≤ st.target k ∨
          n+1<st.localCap k)) ∧
    (∀ t < σ ω, ∀ k j n, (S t ω).1 = .stage k j n →
      ∀ a : B.support, B.launchAction start st q L t ω = a.val →
        0 < B.launchCoordinate start st q L a t ω) ∧
    (B.launchCleanupEntry start st q L ω < σ ω → ∀ a : B.support, a.val ∈ st.core →
      B.launchCoordinate start st q L a (B.launchCleanupEntry start st q L ω) ω ≤
        d*L+2*(ε*L)) := by
  dsimp only
  have hBounds := B.launch_stage_and_cleanupEntry_bounds start st q L u l ε d hr hUnique hCore hNoncore
    hFirst hScales hNext hStages hLarge hSmall
  refine ⟨?_,?_,?_,?_⟩
  · intro _ a ha
    let a' : B.support := ⟨a,hCore a ha⟩
    have h := hProbe a' ha
    rw [B.launchCoordinate_eq_controller start st q L] at h
    exact h
  · intro t ht k j n hm hl
    change ((T).observedState tr gain hG t ω).1 = _ at hm
    have hv := (T).phaseAValid_observedMode tr gain hG hr ω t
    rw [hm] at hv
    have hK := hOther k hv.1 hl
    subst k
    have hInit (hReach : ω ∈ (T).epochReached tr gain hG 0 0) :
        ∀ c ∈ st.core, l 0 ≤ (T).observedCoordinate tr gain hG c ((T).epochEntry tr gain hG 0 0 ω) ω ∧
          (T).observedCoordinate tr gain hG c ((T).epochEntry tr gain hG 0 0 ω) ω ≤ u 0 := by
      rw [hFirst.1,hFirst.2]
      exact (T).actual_firstStage_entry tr gain hG ω hr hReach
    exact (T).stage_monitor_and_localCap_of_good tr gain hG ω t 0 j n hr hUnique ht hm (l 0) (u 0)
      (hScales 0 hv.1) hInit (fun hReach => B.epochMonitorGood_of_not_stageBad start st q L ω 0 j hv.2 hReach hFail)
  · intro t ht k j n hm a ha
    change (T).phaseAction ((T).observedState tr gain hG t ω).1=a.val at ha
    change ((T).observedState tr gain hG t ω).1 = _ at hm
    rw [hm] at ha
    have ha' : (T).stageAction k j = a.val := ha
    rw [B.launchCoordinate_eq_controller start st q L]
    change 0 < (T).observedCoordinate tr gain hG a.val t ω
    rw [← ha']
    exact hBounds.1 ω t k j n ht hm
  · intro hh a ha
    rw [B.launchCoordinate_eq_controller start st q L]
    have h := hBounds.2 ω hGood hh a.val ha
    change (T).observedCoordinate tr gain hG a.val (B.launchCleanupEntry start st q L ω) ω ≤ _ at h
    change (T).observedCoordinate tr gain hG a.val (B.launchCleanupEntry start st q L ω) ω ≤ _
    simpa only [mul_assoc] using h

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis
