module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixStageCleanup
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentDeviations

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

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

theorem launchPullCount_mono (a : A) (ω : LaunchOutcomes Y) :
    Monotone (fun n => B.launchPullCount start st q L a n ω) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [B.launchPullCount_succ start st q L a n ω]
  exact Nat.le_add_right _ _

/-- Instantiate the stage invariants in the actual centered likelihood
history. Every sampled stage coordinate is positive. On the joint good
event the core cleanup begins below the late-scale bound plus the two
global centered deviations. -/
theorem launch_stage_and_cleanupEntry_bounds (u l : ℕ → ℝ) (ε d : ℝ)
    (hr : 0 < st.core.length) (hUnique : st.core.Nodup)
    (hCore : ∀ a ∈ st.core, a ∈ B.support) (hNoncore : ∀ a ∈ st.noncore, a ∈ B.support)
    (hFirst : l 0 = st.entryLower ∧ u 0 = st.entryUpper)
    (hScales : ∀ k<st.stages, 4 ≤ st.target k ∧ st.target k ≤ l k/4 ∧
      st.radius k = st.target k/(16*(st.core.length:ℝ)) ∧ 2*u k ≤ (st.localCap k:ℝ))
    (hNext : ∀ k, l (k+1) ≤ st.target k/2 ∧ 2*st.target k ≤ u (k+1))
    (hStages : 2 ≤ st.stages) (hLarge : st.largeStage 0 = true)
    (hSmall : ∀ k<st.stages, 0 < k → u k ≤ d*L) :
    (∀ (ω : LaunchOutcomes Y) (n k j s : ℕ),
      n < (((T).controller gain hG).stopped tr).time ω →
      ((T).observedState tr gain hG n ω).1 = .stage k j s →
      0 < (T).observedCoordinate tr gain hG ((T).stageAction k j) n ω) ∧
    (∀ ω ∈ B.launchGoodEvent start st q L ε,
      let f := (T).cleanupEntry tr gain hG ω
      f < (((T).controller gain hG).stopped tr).time ω →
      ∀ c ∈ st.core, (T).observedCoordinate tr gain hG c f ω ≤ d*L+2*ε*L) := by
  have hStart (ω : LaunchOutcomes Y) (k : ℕ)
      (hLive : ω ∈ (T).epochReached tr gain hG k 0) :=
    (T).actual_stageStart_interval tr gain hG ω k hr hUnique l u
      (fun hh => by
        rw [hFirst.1,hFirst.2]
        exact (T).actual_firstStage_entry tr gain hG ω hr hh) hScales hNext hLive
  constructor
  · intro ω n k j s hLive hMode
    have hv := (T).phaseAValid_observedMode tr gain hG hr ω n
    rw [hMode] at hv
    have hData := hScales k hv.1
    have hg : 0 < (T).target k := (by norm_num : (0:ℝ)<4).trans_le hData.1
    exact hg.trans
      ((T).observedStage_active_above_target tr gain hG ω n k j s hr hUnique hLive hMode
        (l k) (u k) hData (hStart ω k))
  · intro ω hω f hLive c hc
    obtain ⟨k,hk,hk₀,hReach,hOrder⟩ :=
      (T).cleanupEntry_after_lateStage tr gain hG ω hr hStages hLarge hLive
    let a : B.support := ⟨c,hCore c hc⟩
    let e := (T).epochEntry tr gain hG k 0 ω
    have hCap : f ≤ B.launchCap L := hLive.le.trans ((T).controller_stops_by_cap gain hG tr ω)
    have hUE := abs_le.mp (hω (Sum.inl a) e (hOrder.trans hCap))
    have hUF := abs_le.mp (hω (Sum.inl a) f hCap)
    rw [B.launchCenteredDeviation_inl start st q L hCore hNoncore] at hUE hUF
    have hCount : (B.launchPullCount start st q L a.val e ω:ℝ) ≤
        (B.launchPullCount start st q L a.val f ω:ℝ) :=
      Nat.cast_le.mpr (B.launchPullCount_mono start st q L a.val ω hOrder)
    have h0 := (hStart ω k hReach c hc).2.trans (hSmall k hk hk₀)
    have hEq (n : ℕ) : B.launchCoordinate start st q L a n ω =
        (T).observedCoordinate tr gain hG c n ω :=
      B.launchCoordinate_eq_controller start st q L a n ω
    rw [hEq e] at hUE
    rw [hEq f] at hUF
    linarith only [h0,hUE.1,hUF.2,hCount]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis
