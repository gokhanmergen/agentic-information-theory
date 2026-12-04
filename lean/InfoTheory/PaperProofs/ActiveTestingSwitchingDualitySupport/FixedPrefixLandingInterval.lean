module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixEpochLanding

@[expose] public section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {Ω H : Type*} {R Y A : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace H] [Fintype A] [MeasurableSingletonClass A] [Countable H] [DecidableEq A]
    (T : FixedPrefixPlan H A) (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))

/-- On an uninterrupted actual epoch with a good monitor, the crossing
lands within the claimed margin, and all inactive coordinates move
by at most the monitor radius. -/
theorem actual_epoch_landing_interval (k j : ℕ) (ω : Ω)
    (hLive : ω ∈ T.epochReached tr gain hGain k j)
    (hCap : T.epochExit tr gain hGain k j ω < T.globalCap)
    (hAct : T.stageAction k j ∈ T.core)
    (hStart : T.target k < T.observedCoordinate tr gain hGain (T.stageAction k j)
      (T.epochEntry tr gain hGain k j ω) ω)
    (hCapEnough : T.observedCoordinate tr gain hGain (T.stageAction k j)
      (T.epochEntry tr gain hGain k j ω) ω + T.radius k - (T.localCap k:ℝ) ≤ T.target k)
    (hGood : ∀ (s : ℕ), T.epochEntry tr gain hGain k j ω+s ≤ T.epochExit tr gain hGain k j ω →
      ∀ c ∈ T.core,
      |T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain k j ω+s) ω -
        T.observedCoordinate tr gain hGain c (T.epochEntry tr gain hGain k j ω) ω +
        (if c = T.stageAction k j then (s:ℝ) else 0)| ≤ T.radius k) :
    let e := T.epochEntry tr gain hGain k j ω
    let f := T.epochExit tr gain hGain k j ω
    let θ (c : A) (n : ℕ) := T.observedCoordinate tr gain hGain c n ω
    T.target k-1-2*T.radius k < θ (T.stageAction k j) f ∧
      θ (T.stageAction k j) f ≤ T.target k ∧
      ∀ c ∈ T.core, c ≠ T.stageAction k j → |θ c f-θ c e| ≤ T.radius k := by
  dsimp only
  let e := T.epochEntry tr gain hGain k j ω
  let f := T.epochExit tr gain hGain k j ω
  let a := T.stageAction k j
  let θ (c : A) (n : ℕ) := T.observedCoordinate tr gain hGain c n ω
  have he : e < f := T.epochEntry_lt_exit tr gain hGain k j ω hLive
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt he).ne'
  have hf : f = e+(s+1) := by omega
  have hBefore : e+s < f := by omega
  have hEq : e+(f-e) = f := Nat.add_sub_of_le he.le
  have hGoodExit (c : A) (hc : c ∈ T.core) :
      |θ c f-θ c e+(if c=a then ((f-e:ℕ):ℝ) else 0)| ≤ T.radius k := by
    have hh := hGood (f-e) hEq.le c hc
    change |θ c (e+(f-e))-θ c e+(if c=a then ((f-e:ℕ):ℝ) else 0)| ≤ T.radius k at hh
    rwa [hEq] at hh
  have hLand : θ a f ≤ T.target k :=
    T.epoch_exit_crosses_on_monitor_good tr gain hGain k j ω hLive hCap hAct hCapEnough hGoodExit
  have hPre : T.target k < θ a (e+s) := by
    cases s with
    | zero =>
      change T.target k < θ a e at hStart
      simpa only [Nat.add_zero] using hStart
    | succ t =>
      exact (T.inside_epoch_positive_bounds tr gain hGain k j ω t hBefore).2
  have hPrevDev := (abs_le.mp (hGood s hBefore.le a hAct)).2
  have hExitDev := (abs_le.mp (hGoodExit a hAct)).1
  change θ a (e+s)-θ a e + (if a=a then (s:ℝ) else 0) ≤ T.radius k at hPrevDev
  change -T.radius k ≤ θ a f-θ a e + (if a=a then ((f-e:ℕ):ℝ) else 0) at hExitDev
  simp at hPrevDev
  simp [hs,Nat.cast_succ] at hExitDev
  change T.target k-1-2*T.radius k < θ a f ∧ θ a f ≤ T.target k ∧
    ∀ c ∈ T.core, c ≠ a → |θ c f-θ c e| ≤ T.radius k
  refine ⟨by linarith only [hPre,hPrevDev,hExitDev],hLand,?_⟩
  intro c hc hna
  simpa only [if_neg hna,add_zero] using hGoodExit c hc

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
