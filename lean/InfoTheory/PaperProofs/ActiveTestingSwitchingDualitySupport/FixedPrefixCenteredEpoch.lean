module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixEpochProbability

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {Ω H : Type*} {R Y A : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace H] [Fintype A] [DecidableEq A] [MeasurableSingletonClass A] [Countable H]
    (T : FixedPrefixPlan H A) (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))
    (seed : Measure R) [IsProbabilityMeasure seed]

def observedCoordinate (c : A) (n : ℕ) (ω : Ω) : ℝ :=
  T.coordinate (T.observedState tr gain hGain n ω).2.2.1 c

theorem observedCoordinate_add_reward (inc : A → A → Y → ℝ)
    (hAffine : ∀ score a y c, T.coordinate (fun j => score j+gain a j y) c =
      T.coordinate score c+inc a c y)
    (c : A) (n : ℕ) (ω : Ω) :
    T.observedCoordinate tr gain hGain c (n+1) ω =
      T.observedCoordinate tr gain hGain c n ω+
        tr.sampledReward ((T.controller gain hGain).policy seed) (fun a => inc a c) n ω := by
  unfold observedCoordinate
  rw [T.observedState_succ tr gain hGain n ω]
  simp only [update,stepScore,CausalTrace.sampledReward,tr.coherent]
  exact hAffine _ _ _ _

/-- From epoch entry through the final observation, the actual change
in a coordinate equals the sum of its centered increments plus the
canonical drift on its scheduled action. -/
theorem epoch_centered_coordinate (k j : ℕ) (ω : Ω) (c : A) (s : ℕ)
    (hs : T.epochEntry tr gain hGain k j ω+s ≤ T.epochExit tr gain hGain k j ω)
    (inc : A → A → Y → ℝ)
    (hAffine : ∀ score a y c, T.coordinate (fun j => score j+gain a j y) c =
      T.coordinate score c+inc a c y)
    (mean : A → ℝ) (hMean : mean (T.stageAction k j) = -(if c = T.stageAction k j then 1 else 0)) :
    let e := T.epochEntry tr gain hGain k j ω
    let p := (T.controller gain hGain).policy seed
    T.observedCoordinate tr gain hGain c (e+s) ω - T.observedCoordinate tr gain hGain c e ω +
      (if c = T.stageAction k j then (s:ℝ) else 0) =
      ∑ n ∈ Finset.range s, tr.sampledReward p (fun a y => inc a c y-mean a) (e+n) ω := by
  dsimp only
  let e := T.epochEntry tr gain hGain k j ω
  let out := T.epochExit tr gain hGain k j ω
  let p := (T.controller gain hGain).policy seed
  let θ (n : ℕ) := T.observedCoordinate tr gain hGain c n ω
  change θ (e+s)-θ e + (if c = T.stageAction k j then (s:ℝ) else 0) =
    ∑ n ∈ Finset.range s, tr.sampledReward p (fun a y => inc a c y-mean a) (e+n) ω
  induction s with
  | zero => simp
  | succ s ih =>
    have hLt : e+s < out := (Nat.lt_succ_self _).trans_le hs
    have hA := T.action_between_epochEntry_and_exit tr gain hGain seed k j ω (Nat.le_add_right _ _) hLt
    have hInc : tr.sampledReward p (fun a y => inc a c y-mean a) (e+s) ω =
        tr.sampledReward p (fun a => inc a c) (e+s) ω - mean (T.stageAction k j) := by
      simp only [CausalTrace.sampledReward,tr.coherent]
      have he : p.next (e+s) (tr.atTime (e+s) ω) = T.stageAction k j := hA
      rw [he]
    have hStep : θ (e+s+1) = θ (e+s)+tr.sampledReward p (fun a => inc a c) (e+s) ω :=
      T.observedCoordinate_add_reward tr gain hGain seed inc hAffine c (e+s) ω
    rw [Finset.sum_range_succ,hInc,hMean,← ih hLt.le]
    change θ (e+s+1)-θ e + (if c = T.stageAction k j then ((s+1:ℕ):ℝ) else 0) = _
    rw [hStep,Nat.cast_succ]
    split <;> ring

/-- Transfer the maximal inequality to the centered coordinate
displacement of the actual Phase A epoch. -/
theorem epoch_coordinate_deviation {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Kernel A Y} [IsMarkovKernel P]
    (hLaw : tr.HasCausalLaw μ ((T.controller gain hGain).policy seed) P)
    (a₀ : A) (reference : Ω) (k j : ℕ) (hCap : 0 < T.localCap k)
    (c : A) (inc : A → A → Y → ℝ)
    (hAffine : ∀ score a y c, T.coordinate (fun j => score j+gain a j y) c =
      T.coordinate score c+inc a c y)
    (mean : A → ℝ) (hMean : mean (T.stageAction k j) = -(if c = T.stageAction k j then 1 else 0))
    (hZ : Measurable (Function.uncurry (fun a y => inc a c y-mean a))) (t q d : ℝ)
    (ht : 0 < t) (hq : 0 ≤ q)
    (hpos : ∀ a, (∫⁻ y, ENNReal.ofReal (Real.exp (t*(inc a c y-mean a))) ∂P a) ≤
      ENNReal.ofReal (Real.exp q))
    (hneg : ∀ a, (∫⁻ y, ENNReal.ofReal (Real.exp (-t*(inc a c y-mean a))) ∂P a) ≤
      ENNReal.ofReal (Real.exp q)) :
    let e := T.epochEntry tr gain hGain k j
    let f := T.epochExit tr gain hGain k j
    let θ := T.observedCoordinate tr gain hGain c
    μ (T.epochReached tr gain hGain k j ∩ {ω | ∃ s, e ω+s ≤ f ω ∧
      d < |θ (e ω+s) ω-θ (e ω) ω+(if c = T.stageAction k j then (s:ℝ) else 0)|}) ≤
      ENNReal.ofReal (2*Real.exp (-t*d+q*(T.localCap k:ℝ))) * μ (T.epochReached tr gain hGain k j) := by
  refine (measure_mono ?_).trans (T.epoch_reward_deviation tr gain hGain seed hLaw a₀ reference
    k j hCap (fun a y => inc a c y-mean a) hZ t q d ht hq hpos hneg)
  rintro ω ⟨hω,s,hs,hDev⟩
  refine ⟨hω,s,hs,?_⟩
  rwa [← T.epoch_centered_coordinate tr gain hGain seed k j ω c s hs inc hAffine mean hMean]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
