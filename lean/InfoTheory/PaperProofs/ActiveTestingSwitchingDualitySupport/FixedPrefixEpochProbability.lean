module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixEpochTime

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan

noncomputable section

universe u

variable {Ω H : Type*} {R Y A : Type u}
    [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace H] [Fintype A] [MeasurableSingletonClass A] [Countable H] [DecidableEq A]
    (T : FixedPrefixPlan H A) (tr : CausalTrace Ω R Y)
    (gain : A → H → Y → ℝ) (hGain : ∀ a j, Measurable (gain a j))

/-- Event that the actual bounded controller reaches this epoch before
it stops. Its intersection with each entry-time slice is predictable. -/
def epochReached (k j : ℕ) : Set Ω :=
  {ω | T.epochEntry tr gain hGain k j ω < ((T.controller gain hGain).stopped tr).time ω}

theorem epochReached_slice (k j n : ℕ) :
    MeasurableSet[tr.historySigma n]
      (T.epochReached tr gain hGain k j ∩ {ω | T.epochEntry tr gain hGain k j ω = n}) := by
  let τ := ((T.controller gain hGain).stopped tr).time
  have hlt : MeasurableSet[tr.historySigma n] {ω | n < τ ω} := by
    simpa only [Set.compl_setOf,not_le] using (tr.measurableSet_time_le_of_slices
      ((T.controller gain hGain).stopped tr).time_slice n).compl
  have hEq : T.epochReached tr gain hGain k j ∩ {ω | T.epochEntry tr gain hGain k j ω = n} =
      {ω | n < τ ω} ∩ {ω | T.epochEntry tr gain hGain k j ω = n} := by
    ext ω
    simp only [epochReached,mem_inter_iff,mem_setOf_eq,τ]
    constructor
    · rintro ⟨h,he⟩
      exact ⟨he ▸ h,he⟩
    · rintro ⟨h,he⟩
      exact ⟨he.symm ▸ h,he⟩
  rw [hEq]
  exact hlt.inter (T.epochEntry_slice tr gain hGain k j n)

/-- A disturbance in a coordinate before the local cap of an actual
epoch obeys the stopped maximal bound. The test uses the observations
on the original trajectory up to exit. No independence of the entry
event and the preceding observations is assumed. -/
theorem epoch_reward_deviation {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Kernel A Y} [IsMarkovKernel P] (seed : Measure R) [IsProbabilityMeasure seed]
    (hLaw : tr.HasCausalLaw μ ((T.controller gain hGain).policy seed) P)
    (a₀ : A) (reference : Ω) (k j : ℕ) (hCap : 0 < T.localCap k)
    (Z : A → Y → ℝ) (hZ : Measurable (Function.uncurry Z)) (t c d : ℝ)
    (ht : 0 < t) (hc : 0 ≤ c)
    (hpos : ∀ a, (∫⁻ y, ENNReal.ofReal (Real.exp (t*Z a y)) ∂P a) ≤ ENNReal.ofReal (Real.exp c))
    (hneg : ∀ a, (∫⁻ y, ENNReal.ofReal (Real.exp (-t*Z a y)) ∂P a) ≤ ENNReal.ofReal (Real.exp c)) :
    let e := T.epochEntry tr gain hGain k j
    let f := T.epochExit tr gain hGain k j
    let p := (T.controller gain hGain).policy seed
    μ (T.epochReached tr gain hGain k j ∩ {ω | ∃ s, e ω+s ≤ f ω ∧
      d < |∑ n ∈ Finset.range s, tr.sampledReward p Z (e ω+n) ω|}) ≤
      ENNReal.ofReal (2*Real.exp (-t*d+c*(T.localCap k:ℝ))) * μ (T.epochReached tr gain hGain k j) := by
  refine (measure_mono ?_).trans (hLaw.stopped_reward_crossing_bound a₀ reference
    (T.epochEntry tr gain hGain k j) (T.epochReached tr gain hGain k j)
    (T.epochReached_slice tr gain hGain k j) Z hZ (T.localCap k) t c d ht hc hpos hneg)
  rintro ω ⟨hω,s,hs,hDev⟩
  exact ⟨hω,s,Nat.le_of_add_le_add_left
    (hs.trans (T.epoch_duration_le_cap tr gain hGain k j ω hCap)),hDev⟩

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
