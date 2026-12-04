module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupDrift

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

/-- The cleanup clock event on which the entry coordinates are all
at most the chosen level. -/
def cleanupEntryBelow (b : ℝ) : Set Ω :=
  {ω | T.cleanupEntry tr gain hGain ω < ((T.controller gain hGain).stopped tr).time ω ∧
    ∀ c ∈ T.core, T.observedCoordinate tr gain hGain c (T.cleanupEntry tr gain hGain ω) ω ≤ b}

theorem cleanupEntryBelow_slice (b : ℝ) (n : ℕ) :
    MeasurableSet[tr.historySigma n]
      (T.cleanupEntryBelow tr gain hGain b ∩ {ω | T.cleanupEntry tr gain hGain ω = n}) := by
  have hLive : MeasurableSet[tr.historySigma n] {ω | n < ((T.controller gain hGain).stopped tr).time ω} := by
    simpa only [Set.compl_setOf,not_le] using (tr.measurableSet_time_le_of_slices
      ((T.controller gain hGain).stopped tr).time_slice n).compl
  let G (c : T.core.toFinset) := {ω | T.observedCoordinate tr gain hGain c.val n ω ≤ b}
  have hG (c : T.core.toFinset) : MeasurableSet[tr.historySigma n] (G c) := by
    have hc : @Measurable Ω ℝ (tr.historySigma n) _
        (T.observedCoordinate tr gain hGain c.val n) :=
      ((T.coordinate_measurable c.val).comp
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp
          ((T.controller gain hGain).measurable_replay n))).comp (comap_measurable (tr.atTime n))
    exact measurableSet_le hc measurable_const
  have he : T.cleanupEntryBelow tr gain hGain b ∩ {ω | T.cleanupEntry tr gain hGain ω = n} =
      ({ω | n < ((T.controller gain hGain).stopped tr).time ω} ∩ ⋂ c : T.core.toFinset,G c) ∩
        {ω | T.cleanupEntry tr gain hGain ω = n} := by
    ext ω
    simp only [cleanupEntryBelow,G,mem_inter_iff,mem_iInter,mem_setOf_eq,Subtype.forall,List.mem_toFinset]
    constructor
    · rintro ⟨⟨hLive,hBound⟩,he⟩
      exact ⟨⟨he ▸ hLive,he ▸ hBound⟩,he⟩
    · rintro ⟨⟨hLive,hBound⟩,he⟩
      exact ⟨⟨he.symm ▸ hLive,he.symm ▸ hBound⟩,he⟩
  rw [he]
  exact (hLive.inter (@MeasurableSet.iInter Ω _ (tr.historySigma n) _ _ hG)).inter
    (T.cleanupEntry_slice tr gain hGain n)

/-- The core cleanup survival probability at positive complete sweeps,
with an entry-dependent cutoff and a uniform exponential tail. -/
theorem cleanup_survival_tail {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Kernel A Y} [IsMarkovKernel P] (seed : Measure R) [IsProbabilityMeasure seed]
    (hLaw : tr.HasCausalLaw μ ((T.controller gain hGain).policy seed) P)
    (a₀ : A) (reference : Ω) (n : ℕ) (hn : 0 < n)
    (hCore : 0 < T.core.length) (hUnique : T.core.Nodup)
    (inc : A → A → Y → ℝ)
    (hAffine : ∀ score a y c, T.coordinate (fun j => score j+gain a j y) c =
      T.coordinate score c+inc a c y)
    (mean : A → A → ℝ) (hMean : ∀ a ∈ T.core, ∀ c ∈ T.core,
      mean a c = -(if a=c then 1 else 0))
    (hMeas : ∀ c ∈ T.core, Measurable (Function.uncurry (fun a y => inc a c y-mean a c)))
    (t K : ℝ) (ht : 0 < t) (hK : 0 ≤ K)
    (hpos : ∀ c ∈ T.core, ∀ a, (∫⁻ y, ENNReal.ofReal (Real.exp (t*(inc a c y-mean a c))) ∂P a) ≤
      ENNReal.ofReal (Real.exp (K*t^2)))
    (hneg : ∀ c ∈ T.core, ∀ a, (∫⁻ y, ENNReal.ofReal (Real.exp (-t*(inc a c y-mean a c))) ∂P a) ≤
      ENNReal.ofReal (Real.exp (K*t^2))) :
    let E := T.cleanupEntryBelow tr gain hGain ((n:ℝ)/2)
    μ (E ∩ {ω | T.cleanupEntry tr gain hGain ω+T.core.length*n < T.cleanupExit tr gain hGain ω}) ≤
      ENNReal.ofReal (2*(T.core.toFinset.card:ℝ)*Real.exp
        (-t*((n:ℝ)/2)+(K*t^2)*(T.core.length:ℝ)*n)) * μ E := by
  dsimp only
  let E := T.cleanupEntryBelow tr gain hGain ((n:ℝ)/2)
  let N := T.core.length*n
  let p := (T.controller gain hGain).policy seed
  let F (c : T.core.toFinset) := E ∩ {ω | ∃ s ≤ N, (n:ℝ)/2 <
    |∑ j ∈ Finset.range s, tr.sampledReward p (fun a y => inc a c.val y-mean a c.val)
      (T.cleanupEntry tr gain hGain ω+j) ω|}
  have hsub : E ∩ {ω | T.cleanupEntry tr gain hGain ω+T.core.length*n <
      T.cleanupExit tr gain hGain ω} ⊆ ⋃ c : T.core.toFinset,F c := by
    rintro ω ⟨hE,hAbove⟩
    have hStart : ∀ c ∈ T.core,
        T.observedCoordinate tr gain hGain c (T.cleanupEntry tr gain hGain ω) ω ≤ (n:ℝ)/2 := hE.2
    obtain ⟨c,hc,hDev⟩ := T.cleanup_survival_requires_deviation tr gain hGain seed ω n hn hCore
      hUnique hAbove hStart inc hAffine mean hMean
    exact mem_iUnion.mpr ⟨⟨c,List.mem_toFinset.mpr hc⟩,hE,N,le_rfl,hDev.trans_le (le_abs_self _)⟩
  let B := ENNReal.ofReal (2*Real.exp (-t*((n:ℝ)/2)+(K*t^2)*(N:ℝ))) * μ E
  have hF (c : T.core.toFinset) : μ (F c) ≤ B := by
    have hc := List.mem_toFinset.mp c.property
    exact hLaw.stopped_reward_crossing_bound a₀ reference (T.cleanupEntry tr gain hGain) E
      (T.cleanupEntryBelow_slice tr gain hGain ((n:ℝ)/2)) (fun a y => inc a c.val y-mean a c.val)
      (hMeas c hc) N t (K*t^2) ((n:ℝ)/2) ht (by positivity) (hpos c hc) (hneg c hc)
  calc
    _ ≤ μ (⋃ c : T.core.toFinset,F c) := measure_mono hsub
    _ ≤ ∑' c : T.core.toFinset, μ (F c) := measure_iUnion_le F
    _ ≤ ∑' _c : T.core.toFinset, B := ENNReal.tsum_le_tsum hF
    _ = _ := by
      simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      dsimp only [B,N]
      push_cast
      rw [← mul_assoc,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      congr 2 <;> ring

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedPrefixPlan
