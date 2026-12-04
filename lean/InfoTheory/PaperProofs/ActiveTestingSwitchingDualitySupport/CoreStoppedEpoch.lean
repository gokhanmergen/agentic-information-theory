module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CoreEpochUniform

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

noncomputable section

universe u v

variable {R Y A : Type u} {Ω : Type*}
    [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]

/-- A tube test of the original causal trajectory, reindexed at a random
entry. The arbitrary reference path supplies a seed to the restarted
action rule. Its choice does not affect any requested action in the test. -/
def coreStoppedTube (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (reference : Ω) (support core : Finset A) (inc : A → A → Y → ℝ)
    (start : (n : ℕ) → CausalHistory R Y n → A → ℝ)
    (σ : Ω → ℕ) (d b : ℝ) : Set Ω :=
  {ω | let n := σ ω
    (restartTrace n).trajectory (tr.trajectory ω) ∈
      (policy.restartAt n (tr.atTime n reference)).tubePathEvent support core
        (policy.next n) inc (start n) d b}

private theorem tape_tubePathEvent_congr {S : Type u} [MeasurableSpace S]
    (p q : CausalPolicy S Y A) (hNext : ∀ k z, p.next k z = q.next k z)
    (support core : Finset A) (activate : S → A) (inc : A → A → Y → ℝ)
    (start : S → A → ℝ) (d b : ℝ) :
    p.tubePathEvent support core activate inc start d b =
      q.tubePathEvent support core activate inc start d b := by
  simp only [CausalPolicy.tubePathEvent,CausalPolicy.tubeEnd,CausalPolicy.tubeReward,
    CausalPolicy.tubeAction,hNext] <;> rfl

private theorem restart_tubePathEvent_eq (policy : CausalPolicy R Y A)
    (n : ℕ) (x y : CausalHistory R Y n) (support core : Finset A)
    (inc : A → A → Y → ℝ) (start : CausalHistory R Y n → A → ℝ) (d b : ℝ) :
    (policy.restartAt n x).tubePathEvent support core (policy.next n) inc start d b =
      (policy.restartAt n y).tubePathEvent support core (policy.next n) inc start d b := by
  apply tape_tubePathEvent_congr
  intro k z
  rfl

private theorem restart_tape_tube_bound (policy : CausalPolicy R Y A)
    (P : Kernel A Y) [IsMarkovKernel P]
    (n : ℕ) (x y : CausalHistory R Y n) (support core : Finset A)
    (inc : A → A → Y → ℝ) (start : CausalHistory R Y n → A → ℝ)
    (hStart : ∀ c, Measurable (fun r => start r c)) (d b c : ℝ)
    (hTube : ∀ τ : (CausalHistory R Y n × (A × ℕ → Y)) → ℕ,
      ((policy.restartAt n x).tapeLaw P).real
        ((policy.restartAt n x).coreEpochTube support core (policy.next n x) inc (start x) τ d b) ≤ c) :
    (policy.restartAt n x).tapeLaw P ((policy.restartAt n x).tapeTrace.trajectory ⁻¹'
      (policy.restartAt n y).tubePathEvent support core (policy.next n) inc start d b) ≤
        ENNReal.ofReal c := by
  rw [restart_tubePathEvent_eq policy n y x]
  let p := policy.restartAt n x
  change (p.tapeLaw P) (p.tapeTrace.trajectory ⁻¹'
    p.tubePathEvent support core (policy.next n) inc start d b) ≤ ENNReal.ofReal c
  apply p.tapePathEvent_le_of_coreEpochTube P x rfl support core (policy.next n)
    (policy.next_measurable n) inc start hStart d b (ENNReal.ofReal c)
  intro τ
  let T := p.coreEpochTube support core (policy.next n x) inc (start x) τ d b
  change p.tapeLaw P T ≤ ENNReal.ofReal c
  letI : IsProbabilityMeasure p.seed := p.seed_probability
  letI : IsProbabilityMeasure (p.tapeLaw P) := inferInstanceAs (IsProbabilityMeasure
    (p.seed.prod (Measure.infinitePi (fun i : A × ℕ => P i.1))))
  have hMass : p.tapeLaw P T ≠ ∞ := measure_ne_top _ _
  have hReal : (p.tapeLaw P).real T ≤ c := hTube τ
  rw [← ofReal_measureReal hMass]
  exact ENNReal.ofReal_le_ofReal hReal

private theorem HasCausalLaw.coreStoppedTube_bound_from_kernel
    {tr : CausalTrace Ω R Y} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {policy : CausalPolicy R Y A} {P : Kernel A Y} [IsMarkovKernel P]
    (h : tr.HasCausalLaw μ policy P) (a₀ : A) (reference : Ω)
    (support core : Finset A) (inc : A → A → Y → ℝ) (hInc : ∀ a c, Measurable (inc a c))
    (start : (n : ℕ) → CausalHistory R Y n → A → ℝ)
    (hStart : ∀ n c, Measurable (fun r => start n r c))
    (σ : Ω → ℕ) (E : Set Ω)
    (hE : ∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | σ ω = n})) (d b c : ℝ)
    (hTube : ∀ ω ∈ E, ∀ τ : (CausalHistory R Y (σ ω) × (A × ℕ → Y)) → ℕ,
      let n := σ ω
      let x := tr.atTime n ω
      let p := policy.restartAt n x
      (p.tapeLaw P).real (p.coreEpochTube support core (policy.next n x) inc (start n x) τ d b) ≤ c) :
    μ (E ∩ tr.coreStoppedTube policy reference support core inc start σ d b) ≤
      ENNReal.ofReal c * μ E := by
  let F (n : ℕ) :=
    (policy.restartAt n (tr.atTime n reference)).tubePathEvent support core (policy.next n) inc (start n) d b
  have hF n : MeasurableSet (F n) :=
    (policy.restartAt n (tr.atTime n reference)).measurableSet_tubePathEvent
      support core (policy.next n) (policy.next_measurable n) inc hInc (start n) (hStart n) d b
  refine h.stopped_tape_event_bound a₀ σ E hE F hF (ENNReal.ofReal c) ?_
  intro ω hω
  exact restart_tape_tube_bound policy P (σ ω) (tr.atTime (σ ω) ω) (tr.atTime (σ ω) reference)
    support core inc (start (σ ω)) (hStart (σ ω)) d b c (hTube ω hω)

/-- The uniform projected floor bounds stopped-epoch failures in the actual
causal law, weighted by the probability of reaching the epoch. -/
theorem core_stopped_tube_probability (P : Kernel A Y) [IsMarkovKernel P]
    (hBE : ShevtsovaBerryEsseen.{u})
    (support core : Finset A) (hCore : core ⊆ support)
    (inc : A → A → Y → ℝ) (hInc : ∀ a c, Measurable (inc a c))
    (hMean : ∀ a ∈ core, ∀ c ∈ core, (∫ y, inc a c y ∂P a) = -(if c=a then 1 else 0))
    (hLp : ∀ a ∈ core, ∀ c ∈ core, MemLp (inc a c) 2 (P a))
    (hThird : ∀ a ∈ core, ∀ c ∈ core, Integrable (fun y => |inc a c y|^3) (P a))
    (hNoise : ∀ a ∈ core, ∃ c ∈ core, c ≠ a ∧ 0 < variance (inc a c) (P a)) :
    ∃ m₀ C₁ C₂ C₃ : ℝ, 32 ≤ m₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 ≤ C₃ ∧
      ∀ {Ω : Type v} {R : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
        {tr : CausalTrace Ω R Y} {μ : Measure Ω} [IsProbabilityMeasure μ]
        {policy : CausalPolicy R Y A},
      tr.HasCausalLaw μ policy P → ∀ (a₀ : A) (reference : Ω),
      ∀ (start : (n : ℕ) → CausalHistory R Y n → A → ℝ),
      (∀ n c, Measurable (fun r => start n r c)) →
      ∀ (σ : Ω → ℕ) (E : Set Ω),
        (∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | σ ω = n})) →
      ∀ m d b : ℝ, m₀ ≤ m → 1 ≤ d+b → d+b ≤ Real.sqrt (m/2) → d+b ≤ m/4 →
      (∀ ω ∈ E, policy.next (σ ω) (tr.atTime (σ ω) ω) ∈ core) →
      (∀ ω ∈ E, ∃ c ∈ core, m ≤ |start (σ ω) (tr.atTime (σ ω) ω) c|) →
        μ (E ∩ tr.coreStoppedTube policy reference support core inc start σ d b) ≤
          ENNReal.ofReal (C₁*(d+b)/Real.sqrt (m/2)+C₂*(m/2)^(-(1/16):ℝ)+C₃/m) * μ E := by
  obtain ⟨m₀,C₁,C₂,C₃,hm₀,hC₁,hC₂,hC₃,hBound⟩ :=
    CausalPolicy.coreEpochTube_uniform hBE P support core hCore inc hInc hMean hLp hThird hNoise
  refine ⟨m₀,C₁,C₂,C₃,hm₀,hC₁,hC₂,hC₃,?_⟩
  intro Ω R _ _ tr μ _ policy h a₀ reference start hStart σ E hE m d b hm hd hSqrt hQuart hAct hBig
  apply h.coreStoppedTube_bound_from_kernel a₀ reference support core inc hInc start hStart σ E hE d b
  intro ω hω τ
  exact hBound (policy.restartAt (σ ω) (tr.atTime (σ ω) ω)) _ (hAct ω hω) _
    τ m d b hm (hBig ω hω) hd hSqrt hQuart

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
