module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConverseCorePotential
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConverseFloorArithmetic

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

noncomputable section

universe u v

variable {Ω : Type*} {R Y A : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace Y] [MeasurableSpace A] [Fintype A] [DecidableEq A]
    [MeasurableSingletonClass A]

variable (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)

/-- The failure event for the next guarded core epoch of an actual
stopped policy. The event (G) encodes the external-action budget. -/
def coreEpochDrop (core : Finset A) (hCore : core.Nonempty) (inc : A → A → Y → ℝ)
    (initial : A → ℝ) (τ : Ω → ℕ) (e : ℕ) (m d : ℝ) (G : Set Ω) : Set Ω :=
  (G ∩ tr.coreEpochEntry policy core inc initial τ e m) ∩
    {ω | tr.corePotential policy core hCore inc initial
      (VirtualEpochs.clock core (tr.sampleAction policy) τ (e+1) ω) ω ≤ d}

theorem measurable_clock (core : Finset A) (τ : Ω → ℕ)
    (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n}) (e : ℕ) :
    Measurable (VirtualEpochs.clock core (tr.sampleAction policy) τ e) := by
  apply measurable_to_countable'
  intro n
  exact tr.historySigma_le n _ (VirtualEpochs.clock_adapted tr core (tr.sampleAction policy) τ
    (fun k a => ((policy.next_measurable k).comp (comap_measurable (tr.atTime k)))
      (measurableSet_singleton a)) hτ e n)

theorem measurableSet_coreEpochEntry (core : Finset A) (inc : A → A → Y → ℝ)
    (hInc : ∀ a c, Measurable (inc a c)) (initial : A → ℝ) (τ : Ω → ℕ)
    (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n}) (e : ℕ) (m : ℝ) :
    MeasurableSet (tr.coreEpochEntry policy core inc initial τ e m) := by
  have hE (n : ℕ) := tr.historySigma_le n _ (tr.coreEpochEntry_history_slice policy core inc hInc initial τ hτ e m n)
  have he : tr.coreEpochEntry policy core inc initial τ e m =
      ⋃ n, tr.coreEpochEntry policy core inc initial τ e m ∩
        {ω | VirtualEpochs.clock core (tr.sampleAction policy) τ e ω = n} := by
    ext ω
    simp
  rw [he]
  exact MeasurableSet.iUnion hE

theorem measurableSet_coreEpochDrop (core : Finset A) (hCore : core.Nonempty) (inc : A → A → Y → ℝ)
    (hInc : ∀ a c, Measurable (inc a c)) (initial : A → ℝ) (τ : Ω → ℕ)
    (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n}) (e : ℕ) (m d : ℝ)
    (G : Set Ω) (hG : MeasurableSet G) :
    MeasurableSet (tr.coreEpochDrop policy core hCore inc initial τ e m d G) :=
  (hG.inter (tr.measurableSet_coreEpochEntry policy core inc hInc initial τ hτ e m)).inter
    (tr.measurableSet_corePotential_le policy core hCore inc hInc initial _
      (tr.measurable_clock policy core τ hτ (e+1)) d)

/-- Under the actual causal law the failure mass at every live core
epoch satisfies the same uniform two-dimensional estimate. -/
theorem core_epoch_drop_uniform (P : Kernel A Y) [IsMarkovKernel P]
    (hBE : ShevtsovaBerryEsseen.{u})
    (support core : Finset A) (hCore : core ⊆ support) (hNonempty : core.Nonempty)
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
      ∀ (initial : A → ℝ) (τ : Ω → ℕ),
        (∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n}) →
      ∀ e : ℕ, ∀ m d b : ℝ, m₀ ≤ m → 1 ≤ d+b → d+b ≤ Real.sqrt (m/2) → d+b ≤ m/4 →
      ∀ G : Set Ω,
        (∀ ω ∈ G, ∀ k, k < τ ω → tr.sampleAction policy k ω ∈ support →
          tr.sampleAction policy k ω ∉ core → ∀ c ∈ core, tr.coordinateIncrement policy inc c k ω = 0) →
        (∀ ω ∈ G, ∀ c ∈ core, tr.outsideDisplacement policy support inc c τ ω ≤ b) →
        μ.real (tr.coreEpochDrop policy core hNonempty inc initial τ e m d G) ≤
          C₁*(d+b)/Real.sqrt (m/2)+C₂*(m/2)^(-(1/16):ℝ)+C₃/m := by
  obtain ⟨m₀,C₁,C₂,C₃,hm₀,hC₁,hC₂,hC₃,hBound⟩ :=
    core_stopped_tube_probability P hBE support core hCore inc hInc hMean hLp hThird hNoise
  refine ⟨m₀,C₁,C₂,C₃,hm₀,hC₁,hC₂,hC₃,?_⟩
  intro Ω R _ _ tr μ _ policy h a₀ reference initial τ hτ e m d b hm hOne hWidth hQuart G hPeeled hOutside
  let E := tr.coreEpochEntry policy core inc initial τ e m
  let c := C₁*(d+b)/Real.sqrt (m/2)+C₂*(m/2)^(-(1/16):ℝ)+C₃/m
  have hc : 0 ≤ c := by
    have hd : 0 ≤ d+b := by linarith
    have hm' : 0 ≤ m := by linarith
    dsimp only [c]
    positivity
  have hB := hBound h a₀ reference (policy.coordinateHistory inc initial)
    (fun n a => policy.measurable_coordinateHistory inc hInc initial a n)
    (VirtualEpochs.clock core (tr.sampleAction policy) τ e) E
    (tr.coreEpochEntry_history_slice policy core inc hInc initial τ hτ e m)
    m d b hm hOne hWidth hQuart
    (fun ω hω => VirtualEpochs.clock_action_core core (tr.sampleAction policy) τ ω e hω.1)
    (fun ω hω => hω.2)
  have hBound' := hB.trans (mul_le_of_le_one_right' (prob_le_one : μ E ≤ 1))
  have hDrop := tr.measure_coreEpochDrop_le policy reference support core inc initial τ e m d b G
    hPeeled hOutside (ENNReal.ofReal c) hBound'
  change (μ _).toReal ≤ c
  rw [← ENNReal.toReal_ofReal hc]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  refine (measure_mono ?_).trans hDrop
  rintro ω ⟨⟨hG,hE⟩,hSmall⟩
  exact ⟨⟨hG,hE⟩,(tr.corePotential_le_iff policy core hNonempty inc initial _ ω d).mp hSmall⟩

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
