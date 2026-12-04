module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CoreEpochRealization

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

noncomputable section

universe u

variable {Ω : Type*} {R Y A : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace Y] [MeasurableSpace A] [Fintype A] [DecidableEq A]
    [MeasurableSingletonClass A]

variable (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)

/-- The event on which the next core epoch starts at the large scale. -/
def coreEpochEntry (core : Finset A) (inc : A → A → Y → ℝ) (initial : A → ℝ)
    (τ : Ω → ℕ) (e : ℕ) (m : ℝ) : Set Ω :=
  {ω | let n := VirtualEpochs.clock core (tr.sampleAction policy) τ e ω
    n < τ ω ∧ ∃ c ∈ core, m ≤ |policy.coordinateHistory inc initial n (tr.atTime n ω) c|}

theorem coreEpochEntry_history_slice (core : Finset A) (inc : A → A → Y → ℝ)
    (hInc : ∀ a c, Measurable (inc a c)) (initial : A → ℝ)
    (τ : Ω → ℕ) (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n})
    (e : ℕ) (m : ℝ) (n : ℕ) :
    MeasurableSet[tr.historySigma n]
      ((tr.coreEpochEntry policy core inc initial τ e m) ∩
        {ω | VirtualEpochs.clock core (tr.sampleAction policy) τ e ω = n}) := by
  let E (c : core) := {ω | m ≤ |policy.coordinateHistory inc initial n (tr.atTime n ω) c.val|}
  have hE (c : core) : MeasurableSet[tr.historySigma n] (E c) := by
    have hC : @Measurable Ω ℝ (tr.historySigma n) _
        (fun ω => |policy.coordinateHistory inc initial n (tr.atTime n ω) c.val|) := by
      have hN : Measurable (fun x => |policy.coordinateHistory inc initial n x c.val|) := by
        simpa only [Real.norm_eq_abs] using (policy.measurable_coordinateHistory inc hInc initial c n).norm
      exact hN.comp (comap_measurable (tr.atTime n))
    exact measurableSet_le measurable_const hC
  have hL : MeasurableSet[tr.historySigma n] {ω | n < τ ω} := by
    simpa only [Set.compl_setOf,not_le] using (tr.measurableSet_time_le_of_slices hτ n).compl
  have hC := VirtualEpochs.clock_adapted tr core (tr.sampleAction policy) τ
    (fun k a => ((policy.next_measurable k).comp (comap_measurable (tr.atTime k)))
      (measurableSet_singleton a)) hτ e n
  have he : (tr.coreEpochEntry policy core inc initial τ e m ∩
        {ω | VirtualEpochs.clock core (tr.sampleAction policy) τ e ω = n}) =
      ({ω | n < τ ω} ∩ (⋃ c : core, E c)) ∩
        {ω | VirtualEpochs.clock core (tr.sampleAction policy) τ e ω = n} := by
    ext ω
    simp only [mem_inter_iff,mem_iUnion,mem_setOf_eq,coreEpochEntry,E,Subtype.exists]
    constructor
    · rintro ⟨⟨hLive,c,hc,hX⟩,hn⟩
      exact ⟨⟨hn ▸ hLive,c,hc,hn ▸ hX⟩,hn⟩
    · rintro ⟨⟨hLive,c,hc,hX⟩,hn⟩
      exact ⟨⟨hn.symm ▸ hLive,c,hc,hn.symm ▸ hX⟩,hn⟩
  rw [he]
  exact (hL.inter (@MeasurableSet.iUnion Ω _ (tr.historySigma n) _ _ hE)).inter hC

/-- On paths with bounded external displacement and zero peeled increments,
a fall through the next threshold lies in the stopped tube test. -/
theorem measure_coreEpochDrop_le {μ : Measure Ω} (reference : Ω) (support core : Finset A)
    (inc : A → A → Y → ℝ) (initial : A → ℝ) (τ : Ω → ℕ) (e : ℕ) (m d b : ℝ)
    (G : Set Ω)
    (hPeeled : ∀ ω ∈ G, ∀ k, k < τ ω → tr.sampleAction policy k ω ∈ support →
      tr.sampleAction policy k ω ∉ core → ∀ c ∈ core, tr.coordinateIncrement policy inc c k ω = 0)
    (hOutside : ∀ ω ∈ G, ∀ c ∈ core,
      (∑ k ∈ Finset.range (τ ω), if tr.sampleAction policy k ω ∉ support then
        |tr.coordinateIncrement policy inc c k ω| else 0) ≤ b)
    (q : ℝ≥0∞)
    (hTube : μ (tr.coreEpochEntry policy core inc initial τ e m ∩
      tr.coreStoppedTube policy reference support core inc (policy.coordinateHistory inc initial)
        (VirtualEpochs.clock core (tr.sampleAction policy) τ e) d b) ≤ q) :
    μ ((G ∩ tr.coreEpochEntry policy core inc initial τ e m) ∩
      {ω | let n := VirtualEpochs.clock core (tr.sampleAction policy) τ (e+1) ω
        ∀ c ∈ core, |policy.coordinateHistory inc initial n (tr.atTime n ω) c| ≤ d}) ≤ q := by
  refine (measure_mono ?_).trans hTube
  rintro ω ⟨⟨hω,hEntry⟩,hDrop⟩
  exact ⟨hEntry,tr.stoppedTube_of_virtual_epoch policy reference support core inc initial τ e ω d b
    hEntry.1 (hPeeled ω hω) hDrop (hOutside ω hω)⟩

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
