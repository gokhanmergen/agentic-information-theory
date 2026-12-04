module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroPolicySplit

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

noncomputable section

universe u

variable {Ω : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y]

theorem firstTrigger_exists (σ τ : Ω → ℕ) (hOrder : ∀ ω, σ ω ≤ τ ω)
    (E : ℕ → Set Ω) (ω : Ω) :
    ∃ n, σ ω ≤ n ∧ (τ ω ≤ n ∨ ω ∈ E n) := ⟨τ ω,hOrder ω,Or.inl le_rfl⟩

/-- A predictable event can close a run before its next observation.
The finite terminal time always closes the run if no event arose. -/
def firstTrigger (σ τ : Ω → ℕ) (hOrder : ∀ ω, σ ω ≤ τ ω) (E : ℕ → Set Ω) (ω : Ω) : ℕ := by
  classical
  exact Nat.find (firstTrigger_exists σ τ hOrder E ω)

theorem firstTrigger_spec (σ τ : Ω → ℕ) (hOrder : ∀ ω, σ ω ≤ τ ω) (E : ℕ → Set Ω) (ω : Ω) :
    σ ω ≤ firstTrigger σ τ hOrder E ω ∧
      (τ ω ≤ firstTrigger σ τ hOrder E ω ∨ ω ∈ E (firstTrigger σ τ hOrder E ω)) := by
  classical
  exact Nat.find_spec (firstTrigger_exists σ τ hOrder E ω)

theorem firstTrigger_le_stop (σ τ : Ω → ℕ) (hOrder : ∀ ω, σ ω ≤ τ ω) (E : ℕ → Set Ω) (ω : Ω) :
    firstTrigger σ τ hOrder E ω ≤ τ ω := by
  classical
  exact Nat.find_min' (firstTrigger_exists σ τ hOrder E ω) ⟨hOrder ω,Or.inl le_rfl⟩

theorem firstTrigger_before (σ τ : Ω → ℕ) (hOrder : ∀ ω, σ ω ≤ τ ω) (E : ℕ → Set Ω)
    (ω : Ω) {j : ℕ} (hStart : σ ω ≤ j) (hj : j < firstTrigger σ τ hOrder E ω) :
    j < τ ω ∧ ω ∉ E j := by
  classical
  have hNo : ¬(σ ω ≤ j ∧ (τ ω ≤ j ∨ ω ∈ E j)) :=
    Nat.find_min (firstTrigger_exists σ τ hOrder E ω) hj
  exact ⟨lt_of_not_ge (fun h => hNo ⟨hStart,Or.inl h⟩),fun h => hNo ⟨hStart,Or.inr h⟩⟩

theorem measurableSet_time_le_of_slices (tr : CausalTrace Ω R Y) {τ : Ω → ℕ}
    (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n}) (n : ℕ) :
    MeasurableSet[tr.historySigma n] {ω | τ ω ≤ n} := by
  have he : {ω | τ ω ≤ n} = ⋃ j : Fin (n+1), {ω | τ ω = j.val} := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨⟨τ ω,Nat.lt_succ_of_le h⟩,rfl⟩
    · intro h
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
      change τ ω = j.val at hj
      change τ ω ≤ n
      exact hj.symm ▸ Nat.le_of_lt_succ j.isLt
  rw [he]
  exact @MeasurableSet.iUnion Ω _ (tr.historySigma n) _ _ fun j =>
    tr.historyFiltration.mono (Nat.le_of_lt_succ j.isLt) _ (hτ j.val)

/-- Successive virtual core epochs can be defined as adapted first
triggers, including random entry and termination at the entry time. -/
theorem measurableSet_firstTrigger_slice (tr : CausalTrace Ω R Y)
    (σ τ : Ω → ℕ) (hOrder : ∀ ω, σ ω ≤ τ ω) (E : ℕ → Set Ω)
    (hσ : ∀ n, MeasurableSet[tr.historySigma n] {ω | σ ω = n})
    (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n})
    (hE : ∀ n, MeasurableSet[tr.historySigma n] (E n)) (n : ℕ) :
    MeasurableSet[tr.historySigma n] {ω | firstTrigger σ τ hOrder E ω = n} := by
  classical
  let T (n : ℕ) : Set Ω := {ω | σ ω ≤ n} ∩ ({ω | τ ω ≤ n} ∪ E n)
  have hT (n : ℕ) : MeasurableSet[tr.historySigma n] (T n) :=
    (tr.measurableSet_time_le_of_slices hσ n).inter
      ((tr.measurableSet_time_le_of_slices hτ n).union (hE n))
  have hEq : {ω | firstTrigger σ τ hOrder E ω = n} =
      T n ∩ ⋂ k : Fin n,(T k.val)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff]
    constructor
    · intro h
      constructor
      · exact h ▸ firstTrigger_spec σ τ hOrder E ω
      · intro k
        have hk : k.val < firstTrigger σ τ hOrder E ω := h.symm ▸ k.isLt
        exact Nat.find_min (firstTrigger_exists σ τ hOrder E ω) hk
    · rintro ⟨ht,hprev⟩
      have h₁ : firstTrigger σ τ hOrder E ω ≤ n := Nat.find_min' (firstTrigger_exists σ τ hOrder E ω) ht
      by_contra hn
      have hlt : firstTrigger σ τ hOrder E ω < n := lt_of_le_of_ne h₁ hn
      exact hprev ⟨firstTrigger σ τ hOrder E ω,hlt⟩ (firstTrigger_spec σ τ hOrder E ω)
  rw [hEq]
  refine (hT n).inter (@MeasurableSet.iInter Ω _ (tr.historySigma n) _ _ fun k => ?_)
  exact (tr.historyFiltration.mono k.isLt.le _ (hT k.val)).compl

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
