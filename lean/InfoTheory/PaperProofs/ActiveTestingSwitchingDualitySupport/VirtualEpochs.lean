module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FirstTrigger

@[expose] public section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

namespace VirtualEpochs

noncomputable section

universe u

variable {Ω A : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace Y]
    [Fintype A] [DecidableEq A]

/-- The first time at which the next action is in the core, truncated at the end
of sampling. -/
def initialTime (C : Finset A) (act : ℕ → Ω → A) (τ : Ω → ℕ) : Ω → ℕ :=
  firstTrigger (fun _ => 0) τ (fun _ => Nat.zero_le _)
    (fun n => {ω | act n ω ∈ C})

/-- After one observation from the entry action, look for the next distinct
core action. Observations from outside the core stay within the current epoch. -/
def endTime (C : Finset A) (act : ℕ → Ω → A) (τ σ : Ω → ℕ) : Ω → ℕ :=
  firstTrigger (fun ω => min (σ ω+1) (τ ω)) τ (fun _ => min_le_right ..)
    (fun n => {ω | σ ω ≤ n ∧ act n ω ∈ C ∧ act n ω ≠ act (σ ω) ω})

theorem initialTime_le (C : Finset A) (act : ℕ → Ω → A) (τ : Ω → ℕ) (ω : Ω) :
    initialTime C act τ ω ≤ τ ω :=
  firstTrigger_le_stop _ _ _ _ _

theorem initialTime_core (C : Finset A) (act : ℕ → Ω → A) (τ : Ω → ℕ)
    (ω : Ω) (h : initialTime C act τ ω < τ ω) : act (initialTime C act τ ω) ω ∈ C := by
  have hx := firstTrigger_spec (fun _ => 0) τ (fun _ => Nat.zero_le _)
    (fun n => {ω | act n ω ∈ C}) ω
  exact hx.2.resolve_left (not_le_of_gt h)

theorem initialTime_before (C : Finset A) (act : ℕ → Ω → A) (τ : Ω → ℕ)
    (ω : Ω) {k : ℕ} (h : k < initialTime C act τ ω) : act k ω ∉ C := by
  have hx := firstTrigger_before (fun _ => 0) τ (fun _ => Nat.zero_le _)
    (fun n => {ω | act n ω ∈ C}) ω (Nat.zero_le k) h
  exact hx.2

theorem endTime_le (C : Finset A) (act : ℕ → Ω → A) (τ σ : Ω → ℕ) (ω : Ω) :
    endTime C act τ σ ω ≤ τ ω :=
  firstTrigger_le_stop _ _ _ _ _

theorem endTime_lower (C : Finset A) (act : ℕ → Ω → A) (τ σ : Ω → ℕ) (ω : Ω) :
    min (σ ω + 1) (τ ω) ≤ endTime C act τ σ ω :=
  (firstTrigger_spec (fun ω => min (σ ω+1) (τ ω)) τ (fun _ => min_le_right ..)
    (fun n => {ω | σ ω ≤ n ∧ act n ω ∈ C ∧ act n ω ≠ act (σ ω) ω}) ω).1

theorem endTime_next_action (C : Finset A) (act : ℕ → Ω → A) (τ σ : Ω → ℕ)
    (ω : Ω) (h : endTime C act τ σ ω < τ ω) :
    act (endTime C act τ σ ω) ω ∈ C ∧ act (endTime C act τ σ ω) ω ≠ act (σ ω) ω := by
  have hx := firstTrigger_spec (fun ω => min (σ ω+1) (τ ω)) τ (fun _ => min_le_right ..)
    (fun n => {ω | σ ω ≤ n ∧ act n ω ∈ C ∧ act n ω ≠ act (σ ω) ω}) ω
  exact (hx.2.resolve_left (not_le_of_gt h)).2

theorem endTime_same_core_action (C : Finset A) (act : ℕ → Ω → A) (τ σ : Ω → ℕ)
    (ω : Ω) {k : ℕ} (hs : σ ω ≤ k) (he : k < endTime C act τ σ ω)
    (hCore : act k ω ∈ C) : act k ω = act (σ ω) ω := by
  by_cases hEq : k = σ ω
  · rw [hEq]
  · have hStart : min (σ ω+1) (τ ω) ≤ k :=
      le_trans (min_le_left ..) (by omega)
    have hx := firstTrigger_before (fun ω => min (σ ω+1) (τ ω)) τ (fun _ => min_le_right ..)
      (fun n => {ω | σ ω ≤ n ∧ act n ω ∈ C ∧ act n ω ≠ act (σ ω) ω}) ω hStart he
    by_contra hn
    exact hx.2 ⟨hs,hCore,hn⟩

private theorem core_mem_slices (tr : CausalTrace Ω R Y) (C : Finset A)
    (act : ℕ → Ω → A) (hact : ∀ n a, MeasurableSet[tr.historySigma n] {ω | act n ω = a})
    (n : ℕ) :
    MeasurableSet[tr.historySigma n] {ω | act n ω ∈ C} := by
  have hEq : {ω | act n ω ∈ C} = ⋃ a : C, {ω | act n ω = a.val} := by
    ext ω
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨⟨act n ω,h⟩,rfl⟩
    · intro h
      obtain ⟨a,ha⟩ := mem_iUnion.mp h
      change act n ω = a.val at ha
      change act n ω ∈ C
      rw [ha]
      exact a.property
  rw [hEq]
  exact @MeasurableSet.iUnion Ω _ (tr.historySigma n) _ _ fun a => hact n a.val

theorem initialTime_adapted (tr : CausalTrace Ω R Y) (C : Finset A)
    (act : ℕ → Ω → A) (τ : Ω → ℕ)
    (hact : ∀ n a, MeasurableSet[tr.historySigma n] {ω | act n ω = a})
    (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n}) (n : ℕ) :
    MeasurableSet[tr.historySigma n] {ω | initialTime C act τ ω = n} := by
  unfold initialTime
  apply tr.measurableSet_firstTrigger_slice _ _ _ _ _ hτ (core_mem_slices tr C act hact)
  intro j
  by_cases h : 0 = j
  · simp [h]
  · simp [h]

private theorem minSucc_adapted (tr : CausalTrace Ω R Y) (σ τ : Ω → ℕ)
    (hσ : ∀ n, MeasurableSet[tr.historySigma n] {ω | σ ω = n})
    (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n}) (n : ℕ) :
    MeasurableSet[tr.historySigma n] {ω | min (σ ω+1) (τ ω) = n} := by
  have h (j : ℕ) : MeasurableSet[tr.historySigma j] {ω | σ ω+1 = j} := by
    cases j with
    | zero => simp
    | succ j =>
      have he : {ω | σ ω+1 = j+1} = {ω | σ ω = j} := by
        ext ω
        simp
      rw [he]
      exact tr.historyFiltration.mono (Nat.le_succ j) _ (hσ j)
  -- At time zero, at least one sample is required from the entry action.
  cases n with
  | zero =>
    have hzero : {ω | min (σ ω+1) (τ ω) = 0} = {ω | τ ω = 0} := by
      ext ω
      simp only [mem_setOf_eq]
      omega
    rw [hzero]
    exact hτ 0
  | succ n =>
    have he : {ω | min (σ ω+1) (τ ω) = n+1} =
        ({ω | σ ω+1 = n+1} ∩ {ω | τ ω ≤ n}ᶜ) ∪
          ({ω | τ ω = n+1} ∩ {ω | σ ω+1 ≤ n}ᶜ) := by
      ext ω
      simp only [mem_setOf_eq,mem_union,mem_inter_iff,mem_compl_iff]
      omega
    rw [he]
    have hhτ := tr.historyFiltration.mono (Nat.le_succ n) _
      (tr.measurableSet_time_le_of_slices hτ n)
    have hhσ := tr.historyFiltration.mono (Nat.le_succ n) _
      (tr.measurableSet_time_le_of_slices h n)
    exact ((h (n+1)).inter hhτ.compl).union ((hτ (n+1)).inter hhσ.compl)

theorem endTime_adapted (tr : CausalTrace Ω R Y) (C : Finset A)
    (act : ℕ → Ω → A) (τ σ : Ω → ℕ)
    (hact : ∀ n a, MeasurableSet[tr.historySigma n] {ω | act n ω = a})
    (hσ : ∀ n, MeasurableSet[tr.historySigma n] {ω | σ ω = n})
    (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n}) (n : ℕ) :
    MeasurableSet[tr.historySigma n] {ω | endTime C act τ σ ω = n} := by
  unfold endTime
  apply tr.measurableSet_firstTrigger_slice _ _ _ _ (minSucc_adapted tr σ τ hσ hτ) hτ
  intro j
  have he : {ω | σ ω ≤ j ∧ act j ω ∈ C ∧ act j ω ≠ act (σ ω) ω} =
      ⋃ k : Fin (j+1), ⋃ a : A,
        {ω | σ ω = k.val} ∩ ({ω | act k.val ω = a} ∩
          ({ω | act j ω ∈ C} ∩ {ω | act j ω = a}ᶜ)) := by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_compl_iff]
    constructor
    · rintro ⟨hk,hc,hd⟩
      exact ⟨⟨σ ω,Nat.lt_succ_of_le hk⟩,act (σ ω) ω,rfl,rfl,hc,hd⟩
    · rintro ⟨k,a,hk,ha,hc,hd⟩
      exact ⟨hk.symm ▸ Nat.le_of_lt_succ k.isLt,hc,by simpa [hk,ha] using hd⟩
  rw [he]
  exact @MeasurableSet.iUnion Ω _ (tr.historySigma j) _ _ fun k =>
    @MeasurableSet.iUnion Ω _ (tr.historySigma j) _ _ fun a =>
      (tr.historyFiltration.mono (Nat.le_of_lt_succ k.isLt) _ (hσ k.val)).inter
        ((tr.historyFiltration.mono (Nat.le_of_lt_succ k.isLt) _ (hact k.val a)).inter
          ((core_mem_slices tr C act hact j).inter (hact j a).compl))

/-- The sequence of successive entry times, held fixed once sampling is over. -/
def clock (C : Finset A) (act : ℕ → Ω → A) (τ : Ω → ℕ) : ℕ → Ω → ℕ
  | 0 => initialTime C act τ
  | e+1 => endTime C act τ (clock C act τ e)

theorem clock_adapted (tr : CausalTrace Ω R Y) (C : Finset A)
    (act : ℕ → Ω → A) (τ : Ω → ℕ)
    (hact : ∀ n a, MeasurableSet[tr.historySigma n] {ω | act n ω = a})
    (hτ : ∀ n, MeasurableSet[tr.historySigma n] {ω | τ ω = n}) :
    ∀ e n, MeasurableSet[tr.historySigma n] {ω | clock C act τ e ω = n}
  | 0 => initialTime_adapted tr C act τ hact hτ
  | e+1 => endTime_adapted tr C act τ _ hact (clock_adapted tr C act τ hact hτ e) hτ

theorem clock_le (C : Finset A) (act : ℕ → Ω → A) (τ : Ω → ℕ) (ω : Ω) :
    ∀ e, clock C act τ e ω ≤ τ ω
  | 0 => initialTime_le C act τ ω
  | _+1 => endTime_le C act τ _ ω

theorem clock_strict (C : Finset A) (act : ℕ → Ω → A) (τ : Ω → ℕ) (ω : Ω)
    (e : ℕ) (h : clock C act τ e ω < τ ω) :
    clock C act τ e ω < clock C act τ (e+1) ω := by
  have hb := endTime_lower C act τ (clock C act τ e) ω
  exact lt_of_lt_of_le (lt_min (Nat.lt_succ_self _) h) hb

theorem clock_action_core (C : Finset A) (act : ℕ → Ω → A) (τ : Ω → ℕ)
    (ω : Ω) : ∀ e, clock C act τ e ω < τ ω → act (clock C act τ e ω) ω ∈ C
  | 0 => initialTime_core C act τ ω
  | _+1 => fun h => (endTime_next_action C act τ _ ω h).1

end

end VirtualEpochs

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace
