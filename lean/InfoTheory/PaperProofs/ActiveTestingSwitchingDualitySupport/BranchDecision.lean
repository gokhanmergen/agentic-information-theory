module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ScheduledDecision

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

open Classical in
/-- Choose from the accepted candidates, defaulting to an element
of the current branch's label set when none passes. -/
def selectAccepted {H : Type*} (pool : Finset H) (accept : H → Prop) (fallback : H) : H :=
  if h : (pool.filter accept).Nonempty then h.choose else fallback

open Classical in
theorem selectAccepted_mem {H : Type*} (pool : Finset H) (accept : H → Prop)
    (fallback : H) (hFallback : fallback ∈ pool ∨ (pool.filter accept).Nonempty) :
    selectAccepted pool accept fallback ∈ pool := by
  unfold selectAccepted
  split
  · exact (Finset.mem_filter.mp ‹(pool.filter accept).Nonempty›.choose_spec).1
  · exact hFallback.resolve_right ‹¬(pool.filter accept).Nonempty›

open Classical in
theorem selectAccepted_passes {H : Type*} (pool : Finset H) (accept : H → Prop)
    (fallback : H) (h : (pool.filter accept).Nonempty) :
    accept (selectAccepted pool accept fallback) := by
  unfold selectAccepted
  rw [dite_eq_left h]
  exact (Finset.mem_filter.mp h.choose_spec).2

theorem selectAccepted_spec {H : Type*} (pool : Finset H) (accept : H → Prop)
    (fallback : H) (h : ∃ i ∈ pool, accept i) :
    selectAccepted pool accept fallback ∈ pool ∧ accept (selectAccepted pool accept fallback) := by
  classical
  obtain ⟨i,hi,ha⟩ := h
  have he : (pool.filter accept).Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,ha⟩⟩
  exact ⟨selectAccepted_mem pool accept fallback (Or.inr he),
    selectAccepted_passes pool accept fallback he⟩

/-- Filtering a finite label pool by observable pass events, and then
selecting a label, is a measurable decision. -/
theorem measurable_selectAccepted {X H : Type*} [MeasurableSpace X] [MeasurableSpace H]
    [Fintype H] [DecidableEq H] (pool : Finset H) (pass : H → Set X)
    (hPass : ∀ i, MeasurableSet (pass i)) (fallback : H) :
    Measurable (fun x => selectAccepted pool (fun i => x ∈ pass i) fallback) := by
  classical
  letI : MeasurableSpace (Finset H) := ⊤
  letI : MeasurableSingletonClass (Finset H) := ⟨fun _ => trivial⟩
  let filterAt (x : X) : Finset H := pool.filter (fun i => x ∈ pass i)
  have hFilter : Measurable filterAt := by
    refine measurable_to_countable' (f := filterAt) ?_
    intro C
    have he : filterAt ⁻¹' {C} =
        ⋂ i : H, {x | (i ∈ pool ∧ x ∈ pass i) ↔ i ∈ C} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, Finset.ext_iff, filterAt,
        Finset.mem_filter, mem_iInter, mem_ofPred_eq]
    rw [he]
    apply MeasurableSet.iInter
    intro i
    by_cases hpool : i ∈ pool <;> by_cases hC : i ∈ C
    · simpa [hpool,hC] using hPass i
    · have he : {x | (i ∈ pool ∧ x ∈ pass i) ↔ i ∈ C} = (pass i)ᶜ := by
        ext x
        simp [hpool,hC]
      rw [he]
      exact (hPass i).compl
    · simp [hpool,hC]
    · simp [hpool,hC]
  let decode (C : Finset H) := if h : C.Nonempty then h.choose else fallback
  exact (measurable_of_countable decode).comp hFilter

namespace CausalPolicy

variable {A H Q : Type*} {R Y : Type u} [MeasurableSpace R] [MeasurableSpace Y]
    [MeasurableSpace A] [Countable A] [Fintype H] [DecidableEq H] [MeasurableSpace H]

/-- The controller's branch decision searches the current label set
for a label that wins against all labels assigned to other children. -/
def branchDecision (policy : CausalPolicy R Y A) (P : H → Kernel A Y)
    [∀ i, IsMarkovKernel (P i)] (n : ℕ) (pool : Finset H) (child : H → Q) (fallback : H)
    (x : CausalHistory R Y n) : H := by
  classical
  exact selectAccepted pool (fun i =>
    ∀ j ∈ pool, child j ≠ child i → 0 < policy.logLikelihood (P i) (P j) n x) fallback

theorem measurable_branchDecision (policy : CausalPolicy R Y A) (P : H → Kernel A Y)
    [∀ i, IsMarkovKernel (P i)] (n : ℕ) (pool : Finset H) (child : H → Q) (fallback : H) :
    Measurable (policy.branchDecision P n pool child fallback) := by
  classical
  let pass i := {x | ∀ j ∈ pool, child j ≠ child i → 0 < policy.logLikelihood (P i) (P j) n x}
  have he i : pass i = ⋂ j : {j // j ∈ pool ∧ child j ≠ child i},
      {x | 0 < policy.logLikelihood (P i) (P j.val) n x} := by
    ext x
    simp [pass]
  apply measurable_selectAccepted pool pass _ fallback
  intro i
  rw [he]
  exact MeasurableSet.iInter fun j =>
    measurableSet_lt measurable_const (policy.measurable_logLikelihood (P i) (P j.val) n)

theorem branchDecision_mem (policy : CausalPolicy R Y A) (P : H → Kernel A Y)
    [∀ i, IsMarkovKernel (P i)] (n : ℕ) (pool : Finset H) (child : H → Q) (fallback : H)
    (hFallback : fallback ∈ pool) (x : CausalHistory R Y n) :
    policy.branchDecision P n pool child fallback x ∈ pool :=
  selectAccepted_mem _ _ _ (Or.inl hFallback)

/-- Conditional assignment of the first erroneous branch to a
pairwise sign error. The event can impose any additional history
restriction, such as reaching this node along the intended route. -/
theorem branchDecision_error_le (policy : CausalPolicy R Y A)
    (P : H → Kernel A Y) [∀ i, IsMarkovKernel (P i)] (hAC : ∀ i j a, P i a ≪ P j a)
    [DecidableEq Q] (n : ℕ) (pool : Finset H) (child : H → Q) (fallback i : H) (hi : i ∈ pool)
    (E : Set (CausalHistory R Y n)) :
    policy.historyLaw (P i) n
      (E ∩ {x | child (policy.branchDecision P n pool child fallback x) ≠ child i}) ≤
      ∑ j : {j // j ∈ pool ∧ child j ≠ child i},
        policy.historyLaw (P i) n (E ∩ {x | policy.logLikelihood (P i) (P j.val) n x ≤ 0}) := by
  classical
  let choice := policy.branchDecision P n pool child fallback
  let ok (x : CausalHistory R Y n) (i : H) :=
    ∀ j ∈ pool, child j ≠ child i → 0 < policy.logLikelihood (P i) (P j) n x
  have hAnti : ∀ᵐ x ∂policy.historyLaw (P i) n, ∀ j : H,
      policy.logLikelihood (P i) (P j) n x + policy.logLikelihood (P j) (P i) n x = 0 :=
    ae_all_iff.mpr fun j => policy.historyLaw_logLikelihood_antisymm (P i) (P j)
      (hAC i j) (hAC j i) n
  have hsubset : ∀ᵐ x ∂policy.historyLaw (P i) n,
      x ∈ E ∩ {x | child (choice x) ≠ child i} →
        x ∈ ⋃ j : {j // j ∈ pool ∧ child j ≠ child i},
          E ∩ {x | policy.logLikelihood (P i) (P j.val) n x ≤ 0} := by
    filter_upwards [hAnti] with x hA hx
    by_contra hnone
    have hok : ok x i := by
      intro j hj hch
      by_contra! hsign
      exact hnone (Set.mem_iUnion.mpr ⟨⟨j,hj,hch⟩,hx.1,hsign⟩)
    obtain ⟨hmem,hpass⟩ : choice x ∈ pool ∧ ok x (choice x) :=
      selectAccepted_spec pool (ok x) fallback ⟨i,hi,hok⟩
    have hch : child (choice x) ≠ child i := hx.2
    have hp := hpass i hi (fun e => hch e.symm)
    have hn := hok (choice x) hmem hch
    linarith only [hp,hn,hA (choice x)]
  exact (measure_mono_ae hsubset).trans ((measure_iUnion_le _).trans_eq (tsum_fintype _))

end CausalPolicy

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
