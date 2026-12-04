module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.RestartPolicy

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {R Y : Type u} {A : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]

namespace CausalHistory

/-- Transport a history along an equality of lengths. -/
def reindex {n m : ℕ} (h : n = m) : CausalHistory R Y n ≃ᵐ CausalHistory R Y m := by
  subst m
  exact MeasurableEquiv.refl _

theorem reindex_succ_fst {n m : ℕ} (h : n = m) (x : CausalHistory R Y (n+1)) :
    (reindex (congrArg Nat.succ h) x).1 = reindex h x.1 := by
  subst m
  rfl

end CausalHistory

namespace CausalTrace

/-- Reconstruct coherent histories from the full trajectory by retaining
each newly observed sample. This is the trace shared by all hypotheses. -/
def realizedTrace : CausalTrace ((n : ℕ) → CausalHistory R Y n) R Y where
  atTime n := CausalHistory.reindex (Nat.zero_add n) ∘
    CausalHistory.extendEquiv 0 n ∘ (restartTrace (R := R) (Y := Y) 0).atTime n
  measurable_atTime n := (CausalHistory.reindex (Nat.zero_add n)).measurable.comp
    ((CausalHistory.extendEquiv 0 n).measurable.comp ((restartTrace 0).measurable_atTime n))
  coherent n x := by
    change (CausalHistory.reindex (congrArg Nat.succ (Nat.zero_add n))
        (CausalHistory.extendEquiv 0 (n+1) ((restartTrace 0).atTime (n+1) x))).1 = _
    rw [CausalHistory.reindex_succ_fst]
    change CausalHistory.reindex (Nat.zero_add n)
        (CausalHistory.extendEquiv 0 n (((restartTrace 0).atTime (n+1) x).1)) = _
    rw [(restartTrace 0).coherent]
    rfl

end CausalTrace

namespace CausalPolicy

/-- Realize the chosen causal strategy by integrating the initial seed
against the kernel on complete future observations. -/
def realizedLaw (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P] :
    Measure ((n : ℕ) → CausalHistory R Y n) :=
  (policy.trajectoryRestart P 0) ∘ₘ policy.seed

instance (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P] :
    IsProbabilityMeasure (policy.realizedLaw P) := by
  let initial : Measure (CausalHistory R Y 0) := policy.seed
  have hinit : IsProbabilityMeasure initial := policy.seed_probability
  refine ⟨?_⟩
  change ((policy.trajectoryRestart P 0) ∘ₘ initial) Set.univ = 1
  rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
  simp

private theorem advanceKernel_map_comp_reindex (policy : CausalPolicy R Y A)
    (P : Kernel A Y) {X : Type*} [MeasurableSpace X] {n m : ℕ} (h : n = m)
    (K : Kernel X (CausalHistory R Y n)) :
    ((policy.advanceKernel P n) ∘ₖ K).map (CausalHistory.reindex (congrArg Nat.succ h)) =
      policy.advanceKernel P m ∘ₖ K.map (CausalHistory.reindex h) := by
  subst m
  change (policy.advanceKernel P n ∘ₖ K).map id = policy.advanceKernel P n ∘ₖ K.map id
  simp only [Kernel.map_id]

private theorem realizedTrace_map_kernel (policy : CausalPolicy R Y A) (P : Kernel A Y)
    [IsMarkovKernel P] (n : ℕ) :
    (policy.trajectoryRestart P 0).map (CausalTrace.realizedTrace.atTime n) =
      (policy.restartKernel P 0 n).map (CausalHistory.reindex (Nat.zero_add n)) := by
  ext x S hS
  let e := CausalHistory.extendEquiv (R := R) (Y := Y) 0 n
  let f := CausalHistory.reindex (R := R) (Y := Y) (Nat.zero_add n)
  rw [Kernel.map_apply' _ (CausalTrace.realizedTrace.measurable_atTime n) _ hS]
  change (policy.trajectoryRestart P 0 x)
    ((f ∘ e ∘ (CausalTrace.restartTrace 0).atTime n) ⁻¹' S) = _
  rw [Set.preimage_comp, Set.preimage_comp,
    ← Measure.map_apply ((CausalTrace.restartTrace 0).measurable_atTime n)
      (e.measurable (f.measurable hS)), policy.trajectoryRestart_map_restartTrace]
  rw [← Measure.map_apply e.measurable (f.measurable hS),
    Measure.map_map e.measurable e.symm.measurable]
  simp only [e, MeasurableEquiv.self_comp_symm, Measure.map_id]
  exact (Kernel.map_apply' _ f.measurable _ hS).symm

theorem realizedLaw_hasCausalLaw (policy : CausalPolicy R Y A) (P : Kernel A Y)
    [IsMarkovKernel P] : CausalTrace.realizedTrace.HasCausalLaw (policy.realizedLaw P) policy P := by
  let initial : Measure (CausalHistory R Y 0) := policy.seed
  have hinit : IsProbabilityMeasure initial := policy.seed_probability
  have hm n : (policy.realizedLaw P).map (CausalTrace.realizedTrace.atTime n) =
      (policy.restartKernel P 0 n).map (CausalHistory.reindex (Nat.zero_add n)) ∘ₘ initial := by
    change ((policy.trajectoryRestart P 0) ∘ₘ initial).map (CausalTrace.realizedTrace.atTime n) = _
    rw [Measure.map_comp initial (policy.trajectoryRestart P 0)
      (CausalTrace.realizedTrace.measurable_atTime n), policy.realizedTrace_map_kernel]
  refine ⟨?_, fun n => ?_⟩
  · rw [hm]
    change Kernel.id.map id ∘ₘ initial = initial
    rw [Kernel.map_id, Measure.id_comp]
  · have hfinite : IsProbabilityMeasure ((policy.realizedLaw P).map
        (CausalTrace.realizedTrace.atTime n)) := by
      constructor
      rw [Measure.map_apply (CausalTrace.realizedTrace.measurable_atTime n) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    rw [Measure.compProd_eq_comp_prod, hm n, Measure.comp_assoc, hm (n+1)]
    apply congrArg (fun (K : Kernel (CausalHistory R Y 0) (CausalHistory R Y (n+1))) =>
      K ∘ₘ initial)
    exact policy.advanceKernel_map_comp_reindex P (Nat.zero_add n) (policy.restartKernel P 0 n)

end CausalPolicy

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
