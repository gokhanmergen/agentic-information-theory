module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackSpliceKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

private theorem compProd_restrict_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    {S : Set X} (hS : MeasurableSet S) :
    (μ ⊗ₘ κ).restrict (Prod.fst ⁻¹' S) = μ.restrict S ⊗ₘ κ := by
  ext E hE
  rw [Measure.restrict_apply hE, Measure.compProd_apply (hE.inter (measurable_fst hS)),
    Measure.compProd_apply hE, ← lintegral_indicator hS]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Set.preimage_inter]
    congr 1
    exact Set.inter_eq_left.mpr (fun y _ => hx)
  · rw [Set.indicator_of_notMem hx, Set.preimage_inter,
      show Prod.mk x ⁻¹' (Prod.fst ⁻¹' S) = ∅ by ext y; exact iff_false_intro hx,
      Set.inter_empty, measure_empty]

namespace FiniteController

variable {R Y A S U : Type u} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace S] [MeasurableSpace U]

variable (p : FiniteController R Y S A) (f : A → FiniteController PUnit.{u+1} Y U A)
  (a₀ : A) (target : ℕ)

private theorem spliceWaiting_succ (n : ℕ) :
    p.spliceWaiting (n+1) = Prod.fst ⁻¹' (p.spliceWaiting n ∩
      {x | p.announcement (p.replay n x) = 0}) := by
  ext x
  simp only [spliceWaiting, Set.mem_preimage, Set.mem_inter_iff,Set.mem_ofPred_eq]
  constructor
  · intro hx
    refine ⟨fun k hk => ?_,?_⟩
    · rw [← CausalHistory.truncateTo_next hk.le]
      exact hx k (by omega)
    · have h := hx n (Nat.lt_succ_self n)
      rwa [CausalHistory.truncateTo_next (le_refl n), CausalHistory.truncateTo_self] at h
  · rintro ⟨hx,hn⟩ k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · rw [CausalHistory.truncateTo_next hlt.le]
      exact hx k hlt
    · rwa [CausalHistory.truncateTo_next (le_refl k), CausalHistory.truncateTo_self]

/-- The law before and at the first prefix announcement is exactly the
law of the original finite prefix acting alone. -/
theorem splice_historyLaw_waiting (seed : Measure R) [IsProbabilityMeasure seed]
    (P : Kernel A Y) [IsMarkovKernel P] (n : ℕ) :
    (((p.spliceFallback f a₀ target).policy seed).historyLaw P n).restrict (p.spliceWaiting n) =
      ((p.policy seed).historyLaw P n).restrict (p.spliceWaiting n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let E : Set (CausalHistory R Y n) := {x | p.announcement (p.replay n x) = 0}
    let T := p.spliceWaiting n ∩ E
    have hE : MeasurableSet E :=
      (p.announcement_measurable.comp (p.measurable_replay n)) (measurableSet_singleton 0)
    have hT : MeasurableSet T := (p.measurableSet_spliceWaiting n).inter hE
    let q₁ := (p.spliceFallback f a₀ target).policy seed
    let q₂ := p.policy seed
    let p₁ := q₁.historyLaw P n
    let p₂ := q₂.historyLaw P n
    let κ₁ := P.comap (q₁.next n) (q₁.next_measurable n)
    let κ₂ := P.comap (q₂.next n) (q₂.next_measurable n)
    have hres : p₁.restrict T = p₂.restrict T := by
      unfold T
      rw [Set.inter_comm, ← Measure.restrict_restrict hE, ← Measure.restrict_restrict hE, ih]
    have hpre : p.spliceWaiting (n+1) = Prod.fst ⁻¹' T := p.spliceWaiting_succ n
    change (p₁ ⊗ₘ κ₁).restrict (p.spliceWaiting (n+1)) = (p₂ ⊗ₘ κ₂).restrict (p.spliceWaiting (n+1))
    rw [hpre,compProd_restrict_fst p₁ κ₁ hT,compProd_restrict_fst p₂ κ₂ hT,hres]
    apply Measure.compProd_congr
    filter_upwards [ae_restrict_mem hT (μ := p₂)] with x hx
    simp only [κ₁,κ₂,Kernel.comap_apply]
    congr 1
    change (p.spliceFallback f a₀ target).action ((p.spliceFallback f a₀ target).replay n x) =
      p.action (p.replay n x)
    rw [p.splice_replay_wait f a₀ target n x hx.1 hx.2]
    rfl

/-- The two policies induce identical finite history measures on every
measurable refinement of a first prefix decision. -/
theorem splice_historyLaw_entry (seed : Measure R) [IsProbabilityMeasure seed]
    (P : Kernel A Y) [IsMarkovKernel P] (n code : ℕ) (a : A) :
    (((p.spliceFallback f a₀ target).policy seed).historyLaw P n).restrict (p.spliceEntry a₀ n code a) =
      ((p.policy seed).historyLaw P n).restrict (p.spliceEntry a₀ n code a) := by
  let T := {x : CausalHistory R Y n | p.announcement (p.replay n x) = code}
  let U := {x : CausalHistory R Y n | p.splicePredecessor a₀ n x = a}
  have hT : MeasurableSet T :=
    (p.announcement_measurable.comp (p.measurable_replay n)) (measurableSet_singleton code)
  have hU : MeasurableSet U := p.measurable_splicePredecessor a₀ n (measurableSet_singleton a)
  change Measure.restrict (((p.spliceFallback f a₀ target).policy seed).historyLaw P n)
      ((p.spliceWaiting n ∩ T) ∩ U) =
    Measure.restrict ((p.policy seed).historyLaw P n) ((p.spliceWaiting n ∩ T) ∩ U)
  simp_rw [Set.inter_comm (p.spliceWaiting n ∩ T) U,Set.inter_comm (p.spliceWaiting n) T,
    ← Measure.restrict_restrict hU, ← Measure.restrict_restrict hT,
    p.splice_historyLaw_waiting f a₀ target seed P n]

end FiniteController

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
