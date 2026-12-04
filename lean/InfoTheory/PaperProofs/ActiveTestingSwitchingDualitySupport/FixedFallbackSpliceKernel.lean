module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackSplicePath

@[expose] public section

open MeasureTheory ProbabilityTheory Set Preorder
open scoped BigOperators ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

namespace CausalPolicy

variable {R Y A : Type u} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]

/-- Policies whose actions agree on extensions of a measurable entry
condition have identical conditional future laws at each entry satisfying it. -/
theorem trajectoryRestart_eq_on_prefix (p q : CausalPolicy R Y A) (P : Kernel A Y)
    [IsMarkovKernel P] (n : ℕ) {S : Set (CausalHistory R Y n)} (hS : MeasurableSet S)
    (hag : ∀ k y, CausalHistory.truncate n k y ∈ S → p.next (n+k) y = q.next (n+k) y)
    {x : CausalHistory R Y n} (hx : x ∈ S) :
    p.trajectoryRestart P n x = q.trajectoryRestart P n x := by
  have hfinite : ∀ k, p.restartKernel P n k x = q.restartKernel P n k x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (p.advanceKernel P (n+k) ∘ₖ p.restartKernel P n k) x =
        (q.advanceKernel P (n+k) ∘ₖ q.restartKernel P n k) x
      rw [Kernel.comp_apply, Kernel.comp_apply, ih]
      have hz : q.restartKernel P n k x ((CausalHistory.truncate n k ⁻¹' S)ᶜ) = 0 := by
        rw [← Set.preimage_compl, ← Kernel.map_apply' _ (CausalHistory.measurable_prefix n k) _
          hS.compl, q.restartKernel_map_prefix P n k, Kernel.id_apply, Measure.dirac_apply' _ hS.compl]
        simp [hx]
      have hAE : ∀ᵐ y ∂q.restartKernel P n k x, CausalHistory.truncate n k y ∈ S := ae_iff.mpr hz
      apply Measure.bind_congr_right
      filter_upwards [hAE] with y hy
      let κ₁ := P.comap (p.next (n+k)) (p.next_measurable (n+k))
      let κ₂ := P.comap (q.next (n+k)) (q.next_measurable (n+k))
      change (Kernel.id ×ₖ κ₁) y = (Kernel.id ×ₖ κ₂) y
      rw [Kernel.prod_apply, Kernel.prod_apply]
      congr 1
      exact congrArg P (hag k y hy)
  let F (m : ℕ) := (p.trajectoryRestart P n x).map (frestrictLe m)
  have hprojective : IsProjectiveMeasureFamily (inducedFamily F) := by
    apply isProjectiveMeasureFamily_inducedFamily
    intro i j hij
    dsimp only [F]
    rw [Measure.map_map (measurable_frestrictLe₂ hij) (measurable_frestrictLe j),
      frestrictLe₂_comp_frestrictLe hij]
  have : ∀ m, IsFiniteMeasure (F m) := by intro m; dsimp [F]; infer_instance
  have hp : IsProjectiveLimit (p.trajectoryRestart P n x) (inducedFamily F) :=
    (isProjectiveLimit_nat_iff hprojective _).mpr fun m => (inducedFamily_Iic F m).symm
  apply hp.unique
  apply (isProjectiveLimit_nat_iff' hprojective _ n).mpr
  intro m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [inducedFamily_Iic]
  change (q.trajectoryRestart P n x).map _ = (p.trajectoryRestart P n x).map _
  rw [← Kernel.map_apply _ (measurable_frestrictLe (n+k)), ← Kernel.map_apply _ (measurable_frestrictLe (n+k)),
    q.trajectoryRestart_map_prefix P n k, p.trajectoryRestart_map_prefix P n k,
    Kernel.map_apply _ (CausalHistory.measurable_toTrajectoryPrefix _),
    Kernel.map_apply _ (CausalHistory.measurable_toTrajectoryPrefix _), hfinite k]

end CausalPolicy

namespace FiniteController

variable {R Y A S U : Type u} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace S] [MeasurableSpace U]

variable (p : FiniteController R Y S A)

/-- A finite history with no earlier prefix announcement. -/
def spliceWaiting (n : ℕ) : Set (CausalHistory R Y n) :=
  {x | ∀ k (hk : k < n), p.announcement (p.replay k (CausalHistory.truncateTo hk.le x)) = 0}

theorem measurableSet_spliceWaiting (n : ℕ) : MeasurableSet (p.spliceWaiting n) := by
  have h : p.spliceWaiting n = ⋂ k : Fin n,
      {x | p.announcement (p.replay k.val (CausalHistory.truncateTo k.isLt.le x)) = 0} := by
    ext x
    simp only [spliceWaiting,Set.mem_ofPred_eq,Set.mem_iInter,Fin.forall_iff]
  rw [h]
  apply MeasurableSet.iInter
  intro k
  let j : Finset.Iic n := ⟨k.val,Finset.mem_Iic.mpr k.isLt.le⟩
  have hm := (measurable_pi_apply j).comp (CausalHistory.measurable_toTrajectoryPrefix (R := R) (Y := Y) n)
  exact (p.announcement_measurable.comp ((p.measurable_replay k.val).comp hm)) (measurableSet_singleton 0)

/-- Measurable entry condition including the real predecessor action and
the prefix's first nonzero decision. -/
def spliceEntry (a₀ : A) (n code : ℕ) (a : A) : Set (CausalHistory R Y n) :=
  p.spliceWaiting n ∩
    {x | p.announcement (p.replay n x) = code} ∩
    {x | p.splicePredecessor a₀ n x = a}

theorem measurableSet_spliceEntry (a₀ : A) (n code : ℕ) (a : A) :
    MeasurableSet (p.spliceEntry a₀ n code a) :=
  ((p.measurableSet_spliceWaiting n).inter
    ((p.announcement_measurable.comp (p.measurable_replay n)) (measurableSet_singleton code))).inter
    (p.measurable_splicePredecessor a₀ n (measurableSet_singleton a))

theorem mem_spliceEntry_atTime {Ω : Type*} [MeasurableSpace Ω]
    (tr : CausalTrace Ω R Y) (ω : Ω) (a₀ a : A) (n i : ℕ) :
    tr.atTime n ω ∈ p.spliceEntry a₀ n (i+1) a ↔
      (p.stopped tr).time ω = n ∧ (p.stopped tr).report ω = i ∧
        p.splicePredecessor a₀ n (tr.atTime n ω) = a := by
  rw [show ((p.stopped tr).time ω = n ∧ (p.stopped tr).report ω = i ∧
      p.splicePredecessor a₀ n (tr.atTime n ω) = a) ↔
      ((p.stopped tr).time ω = n ∧ (p.stopped tr).report ω = i) ∧
        p.splicePredecessor a₀ n (tr.atTime n ω) = a from and_assoc.symm,
    p.stopped_outcome_iff]
  simp only [spliceEntry,spliceWaiting,CausalDecisionRule.decisionAt,Set.mem_inter_iff,
    Set.mem_ofPred_eq,Set.mem_iInter,tr.truncateTo_atTime,rule,Function.comp_apply]
  constructor
  · rintro ⟨⟨hw,hi⟩,ha⟩
    exact ⟨⟨hi,fun k => hw k.val k.isLt⟩,ha⟩
  · rintro ⟨⟨hi,hw⟩,ha⟩
    exact ⟨⟨fun k hk => hw ⟨k,hk⟩,hi⟩,ha⟩

end FiniteController

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
