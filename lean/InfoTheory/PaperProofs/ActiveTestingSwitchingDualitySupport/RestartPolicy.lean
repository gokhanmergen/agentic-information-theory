module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.InfiniteEpoch

@[expose] public section

open MeasureTheory ProbabilityTheory Set Preorder MeasurableEquiv
open scoped ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {R Y : Type u} [MeasurableSpace R] [MeasurableSpace Y]

namespace CausalHistory

/-- Rebracket an extended history as a fixed prefix and a sequence of
additional observations. -/
def extendEquiv (n : ℕ) : (k : ℕ) →
    CausalHistory (CausalHistory R Y n) Y k ≃ᵐ CausalHistory R Y (n+k)
  | 0 => MeasurableEquiv.refl _
  | k+1 => (extendEquiv n k).prodCongr (MeasurableEquiv.refl _)

def readTail (n m : ℕ) : (k : ℕ) → n+k ≤ m →
    ((i : Finset.Iic m) → CausalHistory R Y i) → CausalHistory (CausalHistory R Y n) Y k
  | 0, h, x => x ⟨n, Finset.mem_Iic.mpr h⟩
  | k+1, h, x =>
    (readTail n m k (Nat.le_of_succ_le h) x, (x ⟨n+k+1, Finset.mem_Iic.mpr h⟩).2)

theorem measurable_readTail (n m : ℕ) :
    ∀ k (h : n+k ≤ m), Measurable (readTail (R := R) (Y := Y) n m k h)
  | 0, _ => measurable_pi_apply _
  | k+1, h => (measurable_readTail n m k (Nat.le_of_succ_le h)).prodMk
    (measurable_snd.comp (measurable_pi_apply (⟨n+k+1, Finset.mem_Iic.mpr h⟩ : Finset.Iic m)))

private theorem readTail_toTrajectoryPrefix (n m : ℕ) :
    ∀ k (h : n+k ≤ m) (x : CausalHistory R Y m),
      readTail n m k h (toTrajectoryPrefix m x) =
        (extendEquiv n k).symm (truncateTo h x)
  | 0, _, _ => rfl
  | k+1, h, x => by
    change (readTail n m k (Nat.le_of_succ_le h) (toTrajectoryPrefix m x),
      (truncateTo h x).2) = ((extendEquiv n k).symm (truncateTo h x).1, (truncateTo h x).2)
    rw [readTail_toTrajectoryPrefix n m k, truncateTo_pred h]

end CausalHistory

namespace CausalTrace

/-- Read only the initial history and the subsequent observations from
an arbitrary tuple of histories. The result is coherent pointwise,
without any measurability requirement on the diagonal of the sample space. -/
def restartTrace (n : ℕ) :
    CausalTrace ((m : ℕ) → CausalHistory R Y m) (CausalHistory R Y n) Y where
  atTime k x := CausalHistory.readTail n (n+k) k le_rfl (frestrictLe (n+k) x)
  measurable_atTime k :=
    (CausalHistory.measurable_readTail n (n+k) k le_rfl).comp (measurable_frestrictLe _)
  coherent k x := by
    have hEq : ∀ j m (h : n + j ≤ m),
        CausalHistory.readTail n m j h (frestrictLe m x) =
          CausalHistory.readTail n (n+j) j le_rfl (frestrictLe (n+j) x) := by
      intro j
      induction j with
      | zero => intros; rfl
      | succ j ih =>
        intro m hm
        change (CausalHistory.readTail n m j (Nat.le_of_succ_le hm) (frestrictLe m x),
          (x (n+j+1)).2) =
          (CausalHistory.readTail n (n+j+1) j (Nat.le_succ _) (frestrictLe (n+j+1) x),
            (x (n+j+1)).2)
        rw [ih m, ih (n+j+1)]
    exact hEq k (n+k+1) (Nat.le_succ _)

end CausalTrace

namespace CausalPolicy

variable {A : Type*} [MeasurableSpace A]

/-- A policy restarted with a deterministic observed history as its seed. -/
def restartAt (policy : CausalPolicy R Y A) (n : ℕ) (x : CausalHistory R Y n) :
    CausalPolicy (CausalHistory R Y n) Y A where
  seed := Measure.dirac x
  seed_probability := inferInstance
  next k y := policy.next (n+k) (CausalHistory.extendEquiv n k y)
  next_measurable k := (policy.next_measurable (n+k)).comp (CausalHistory.extendEquiv n k).measurable

theorem trajectoryRestart_map_restartTrace (policy : CausalPolicy R Y A)
    (P : Kernel A Y) [IsMarkovKernel P] (n k : ℕ) (x : CausalHistory R Y n) :
    ((policy.trajectoryRestart P n) x).map ((CausalTrace.restartTrace n).atTime k) =
      (policy.restartKernel P n k x).map (CausalHistory.extendEquiv n k).symm := by
  rw [show (CausalTrace.restartTrace (R := R) (Y := Y) n).atTime k =
    CausalHistory.readTail n (n+k) k le_rfl ∘ frestrictLe (n+k) from rfl]
  rw [← Measure.map_map (CausalHistory.measurable_readTail n (n+k) k le_rfl)
    (measurable_frestrictLe (n+k)),
    ← Kernel.map_apply _ (measurable_frestrictLe (n+k)), trajectoryRestart_map_prefix,
    Kernel.map_apply _ (CausalHistory.measurable_toTrajectoryPrefix _), Measure.map_map
      (CausalHistory.measurable_readTail n (n+k) k le_rfl)
      (CausalHistory.measurable_toTrajectoryPrefix _)]
  congr 1
  funext y
  exact (CausalHistory.readTail_toTrajectoryPrefix n (n+k) k le_rfl y).trans (by
    rw [CausalHistory.truncateTo_self]
    rfl)

private theorem compProd_map_prodMk {X X' Z : Type*} [MeasurableSpace X] [MeasurableSpace X']
    [MeasurableSpace Z] (μ : Measure X) [SFinite μ] (κ : Kernel X Z) [IsMarkovKernel κ]
    (κ' : Kernel X' Z) [IsMarkovKernel κ'] (f : X → X') (hf : Measurable f)
    (hκ : ∀ x, κ' (f x) = κ x) :
    (μ ⊗ₘ κ).map (fun p => (f p.1,p.2)) = (μ.map f) ⊗ₘ κ' := by
  ext S hS
  have hfm : Measurable (fun p : X × Z => (f p.1,p.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hfm hS, Measure.compProd_apply (hfm hS), Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hf]
  apply lintegral_congr
  intro x
  rw [hκ x]
  rfl

/-- Fixing the stopped history yields a genuine causal policy under each
hypothesis. The reconstructed history process has the same finite laws
as the restart kernel and can be stopped again. -/
theorem restartAt_hasCausalLaw (policy : CausalPolicy R Y A) (P : Kernel A Y)
    [IsMarkovKernel P] (n : ℕ) (x : CausalHistory R Y n) :
    (CausalTrace.restartTrace n).HasCausalLaw (policy.trajectoryRestart P n x)
      (policy.restartAt n x) P := by
  refine ⟨?_, fun k => ?_⟩
  · rw [policy.trajectoryRestart_map_restartTrace P n 0 x]
    change Measure.map id (Kernel.id x) = Measure.dirac x
    rw [Measure.map_id, Kernel.id_apply]
  · rw [policy.trajectoryRestart_map_restartTrace P n (k+1) x,
      policy.trajectoryRestart_map_restartTrace P n k x]
    let μ := policy.restartKernel P n k x
    let e := (CausalHistory.extendEquiv (R := R) (Y := Y) n k).symm
    let κ := P.comap (policy.next (n+k)) (policy.next_measurable (n+k))
    let κ' := P.comap ((policy.restartAt n x).next k) ((policy.restartAt n x).next_measurable k)
    have hμ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
    have hAdv : policy.restartKernel P n (k+1) x = μ ⊗ₘ κ := by
      change (policy.advanceKernel P (n+k) ∘ₖ policy.restartKernel P n k) x = μ ⊗ₘ κ
      rw [Measure.compProd_eq_comp_prod, Kernel.comp_apply]
      rfl
    rw [hAdv]
    change (μ ⊗ₘ κ).map (fun p => (e p.1,p.2)) = (μ.map e) ⊗ₘ κ'
    apply compProd_map_prodMk μ κ κ' e e.measurable
    intro y
    simp [κ,κ',restartAt,e]

end CausalPolicy

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
