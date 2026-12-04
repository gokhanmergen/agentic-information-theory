module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackExpected

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A R Y : Type u} [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A]
  [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableSpace R] [MeasurableSpace Y]

namespace CausalHistory

/-- Change a controller's seed and retain every observation after its own
start. This changes only the remembered prefix at a restart. -/
def mapRestartSeed {R' : Type u} (f : R → R') :
    (k : ℕ) → CausalHistory R Y k → CausalHistory R' Y k
  | 0 => f
  | k+1 => fun h => (mapRestartSeed f k h.1,h.2)

end CausalHistory

namespace TreeControllerPlan

omit [DecidableEq H] [DecidableEq A] in
/-- The fallback's state depends only on subsequent observations, since
replaying it begins at a fixed action and zero score for every seed. -/
theorem replay_mapRestartSeed (T : TreeControllerPlan H A)
    (laws : H → Kernel A Y) [∀ i, IsMarkovKernel (laws i)] (initial : H) (label : H → ℕ)
    {R' : Type u} [MeasurableSpace R'] (f : R → R') (k : ℕ) (h : CausalHistory R Y k) :
    ((T).controller laws initial label).replay k (CausalHistory.mapRestartSeed f k h) =
      ((T).controller laws initial label).replay k h := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change T.step laws (((T).controller laws initial label).replay k
      (CausalHistory.mapRestartSeed f k h.1),h.2) =
        T.step laws (((T).controller laws initial label).replay k h.1,h.2)
    rw [ih]

end TreeControllerPlan

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y) {a₀ : A} (t : AdaptiveTree M.divergence a₀)
  (q : ℝ≥0∞) (initial : H) (label : H → ℕ) (L : ℝ)

local notation "T" => M.fixedFallbackPlan t q initial L

/-- Follow a given policy until a restart time. For later actions replay
the fresh fallback on the observations received since that restart. -/
def attachFixedFallback (priorPolicy : CausalPolicy R Y A) (n : ℕ) : CausalPolicy R Y A where
  seed := priorPolicy.seed
  seed_probability := priorPolicy.seed_probability
  next k :=
    if hk : n ≤ k then
      let r := CausalHistory.reindex (R := R) (Y := Y) (Nat.add_sub_of_le hk).symm
      let e := CausalHistory.extendEquiv (R := R) (Y := Y) n (k-n)
      let ctl := (T).controller (R := CausalHistory R Y n) M.law initial label
      ctl.action ∘ ctl.replay (k-n) ∘ e.symm ∘ r
    else priorPolicy.next k
  next_measurable k := by
    split
    · exact (((T).controller M.law initial label).action_measurable.comp
        (((T).controller M.law initial label).measurable_replay (k-n))).comp
          ((CausalHistory.extendEquiv n (k-n)).symm.measurable.comp
            (CausalHistory.reindex _).measurable)
    · exact priorPolicy.next_measurable k

omit [DecidableEq A] in
theorem attachFixedFallback_before (priorPolicy : CausalPolicy R Y A) {n k : ℕ} (hk : k < n) :
    (M.attachFixedFallback t q initial label L priorPolicy n).next k = priorPolicy.next k := by
  simp [attachFixedFallback, not_le_of_gt hk]

omit [DecidableEq H] [DecidableEq A] in
private theorem extended_reindex_replay (plan : TreeControllerPlan H A) (laws : H → Kernel A Y)
    [∀ i, IsMarkovKernel (laws i)] (initial : H) (label : H → ℕ) (n k m : ℕ)
    (hm : m = k) (h : CausalHistory (CausalHistory R Y n) Y k)
    (e : n+k = n+m) :
    (plan.controller laws initial label).replay m
      ((CausalHistory.extendEquiv n m).symm
        (CausalHistory.reindex e (CausalHistory.extendEquiv n k h))) =
       (plan.controller laws initial label).replay k h := by
  subst m
  have hr : CausalHistory.reindex (R := R) (Y := Y) (rfl : n+k = n+k) =
      MeasurableEquiv.refl _ := rfl
  rw [hr,MeasurableEquiv.refl_apply,MeasurableEquiv.symm_apply_apply]

omit [DecidableEq A] in
/-- Conditioning the attached continuation on any prior history realizes
the fresh controller with this history as a discarded seed. -/
theorem restartAt_attachFixedFallback (priorPolicy : CausalPolicy R Y A) (n : ℕ)
    (x : CausalHistory R Y n) :
    (M.attachFixedFallback t q initial label L priorPolicy n).restartAt n x =
      ((T).controller M.law initial label).policy (Measure.dirac x) := by
  have hn : ∀ k, ((M.attachFixedFallback t q initial label L priorPolicy n).restartAt n x).next k =
        (((T).controller M.law initial label).policy (Measure.dirac x)).next k := by
    intro k
    funext h
    change (M.attachFixedFallback t q initial label L priorPolicy n).next (n+k)
      (CausalHistory.extendEquiv n k h) =
        ((T).controller (R := CausalHistory R Y n) M.law initial label).action
          (((T).controller M.law initial label).replay k h)
    unfold attachFixedFallback
    simp only [Nat.le_add_right, dite_true, Function.comp_apply]
    apply congrArg ((T).controller (R := CausalHistory R Y n) M.law initial label).action
    exact extended_reindex_replay T M.law initial label n k _ (Nat.add_sub_cancel_left n k) h _
  generalize hp : (M.attachFixedFallback t q initial label L priorPolicy n).restartAt n x = p at hn ⊢
  generalize hr : ((T).controller M.law initial label).policy (Measure.dirac x) = r at hn ⊢
  have hSeed : p.seed = r.seed := by rw [← hp, ← hr]; rfl
  have hNext : p.next = r.next := funext hn
  cases p
  cases r
  simp_all

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
