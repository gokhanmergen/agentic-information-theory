import InfoTheory.Solutions.MacWithFeedbackSupport.Selector
import InfoTheory.Solutions.MacWithFeedbackSupport.StrategyChannel
import Mathlib.Data.Finset.Sort

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)

variable {k : ℕ}

private abbrev retained (mask : Finset (Fin k)) := mask.orderIsoOfFin rfl

private def binaryOutput (x : Fin 2) : Fin 3 := x.castLE (by decide)

/-- Insert erasures in a retained sequence according to a fixed mask of physical times. -/
def insertErasures (mask : Finset (Fin k)) (z : Fin mask.card → Fin 2) (i : Fin k) : Fin 3 :=
  if hi : i ∈ mask then binaryOutput (z ((retained mask).symm ⟨i, hi⟩)) else 2

theorem insertErasures_kept (mask : Finset (Fin k)) (z : Fin mask.card → Fin 2)
    (j : Fin mask.card) :
    insertErasures mask z (retained mask j) = binaryOutput (z j) := by
  unfold insertErasures
  rw [dite_eq_left (retained mask j).property]
  simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]

/-- Physical output 2 is the erasure symbol. -/
def outputMask (y : Fin k → Fin 3) : Finset (Fin k) :=
  Finset.univ.filter (fun i => (y i).val < 2)

theorem outputMask_insertErasures (mask : Finset (Fin k)) (z : Fin mask.card → Fin 2) :
    outputMask (insertErasures mask z) = mask := by
  ext i
  simp only [outputMask, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ mask
  · rw [insertErasures, dite_eq_left hi]
    exact iff_of_true (z ((retained mask).symm ⟨i, hi⟩)).isLt hi
  · rw [insertErasures, dite_eq_right hi]
    exact iff_of_false (by decide) hi

/-- A ternary output sequence is equivalent to a mask and a binary sequence indexed
by the mask's cardinality. -/
noncomputable def maskOutputEquiv (k : ℕ) :
    (Σ mask : Finset (Fin k), Fin mask.card → Fin 2) ≃ (Fin k → Fin 3) :=
  Equiv.ofBijective (fun z => insertErasures z.1 z.2) (by
    constructor
    · rintro ⟨mask, z⟩ ⟨mask', z'⟩ h
      have heq : mask = mask' := by
        change insertErasures mask z = insertErasures mask' z' at h
        simpa [outputMask_insertErasures] using congrArg outputMask h
      subst mask'
      congr 1
      funext j
      apply Fin.ext
      have hj := congrFun h (retained mask j).val
      change insertErasures mask z (retained mask j) =
        insertErasures mask z' (retained mask j) at hj
      rw [insertErasures_kept, insertErasures_kept] at hj
      exact congrArg (fun y : Fin 3 => y.val) hj
    · intro y
      let m := outputMask y
      let z : Fin m.card → Fin 2 := fun j =>
        ⟨(y (retained m j)).val, (Finset.mem_filter.mp (retained m j).property).2⟩
      refine ⟨⟨m, z⟩, ?_⟩
      funext i
      change insertErasures m z i = y i
      by_cases hi : i ∈ m
      · rw [insertErasures, dite_eq_left hi]
        apply Fin.ext
        simp only [binaryOutput, z, Fin.val_castLE, OrderIso.apply_symm_apply]
      · rw [insertErasures, dite_eq_right hi]
        have h₁ : ¬ (y i).val < 2 :=
          fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact Fin.ext (by have := (y i).isLt; omega))

/-- A compressed strategy runs the original encoder at each retained time, with the prescribed
erasure symbols inserted in its feedback history. -/
def compressStrategy {X : Type*} (mask : Finset (Fin k))
    (s : MACFeedbackStrat k X (Fin 3)) : MACFeedbackStrat mask.card X (Fin 2) :=
  fun t h =>
    let current := retained mask t
    s current (fun j =>
      let previous : Fin k := ⟨j.val, j.isLt.trans current.val.isLt⟩
      if hj : previous ∈ mask then
        let pos := (retained mask).symm ⟨previous, hj⟩
        have hpos : pos < t := by
          rw [← (retained mask).symm_apply_apply t]
          exact (retained mask).symm.strictMono (show (⟨previous, hj⟩ : mask) < current from j.isLt)
        binaryOutput (h ⟨pos.val, hpos⟩)
      else 2)

private theorem compressStrategy_apply {X : Type*} (mask : Finset (Fin k))
    (s : MACFeedbackStrat k X (Fin 3)) (z : Fin mask.card → Fin 2) (t : Fin mask.card) :
    compressStrategy mask s t (fun j => z ⟨j.val, j.isLt.trans t.isLt⟩) =
      s (retained mask t)
        (fun j => insertErasures mask z ⟨j.val, j.isLt.trans (retained mask t).val.isLt⟩) := by
  unfold compressStrategy
  rfl

open Classical in
/-- For every input strategy pair, the likelihood of an output with a fixed half-erasure mask
is the compressed channel likelihood times the mask probability `2 ^ (-k)`. -/
theorem half_mask_transition (W : MACChannel (Fin 2) (Fin 2) (Fin 2))
    (mask : Finset (Fin k)) (s t : MACFeedbackStrat k (Fin 2) (Fin 3))
    (z : Fin mask.card → Fin 2) :
    strategyLikelihood (thinBinary W (1 / 2) (by norm_num) (by norm_num))
        (s, t) (insertErasures mask z) =
      (1 / 2 : ℝ) ^ k *
        strategyLikelihood W (compressStrategy mask s, compressStrategy mask t) z := by
  let out := insertErasures mask z
  let symbol (i : Fin k) :=
    (s i (fun j => out ⟨j.val, j.isLt.trans i.isLt⟩),
      t i (fun j => out ⟨j.val, j.isLt.trans i.isLt⟩))
  let f (i : Fin k) := if hi : i ∈ mask then
    W.trans (symbol i) (z ((retained mask).symm ⟨i, hi⟩)) else 1
  have huse (i : Fin k) :
      (thinBinary W (1 / 2) (by norm_num) (by norm_num)).trans
          (symbol i) (out i) = (1 / 2) * f i := by
    by_cases hi : i ∈ mask
    · simp only [f, out, insertErasures, dite_eq_left hi, thinBinary]
      have hy : (binaryOutput (z ((retained mask).symm ⟨i, hi⟩))).val < 2 :=
        (z ((retained mask).symm ⟨i, hi⟩)).isLt
      rw [dite_eq_left hy]
      rfl
    · have hy : ¬ (2 : Fin 3).val < 2 := by decide
      simp only [f, out, insertErasures, dite_eq_right hi, thinBinary, dite_eq_right hy]
      norm_num
  have hfilter : (∏ i : Fin k, f i) = ∏ i ∈ mask, f i := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    exact dite_eq_right hi
  simp only [strategyLikelihood]
  change (∏ i, (thinBinary W (1 / 2) (by norm_num) (by norm_num)).trans (symbol i) (out i)) = _
  simp_rw [huse, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hfilter]
  congr 1
  rw [← Finset.prod_coe_sort, ← (retained mask).toEquiv.prod_comp (fun i : mask => f i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  change f (retained mask i).val = _
  simp only [f, dite_eq_left (retained mask i).property, Subtype.coe_eta,
    OrderIso.symm_apply_apply, compressStrategy_apply, symbol, out]

open Classical in
/-- The total mass for a fixed mask is independent of the strategy pair. -/
theorem half_mask_mass (W : MACChannel (Fin 2) (Fin 2) (Fin 2))
    (mask : Finset (Fin k)) (s t : MACFeedbackStrat k (Fin 2) (Fin 3)) :
    (∑ z : Fin mask.card → Fin 2,
      strategyLikelihood (thinBinary W (1 / 2) (by norm_num) (by norm_num))
        (s, t) (insertErasures mask z)) = (1 / 2 : ℝ) ^ k := by
  simp_rw [half_mask_transition, ← Finset.mul_sum]
  have hmass : (∑ z, strategyLikelihood W (compressStrategy mask s, compressStrategy mask t) z) = 1 :=
    Bridge.feedbackCausalProd_sum_one mask.card
      (fun i h y => W.trans (compressStrategy mask s i h, compressStrategy mask t i h) y)
      (fun _ _ => W.sum_one _)
  rw [hmass, mul_one]

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.half_mask_transition,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.half_mask_mass] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
