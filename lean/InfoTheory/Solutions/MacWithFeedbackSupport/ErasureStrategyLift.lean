import InfoTheory.Solutions.MacWithFeedbackSupport.ErasureMask

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)

private abbrev physicalTime {k : ℕ} (s : Finset (Fin k)) := s.orderIsoOfFin rfl

/-- Run a binary strategy on the retained uses, with a fixed input after it finishes. -/
def liftErasureStrategy {X : Type*} {m k : ℕ} (idle : X)
    (s : MACFeedbackStrat m X (Fin 2)) : MACFeedbackStrat k X (Fin 3) :=
  fun i y =>
    let mask := outputMask y
    if h : mask.card < m then
      s ⟨mask.card, h⟩ fun j =>
        ⟨(y (physicalTime mask j)).val,
          (Finset.mem_filter.mp (physicalTime mask j).property).2⟩
    else idle

/-- Extend a strategy with fixed inputs, leaving its first (m) decisions intact. -/
def extendStrategy {X Y : Type*} {m k : ℕ} (idle : X)
    (s : MACFeedbackStrat m X Y) : MACFeedbackStrat k X Y :=
  fun i h => if h' : i.val < m then s ⟨i.val, h'⟩ h else idle

private def earlierIndex {k : ℕ} (mask : Finset (Fin k)) (i : Fin mask.card)
    (j : Fin i.val) : Fin (physicalTime mask i).val.val :=
  ⟨(physicalTime mask ⟨j.val, j.isLt.trans i.isLt⟩).val.val,
    (physicalTime mask).strictMono j.isLt⟩

private theorem earlierIndex_strictMono {k : ℕ} (mask : Finset (Fin k)) (i : Fin mask.card) :
    StrictMono (earlierIndex mask i) :=
  fun _ _ h => (physicalTime mask).strictMono h

private def expandHistory {k : ℕ} (mask : Finset (Fin k)) (i : Fin mask.card)
    (h : Fin i.val → Fin 2) (j : Fin (physicalTime mask i).val.val) : Fin 3 :=
  let prev : Fin k := ⟨j.val, j.isLt.trans (physicalTime mask i).val.isLt⟩
  if hj : prev ∈ mask then
    let t := (physicalTime mask).symm ⟨prev, hj⟩
    have ht : t < i := by
      rw [← (physicalTime mask).symm_apply_apply i]
      exact (physicalTime mask).symm.strictMono (show (⟨prev, hj⟩ : mask) < physicalTime mask i from j.isLt)
    (h ⟨t.val, ht⟩).castLE (by decide)
  else 2

private theorem earlierMask_mem {k : ℕ} (mask : Finset (Fin k)) (i : Fin mask.card)
    (h : Fin i.val → Fin 2) (j : Fin (physicalTime mask i).val.val) :
    j ∈ outputMask (expandHistory mask i h) ↔
      (⟨j.val, j.isLt.trans (physicalTime mask i).val.isLt⟩ : Fin k) ∈ mask := by
  simp only [outputMask, Finset.mem_filter, Finset.mem_univ, true_and, expandHistory]
  split_ifs with hm
  · exact iff_of_true (show (h _).val < 2 from (h _).isLt) hm
  · exact iff_of_false (by decide) hm

private theorem earlierIndex_mem {k : ℕ} (mask : Finset (Fin k)) (i : Fin mask.card)
    (h : Fin i.val → Fin 2) (j : Fin i.val) :
    earlierIndex mask i j ∈ outputMask (expandHistory mask i h) :=
  (earlierMask_mem mask i h _).mpr (physicalTime mask ⟨j.val, j.isLt.trans i.isLt⟩).property

private theorem earlierIndex_surj {k : ℕ} (mask : Finset (Fin k)) (i : Fin mask.card)
    (h : Fin i.val → Fin 2) (j : Fin (physicalTime mask i).val.val)
    (hj : j ∈ outputMask (expandHistory mask i h)) :
    ∃ t : Fin i.val, earlierIndex mask i t = j := by
  let p : mask := ⟨⟨j.val, j.isLt.trans (physicalTime mask i).val.isLt⟩,
    (earlierMask_mem mask i h j).mp hj⟩
  let t := (physicalTime mask).symm p
  have ht : t < i := by
    dsimp [t]
    rw [← (physicalTime mask).symm_apply_apply i]
    exact (physicalTime mask).symm.strictMono (show p < physicalTime mask i from j.isLt)
  refine ⟨⟨t.val, ht⟩, Fin.ext ?_⟩
  change (physicalTime mask t).val.val = j.val
  rw [OrderIso.apply_symm_apply]

private theorem earlierMask_card {k : ℕ} (mask : Finset (Fin k)) (i : Fin mask.card)
    (h : Fin i.val → Fin 2) : (outputMask (expandHistory mask i h)).card = i.val := by
  calc
    _ = (Finset.univ : Finset (Fin i.val)).card := by
      symm
      exact Finset.card_bij (fun j _ => earlierIndex mask i j)
        (fun j _ => earlierIndex_mem mask i h j)
        (fun _ _ _ _ heq => (earlierIndex_strictMono mask i).injective heq)
        (fun j hj => by
          obtain ⟨t, ht⟩ := earlierIndex_surj mask i h j hj
          exact ⟨t, Finset.mem_univ _, ht⟩)
    _ = _ := by simp

private theorem expandHistory_apply {k : ℕ} (mask : Finset (Fin k)) (i : Fin mask.card)
    (h : Fin i.val → Fin 2) (j : Fin i.val) :
    (expandHistory mask i h (earlierIndex mask i j)).val = (h j).val := by
  unfold expandHistory
  have hm : (⟨(earlierIndex mask i j).val,
    (earlierIndex mask i j).isLt.trans (physicalTime mask i).val.isLt⟩ : Fin k) ∈ mask :=
    (physicalTime mask ⟨j.val, j.isLt.trans i.isLt⟩).property
  rw [dite_eq_left hm]
  change (h ⟨((physicalTime mask).symm
    (physicalTime mask ⟨j.val, j.isLt.trans i.isLt⟩)).val, _⟩).val = (h j).val
  simp only [OrderIso.symm_apply_apply, Fin.eta]

private theorem strategy_congr {X Y : Type*} {m a b : ℕ}
    (s : MACFeedbackStrat m X Y) (h : a = b) (ha : a < m) (hb : b < m)
    (y : Fin a → Y) (z : Fin b → Y) (hy : ∀ j, y j = z (Fin.cast h j)) :
    s ⟨a, ha⟩ y = s ⟨b, hb⟩ z := by
  subst b
  congr 1
  exact funext hy

/-- At every fixed erasure mask, lifting and then compressing retains the original
strategy decisions for each available use and inserts only idle inputs afterward. -/
theorem compress_liftErasureStrategy {X : Type*} {m k : ℕ} (idle : X)
    (s : MACFeedbackStrat m X (Fin 2)) (mask : Finset (Fin k)) :
    compressStrategy mask (liftErasureStrategy idle s) = extendStrategy idle s := by
  funext i h
  change liftErasureStrategy idle s (physicalTime mask i).val (expandHistory mask i h) =
    extendStrategy idle s i h
  let a := outputMask (expandHistory mask i h)
  have ha : a.card = i.val := earlierMask_card mask i h
  have hi : earlierIndex mask i = a.orderEmbOfFin ha :=
    Finset.orderEmbOfFin_unique ha (earlierIndex_mem mask i h) (earlierIndex_strictMono mask i)
  change (if hag : a.card < m then s ⟨a.card, hag⟩ (fun j =>
      ⟨(expandHistory mask i h (physicalTime a j)).val,
        (Finset.mem_filter.mp (physicalTime a j).property).2⟩) else idle) = _
  unfold extendStrategy
  split_ifs with hg hg' hg'
  · apply strategy_congr s ha
    intro j
    apply Fin.ext
    have hindex : earlierIndex mask i (Fin.cast ha j) = (physicalTime a j).val :=
      congrFun hi (Fin.cast ha j)
    change (expandHistory mask i h (physicalTime a j)).val = _
    exact (congrArg (fun t => (expandHistory mask i h t).val) hindex).symm.trans
      (expandHistory_apply mask i h (Fin.cast ha j))
  · omega
  · omega
  · rfl

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.compress_liftErasureStrategy
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
