module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TreeController
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.RouteBranching
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.BranchDecision

@[expose] public section

open MeasureTheory Set
open scoped InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {H A : Type*} [Fintype H] [DecidableEq H] [MeasurableSpace H]
  [MeasurableSingletonClass H]

namespace TreeTopology

variable {a₀ : A} (t : TreeTopology H A a₀)

/-- Representatives are interchangeable exactly while their historical
prefixes agree. -/
def branchPool (i : H) (n : ℕ) : Finset H :=
  Finset.univ.filter (fun j => (t.path j).take n = (t.path i).take n)

@[simp] theorem mem_branchPool {i j : H} {n : ℕ} :
    j ∈ t.branchPool i n ↔ (t.path j).take n = (t.path i).take n := by
  simp [branchPool]

theorem self_mem_branchPool (i : H) (n : ℕ) : i ∈ t.branchPool i n := by simp

theorem branchPool_congr {i j : H} {n : ℕ} (h : j ∈ t.branchPool i n) :
    t.branchPool j n = t.branchPool i n := by
  ext k
  rw [mem_branchPool,mem_branchPool,(t.mem_branchPool).mp h]

theorem all_share_root (i j : H) : j ∈ t.branchPool i 1 := by
  have hs (h : H) : (t.path h).take 1 = [0] := by
    cases hh : t.path h with
    | nil => have hr := t.root h; simp [hh] at hr
    | cons u us =>
      have hu := t.root h
      simp [hh] at hu
      simp [hh,hu]
  exact (t.mem_branchPool).mpr ((hs j).trans (hs i).symm)

theorem path_length_pos (i : H) : 0 < (t.path i).length := by
  cases h : t.path i with
  | nil => have hi := t.root i; simp [h] at hi
  | cons u us => simp

/-- The next child is its full prefix, so equal child selections preserve
every sampled action and dwell on the traversed portion. -/
def chooseBranch (i : H) (k : ℕ) (score : TreeScore H) : H :=
  selectAccepted (t.branchPool i (k+1))
    (fun j => ∀ h ∈ t.branchPool i (k+1),
      (t.path h).take (k+2) ≠ (t.path j).take (k+2) → 0 < score (j,h)) i

theorem measurable_chooseBranch (i : H) (k : ℕ) :
    Measurable (t.chooseBranch i k) := by
  classical
  let pool := t.branchPool i (k+1)
  let pass (j : H) : Set (TreeScore H) := {score |
    ∀ h ∈ pool, (t.path h).take (k+2) ≠ (t.path j).take (k+2) → 0 < score (j,h)}
  refine measurable_selectAccepted pool pass (fun j => ?_) i
  have he : pass j = ⋂ h : {h // h ∈ pool ∧
      (t.path h).take (k+2) ≠ (t.path j).take (k+2)}, {s | 0 < s (j,h.val)} := by
    ext s
    simp [pass]
  rw [he]
  exact MeasurableSet.iInter fun h => measurableSet_lt measurable_const (measurable_pi_apply (j,h.val))

theorem chooseBranch_mem (i : H) (k : ℕ) (score : TreeScore H) :
    t.chooseBranch i k score ∈ t.branchPool i (k+1) :=
  selectAccepted_mem _ _ _ (Or.inl (t.self_mem_branchPool i (k+1)))

/-- If the true label defeats all labels in the other current children,
the selected representative belongs to the true child. -/
theorem chooseBranch_correct (i j : H) (k : ℕ) (score : TreeScore H)
    (hi : i ∈ t.branchPool j (k+1))
    (hAnti : ∀ h : H, score (i,h) + score (h,i) = 0)
    (hWin : ∀ h ∈ t.branchPool j (k+1),
      (t.path h).take (k+2) ≠ (t.path i).take (k+2) → 0 < score (i,h)) :
    (t.path (t.chooseBranch j k score)).take (k+2) = (t.path i).take (k+2) := by
  classical
  let pool := t.branchPool j (k+1)
  let pass (a : H) := ∀ h ∈ pool,
    (t.path h).take (k+2) ≠ (t.path a).take (k+2) → 0 < score (a,h)
  let b := t.chooseBranch j k score
  by_contra hNe
  obtain ⟨hb,hWin'⟩ : b ∈ pool ∧ pass b :=
    selectAccepted_spec pool pass j ⟨i,hi,hWin⟩
  have hpos := hWin b hb hNe
  have hneg := hWin' i hi (fun he => hNe he.symm)
  linarith only [hAnti b,hpos,hneg]

/-- At a terminal node a candidate must beat every rival by the confidence
threshold, even a rival whose assigned route has already diverged. -/
def verifyScore (threshold : ℝ) (score : TreeScore H) (i : H) : Prop :=
  ∀ j, j ≠ i → threshold ≤ score (i,j)

theorem measurableSet_verifyScore (threshold : ℝ) (i : H) :
    MeasurableSet {score | verifyScore threshold score i} := by
  have h : {score | verifyScore threshold score i} =
      ⋂ j : {j // j ≠ i}, {score | threshold ≤ score (i,j.val)} := by
    ext score
    simp [verifyScore]
  rw [h]
  exact MeasurableSet.iInter fun j =>
    measurableSet_le measurable_const (measurable_pi_apply (i,j.val))

open Classical in
def verifyLeaf (threshold : ℝ) (i : H) (k : ℕ) (score : TreeScore H) : Option H :=
  if ∃ j ∈ t.branchPool i (k+1), verifyScore threshold score j
  then some (selectAccepted (t.branchPool i (k+1)) (verifyScore threshold score) i)
  else none

theorem measurable_verifyLeaf (threshold : ℝ) (i : H) (k : ℕ) :
    Measurable (t.verifyLeaf threshold i k) := by
  classical
  let pool := t.branchPool i (k+1)
  let pass (j : H) : Set (TreeScore H) := {s | verifyScore threshold s j}
  have he : {s | ∃ j ∈ pool, verifyScore threshold s j} =
      ⋃ j : {j // j ∈ pool}, pass j.val := by
    ext s
    simp [pass]
  have hMeas := measurable_selectAccepted pool pass (measurableSet_verifyScore threshold) i
  have hset : MeasurableSet {s | ∃ j ∈ pool, verifyScore threshold s j} := by
    rw [he]
    exact MeasurableSet.iUnion fun j => measurableSet_verifyScore threshold j.val
  have hSome : Measurable (fun s : TreeScore H =>
      some (selectAccepted pool (verifyScore threshold s) i)) :=
    (measurable_of_countable (some : H → Option H)).comp hMeas
  have hm : Measurable (fun s : TreeScore H =>
      if ∃ j ∈ pool, verifyScore threshold s j
      then some (selectAccepted pool (verifyScore threshold s) i) else (none : Option H)) :=
    hSome.ite hset (measurable_const (a := (none : Option H)))
  convert hm using 1
  funext score
  by_cases ht : ∃ j ∈ t.branchPool i (k+1), verifyScore threshold score j <;>
    simp [verifyLeaf,pool,ht]

theorem verifyLeaf_passes (threshold : ℝ) (i : H) (k : ℕ) (score : TreeScore H)
    {j : H} (hj : t.verifyLeaf threshold i k score = some j) :
    verifyScore threshold score j := by
  classical
  unfold verifyLeaf at hj
  split at hj
  · obtain ⟨rfl⟩ := hj
    exact (selectAccepted_spec _ _ _ (by assumption)).2
  · simp at hj

theorem verifyLeaf_ne_none (threshold : ℝ) (i : H) (k : ℕ) (score : TreeScore H)
    {j : H} (hj : j ∈ t.branchPool i (k+1)) (hPass : verifyScore threshold score j) :
    t.verifyLeaf threshold i k score ≠ none := by
  classical
  unfold verifyLeaf
  split
  · simp
  · rename_i hNone
    exact False.elim (hNone ⟨j,hj,hPass⟩)

end TreeTopology

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
