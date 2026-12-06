import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.TaggedSplit

/-!
# Erasing all fixed-block deletion tags

An arbitrary tuple of full blocks and one remainder can be split at the
input boundaries. Concatenation pushes forward the tagged product row to
the deletion row of the concatenated input.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

/-- Length of a sequence of (t) blocks and one remainder. -/
abbrev blockLength (b r : ℕ) : ℕ → ℕ
  | 0 => r
  | t + 1 => b + blockLength b r t

theorem blockLength_eq (b r t : ℕ) : blockLength b r t = t * b + r := by
  induction t with
  | zero => simp [blockLength]
  | succ t ih => simp [blockLength, ih, Nat.succ_mul, Nat.add_left_comm, Nat.add_comm]

/-- Erase the observed boundaries. -/
def concatBlockTraces {b r : ℕ} : (t : ℕ) → (Fin t → Trace b) → Trace r → Trace (blockLength b r t)
  | 0, _, y => y
  | t + 1, y, yr => appendTrace (y 0, concatBlockTraces t (fun j => y j.succ) yr)

/-- Input formed from fixed-length blocks and a remainder. -/
def concatBlockInputs {b : ℕ} : (t : ℕ) → (Fin t → Fin b → Bool) → List Bool → List Bool
  | 0, _, u => u
  | t + 1, x, u => List.ofFn (x 0) ++ concatBlockInputs t (fun j => x j.succ) u

theorem concatBlockInputs_length {b r t : ℕ} (x : Fin t → Fin b → Bool)
    (u : List Bool) (hu : u.length = r) : (concatBlockInputs t x u).length = blockLength b r t := by
  induction t with
  | zero => exact hu
  | succ t ih => simp [concatBlockInputs, blockLength, ih]

theorem deletionProb_concatBlockTraces (d : ℝ) {b r t : ℕ} (x : Fin t → Fin b → Bool)
    (u : List Bool) (hu : u.length = r) (y : Trace (blockLength b r t)) :
    (∑ a : (Fin t → Trace b) × Trace r, if concatBlockTraces t a.1 a.2 = y then
      (∏ j, deletionProb d (List.ofFn (x j)) (traceList (a.1 j))) *
        deletionProb d u (traceList a.2) else 0) =
      deletionProb d (concatBlockInputs t x u) (traceList y) := by
  classical
  induction t with
  | zero =>
    rw [Fintype.sum_prod_type]
    change Trace r at y
    simp [concatBlockTraces, concatBlockInputs]
  | succ t ih =>
    change Trace (b + blockLength b r t) at y
    let e : (Trace b × (Fin t → Trace b)) × Trace r ≃
        (Fin (t + 1) → Trace b) × Trace r :=
      (Fin.consEquiv (fun _ : Fin (t + 1) => Trace b)).prodCongr (Equiv.refl _)
    rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [e, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, concatBlockTraces, concatBlockInputs]
    let x' : Fin t → Fin b → Bool := fun j => x j.succ
    let A (a : Trace b) := deletionProb d (List.ofFn (x 0)) (traceList a)
    let D (z : (Fin t → Trace b) × Trace r) :=
      (∏ j, deletionProb d (List.ofFn (x' j)) (traceList (z.1 j))) * deletionProb d u (traceList z.2)
    let C (z : (Fin t → Trace b) × Trace r) := concatBlockTraces t z.1 z.2
    rw [← deletionProb_taggedSplit d (List.ofFn (x 0)) (concatBlockInputs t x' u)
      (by simp) (concatBlockInputs_length x' u hu).le y, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_assoc]
    have hprod := Fintype.sum_prod_type (fun z : (Fin t → Trace b) × Trace r =>
      if appendTrace (a, C z) = y then A a * D z else 0)
    refine hprod.symm.trans ?_
    have hsplit (z : (Fin t → Trace b) × Trace r) :
        (if appendTrace (a, C z) = y then A a * D z else 0) =
        ∑ w : Trace (blockLength b r t), if appendTrace (a, w) = y then
          if C z = w then A a * D z else 0 else 0 := by
      rw [Finset.sum_eq_single (C z)]
      · simp
      · intro w _ hw
        simp [Ne.symm hw]
      · simp
    simp only [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : appendTrace (a, w) = y
    · simp only [hw, ite_true]
      have hh (z : (Fin t → Trace b) × Trace r) :
          (if C z = w then A a * D z else 0) = A a * (if C z = w then D z else 0) := by
        by_cases hz : C z = w <;> simp [hz]
      simp_rw [hh, ← Finset.mul_sum]
      congr 1
      exact ih x' w
    · simp [hw]

/-- Split any input of the prescribed length into full blocks and a remainder. -/
theorem exists_concatBlockInputs {b r t : ℕ} (l : List Bool)
    (hl : l.length = blockLength b r t) :
    ∃ (x : Fin t → Fin b → Bool) (u : List Bool), u.length = r ∧ concatBlockInputs t x u = l := by
  induction t generalizing l with
  | zero => exact ⟨Fin.elim0, l, hl, rfl⟩
  | succ t ih =>
    change l.length = b + blockLength b r t at hl
    have htake : (l.take b).length = b := by simp [List.length_take, hl]
    have hdrop : (l.drop b).length = blockLength b r t := by simp [hl]
    obtain ⟨x, u, hu, hx⟩ := ih (l.drop b) hdrop
    let first (i : Fin b) := (l.take b).get (Fin.cast htake.symm i)
    have hf : List.ofFn first = l.take b := by
      rw [← List.ofFn_get (l.take b)]
      exact (List.ofFn_congr htake (l.take b).get).symm
    refine ⟨Fin.cons first x, u, hu, ?_⟩
    simp [concatBlockInputs, hf, hx]

/-- The concatenation at a length specified by a block decomposition. -/
def blockTraceAtLength {b r t n : ℕ} (h : blockLength b r t = n)
    (z : (Fin t → Trace b) × Trace r) : Trace n :=
  packTrace (traceList (concatBlockTraces t z.1 z.2))
    ((traceList_length_le _).trans h.le)

@[simp] theorem traceList_blockTraceAtLength {b r t n : ℕ} (h : blockLength b r t = n)
    (z : (Fin t → Trace b) × Trace r) :
    traceList (blockTraceAtLength h z) = traceList (concatBlockTraces t z.1 z.2) :=
  traceList_packTrace _ _

/-- Exact deletion pushforward when the given word length is expressed as a
quotient and remainder. -/
theorem deletionProb_blockTraceAtLength (d : ℝ) {b r t n : ℕ}
    (h : blockLength b r t = n) (x : Fin t → Fin b → Bool)
    (u : List Bool) (hu : u.length = r) (y : Trace n) :
    (∑ z : (Fin t → Trace b) × Trace r, if blockTraceAtLength h z = y then
      (∏ j, deletionProb d (List.ofFn (x j)) (traceList (z.1 j))) *
        deletionProb d u (traceList z.2) else 0) =
      deletionProb d (concatBlockInputs t x u) (traceList y) := by
  let y' : Trace (blockLength b r t) := packTrace (traceList y)
    ((traceList_length_le y).trans h.symm.le)
  have hy : traceList y' = traceList y := traceList_packTrace _ _
  have heq (z) : blockTraceAtLength h z = y ↔ concatBlockTraces t z.1 z.2 = y' := by
    rw [← traceList_injective.eq_iff, ← traceList_injective.eq_iff]
    simp only [traceList_blockTraceAtLength, hy]
  simp_rw [heq, deletionProb_concatBlockTraces d x u hu, hy]

/-- At a fixed received trace, the candidate partitions inject into their
length vectors. Padding lengths are at most the full block length. -/
theorem card_blockTrace_partitions_le {b r t n : ℕ} (h : blockLength b r t = n)
    (hr : r ≤ b) (y : Trace n) :
    (Finset.univ.filter (fun z : (Fin t → Trace b) × Trace r => blockTraceAtLength h z = y)).card
      ≤ (b + 1) ^ (t + 1) := by
  classical
  let lengths (z : (Fin t → Trace b) × Trace r) : Fin (t + 1) → Fin (b + 1) :=
    Fin.cons (Fin.castLE (by omega : r + 1 ≤ b + 1) z.2.1) (fun i => (z.1 i).1)
  have injectOn : ∀ z w : (Fin t → Trace b) × Trace r,
      concatBlockTraces t z.1 z.2 = concatBlockTraces t w.1 w.2 →
      lengths z = lengths w → z = w := by
    intro z w hz hlen
    have hleft (i : Fin t) : (z.1 i).1.val = (w.1 i).1.val := by
      simpa [lengths] using congrArg Fin.val (congrFun hlen i.succ)
    clear hlen
    have haux : ∀ (k : ℕ) (v v' : Fin k → Trace b),
      (∀ i, (v i).1.val = (v' i).1.val) →
      traceList (concatBlockTraces k v z.2) = traceList (concatBlockTraces k v' w.2) →
      v = v' ∧ z.2 = w.2 := by
      intro k
      induction k with
      | zero =>
        intro v v' _ hcat
        exact ⟨Subsingleton.elim _ _, traceList_injective hcat⟩
      | succ k ih =>
        intro v v' hlen hcat
        have happ : traceList (v 0) ++ traceList (concatBlockTraces k (fun i => v i.succ) z.2) =
            traceList (v' 0) ++ traceList (concatBlockTraces k (fun i => v' i.succ) w.2) := by
          simpa only [concatBlockTraces, traceList_appendTrace] using hcat
        have hn : (traceList (v 0)).length = (traceList (v' 0)).length := by
          simpa using hlen 0
        have h0 : v 0 = v' 0 := by
          apply traceList_injective
          have hh := congrArg (List.take ((traceList (v 0)).length)) happ
          calc
            _ = (traceList (v 0) ++ traceList (concatBlockTraces k (fun i => v i.succ) z.2)).take
                (traceList (v 0)).length := by simp
            _ = _ := hh.trans (by rw [hn]; simp)
        rw [h0, List.append_cancel_left_eq] at happ
        obtain ⟨hnext, hr⟩ := ih (fun i => v i.succ) (fun i => v' i.succ)
          (fun i => hlen i.succ) happ
        exact ⟨funext fun i => Fin.cases h0 (congrFun hnext) i, hr⟩
    obtain ⟨hblocks, hrem⟩ := haux t z.1 w.1 hleft (congrArg traceList hz)
    exact Prod.ext hblocks hrem
  classical
  let S := Finset.univ.filter (fun z : (Fin t → Trace b) × Trace r => blockTraceAtLength h z = y)
  have hj : Set.InjOn lengths (↑S : Set ((Fin t → Trace b) × Trace r)) := by
    intro z hz w hw hl
    have hz' := (Finset.mem_filter.mp (show z ∈ S from hz)).2
    have hw' := (Finset.mem_filter.mp (show w ∈ S from hw)).2
    apply injectOn z w _ hl
    apply traceList_injective
    simpa only [traceList_blockTraceAtLength] using congrArg traceList (hz'.trans hw'.symm)
  have hc := Finset.card_image_of_injOn (s := S) hj
  rw [← hc]
  simpa using (S.image lengths).card_le_univ

run_cmd do
  for decl in [``blockLength_eq, ``concatBlockInputs_length, ``deletionProb_concatBlockTraces,
      ``exists_concatBlockInputs, ``deletionProb_blockTraceAtLength,
      ``card_blockTrace_partitions_le] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
