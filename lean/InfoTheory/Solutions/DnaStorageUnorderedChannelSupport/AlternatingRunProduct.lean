import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.AlternatingRunChannel
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.RunTagVector

/-!
# Product run-length channel and its frozen deletion observation
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

open Bridge
open Known.Operational (probDist_eq_of_pmf)

private theorem piProdDist_map_coordwise {A B : Type*} [Fintype A] [Fintype B]
    (n : ℕ) (P : Fin n → ProbDist A) (f : A → B) :
    (piProdDist P).map (fun x i => f (x i)) = piProdDist (fun i => (P i).map f) := by
  classical
  apply probDist_eq_of_pmf
  intro y
  simp only [ProbDist.map, piProdDist]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : (fun i => f (x i)) = y
  · simp [h, congrFun h]
  · obtain ⟨i, hi⟩ : ∃ i, f (x i) ≠ y i := by
      by_contra! h'
      exact h (funext h')
    rw [ite_eq_right h]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

def runBlocksInputList {k m : ℕ} (x : Fin m → Bool) : List Bool :=
  concatBlockInputs m (fun i => alternatingRunInput k (x i)) []

def runBlocksInput {k m : ℕ} (x : Fin m → Bool) : Fin (m * (5 * k)) → Bool :=
  let l := @runBlocksInputList k m x
  have hl : l.length = m * (5 * k) := by
    simpa [l, runBlocksInputList, blockLength_eq] using
      (concatBlockInputs_length (r := 0) (fun i => alternatingRunInput k (x i)) [] rfl)
  fun i => l.get (Fin.cast hl.symm i)

private theorem runBlocksInput_list {k m : ℕ} (x : Fin m → Bool) :
    List.ofFn (@runBlocksInput k m x) = @runBlocksInputList k m x := by
  unfold runBlocksInput
  have hl : (@runBlocksInputList k m x).length = m * (5 * k) := by
    simpa [runBlocksInputList, blockLength_eq] using
      (concatBlockInputs_length (r := 0) (fun i => alternatingRunInput k (x i)) [] rfl)
  exact (List.ofFn_congr hl _).symm.trans (List.ofFn_get (@runBlocksInputList k m x))

private def emptyTrace : Trace 0 := packTrace [] (by simp)

private theorem traceZero_eq (z : Trace 0) : z = emptyTrace := by
  apply traceList_injective
  rw [emptyTrace, traceList_packTrace]
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (traceList_length_le z))

def runBlocksTrace {k m : ℕ} (z : Fin m → RunPair k) : Trace (m * (5 * k)) :=
  blockTraceAtLength (by rw [blockLength_eq, Nat.add_zero]) (fun i => runPairTrace k (z i), emptyTrace)

theorem runBlocksTrace_row {k m : ℕ} (d : ℝ) (hd : 1 - d ∈ Set.Icc 0 1)
    (x : Fin m → Bool) (y : Trace (m * (5 * k))) :
    ((piProdDist fun i => runPairRow k (x i) d hd).map runBlocksTrace).pmf y =
      deletionProb d (List.ofFn (@runBlocksInput k m x)) (traceList y) := by
  let hlen : blockLength (5 * k) 0 m = m * (5 * k) := by rw [blockLength_eq, Nat.add_zero]
  let f := blockTraceAtLength hlen
  let C (zs : Fin m → Trace (5 * k)) := f (zs, emptyTrace)
  have hcomp : @runBlocksTrace k m = C ∘ (fun z i => runPairTrace k (z i)) := rfl
  rw [hcomp, ← map_comp_eq, piProdDist_map_coordwise, runBlocksInput_list]
  have h := deletionProb_blockTraceAtLength d hlen (fun i => alternatingRunInput k (x i)) [] rfl y
  rw [Fintype.sum_prod_type] at h
  have hempty : deletionProb d [] (traceList emptyTrace) = 1 := by simp [emptyTrace, deletionProb, subseqCount]
  have hsingle (a : Fin m → Trace (5 * k)) :
      (∑ b : Trace 0, if f (a, b) = y then
        (∏ j, deletionProb d (List.ofFn (alternatingRunInput k (x j))) (traceList (a j))) *
          deletionProb d [] (traceList b) else 0) =
        if C a = y then ∏ j, deletionProb d (List.ofFn (alternatingRunInput k (x j))) (traceList (a j))
        else 0 := by
    rw [Finset.sum_eq_single emptyTrace]
    · simp [C, hempty]
    · intro b _ hb
      exact (hb (traceZero_eq b)).elim
    · simp
  simp_rw [← show f = blockTraceAtLength hlen from rfl, hsingle] at h
  let rows (i : Fin m) := (runPairRow k (x i) d hd).map (runPairTrace k)
  let output := piProdDist rows
  change (output.map C).pmf y = _
  calc
    _ = ∑ a : Fin m → Trace (5 * k), if C a = y then
        ∏ i, deletionProb d (List.ofFn (alternatingRunInput k (x i))) (traceList (a i)) else 0 := by
      simp only [ProbDist.map]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : C a = y
      · rw [ite_eq_left ha, ite_eq_left ha]
        change (∏ i, (rows i).pmf (a i)) = _
        exact Finset.prod_congr rfl fun i _ => runPairRow_trace k (x i) d hd (a i)
      · simp [ha]
    _ = _ := h

/-- Flatten the pair of run lengths in each symbol in their original order. -/
def flattenRunPairs {k m : ℕ} (z : Fin m → RunPair k) (i : Fin (m * 2)) : RunLength k :=
  let p := z ⟨i.val / 2, by omega⟩
  if i.val % 2 = 0 then p.1 else p.2

private theorem flattenRunPairs_values {k m : ℕ} (z : Fin m → RunPair k) :
    runValueList (flattenRunPairs z) =
      (List.ofFn fun i => [(z i).1.val, (z i).2.val]).flatten := by
  rw [runValueList, List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [List.ofFn_succ, List.ofFn_succ]
  have h₀ : (⟨(i.val * 2 + 0) / 2, by omega⟩ : Fin m) = i := Fin.ext (by change _ / 2 = i.val; omega)
  have h₁ : (⟨(i.val * 2 + 1) / 2, by omega⟩ : Fin m) = i := Fin.ext (by change _ / 2 = i.val; omega)
  simp [flattenRunPairs, h₀, h₁, show (i.val * 2 + 1) % 2 = 1 by omega]

theorem runBlocksTrace_list {k m : ℕ} (z : Fin m → RunPair k)
    (h : ∀ i, (z i).1.val + (z i).2.val ≤ 5 * k) :
    traceList (runBlocksTrace z) = alternatingTrace false (runValueList (flattenRunPairs z)) := by
  rw [flattenRunPairs_values, runBlocksTrace, traceList_blockTraceAtLength]
  induction m with
  | zero => simp [concatBlockTraces, emptyTrace, alternatingTrace]
  | succ m ih =>
    rw [List.ofFn_succ]
    simp only [List.flatten, List.cons_append, List.nil_append, alternatingTrace,
      concatBlockTraces, traceList_appendTrace, runPairTrace_list _ (h 0)]
    rw [ih _ (fun i => h i.succ)]
    simp [alternatingTrace, List.append_assoc]

/-- If all pairs satisfy the block-length bound, the trace and the tags
determine the original pairs of run lengths. -/
def recoverRunPairs {k m : ℕ}
    (y : Trace (m * (5 * k)) × (Fin (m * 2) → Option (RunLength k))) : Fin m → RunPair k :=
  let l := restoreRuns false (traceList y.1) (List.ofFn fun i => (y.2 i).map Fin.val)
  let read (i : ℕ) : RunLength k :=
    if h : l[i]?.getD 0 < 4 * k + 1 then ⟨l[i]?.getD 0, h⟩ else 0
  fun i => (read (i.val * 2), read (i.val * 2 + 1))

theorem recoverRunPairs_eq {k m : ℕ} (z : Fin m → RunPair k)
    (h : ∀ i, (z i).1.val + (z i).2.val ≤ 5 * k) :
    recoverRunPairs (runBlocksTrace z, runTagVector (flattenRunPairs z)) = z := by
  funext i
  have hrestore := restoreRuns_runTagVector false (flattenRunPairs z)
  unfold recoverRunPairs
  rw [runBlocksTrace_list z h, hrestore]
  apply Prod.ext <;> apply Fin.ext
  · have hi : i.val * 2 < m * 2 := by omega
    have hv : (runValueList (flattenRunPairs z))[i.val * 2]? = some (z i).1.val := by
      rw [runValueList, List.getElem?_ofFn]
      have hidx : (⟨i.val * 2 / 2, by omega⟩ : Fin m) = i := Fin.ext (by change _ / 2 = i.val; omega)
      simp [hi, flattenRunPairs, hidx]
    simp [hv, (z i).1.isLt]
  · have hi : i.val * 2 + 1 < m * 2 := by omega
    have hv : (runValueList (flattenRunPairs z))[i.val * 2 + 1]? = some (z i).2.val := by
      rw [runValueList, List.getElem?_ofFn]
      have hidx : (⟨(i.val * 2 + 1) / 2, by omega⟩ : Fin m) = i := Fin.ext (by change _ / 2 = i.val; omega)
      simp [hi, flattenRunPairs, hidx, show (i.val * 2 + 1) % 2 = 1 by omega]
    simp [hv, (z i).2.isLt]

run_cmd do
  for decl in [``runBlocksTrace_row, ``runBlocksTrace_list, ``recoverRunPairs_eq] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
