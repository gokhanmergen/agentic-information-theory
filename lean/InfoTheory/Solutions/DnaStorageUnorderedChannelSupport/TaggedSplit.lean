import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.DeletionConcatenation
import Mathlib.Data.List.OfFn

/-!
# The finite tagged deletion channel

At a fixed input split, the decoder can concatenate the two independently
generated traces. The tagged channel pushes forward to the frozen channel,
including empty traces and splits at either endpoint.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

abbrev Trace (n : ℕ) := Σ k : Fin (n + 1), Fin k.val → Bool

def traceList {n : ℕ} (y : Trace n) : List Bool := List.ofFn y.2

@[simp] theorem traceList_length {n : ℕ} (y : Trace n) :
    (traceList y).length = y.1.val := by
  simp [traceList]

theorem traceList_length_le {n : ℕ} (y : Trace n) :
    (traceList y).length ≤ n := by
  simpa using Nat.le_of_lt_succ y.1.isLt

/-- Store a bounded list as an element of the frozen trace alphabet. -/
def packTrace {n : ℕ} (l : List Bool) (h : l.length ≤ n) : Trace n :=
  ⟨⟨l.length, Nat.lt_succ_of_le h⟩, l.get⟩

@[simp] theorem traceList_packTrace {n : ℕ} (l : List Bool) (h : l.length ≤ n) :
    traceList (packTrace l h) = l := List.ofFn_get l

theorem traceList_injective {n : ℕ} : Function.Injective (@traceList n) := by
  rintro ⟨⟨a, ha⟩, f⟩ ⟨⟨b, hb⟩, g⟩ h
  have hab : a = b := by simpa [traceList] using congrArg List.length h
  subst b
  have hfg : f = g := List.ofFn_injective h
  subst g
  rfl

/-- Erase the tag at the prescribed input split by concatenating the visible pieces. -/
def appendTrace {n m : ℕ} (yz : Trace n × Trace m) : Trace (n + m) :=
  packTrace (traceList yz.1 ++ traceList yz.2) (by
    simp only [List.length_append]
    exact Nat.add_le_add (traceList_length_le yz.1) (traceList_length_le yz.2))

@[simp] theorem traceList_appendTrace {n m : ℕ} (yz : Trace n × Trace m) :
    traceList (appendTrace yz) = traceList yz.1 ++ traceList yz.2 := by
  exact traceList_packTrace _ _

/-- The deletion row is the pushforward of the product row at the input split. -/
theorem deletionProb_taggedSplit (d : ℝ) {n m : ℕ} (x x' : List Bool)
    (hx : x.length ≤ n) (hx' : x'.length ≤ m) (y : Trace (n + m)) :
    (∑ yz : Trace n × Trace m, if appendTrace yz = y then
        deletionProb d x (traceList yz.1) * deletionProb d x' (traceList yz.2)
      else 0) = deletionProb d (x ++ x') (traceList y) := by
  classical
  let l := traceList y
  let allowed := (Finset.range (l.length + 1)).filter
    (fun k => k ≤ n ∧ l.length - k ≤ m)
  let fiber := Finset.univ.filter (fun yz : Trace n × Trace m => appendTrace yz = y)
  rw [← Finset.sum_filter, deletionProb_append]
  change (∑ yz ∈ fiber, deletionProb d x (traceList yz.1) * deletionProb d x' (traceList yz.2)) =
    ∑ k ∈ Finset.range (l.length + 1), deletionProb d x (l.take k) * deletionProb d x' (l.drop k)
  have hfilter :
      (∑ k ∈ allowed, deletionProb d x (l.take k) * deletionProb d x' (l.drop k)) =
        ∑ k ∈ Finset.range (l.length + 1), deletionProb d x (l.take k) *
          deletionProb d x' (l.drop k) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hknot
    have hkl : k ≤ l.length := by simpa using hk
    have hnot : ¬ (k ≤ n ∧ l.length - k ≤ m) := by
      intro h
      exact hknot (Finset.mem_filter.mpr ⟨hk,h⟩)
    by_cases hn : k ≤ n
    · have hlong : x'.length < (l.drop k).length := by
        simp only [List.length_drop]
        have hm : ¬ l.length - k ≤ m := fun hm => hnot ⟨hn, hm⟩
        omega
      have hz : deletionProb d x' (l.drop k) = 0 := by
        unfold deletionProb
        exact ite_eq_right (not_le_of_gt hlong)
      rw [hz, mul_zero]
    · have hlong : x.length < (l.take k).length := by
        rw [List.length_take, min_eq_left hkl]
        omega
      have hz : deletionProb d x (l.take k) = 0 := by
        unfold deletionProb
        exact ite_eq_right (not_le_of_gt hlong)
      rw [hz, zero_mul]
  rw [← hfilter]
  have hcut (yz : Trace n × Trace m) (hyz : yz ∈ fiber) :
      traceList yz.1 ++ traceList yz.2 = l := by
    have hyz' := (Finset.mem_filter.mp hyz).2
    simpa [l] using congrArg traceList hyz'
  have hp (yz : Trace n × Trace m) (hyz : yz ∈ fiber) :
      l.take (traceList yz.1).length = traceList yz.1 := by
    rw [← hcut yz hyz]
    simp
  have hs (yz : Trace n × Trace m) (hyz : yz ∈ fiber) :
      l.drop (traceList yz.1).length = traceList yz.2 := by
    rw [← hcut yz hyz]
    simp
  refine Finset.sum_bij (fun yz _ => (traceList yz.1).length) ?_ ?_ ?_ ?_
  · intro yz hyz
    have hlen := congrArg List.length (hcut yz hyz)
    rw [List.length_append] at hlen
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), traceList_length_le _,
      by have := traceList_length_le yz.2; omega⟩
  · intro a ha b hb hab
    exact Prod.ext
      (traceList_injective ((hp a ha).symm.trans (hab ▸ hp b hb)))
      (traceList_injective ((hs a ha).symm.trans (hab ▸ hs b hb)))
  · intro k hk
    obtain ⟨hkL, hn, hm⟩ := Finset.mem_filter.mp hk
    have hkl : k ≤ l.length := by simpa using hkL
    let y₁ : Trace n := packTrace (l.take k) (by simpa [List.length_take, min_eq_left hkl] using hn)
    let y₂ : Trace m := packTrace (l.drop k) (by simpa using hm)
    refine ⟨(y₁, y₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · apply traceList_injective
      simp [y₁, y₂, l, List.take_append_drop]
    · simp [y₁, List.length_take, min_eq_left hkl]
  · intro yz hyz
    rw [hp yz hyz, hs yz hyz]

run_cmd do
  for decl in [``traceList_injective, ``appendTrace, ``deletionProb_taggedSplit] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
