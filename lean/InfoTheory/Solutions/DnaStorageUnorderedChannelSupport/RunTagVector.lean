import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.RunTagEntropy

/-!
# Coordinatewise vanishing-neighbor tags
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

open Bridge

def runValueList {n q : ℕ} (z : Fin n → Fin q) : List ℕ :=
  List.ofFn fun i => (z i).val

private def revealHead {n q : ℕ} (left : Bool) (z : Fin (n + 1) → Fin q) : Option (Fin q) :=
  if left || (z 0).val == 0 || (runValueList (fun i : Fin n => z i.succ)).head? == some 0 then
    some (z 0) else none

def runTagVectorFrom {q : ℕ} : (n : ℕ) → Bool → (Fin n → Fin q) → Fin n → Option (Fin q)
  | 0, _, _, i => i.elim0
  | n + 1, left, z, i => Fin.cases (revealHead left z)
      (runTagVectorFrom n ((z 0).val == 0) (fun j => z j.succ)) i

def runTagVector {n q : ℕ} (z : Fin n → Fin q) : Fin n → Option (Fin q) :=
  runTagVectorFrom n false z

private theorem tagList_eq_ofFn {q n : ℕ} (z : Fin n → Fin q) (left : Bool) :
    vanishingRunTags left (runValueList z) =
      List.ofFn (fun i => (runTagVectorFrom n left z i).map Fin.val) := by
  induction n generalizing left with
  | zero => simp [runValueList, vanishingRunTags]
  | succ n ih =>
    let tail : Fin n → Fin q := fun i => z i.succ
    have hlist : runValueList z = (z 0).val :: runValueList tail := by simp only [runValueList, List.ofFn_succ, tail]
    rw [hlist, vanishingRunTags, List.ofFn_succ]
    change _ :: vanishingRunTags _ (runValueList tail) =
      (revealHead left z).map Fin.val ::
        List.ofFn (fun i => (runTagVectorFrom n ((z 0).val == 0) tail i).map Fin.val)
    rw [ih tail]
    congr 1
    unfold revealHead
    split_ifs <;> rfl

/-- The revealed vector specializes the list-based restoration rule. -/
theorem restoreRuns_runTagVector {n q : ℕ} (b : Bool) (z : Fin n → Fin q) :
    restoreRuns b (alternatingTrace b (runValueList z))
      (List.ofFn fun i => (runTagVector z i).map Fin.val) = runValueList z := by
  have h := tagList_eq_ofFn z false
  unfold runTagVector
  rw [← h]
  exact restoreRuns_vanishingRunTags _ _

private theorem reveal_probability {Ω : Type*} [Fintype Ω] {q n : ℕ}
    (P : ProbDist Ω) (z : Ω → Fin n → Fin q) (left : Ω → Bool) (a : ℝ) (ha : 0 ≤ a)
    (hleft : (∑ ω, if left ω then P.pmf ω else 0) ≤ a)
    (hzero : ∀ i, (∑ ω, if (z ω i).val = 0 then P.pmf ω else 0) ≤ a) (i : Fin n) :
    (∑ ω, if (runTagVectorFrom n (left ω) (z ω) i).isSome then P.pmf ω else 0) ≤ 3 * a := by
  induction n generalizing left with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have hfirst := hzero 0
      let next (ω : Ω) : Prop := (runValueList (fun j : Fin n => z ω j.succ)).head? = some 0
      classical
      have hnext : (∑ ω, if next ω then P.pmf ω else 0) ≤ a := by
        cases n with
        | zero => simpa [next, runValueList] using ha
        | succ n =>
          apply le_trans _ (hzero (Fin.succ 0))
          apply le_of_eq
          exact Finset.sum_congr rfl fun ω _ => by
            by_cases h : (z ω (Fin.succ 0)).val = 0 <;>
              simp [next, runValueList, List.ofFn_succ, h] <;> rfl
      calc
        _ ≤ ∑ ω, ((if left ω then P.pmf ω else 0) +
            (if (z ω 0).val = 0 then P.pmf ω else 0) + (if next ω then P.pmf ω else 0)) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          have hnon := P.nonneg ω
          cases hl : left ω <;> by_cases hz : (z ω 0).val = 0 <;> by_cases hn : next ω <;>
            simp [runTagVectorFrom, revealHead, hl, hz, hn, next, hnon, add_nonneg]
        _ ≤ _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; linarith
    · apply ih (fun ω j => z ω j.succ) (fun ω => (z ω 0).val == 0)
      · simpa using hzero 0
      · intro j
        exact hzero j.succ

/-- If each run vanishes with marginal probability at most `a`, then the
vanishing-neighbor tags cost at most `n(h₂(3a) + 3a log₂ q)` bits. -/
theorem runTagVector_vanishing_entropy_le {q n : ℕ} (hq : 0 < q)
    (P : ProbDist (Fin n → Fin q)) {a : ℝ} (ha : 0 ≤ a) (ha₂ : 3 * a ≤ 1 / 2)
    (hzero : ∀ i, (∑ z, if (z i).val = 0 then P.pmf z else 0) ≤ a) :
    shannonEntropy (P.map runTagVector) ≤ (n : ℝ) * (binaryEntropy (3 * a) + 3 * a * log2 q) := by
  apply runTagVector_entropy_le hq _ (by positivity) ha₂
  intro i
  let f (o : Option (Fin q)) : ℝ := if o.isSome then 1 else 0
  rw [map_comp_eq]
  have h := sum_pmf_mul_comp P (fun z => runTagVector z i) f
  rw [Fintype.sum_option] at h
  simp only [f, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ite_false, ite_true,
    mul_ite, mul_zero, mul_one, zero_add, runTagVector] at h
  change (∑ j, (P.map (fun z => runTagVectorFrom n false z i)).pmf (some j)) ≤ 3 * a
  rw [← h]
  exact reveal_probability P id (fun _ => false) a ha (by simpa using ha) hzero i

run_cmd do
  for decl in [``restoreRuns_runTagVector, ``runTagVector_vanishing_entropy_le] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
