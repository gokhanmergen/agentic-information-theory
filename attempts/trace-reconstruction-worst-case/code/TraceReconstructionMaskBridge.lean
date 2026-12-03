import TraceReconstructionLowerBound

/-!
The finite mask model below mirrors the definitions in
OpenAI's lean/OAI/Probability/TraceReconstruction/Model.lean,
revision fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb (Apache-2.0).
The bridge identifies that model with the catalog's length-indexed trace alphabet
at deletion probability one half.
-/
namespace TraceReconstructionWorstCaseBridge

open InfoTheory
open scoped BigOperators Topology

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Mask (n : ℕ) := Fin n → Bool

def traceOfMask {n : ℕ} (x : Word n) (a : Mask n) : List Bool :=
  ((List.finRange n).filter fun i => a i).map x

noncomputable def maskWeight {n : ℕ} (q : ℝ) (a : Mask n) : ℝ :=
  ∏ i, if a i then 1 - q else q

noncomputable def traceMass {n : ℕ} (q : ℝ) (x : Word n) (w : List Bool) : ℝ :=
  ∑ a : Mask n, if traceOfMask x a = w then maskWeight q a else 0

def traceSpace (n : ℕ) : Finset (List Bool) :=
  Finset.univ.biUnion fun k : Fin (n + 1) =>
    Finset.univ.image fun x : Word k.val => List.ofFn x

noncomputable def traceTV {n : ℕ} (q : ℝ) (x y : Word n) : ℝ :=
  (1 / 2 : ℝ) * ∑ w ∈ traceSpace n, |traceMass q x w - traceMass q y w|

noncomputable def minTraceTV (n : ℕ) (q : ℝ) : ℝ :=
  sInf {t | ∃ x y : Word n, x ≠ y ∧ t = traceTV q x y}

private theorem traceOfMask_cons {n : ℕ} (x : Word (n + 1)) (b : Bool) (a : Mask n) :
    traceOfMask x (Fin.cons b a) =
      if b then x 0 :: traceOfMask (fun i => x i.succ) a
      else traceOfMask (fun i => x i.succ) a := by
  cases b <;> simp [traceOfMask, List.finRange_succ, List.filter_map, List.map_map,
    Function.comp_def]

/-- The recursion for counting masks is the catalog's skip-or-keep recursion. -/
theorem sum_masks_eq_subseqCount {n : ℕ} (x : Word n) (w : List Bool) :
    (∑ a : Mask n, if traceOfMask x a = w then (1 : ℕ) else 0) =
      subseqCount (List.ofFn x) w := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [traceOfMask, subseqCount]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    change (∑ b : Bool, ∑ a : Mask n, if traceOfMask x (Fin.cons b a) = w then 1 else 0) = _
    simp_rw [traceOfMask_cons]
    rw [Fintype.sum_bool, List.ofFn_succ]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    cases w with
    | nil => simp [subseqCount, ih]
    | cons b w =>
      by_cases hb : x 0 = b <;> simp [subseqCount, hb, ih, add_comm]

private theorem fair_maskWeight {n : ℕ} (a : Mask n) :
    maskWeight (1 / 2 : ℝ) a = (1 / 2 : ℝ) ^ n := by
  unfold maskWeight
  simp only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ite_self]
  simp

theorem fair_traceMass_eq {n : ℕ} (x : Word n) (w : List Bool) :
    traceMass (1 / 2) x w = deletionProb (1 / 2) (List.ofFn x) w := by
  calc
    _ = ((∑ a : Mask n, if traceOfMask x a = w then (1 : ℕ) else 0 : ℕ) : ℝ) *
        (1 / 2 : ℝ) ^ n := by
      rw [Nat.cast_sum, Finset.sum_mul, traceMass]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs
      · rw [fair_maskWeight]
        simp
      · simp
    _ = _ := by
      rw [sum_masks_eq_subseqCount]
      by_cases hw : w.length ≤ n
      · have hPow : (1 / 2 : ℝ) ^ w.length * (1 / 2 : ℝ) ^ (n - w.length) =
            (1 / 2 : ℝ) ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hw]
        simp only [deletionProb, List.length_ofFn, hw, ite_true]
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, hPow]
      · have hCount := Known.subseqCount_eq_zero_of_length_lt (List.ofFn x) w (by simpa using hw)
        simp [deletionProb, hw, hCount]

private theorem mem_traceSpace {n : ℕ} {w : List Bool} :
    w ∈ traceSpace n ↔ w.length ≤ n := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk
    simpa using Nat.le_of_lt_succ k.isLt
  · intro h
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨w.length, Nat.lt_succ_of_le h⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩

/-- A bounded list and the catalog's length-indexed word encode the same trace. -/
noncomputable def traceEquiv (n : ℕ) :
    TraceReconstructionLowerBound.Trace n ≃ ↥(traceSpace n) := by
  let f : TraceReconstructionLowerBound.Trace n → ↥(traceSpace n) :=
    fun z => ⟨List.ofFn z.2, mem_traceSpace.mpr (by simpa using Nat.le_of_lt_succ z.1.isLt)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    have heq : List.ofFn x = List.ofFn y := congrArg Subtype.val h
    have hij : i = j := Fin.ext (by simpa using congrArg List.length heq)
    subst j
    have hxy : x = y := List.ofFn_inj.mp heq
    subst y
    rfl
  · rintro ⟨w, hw⟩
    let k : Fin (n + 1) := ⟨w.length, Nat.lt_succ_of_le (mem_traceSpace.mp hw)⟩
    exact ⟨⟨k, w.get⟩, Subtype.ext (List.ofFn_get w)⟩

theorem oneTraceTV_eq {n : ℕ} (x y : Word n) :
    TraceReconstructionLowerBound.oneTraceTV x y = traceTV (1 / 2) x y := by
  unfold TraceReconstructionLowerBound.oneTraceTV traceTV
  rw [← Finset.sum_coe_sort (traceSpace n)]
  congr 1
  rw [← (traceEquiv n).sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  change |TraceReconstructionLowerBound.traceMass x z -
      TraceReconstructionLowerBound.traceMass y z| =
    |traceMass (1 / 2) x (List.ofFn z.2) - traceMass (1 / 2) y (List.ofFn z.2)|
  rw [fair_traceMass_eq, fair_traceMass_eq]
  rfl

theorem minTraceTV_eq (n : ℕ) :
    TraceReconstructionLowerBound.minTraceTV n = minTraceTV n (1 / 2) := by
  change sInf {t | ∃ x y : Word n, x ≠ y ∧
      t = TraceReconstructionLowerBound.oneTraceTV x y} =
    sInf {t | ∃ x y : Word n, x ≠ y ∧ t = traceTV (1 / 2) x y}
  simp_rw [oneTraceTV_eq]

/-- The mask-model limit is sufficient to disprove the catalog statement. -/
theorem disproof_of_mask_limit
    (hLimit : ∀ a : ℝ, 0 < a →
      Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ a * minTraceTV n (1 / 2))
        Filter.atTop (𝓝 0)) :
    ¬ InfoTheory.Problems.TraceReconstructionWorstCase.Statement := by
  apply TraceReconstructionLowerBound.disproof_of_superpolynomial_one_trace
  intro a ha
  simpa only [minTraceTV_eq] using hLimit a ha

end TraceReconstructionWorstCaseBridge

#print axioms TraceReconstructionWorstCaseBridge.fair_traceMass_eq
#print axioms TraceReconstructionWorstCaseBridge.minTraceTV_eq
#print axioms TraceReconstructionWorstCaseBridge.disproof_of_mask_limit
