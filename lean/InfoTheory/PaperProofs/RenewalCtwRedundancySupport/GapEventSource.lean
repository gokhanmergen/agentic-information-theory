import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.AgeCounts
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.LatentGaps
import Mathlib.Algebra.BigOperators.Intervals

/-! Deterministic transfer of completed latent gaps to the observable CTW event. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped BigOperators

private def allowedGap (s length t : ℕ) : Prop :=
  t < s ∨ t + 1 = length

private theorem obeys_emitGaps {s length : ℕ} (n : ℕ) (d : ℕ) (z : Fin n → ℕ)
    (past : List Bool) {a : ℕ} (ha : observedAge past = some a)
    (hd : allowedGap s length (a + d)) (hz : ∀ i, allowedGap s length (z i)) :
    obeys (renewalPrescription s length) (rowsFrom past (List.ofFn (emitGaps n d z))) =
      true := by
  induction n generalizing d past a with
  | zero => rfl
  | succ n ih =>
    cases d with
    | zero =>
      have hc : ((renewalPrescription s length past).isNone ||
          (renewalPrescription s length past == some true)) = true := by
        cases past with
        | nil => simp [observedAge] at ha
        | cons b rest =>
          rw [renewalPrescription, ha]
          simp only [Option.bind_some]
          split
          · rename_i h
            rcases hd with hsmall | heq
            · simp only [Nat.add_zero] at hsmall
              omega
            · simpa using heq
          · rfl
      simpa only [emitGaps, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, rowsFrom, obeys,
        List.all_cons, Bool.and_eq_true] using
        And.intro hc (ih (z 0) (Fin.tail z) (true :: past) rfl (by simpa only [Nat.zero_add] using hz 0)
          (fun i => hz i.succ))
    | succ d =>
      have hc : ((renewalPrescription s length past).isNone ||
          (renewalPrescription s length past == some false)) = true := by
        cases past with
        | nil => simp [observedAge] at ha
        | cons b rest =>
          rw [renewalPrescription, ha]
          simp only [Option.bind_some]
          split
          · rename_i h
            rcases hd with hsmall | heq
            · omega
            · have : a + 1 ≠ length := by omega
              simp [this]
          · rfl
      have hd' : allowedGap s length (a + 1 + d) :=
        (show a + 1 + d = a + (d + 1) by omega) ▸ hd
      simpa only [emitGaps, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, rowsFrom, obeys,
        List.all_cons, Bool.and_eq_true] using
        And.intro hc (ih d (Fin.init z) (false :: past) (a := a + 1) (by simp [observedAge, ha]) hd'
          (fun i => hz i.castSucc))

/-- The latent gap at an index, extended by zero outside the finite vector. -/
def gapAt {n : ℕ} (z : Fin n → ℕ) (i : ℕ) : ℕ :=
  if h : i < n then z ⟨i, h⟩ else 0

/-- Total length of the first `k` future gaps. -/
def gapSpan {n : ℕ} (z : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (gapAt z i + 1)

/-- Count of length-`length` gaps among the first `k` future gaps. -/
def gapHits {n : ℕ} (z : Fin n → ℕ) (k length : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if gapAt z i + 1 = length then 1 else 0

private theorem le_gapSpan {n : ℕ} (z : Fin n → ℕ) (k : ℕ) : k ≤ gapSpan z k := by
  simpa [gapSpan] using
    (Finset.sum_le_sum (s := Finset.range k) (f := fun _ => (1 : ℕ))
      (g := fun i => gapAt z i + 1) (fun i _ => by omega))

private theorem gapAt_tail {n : ℕ} (z : Fin (n + 1) → ℕ) (i : ℕ) :
    gapAt z (i + 1) = gapAt (Fin.tail z) i := by
  by_cases hi : i < n
  · rw [gapAt, gapAt, dite_eq_left (by omega : i + 1 < n + 1), dite_eq_left hi]
    rfl
  · rw [gapAt, gapAt, dite_eq_right (by omega : ¬ i + 1 < n + 1), dite_eq_right hi]

private theorem gapSpan_succ {n : ℕ} (z : Fin (n + 1) → ℕ) (k : ℕ) :
    gapSpan z (k + 1) = z 0 + 1 + gapSpan (Fin.tail z) k := by
  rw [gapSpan, Finset.sum_range_succ']
  simp only [gapAt_tail]
  rw [show gapAt z 0 = z 0 by rfl, gapSpan, Nat.add_comm]

private theorem gapHits_succ {n : ℕ} (z : Fin (n + 1) → ℕ) (k length : ℕ) :
    gapHits z (k + 1) length =
      (if z 0 + 1 = length then 1 else 0) + gapHits (Fin.tail z) k length := by
  rw [gapHits, Finset.sum_range_succ']
  simp only [gapAt_tail]
  rw [show gapAt z 0 = z 0 by rfl, gapHits, Nat.add_comm]

private theorem gapAt_init {n : ℕ} (z : Fin (n + 1) → ℕ) {i : ℕ} (hi : i < n) :
    gapAt (Fin.init z) i = gapAt z i := by
  rw [gapAt, gapAt, dite_eq_left hi, dite_eq_left (by omega : i < n + 1)]
  rfl

private theorem gapSpan_init {n k : ℕ} (z : Fin (n + 1) → ℕ) (hk : k ≤ n) :
    gapSpan (Fin.init z) k = gapSpan z k := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [gapAt_init z ((Finset.mem_range.mp hi).trans_le hk)]

private theorem gapHits_init {n k : ℕ} (z : Fin (n + 1) → ℕ) (hk : k ≤ n) (length : ℕ) :
    gapHits (Fin.init z) k length = gapHits z k length := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [gapAt_init z ((Finset.mem_range.mp hi).trans_le hk)]

private theorem gapHits_le_completed {length : ℕ} (hL : 0 < length)
    (n d k : ℕ) (z : Fin n → ℕ) (past : List Bool) {a : ℕ}
    (ha : observedAge past = some a) (hspan : d + 1 + gapSpan z k ≤ n) :
    (if a + d + 1 = length then 1 else 0) + gapHits z k length ≤
      completed length (rowsFrom past (List.ofFn (emitGaps n d z))) := by
  induction n generalizing d k past a with
  | zero => omega
  | succ n ih =>
    cases d with
    | zero =>
      have he : (a = length - 1) ↔ a + 1 = length := by omega
      simp only [emitGaps, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, rowsFrom,
        completed, List.countP_cons, Bool.true_and, ha, beq_iff_eq, Option.some.injEq, he,
        Nat.add_zero]
      cases k with
      | zero =>
        simp only [gapHits, Finset.range_zero, Finset.sum_empty]
        split <;> simp
      | succ k =>
        rw [gapHits_succ]
        have hs : z 0 + 1 + gapSpan (Fin.tail z) k ≤ n := by
          rw [gapSpan_succ] at hspan
          omega
        have h := ih (z 0) k (Fin.tail z) (true :: past) rfl hs
        simp only [Nat.zero_add] at h
        change (if a + 1 = length then 1 else 0) +
            ((if z 0 + 1 = length then 1 else 0) + gapHits (Fin.tail z) k length) ≤
          completed length (rowsFrom (true :: past)
            (List.ofFn (emitGaps n (z 0) (Fin.tail z)))) +
            (if a + 1 = length then 1 else 0)
        omega
    | succ d =>
      have hk : k ≤ n := by have := le_gapSpan z k; omega
      simp only [emitGaps, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, rowsFrom,
        completed, List.countP_cons, Bool.false_and, Bool.false_eq_true, ite_false]
      have hs : d + 1 + gapSpan (Fin.init z) k ≤ n := by rw [gapSpan_init z hk]; omega
      have h := ih d k (Fin.init z) (false :: past) (a := a + 1) (by simp [observedAge, ha]) hs
      rw [gapHits_init z hk, show a + 1 + d + 1 = a + (d + 1) + 1 by omega] at h
      exact h

/-- The first completed latent gaps can be read from the observed block. -/
theorem gapHits_le_completed_emit {n length k : ℕ} (z : Fin (n + 1) → ℕ)
    (hL : 0 < length) (hspan : 1 + gapSpan z k ≤ n + 1) :
    gapHits z k length ≤ completed length (rows (List.ofFn (emitGaps (n + 1) 0 z))) := by
  simp only [emitGaps, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, rows, rowsFrom,
    completed, List.countP_cons, observedAge, Bool.true_and, beq_iff_eq,
    reduceCtorEq, ite_false, Nat.add_zero]
  cases k with
  | zero => simp [gapHits]
  | succ k =>
    rw [gapSpan_succ] at hspan
    rw [gapHits_succ]
    exact (by
      have h := gapHits_le_completed hL n (z 0) k (Fin.tail z) [true] rfl (by omega)
      simpa only [Nat.zero_add, completed] using h)

/-- Starting at a renewal, suitable support and span of the latent gaps give
the CTW gap event. The support condition includes the right-censored gap. -/
theorem gapEvent_emitGaps {n s length k m : ℕ} (z : Fin (n + 1) → ℕ)
    (hL : 0 < length) (hsupport : ∀ i, z i < s ∨ z i + 1 = length)
    (hspan : 1 + gapSpan z k ≤ n + 1) (hm : m ≤ gapHits z k length) :
    gapEvent s length m (List.ofFn (emitGaps (n + 1) 0 z)) := by
  constructor
  · simp only [emitGaps, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, rows, rowsFrom,
      obeys, List.all_cons, renewalPrescription, Option.isNone_some, beq_self_eq_true,
      Bool.false_or, Bool.true_and]
    exact obeys_emitGaps n (z 0) (Fin.tail z) [true] rfl (by simpa only [Nat.zero_add, allowedGap] using hsupport 0)
      (fun i => hsupport i.succ)
  · exact hm.trans (gapHits_le_completed_emit z hL hspan)

theorem gapEvent_emitGaps_of_pos {n s length k m : ℕ} (z : Fin n → ℕ)
    (hn : 0 < n) (hL : 0 < length) (hsupport : ∀ i, z i < s ∨ z i + 1 = length)
    (hspan : gapSpan z k < n) (hm : m ≤ gapHits z k length) :
    gapEvent s length m (List.ofFn (emitGaps n 0 z)) := by
  cases n with
  | zero => omega
  | succ n => exact gapEvent_emitGaps z hL hsupport (by omega) hm

private theorem completed_eq_zero_of_absent {length : ℕ} (hL : 0 < length)
    (n d : ℕ) (z : Fin n → ℕ) (past : List Bool) {a : ℕ}
    (ha : observedAge past = some a) (hd : a + d + 1 ≠ length)
    (hz : ∀ i, z i + 1 ≠ length) :
    completed length (rowsFrom past (List.ofFn (emitGaps n d z))) = 0 := by
  induction n generalizing d past a with
  | zero => rfl
  | succ n ih =>
    cases d with
    | zero =>
      have hneq : a ≠ length - 1 := by omega
      simp only [emitGaps, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, rowsFrom, completed,
        List.countP_cons, Bool.true_and, ha, beq_iff_eq, Option.some.injEq, hneq,
        Bool.false_eq_true, ite_false]
      exact ih (z 0) (Fin.tail z) (true :: past) (a := 0) rfl
        (by simpa using hz 0) (fun i => hz i.succ)
    | succ d =>
      simp only [emitGaps, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, rowsFrom, completed,
        List.countP_cons, Bool.false_and, Bool.false_eq_true, ite_false]
      exact ih d (Fin.init z) (false :: past) (a := a + 1) (by simp [observedAge, ha])
        (by omega) (fun i => hz i.castSucc)

theorem completed_emitGaps_eq_zero_of_absent {n length : ℕ} (z : Fin n → ℕ)
    (hL : 0 < length) (hz : ∀ i, z i + 1 ≠ length) :
    completed length (rows (List.ofFn (emitGaps n 0 z))) = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [emitGaps, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, rows, rowsFrom, completed,
      List.countP_cons, observedAge, Bool.true_and, beq_iff_eq, reduceCtorEq, ite_false, Nat.add_zero]
    exact completed_eq_zero_of_absent hL n (z 0) (Fin.tail z) [true] (a := 0) rfl
      (by simpa using hz 0) (fun i => hz i.succ)

end InfoTheory.PaperProofs.RenewalCtwRedundancy
