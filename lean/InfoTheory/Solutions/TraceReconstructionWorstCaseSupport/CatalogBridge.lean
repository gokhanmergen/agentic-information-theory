import InfoTheory.Problems.TraceReconstructionWorstCase
import InfoTheory.Known.Channels
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace TraceReconstructionLowerBound

open InfoTheory
open scoped BigOperators Topology

abbrev Trace (n : ℕ) := Σ k : Fin (n + 1), Fin k.val → Bool

/-- Summing embedding counts over all length-`k` words counts the `k` kept positions. -/
theorem sum_subseqCount (xs : List Bool) (k : ℕ) :
    (∑ y : Fin k → Bool, subseqCount xs (List.ofFn y)) = xs.length.choose k := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => simp [subseqCount]
    | succ k => simp [List.ofFn_succ, subseqCount]
  | cons a xs ih =>
    cases k with
    | zero => simp [subseqCount]
    | succ k =>
      have hSkip :
          (∑ b : Bool, ∑ y : Fin k → Bool, subseqCount xs (b :: List.ofFn y)) =
            xs.length.choose (k + 1) := by
        rw [← ih (k + 1), ← (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp]
        simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ,
          Fin.cons_zero, Fin.cons_succ]
      have hKeep :
          (∑ b : Bool, ∑ y : Fin k → Bool, if a = b then subseqCount xs (List.ofFn y) else 0) =
            xs.length.choose k := by
        cases a <;> simp [ih]
      rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp]
      simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ,
        Fin.cons_zero, Fin.cons_succ, subseqCount, Finset.sum_add_distrib]
      rw [hSkip, hKeep, List.length_cons, Nat.choose_succ_succ, add_comm]

/-- The mass of traces of a given length is the corresponding binomial mass. -/
theorem deletion_length_mass (d : ℝ) {n k : ℕ} (x : Fin n → Bool) (hk : k ≤ n) :
    (∑ y : Fin k → Bool, deletionProb d (List.ofFn x) (List.ofFn y)) =
      (1 - d) ^ k * d ^ (n - k) * (n.choose k : ℝ) := by
  simp only [deletionProb, List.length_ofFn, hk, ite_true]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, sum_subseqCount, List.length_ofFn]
  ring

/-- The catalog's trace alphabet carries the full deletion-channel probability mass. -/
theorem deletion_trace_total (d : ℝ) {n : ℕ} (x : Fin n → Bool) :
    (∑ z : Trace n, deletionProb d (List.ofFn x) (List.ofFn z.2)) = 1 := by
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ k : Fin (n + 1), (1 - d) ^ k.val * d ^ (n - k.val) * (n.choose k.val : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      exact deletion_length_mass d x (Nat.lt_succ_iff.mp k.isLt)
    _ = (1 - d + d) ^ n := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (1 - d) ^ k * d ^ (n - k) * (n.choose k : ℝ)), add_pow]
    _ = 1 := by simp

noncomputable def traceMass {n : ℕ} (x : Fin n → Bool) (z : Trace n) : ℝ :=
  deletionProb (1 / 2 : ℝ) (List.ofFn x) (List.ofFn z.2)

/-- Total mass of the fair deletion channel. -/
theorem traceMass_total {n : ℕ} (x : Fin n → Bool) : ∑ z, traceMass x z = 1 :=
  deletion_trace_total (1 / 2) x

noncomputable def batchMass {α : Type*} {T : ℕ} (p : α → ℝ) (z : Fin T → α) : ℝ :=
  ∏ i, p (z i)

private theorem batch_nonneg {α : Type*} {T : ℕ} {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (z : Fin T → α) : 0 ≤ batchMass p z :=
  Finset.prod_nonneg fun _ _ => hp _

private theorem batch_total_pow {α : Type*} [Fintype α] (p : α → ℝ) (T : ℕ) :
    ∑ z : Fin T → α, batchMass p z = (∑ a, p a) ^ T := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin T => (Finset.univ : Finset α)) (fun _ a => p a)
  rw [Fintype.piFinset_univ] at h
  simpa [batchMass] using h.symm

private theorem batch_total {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ∑ a, p a = 1) (T : ℕ) : ∑ z : Fin T → α, batchMass p z = 1 := by
  rw [batch_total_pow, hp, one_pow]

/-- The L¹ distance of independent batches is at most the batch size times the one-trace distance. -/
theorem batch_l1_le {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp₀ : ∀ a, 0 ≤ p a) (hq₀ : ∀ a, 0 ≤ q a)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) (T : ℕ) :
    (∑ z : Fin T → α, |batchMass p z - batchMass q z|) ≤
      (T : ℝ) * ∑ a, |p a - q a| := by
  induction T with
  | zero => simp [batchMass]
  | succ T ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (T + 1) => α)).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk, batchMass,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    change (∑ a : α, ∑ z : Fin T → α, |p a * batchMass p z - q a * batchMass q z|) ≤ _
    calc
      _ ≤ ∑ a : α, ∑ z : Fin T → α,
          (p a * |batchMass p z - batchMass q z| + |p a - q a| * batchMass q z) := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro z _
        have heq : p a * batchMass p z - q a * batchMass q z =
            p a * (batchMass p z - batchMass q z) + (p a - q a) * batchMass q z := by ring
        rw [heq]
        simpa only [abs_mul, abs_of_nonneg (hp₀ a), abs_of_nonneg (batch_nonneg hq₀ z)]
          using abs_add_le (p a * (batchMass p z - batchMass q z)) ((p a - q a) * batchMass q z)
      _ = (∑ z : Fin T → α, |batchMass p z - batchMass q z|) + ∑ a, |p a - q a| := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, batch_total hq, mul_one,
          ← Finset.sum_mul, hp, one_mul]
      _ ≤ _ := by
        rw [Nat.cast_succ, add_mul, one_mul]
        exact add_le_add_left ih _

private theorem success_le_one_add_l1 {α : Type*} [Fintype α] (P Q : α → ℝ)
    (hQ : ∑ z, Q z = 1) (dec : α → Bool) :
    (∑ z, if dec z = true then P z else 0) + (∑ z, if dec z = false then Q z else 0) ≤
      1 + ∑ z, |P z - Q z| := by
  rw [← hQ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  cases dec z
  · simp
  · simp only [ ite_true, Bool.true_eq_false, ite_false, add_zero]
    linarith [le_abs_self (P z - Q z)]

/-- The catalog's feasibility predicate for a fixed positive number of traces. -/
def Feasible (n T : ℕ) : Prop :=
  0 < T ∧ ∀ x y : Fin n → Bool, x ≠ y →
    ∃ dec : (Fin T → Trace n) → Bool,
      (∑ z, if dec z = true then batchMass (traceMass x) z else 0) +
        (∑ z, if dec z = false then batchMass (traceMass y) z else 0) ≥ 4 / 3

private def fullTrace {n : ℕ} (x : Fin n → Bool) : Trace n := ⟨Fin.last n, x⟩

private theorem traceMass_full {n : ℕ} (x y : Fin n → Bool) :
    traceMass x (fullTrace y) = if x = y then (1 / 2 : ℝ) ^ n else 0 := by
  classical
  change deletionProb (1 / 2 : ℝ) (List.ofFn x) (List.ofFn y) = _
  have hList : List.ofFn x = List.ofFn y ↔ x = y := List.ofFn_inj
  by_cases hxy : x = y <;>
    norm_num [deletionProb, Known.subseqCount_of_length_eq, hList, hxy, div_pow]

private theorem batch_avoid {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    (hp : ∑ a, p a = 1) (a : α) (T : ℕ) :
    (∑ z : Fin T → α, if ∀ i, z i ≠ a then batchMass p z else 0) = (1 - p a) ^ T := by
  classical
  let restricted : α → ℝ := fun b => if b = a then 0 else p b
  have hOmit : ∑ b, restricted b = 1 - p a := by
    have hTerm (b : α) : restricted b = p b - (if b = a then p b else 0) := by
      by_cases hb : b = a <;> simp [restricted, hb]
    simp only [hTerm, Finset.sum_sub_distrib, hp, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc
    _ = ∑ z : Fin T → α, batchMass restricted z := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : ∀ i, z i ≠ a
      · simp [hz, batchMass, restricted]
      · obtain ⟨i, hi⟩ := not_forall.mp hz
        rw [ite_eq_right hz]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [restricted, not_ne_iff.mp hi])
    _ = _ := by rw [batch_total_pow, hOmit]

/-- At a fixed input length, a batch large enough to show a full copy distinguishes every pair. -/
theorem feasible_at_length (n : ℕ) : ∃ T, Feasible n T := by
  classical
  let r : ℝ := 1 - (1 / 2 : ℝ) ^ n
  have hr₀ : 0 ≤ r := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hr₁ : r < 1 := sub_lt_self _ (by positivity)
  have hLim := tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁
  have hev : ∀ᶠ t : ℕ in Filter.atTop, r ^ t < 2 / 3 :=
    hLim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2 / 3))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  let T := K + 1
  refine ⟨T, by omega, ?_⟩
  intro x y hxy
  let dec : (Fin T → Trace n) → Bool := fun z => !decide (∀ i, z i ≠ fullTrace x)
  have hF (z : Fin T → Trace n) : dec z = false ↔ ∀ i, z i ≠ fullTrace x := by simp [dec]
  have hTrue (z : Fin T → Trace n) : dec z = true ↔ ¬ (∀ i, z i ≠ fullTrace x) := by simp [dec]
  have hx := batch_avoid (traceMass x) (traceMass_total x) (fullTrace x) T
  have hy := batch_avoid (traceMass y) (traceMass_total y) (fullTrace x) T
  rw [traceMass_full, ite_eq_left rfl] at hx
  rw [traceMass_full, ite_eq_right hxy.symm, sub_zero, one_pow] at hy
  have hPartition :
      (∑ z : Fin T → Trace n, if ¬ (∀ i, z i ≠ fullTrace x) then batchMass (traceMass x) z else 0) +
        (∑ z : Fin T → Trace n, if ∀ i, z i ≠ fullTrace x then batchMass (traceMass x) z else 0) = 1 := by
    rw [← batch_total (traceMass_total x) T, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : ∀ i, z i ≠ fullTrace x <;> simp [hz]
  have hSmall : r ^ T < 2 / 3 := hK T (by omega)
  refine ⟨dec, ?_⟩
  simp_rw [hTrue, hF, hy]
  change (1 - (1 / 2 : ℝ) ^ n) ^ T < 2 / 3 at hSmall
  linarith

/-- The superpolynomial one-trace closeness of hard pairs excludes every polynomial bound
on the catalog's exact pairwise sample definition. -/
theorem disproof_of_small_one_trace_distance
    (hSmall : ∀ (c : ℕ) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ), 1 ≤ n ∧ ∃ x y : Fin n → Bool, x ≠ y ∧
        (n : ℝ) ^ c * (∑ z, |traceMass x z - traceMass y z|) < ε) :
    ¬ InfoTheory.Problems.TraceReconstructionWorstCase.Statement := by
  rintro ⟨C, c, hC, hBound⟩
  obtain ⟨n, hn, x, y, hxy, hSmall⟩ := hSmall c (1 / (3 * C)) (by positivity)
  set T := traceReconWorstCaseSamples n (1 / 2 : ℝ)
  have hExists : {t : ℕ | Feasible n t}.Nonempty := feasible_at_length n
  have hMin : Feasible n T := Nat.sInf_mem hExists
  obtain ⟨dec, hSuccess⟩ := hMin.2 x y hxy
  have hnn (u : Fin n → Bool) (z : Trace n) : 0 ≤ traceMass u z := by
    unfold traceMass deletionProb
    split_ifs <;> positivity
  have hA := success_le_one_add_l1 (batchMass (traceMass x)) (batchMass (traceMass y))
    (batch_total (traceMass_total y) T) dec
  have hB := batch_l1_le (traceMass x) (traceMass y) (hnn x) (hnn y)
    (traceMass_total x) (traceMass_total y) T
  have hNonneg : 0 ≤ ∑ z, |traceMass x z - traceMass y z| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCBound := mul_le_mul_of_nonneg_right (hBound n hn) hNonneg
  have hProduct := mul_lt_mul_of_pos_left hSmall hC
  have hCancel : C * (1 / (3 * C)) = 1 / 3 := by field_simp
  rw [hCancel, ← mul_assoc] at hProduct
  linarith

/-- One-trace total variation in the catalog's finite output alphabet. -/
noncomputable def oneTraceTV {n : ℕ} (x y : Fin n → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ z, |traceMass x z - traceMass y z|

private def traceDistances (n : ℕ) : Set ℝ :=
  {r | ∃ x y : Fin n → Bool, x ≠ y ∧ r = oneTraceTV x y}

/-- The infimum of one-trace total variation over distinct input words. -/
noncomputable def minTraceTV (n : ℕ) : ℝ :=
  sInf (traceDistances n)

private theorem traceDistances_nonempty {n : ℕ} (hn : 1 ≤ n) : (traceDistances n).Nonempty := by
  let x : Fin n → Bool := fun _ => false
  let y : Fin n → Bool := fun _ => true
  have hxy : x ≠ y := by
    intro h
    have hBit := congrFun h ⟨0, Nat.zero_lt_of_lt hn⟩
    exact Bool.false_ne_true hBit
  exact ⟨oneTraceTV x y, x, y, hxy, rfl⟩

private theorem minTraceTV_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ minTraceTV n := by
  apply le_csInf (traceDistances_nonempty hn)
  rintro _ ⟨x, y, _, rfl⟩
  unfold oneTraceTV
  positivity

/-- The one-trace limit of the preprint, stated on the catalog's alphabet, is sufficient to
refute the frozen polynomial-sample statement. -/
theorem disproof_of_superpolynomial_one_trace
    (hLimit : ∀ a : ℝ, 0 < a →
      Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ a * minTraceTV n) Filter.atTop (𝓝 0)) :
    ¬ InfoTheory.Problems.TraceReconstructionWorstCase.Statement := by
  apply disproof_of_small_one_trace_distance
  intro c ε hε
  have hEvent : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ ((c + 1 : ℕ) : ℝ) * minTraceTV n < ε / 2 :=
    (hLimit ((c + 1 : ℕ) : ℝ) (by positivity)).eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEvent
  let n := max 1 N
  have hn : 1 ≤ n := le_max_left _ _
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hLarge := hN n (le_max_right _ _)
  rw [Real.rpow_natCast] at hLarge
  have hPow : (n : ℝ) ^ c ≤ (n : ℝ) ^ (c + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (by positivity) hnR
  have hSmall : (n : ℝ) ^ c * minTraceTV n < ε / 2 :=
    (mul_le_mul_of_nonneg_right hPow (minTraceTV_nonneg hn)).trans_lt hLarge
  have hScale : 0 < 2 * (n : ℝ) ^ c := by positivity
  have hInf : minTraceTV n < ε / (2 * (n : ℝ) ^ c) := by
    apply (lt_div_iff₀ hScale).2
    calc
      _ = 2 * ((n : ℝ) ^ c * minTraceTV n) := by ring
      _ < ε := by linarith
  obtain ⟨_, ⟨x, y, hxy, rfl⟩, hTV⟩ :=
    exists_lt_of_csInf_lt (traceDistances_nonempty hn) hInf
  refine ⟨n, hn, x, y, hxy, ?_⟩
  calc
    _ = oneTraceTV x y * (2 * (n : ℝ) ^ c) := by unfold oneTraceTV; ring
    _ < ε := (lt_div_iff₀ hScale).1 hTV

end TraceReconstructionLowerBound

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
