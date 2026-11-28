import InfoTheory.Problems.TraceReconstructionWorstCase
import InfoTheory.Known.Channels
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace TraceReconstructionLowerBound

open InfoTheory
open scoped BigOperators Topology

abbrev Trace (n : ℕ) := Σ k : Fin (n + 1), Fin k.val → Bool

noncomputable def traceMass {n : ℕ} (x : Fin n → Bool) (z : Trace n) : ℝ :=
  deletionProb (1 / 2 : ℝ) (List.ofFn x) (List.ofFn z.2)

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
theorem feasible_of_normalization
    (hTotal : ∀ n (x : Fin n → Bool), ∑ z, traceMass x z = 1)
    (n : ℕ) : ∃ T, Feasible n T := by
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
  have hx := batch_avoid (traceMass x) (hTotal n x) (fullTrace x) T
  have hy := batch_avoid (traceMass y) (hTotal n y) (fullTrace x) T
  rw [traceMass_full, ite_eq_left rfl] at hx
  rw [traceMass_full, ite_eq_right hxy.symm, sub_zero, one_pow] at hy
  have hPartition :
      (∑ z : Fin T → Trace n, if ¬ (∀ i, z i ≠ fullTrace x) then batchMass (traceMass x) z else 0) +
        (∑ z : Fin T → Trace n, if ∀ i, z i ≠ fullTrace x then batchMass (traceMass x) z else 0) = 1 := by
    rw [← batch_total (hTotal n x) T, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : ∀ i, z i ≠ fullTrace x <;> simp [hz]
  have hSmall : r ^ T < 2 / 3 := hK T (by omega)
  refine ⟨dec, ?_⟩
  simp_rw [hTrue, hF, hy]
  change (1 - (1 / 2 : ℝ) ^ n) ^ T < 2 / 3 at hSmall
  linarith

/-- The superpolynomial one-trace closeness of hard pairs excludes every polynomial bound
on the catalog's exact pairwise sample definition, when its one-trace laws are normalized. -/
theorem disproof_of_small_one_trace_distance
    (hTotal : ∀ n (x : Fin n → Bool), ∑ z, traceMass x z = 1)
    (hSmall : ∀ (c : ℕ) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ), 1 ≤ n ∧ ∃ x y : Fin n → Bool, x ≠ y ∧
        (n : ℝ) ^ c * (∑ z, |traceMass x z - traceMass y z|) < ε) :
    ¬ InfoTheory.Problems.TraceReconstructionWorstCase.Statement := by
  rintro ⟨C, c, hC, hBound⟩
  obtain ⟨n, hn, x, y, hxy, hSmall⟩ := hSmall c (1 / (3 * C)) (by positivity)
  set T := traceReconWorstCaseSamples n (1 / 2 : ℝ)
  have hExists : {t : ℕ | Feasible n t}.Nonempty := feasible_of_normalization hTotal n
  have hMin : Feasible n T := Nat.sInf_mem hExists
  obtain ⟨dec, hSuccess⟩ := hMin.2 x y hxy
  have hnn (u : Fin n → Bool) (z : Trace n) : 0 ≤ traceMass u z := by
    unfold traceMass deletionProb
    split_ifs <;> positivity
  have hA := success_le_one_add_l1 (batchMass (traceMass x)) (batchMass (traceMass y))
    (batch_total (hTotal n y) T) dec
  have hB := batch_l1_le (traceMass x) (traceMass y) (hnn x) (hnn y)
    (hTotal n x) (hTotal n y) T
  have hNonneg : 0 ≤ ∑ z, |traceMass x z - traceMass y z| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCBound := mul_le_mul_of_nonneg_right (hBound n hn) hNonneg
  have hProduct := mul_lt_mul_of_pos_left hSmall hC
  have hCancel : C * (1 / (3 * C)) = 1 / 3 := by field_simp
  rw [hCancel, ← mul_assoc] at hProduct
  linarith

end TraceReconstructionLowerBound

#print axioms TraceReconstructionLowerBound.batch_l1_le
#print axioms TraceReconstructionLowerBound.feasible_of_normalization
#print axioms TraceReconstructionLowerBound.disproof_of_small_one_trace_distance
