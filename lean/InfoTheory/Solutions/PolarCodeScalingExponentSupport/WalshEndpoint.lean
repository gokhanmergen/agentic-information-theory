import InfoTheory.Bridge.ChannelCoding
import InfoTheory.Bridge.Coding
import Mathlib.Data.Matrix.Mul

/-! Squared Walsh coefficients of the prefix law at the high-entropy endpoint. -/

open scoped BigOperators Matrix

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Bridge

/-- The real sign corresponding to a binary field element. -/
noncomputable def binarySign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

private theorem binary_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have h : b.val = 0 ∨ b.val = 1 := by have := b.val_lt; omega
  exact h.imp (fun h => (ZMod.val_eq_zero b).mp h)
    (fun h => (ZMod.val_injective 2) (h.trans (by decide)))

private theorem binarySign_add (b c : ZMod 2) :
    binarySign (b + c) = binarySign b * binarySign c := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rcases binary_cases b with rfl | rfl <;> rcases binary_cases c with rfl | rfl <;>
    simp [binarySign, h]

private theorem binarySign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    binarySign (∑ i ∈ s, f i) = ∏ i ∈ s, binarySign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [binarySign]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, binarySign_add, ih]

variable {Ι Κ : Type*} [Fintype Ι] [Fintype Κ] [DecidableEq Ι] [DecidableEq Κ]

/-- The real character indexed by the dual binary word. -/
noncomputable def walshSign (u v : Ι → ZMod 2) : ℝ := binarySign (dotProduct u v)

private theorem walshSign_add (a x y : Ι → ZMod 2) :
    walshSign a (x + y) = walshSign a x * walshSign a y := by
  rw [walshSign, dotProduct_add, binarySign_add]
  rfl

private theorem walshSign_comm (a x : Ι → ZMod 2) : walshSign a x = walshSign x a := by
  rw [walshSign, dotProduct_comm]
  rfl

private theorem walshSign_sum (z : Ι → ZMod 2) :
    (∑ a, walshSign a z) = if z = 0 then (Fintype.card (Ι → ZMod 2) : ℝ) else 0 := by
  classical
  by_cases hz : z = 0
  · simp [hz, walshSign, binarySign, dotProduct]
  · obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    let v : Ι → ZMod 2 := Pi.single i 1
    have hd : dotProduct v z = z i := by
      unfold dotProduct
      rw [Finset.sum_eq_single i]
      · simp [v]
      · intro j _ hj
        simp [v, Pi.single_eq_of_ne hj]
      · simp
    have hv : walshSign v z = -1 := by simp [walshSign, hd, binarySign, hi]
    let e : (Ι → ZMod 2) ≃ (Ι → ZMod 2) := Equiv.addLeft v
    have h (a : Ι → ZMod 2) : walshSign (e a) z = -walshSign a z := by
      change walshSign (v + a) z = _
      rw [walshSign_comm (v + a) z, walshSign_add,
        walshSign_comm z v, walshSign_comm z a, hv, neg_one_mul]
    have heq := e.sum_comp (fun a => walshSign a z)
    simp_rw [h, Finset.sum_neg_distrib] at heq
    rw [ite_eq_right hz]
    linarith

private theorem walshSign_mul_sum (x y : Ι → ZMod 2) :
    (∑ a, walshSign a x * walshSign a y) =
      if x = y then (Fintype.card (Ι → ZMod 2) : ℝ) else 0 := by
  have hadd : x + y = 0 ↔ x = y := by
    have hneg : -y = y := by
      funext i
      change -y i = y i
      generalize y i = b
      rcases binary_cases b with rfl | rfl <;> decide
    rw [add_eq_zero_iff_eq_neg, hneg]
  simp_rw [← walshSign_add]
  rw [walshSign_sum]
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left (hadd.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt hadd.mp h)]

/-- Parseval over the real binary characters, with unnormalized coefficients. -/
theorem walsh_parseval (P : ProbDist (Ι → ZMod 2)) :
    (∑ a, (∑ x, P.pmf x * walshSign a x) ^ 2) =
      (Fintype.card (Ι → ZMod 2) : ℝ) * ∑ x, P.pmf x ^ 2 := by
  classical
  let n : ℝ := Fintype.card (Ι → ZMod 2)
  calc
    _ = ∑ a, ∑ x, ∑ y, (P.pmf x * P.pmf y) * (walshSign a x * walshSign a y) := by
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ x, ∑ y, (P.pmf x * P.pmf y) * (if x = y then n else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum, walshSign_mul_sum]
    _ = _ := by
      simp_rw [mul_ite, mul_zero]
      simp [n, pow_two, Finset.mul_sum, mul_comm]

/-- The Walsh coefficient of a linear hash of independent binary noise
is the product of input biases along the corresponding pulled-back character. -/
theorem walsh_coefficient_of_independent_hash
    (P : ProbDist (Ι → ZMod 2)) (Q : Ι → ProbDist (ZMod 2))
    (hprod : ∀ x, P.pmf x = ∏ i, (Q i).pmf (x i))
    (M : Matrix Ι Κ (ZMod 2)) (a : Κ → ZMod 2) :
    (∑ z, (P.map (fun x => x ᵥ* M)).pmf z * walshSign a z) =
      ∏ i, ∑ x, (Q i).pmf x * binarySign ((M *ᵥ a) i * x) := by
  rw [← sum_pmf_mul_comp]
  have hdot (x : Ι → ZMod 2) : dotProduct a (x ᵥ* M) = dotProduct (M *ᵥ a) x := by
    rw [dotProduct_comm a, ← Matrix.dotProduct_mulVec, dotProduct_comm x]
  simp_rw [walshSign, hdot, dotProduct, binarySign_sum, hprod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (Q i).pmf x * binarySign ((M *ᵥ a) i * x))).symm

/-- The entropy deficit to uniform is at most the sum of squared
nonconstant Walsh coefficients divided by `log 2`. -/
theorem entropy_deficit_le_walsh_squares (P : ProbDist (Ι → ZMod 2)) :
    log2 (Fintype.card (Ι → ZMod 2) : ℝ) - shannonEntropy P ≤
      (∑ a ∈ (Finset.univ.erase (0 : Ι → ZMod 2)), (∑ x, P.pmf x * walshSign a x) ^ 2) /
        Real.log 2 := by
  classical
  let n : ℝ := Fintype.card (Ι → ZMod 2)
  let c (a : Ι → ZMod 2) := ∑ x, P.pmf x * walshSign a x
  have hn : 0 < n := by
    change (0 : ℝ) < (Fintype.card (Ι → ZMod 2) : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Ι → ZMod 2))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hzero : c 0 = 1 := by simp [c, walshSign, binarySign, dotProduct, P.sum_one]
  have hsum : (∑ a ∈ Finset.univ.erase 0, c a ^ 2) = n * (∑ x, P.pmf x ^ 2) - 1 := by
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset (Ι → ZMod 2)))
      (fun a => c a ^ 2) (Finset.mem_univ 0)
    rw [hzero, one_pow] at h
    rw [show (∑ a, c a ^ 2) = _ from walsh_parseval P] at h
    linarith
  rw [← Bridge.klDivergence_uniform]
  change _ ≤ (∑ a ∈ Finset.univ.erase 0, c a ^ 2) / Real.log 2
  rw [hsum]
  unfold klDivergence
  have hpoint (x : Ι → ZMod 2) :
      (if P.pmf x ≤ 0 then 0 else P.pmf x * log2 (P.pmf x / (ProbDist.uniform).pmf x)) ≤
        (n * P.pmf x ^ 2 - P.pmf x) / Real.log 2 := by
    rcases (P.nonneg x).eq_or_lt with h | h
    · simp [← h]
    · rw [ite_eq_right h.not_ge]
      change P.pmf x * (Real.log (P.pmf x / (1 / n)) / Real.log 2) ≤ _
      rw [div_div_eq_mul_div, div_one, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hlog.le
      have hmono := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (mul_pos h hn)) h.le
      nlinarith only [hmono]
  refine (Finset.sum_le_sum fun x _ => hpoint x).trans_eq ?_
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, P.sum_one]

/-- Entropy deficit of a linear prefix hash bounded by the product biases
of the nonzero column combinations. -/
theorem entropy_deficit_le_independent_hash
    (P : ProbDist (Ι → ZMod 2)) (Q : Ι → ProbDist (ZMod 2))
    (hprod : ∀ x, P.pmf x = ∏ i, (Q i).pmf (x i))
    (M : Matrix Ι Κ (ZMod 2)) :
    let R := P.map (fun x => x ᵥ* M)
    log2 (Fintype.card (Κ → ZMod 2) : ℝ) - shannonEntropy R ≤
      (∑ a ∈ (Finset.univ.erase (0 : Κ → ZMod 2)),
        ∏ i, if (M *ᵥ a) i = 0 then 1 else ((Q i).pmf 0 - (Q i).pmf 1) ^ 2) / Real.log 2 := by
  classical
  refine (entropy_deficit_le_walsh_squares (P.map (fun x => x ᵥ* M))).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [walsh_coefficient_of_independent_hash P Q hprod M a, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hbit (b : ZMod 2) :
      (∑ x, (Q i).pmf x * binarySign (b * x)) =
        if b = 0 then 1 else (Q i).pmf 0 - (Q i).pmf 1 := by
    rcases binary_cases b with rfl | rfl
    · simp [binarySign, (Q i).sum_one]
    · have hcard : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [hcard]
      norm_num [binarySign]
      ring
  rw [hbit]
  split_ifs <;> simp

/-- Independent reliability labels turn an averaged squared product bias
into the same average squared bias raised to the support size. -/
theorem squared_bias_product_average {L : Type*} [Fintype L]
    (Q : ProbDist L) (B : L → ℝ) (x : Ι → ZMod 2) :
    let ρ := ∑ l, Q.pmf l * B l ^ 2
    (∑ z : Ι → L, (∏ i, Q.pmf (z i)) * ∏ i, if x i = 0 then 1 else B (z i) ^ 2) =
      ρ ^ (Finset.univ.filter (fun i => x i ≠ 0)).card := by
  let ρ := ∑ l, Q.pmf l * B l ^ 2
  let w (i : Ι) (l : L) := Q.pmf l * (if x i = 0 then 1 else B l ^ 2)
  have hw (i : Ι) : (∑ l, w i l) = if x i ≠ 0 then ρ else 1 := by
    by_cases h : x i = 0 <;> simp [h, w, ρ, Q.sum_one]
  calc
    _ = ∑ z : Ι → L, ∏ i, w i (z i) := by simp only [w, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ l, w i l := (Fintype.prod_sum w).symm
    _ = ρ ^ (Finset.univ.filter (fun i => x i ≠ 0)).card := by
      simp_rw [hw]
      rw [← Finset.prod_filter, Finset.prod_const]

/-- The squared binary bias is bounded by the entropy deficit with the
Pinsker constant in bits. Averaging this bound applies to any label law. -/
theorem binary_squared_bias_le_deficit (P : ProbDist (ZMod 2)) :
    (P.pmf 0 - P.pmf 1) ^ 2 ≤ 2 * Real.log 2 * (1 - shannonEntropy P) := by
  let U : ProbDist (ZMod 2) := ProbDist.uniform
  have hcard : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)) := by decide
  have hu (x : ZMod 2) : U.pmf x = 1 / 2 := by simp [U, ProbDist.uniform, ZMod.card]
  have hsum : P.pmf 0 + P.pmf 1 = 1 := by
    have h := P.sum_one
    simpa only [hcard, Finset.sum_insert h01, Finset.sum_singleton] using h
  have htv : tvDistance P U = |P.pmf 0 - 1 / 2| := by
    simp only [tvDistance, hu, hcard, Finset.sum_insert h01,
      Finset.sum_singleton, show P.pmf 1 - 1 / 2 = -(P.pmf 0 - 1 / 2) by linarith,
      abs_neg]
    ring
  have h := pinsker_inequality P U (absCont_uniform P)
  rw [htv, sq_abs, show klDivergence P U = 1 - shannonEntropy P by
    rw [show U = ProbDist.uniform from rfl, klDivergence_uniform]
    rw [ZMod.card, Nat.cast_ofNat, log2, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']] at h
  rw [show P.pmf 0 - P.pmf 1 = 2 * (P.pmf 0 - 1 / 2) by linarith]
  nlinarith only [h]

run_cmd do
  for decl in [``walsh_parseval, ``walsh_coefficient_of_independent_hash,
      ``entropy_deficit_le_walsh_squares, ``entropy_deficit_le_independent_hash,
      ``squared_bias_product_average, ``binary_squared_bias_le_deficit] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
