import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace DeletionKernelTransfer

/-- The catalog's subsequence-count recursion. -/
def subseqCount : List Bool → List Bool → ℕ
  | _, [] => 1
  | [], _ :: _ => 0
  | a :: xs, b :: ys =>
      subseqCount xs (b :: ys) + (if a = b then subseqCount xs ys else 0)

/-- The catalog's finite channel weight. -/
noncomputable def catalogProb (d : ℝ) (xs ys : List Bool) : ℝ :=
  if ys.length ≤ xs.length then
    (subseqCount xs ys : ℝ) * (1 - d) ^ ys.length * d ^ (xs.length - ys.length)
  else 0

/-- The random deletion/survival recursion used in Soysal's channel. -/
noncomputable def recursiveProb (d : ℝ) : List Bool → List Bool → ℝ
  | [], [] => 1
  | [], _ :: _ => 0
  | _ :: xs, [] => d * recursiveProb d xs []
  | a :: xs, b :: ys => d * recursiveProb d xs (b :: ys) +
      (if a = b then (1 - d) * recursiveProb d xs ys else 0)

private theorem count_eq_zero_of_length_lt (xs ys : List Bool) (h : xs.length < ys.length) :
    subseqCount xs ys = 0 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [subseqCount]
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have h₁ : xs.length < (b :: ys).length := by simp only [List.length_cons] at *; omega
      have h₂ : xs.length < ys.length := by simp only [List.length_cons] at h; omega
      simp [subseqCount, ih _ h₁, ih _ h₂]

/-- The two channel representations agree for every word and deletion parameter. -/
theorem catalogProb_eq_recursiveProb (d : ℝ) (xs ys : List Bool) :
    catalogProb d xs ys = recursiveProb d xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp [catalogProb, recursiveProb, subseqCount]
  | cons a xs ih =>
    cases ys with
    | nil =>
      rw [recursiveProb, ← ih]
      simp [catalogProb, subseqCount, pow_succ, mul_comm]
    | cons b ys =>
      rw [recursiveProb, ← ih, ← ih]
      by_cases hLong : xs.length < ys.length
      · have h₁ : ¬ ys.length + 1 ≤ xs.length + 1 := by omega
        have h₂ : ¬ ys.length + 1 ≤ xs.length := by omega
        have h₃ : ¬ ys.length ≤ xs.length := by omega
        simp [catalogProb, h₁, h₂, h₃]
      · have hle : ys.length ≤ xs.length := by omega
        have h₁ : ys.length + 1 ≤ xs.length + 1 := by omega
        by_cases hShort : ys.length + 1 ≤ xs.length
        · have hpow : xs.length - ys.length = (xs.length - (ys.length + 1)) + 1 := by omega
          have hdPow : d ^ (xs.length - ys.length) = d ^ (xs.length - (ys.length + 1)) * d := by
            rw [hpow, pow_succ]
          by_cases hab : a = b <;>
            simp only [catalogProb, List.length_cons, hle, h₁, hShort, if_true,
              subseqCount, hab, if_false, Nat.cast_add, add_zero, Nat.add_sub_add_right, hdPow, pow_succ] <;>
            ring
        · have heq : xs.length = ys.length := by omega
          have hzero : subseqCount xs (b :: ys) = 0 :=
            count_eq_zero_of_length_lt _ _ (by simp [heq])
          by_cases hab : a = b <;>
            simp [catalogProb, List.length_cons, subseqCount, hab, hzero, heq, pow_succ]; ring

/-- A Boolean mask keeps exactly the true positions of the input word. -/
def maskOutput {n : ℕ} (x e : Fin n → Bool) : List Bool :=
  ((List.finRange n).filter (fun i => e i)).map x

private theorem maskOutput_cons {n : ℕ} (a b : Bool) (x e : Fin n → Bool) :
    maskOutput (Fin.cons a x) (Fin.cons b e) =
      if b then a :: maskOutput x e else maskOutput x e := by
  cases b <;> simp [maskOutput, List.finRange_succ, List.filter_map, List.map_map,
    Function.comp_def]

/-- The pushforward mass from independent survival masks in Soysal's definition. -/
noncomputable def maskProbability {n : ℕ} (d : ℝ) (x : Fin n → Bool) (y : List Bool) : ℝ :=
  ∑ e : Fin n → Bool, if maskOutput x e = y then ∏ i, if e i then 1 - d else d else 0

theorem mask_eq_recursive (d : ℝ) (n : ℕ) (x : Fin n → Bool) (y : List Bool) :
    maskProbability d x y = recursiveProb d (List.ofFn x) y := by
  classical
  induction n generalizing y with
  | zero =>
    cases y <;> simp [maskProbability, maskOutput, recursiveProb]
  | succ n ih =>
    rw [← Fin.cons_self_tail x]
    let a : Bool := x 0
    let xs : Fin n → Bool := Fin.tail x
    change maskProbability d (Fin.cons a xs) y = recursiveProb d (List.ofFn (Fin.cons a xs)) y
    rw [List.ofFn_succ]
    unfold maskProbability
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.consEquiv, Equiv.coe_fn_mk,
      maskOutput_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true,
      if_false, if_true]
    have hFirst : (∑ e : Fin n → Bool, if maskOutput xs e = y then
        d * (∏ i, if e i then 1 - d else d) else 0) = d * recursiveProb d (List.ofFn xs) y := by
      rw [← ih xs y, maskProbability, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      split <;> simp [*]
    rw [hFirst]
    cases y with
    | nil => simp [recursiveProb]
    | cons b ys =>
      by_cases hab : a = b
      · subst b
        simp only [List.cons.injEq, true_and, recursiveProb, if_true]
        have hSecond : (∑ e : Fin n → Bool, if maskOutput xs e = ys then
            (1 - d) * (∏ i, if e i then 1 - d else d) else 0) =
            (1 - d) * recursiveProb d (List.ofFn xs) ys := by
          rw [← ih xs ys, maskProbability, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          split <;> simp [*]
        rw [hSecond]
        ring
      · simp [recursiveProb, hab]

/-- The catalog weight is exactly the mask-sum mass, including repeated deletions yielding one word. -/
theorem catalogProb_eq_maskProbability (d : ℝ) (n : ℕ) (x : Fin n → Bool) (y : List Bool) :
    catalogProb d (List.ofFn x) y = maskProbability d x y := by
  rw [catalogProb_eq_recursiveProb, mask_eq_recursive]

/-- The catalog's dependent-tuple output type and Soysal's bounded lists index the same words. -/
def outputEquiv (n : ℕ) : (Σ k : Fin (n + 1), Fin k.val → Bool) ≃
    {ys : List Bool // ys.length ≤ n} where
  toFun y := ⟨List.ofFn y.2, by simpa using Nat.lt_succ_iff.mp y.1.isLt⟩
  invFun y := ⟨⟨y.val.length, Nat.lt_succ_iff.mpr y.property⟩, y.val.get⟩
  left_inv := by
    rintro ⟨⟨k, hk⟩, f⟩
    apply Sigma.ext
    · apply Fin.ext
      simp
    · change HEq (List.ofFn f).get f
      have hLen : (List.ofFn f).length = k := List.length_ofFn
      have hFun : (List.ofFn f).get = fun i => f (Fin.cast hLen i) := by
        funext i
        exact List.get_ofFn f i
      have hCast {m k : ℕ} (h : m = k) (g : Fin k → Bool) :
          HEq (fun i : Fin m => g (Fin.cast h i)) g := by
        subst k
        rfl
      rw [hFun]
      exact hCast hLen f
  right_inv := by
    intro y
    apply Subtype.ext
    exact List.ofFn_get y.val

/-- Relabeling a finite output alphabet and changing from nats to bits preserves the entropy formula. -/
theorem entropy_reindex_bits {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → ℝ) :
    (∑ a : α, Real.negMulLog (p (e a)) / Real.log 2) =
      (-(∑ b : β, p b * Real.log (p b))) / Real.log 2 := by
  calc
    _ = ∑ b : β, Real.negMulLog (p b) / Real.log 2 := e.sum_comp _
    _ = _ := by simp only [← Finset.sum_div, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]

/-- The catalog's entropy difference in bits agrees with the corresponding one in nats. -/
theorem information_reindex_bits {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (e : A ≃ B) (p : X → ℝ) (K : X → B → ℝ) :
    ((∑ a : A, Real.negMulLog (∑ x : X, p x * K x (e a)) / Real.log 2) -
      ∑ x : X, p x * ∑ a : A, Real.negMulLog (K x (e a)) / Real.log 2) =
    ((-(∑ b : B, (∑ x : X, p x * K x b) * Real.log (∑ x : X, p x * K x b))) -
      ∑ x : X, p x * (-(∑ b : B, K x b * Real.log (K x b)))) / Real.log 2 := by
  rw [entropy_reindex_bits e (fun b => ∑ x : X, p x * K x b), sub_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [entropy_reindex_bits e (K x)]
  ring

end DeletionKernelTransfer

#print axioms DeletionKernelTransfer.catalogProb_eq_recursiveProb
#print axioms DeletionKernelTransfer.outputEquiv

#print axioms DeletionKernelTransfer.information_reindex_bits

#print axioms DeletionKernelTransfer.catalogProb_eq_maskProbability
