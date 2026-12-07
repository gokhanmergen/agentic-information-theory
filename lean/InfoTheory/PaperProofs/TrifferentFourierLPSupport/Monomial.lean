import InfoTheory.PaperProofs.TrifferentFourierLPSupport.Rank
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.TrifferentFourierLP

private def lowMonomials (k d : ℕ) : Finset (Fin k → Fin 3) :=
  univ.filter fun m => (∑ j, (m j).val) ≤ d

/-- Number of reduced ternary monomials of total degree at most `d`. -/
def monomCount (k d : ℕ) : ℕ := (lowMonomials k d).card

private def reducedExponent (e : ℕ) : Fin 3 :=
  if e = 0 then 0 else if e % 2 = 1 then 1 else 2

private lemma reducedExponent_le (e : ℕ) : (reducedExponent e).val ≤ e := by
  unfold reducedExponent
  split_ifs <;> simp_all <;> omega

private lemma pow_reducedExponent (x : ZMod 3) (e : ℕ) :
    x ^ (reducedExponent e).val = x ^ e := by
  by_cases he : e = 0
  · simp [he, reducedExponent]
  by_cases hx : x = 0
  · have hr : (reducedExponent e).val ≠ 0 := by
      unfold reducedExponent
      split_ifs <;> simp_all
    simp [hx, zero_pow he, zero_pow hr]
  have hsq : x ^ 2 = 1 := (show ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 by decide) x hx
  have hde : e = 2 * (e / 2) + e % 2 := by omega
  conv_rhs => rw [hde, pow_add, pow_mul, hsq, one_pow, one_mul]
  unfold reducedExponent
  by_cases hm : e % 2 = 1
  · simp [he, hm]
  · have hz : e % 2 = 0 := by omega
    simp [he, hm, hz, hsq]

private def monomialValue {k : ℕ} (x : Fin k → ZMod 3) (m : Fin k → Fin 3) : ZMod 3 :=
  ∏ j, x j ^ (m j).val

private theorem degree_rank_bound {k d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : MvPolynomial (Fin k ⊕ Fin k) (ZMod 3)) (hP : P.totalDegree ≤ d)
    (x : ι → Fin k → ZMod 3) (y : κ → Fin k → ZMod 3) :
    (Matrix.of fun i j => MvPolynomial.eval (Sum.elim (x i) (y j)) P).rank ≤
      2 * monomCount k (d / 2) := by
  classical
  let A := lowMonomials k (d / 2)
  let exL (m : (Fin k ⊕ Fin k) →₀ ℕ) (j : Fin k) := reducedExponent (m (.inl j))
  let exR (m : (Fin k ⊕ Fin k) →₀ ℕ) (j : Fin k) := reducedExponent (m (.inr j))
  have hdeg (m : P.support) : exL m ∈ A ∨ exR m ∈ A := by
    have hd := (MvPolynomial.le_totalDegree m.property).trans hP
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at hd
    have hl : (∑ j, (exL m j).val) ≤ ∑ j, m.val (.inl j) :=
      sum_le_sum fun j _ => reducedExponent_le _
    have hr : (∑ j, (exR m j).val) ≤ ∑ j, m.val (.inr j) :=
      sum_le_sum fun j _ => reducedExponent_le _
    simp only [A, lowMonomials, mem_filter, mem_univ, true_and]
    omega
  let tag (m : P.support) : A ⊕ A :=
    if hm : exL m ∈ A then .inl ⟨_, hm⟩ else .inr ⟨_, (hdeg m).resolve_left hm⟩
  let L : Matrix ι (A ⊕ A) (ZMod 3) := fun i t =>
    match t with
    | .inl a => monomialValue (x i) a
    | .inr a => ∑ m : P.support, if tag m = .inr a then
        P.coeff m * monomialValue (x i) (exL m) else 0
  let R : Matrix (A ⊕ A) κ (ZMod 3) := fun t j =>
    match t with
    | .inl a => ∑ m : P.support, if tag m = .inl a then
        P.coeff m * monomialValue (y j) (exR m) else 0
    | .inr a => monomialValue (y j) a
  have he : (Matrix.of fun i j => MvPolynomial.eval (Sum.elim (x i) (y j)) P) = L * R := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Matrix.of_apply, L, R, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
    rw [sum_comm, sum_comm (s := (univ : Finset A)), ← sum_add_distrib]
    conv_lhs => rw [P.as_sum]
    rw [MvPolynomial.eval_sum, ← sum_attach P.support]
    apply sum_congr rfl
    intro m _
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hl : (∏ t, x i t ^ m.val (.inl t)) = monomialValue (x i) (exL m) :=
      prod_congr rfl (fun t _ => (pow_reducedExponent _ _).symm)
    have hr : (∏ t, y j t ^ m.val (.inr t)) = monomialValue (y j) (exR m) :=
      prod_congr rfl (fun t _ => (pow_reducedExponent _ _).symm)
    rw [hl, hr]
    by_cases h : exL m ∈ A
    · have htag : tag m = .inl ⟨exL m, h⟩ := dif_pos h
      simp [htag, mul_comm, mul_assoc]
    · have htag : tag m = .inr ⟨exR m, (hdeg m).resolve_left h⟩ := dif_neg h
      simp [htag, mul_assoc]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (L.rank_le_card_width.trans_eq (by
    simp [A, monomCount, two_mul]))

/-- The support polynomial in linear coordinates on a parent subspace. -/
theorem repeated_card_subspace {n k : ℕ} {C : Finset (Word n)} (hC : Trifferent C)
    {u : Word n} (hu : u ≠ 0) (V : Submodule (ZMod 3) (Word n))
    (hCV : ∀ x ∈ C, x ∈ V) (basis : Module.Basis (Fin k) (ZMod 3) V) :
    (repeated C u).card ≤ 3 * monomCount k (weight u / 2) := by
  classical
  obtain ⟨D, hD, hcard, htri⟩ := large_restriction C hu
  let x (a : D) : V := ⟨a, hCV _ (mem_filter.mp (hD a.property)).1⟩
  let z (a : D) (j : Fin k) := basis.repr (x a) j
  have hcoord (a : D) (i : Fin n) : (a : Word n) i = ∑ j, z a j * (basis j : Word n) i := by
    have h := congrArg (fun v : V => (v : Word n) i) (basis.sum_repr (x a))
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul] at h
    exact h.symm
  let F (i : Fin n) : MvPolynomial (Fin k ⊕ Fin k) (ZMod 3) := 1 +
    ∑ j, MvPolynomial.C ((basis j : Word n) i / u i) *
      (MvPolynomial.X (.inr j) - MvPolynomial.X (.inl j))
  let P := ∏ i ∈ wordSupport u, F i
  have hf (i : Fin n) : (F i).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  have hp : P.totalDegree ≤ weight u := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simpa [weight] using sum_le_sum (s := wordSupport u) (fun i _ => hf i)
  have he : (Matrix.of fun a b => MvPolynomial.eval (Sum.elim (z a) (z b)) P) =
      (Matrix.of fun (a b : D) => pairEval (wordSupport u) a (a + u) b) := by
    ext a b
    simp only [Matrix.of_apply, P, map_prod]
    unfold pairEval
    apply prod_congr rfl
    intro i _
    simp only [F, map_add, map_one, map_sum, map_mul, map_sub, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Sum.elim_inr, Sum.elim_inl, Pi.add_apply, add_sub_cancel_left]
    rw [hcoord a i, hcoord b i]
    simp only [div_eq_mul_inv, sum_mul, sub_add_eq_add_sub]
    rw [add_sub_assoc, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  have hr := degree_rank_bound P hp z z
  rw [he, rank_restriction_eq hC hu hD (Or.inr htri)] at hr
  omega

/-- The generating-function upper bound on the number of reduced monomials. -/
theorem monomCount_le_weighted (k d : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (monomCount k d : ℝ) ≤ (1 + t + t ^ 2) ^ k / t ^ d := by
  classical
  apply (le_div_iff₀ (pow_pos ht _)).mpr
  calc
    _ = ∑ _ ∈ lowMonomials k d, t ^ d := by simp [monomCount, nsmul_eq_mul]
    _ ≤ ∑ e ∈ lowMonomials k d, t ^ (∑ j, (e j).val) := by
      exact sum_le_sum fun e he => pow_le_pow_of_le_one ht.le ht' (mem_filter.mp he).2
    _ ≤ ∑ e : Fin k → Fin 3, t ^ (∑ j, (e j).val) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = _ := by
      simp_rw [← prod_pow_eq_pow_sum]
      calc
        _ = (∑ e : Fin 3, t ^ e.val) ^ k := (Fintype.sum_pow _ _).symm
        _ = _ := by simp [Fin.sum_univ_three, add_assoc]

end InfoTheory.PaperProofs.TrifferentFourierLP
