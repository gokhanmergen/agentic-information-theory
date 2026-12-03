import InfoTheory.Bridge.CoverThomas
import InfoTheory.Known.MarkovSource

open InfoTheory InfoTheory.Bridge
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

private theorem probability_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ x, P.pmf x = Q.pmf x) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

section Restriction

variable {V I J T : Type*} [Fintype V] [Fintype I] [Fintype J] [Fintype T]

private theorem iid_sum_restrict_left [DecidableEq I] [DecidableEq J] [DecidableEq T] (P : ProbDist V) (e : I ⊕ J ≃ T)
    (f : (I → V) → ℝ) :
    (∑ x : T → V, (∏ k : T, P.pmf (x k)) * f (fun i => x (e (.inl i)))) =
      ∑ y : I → V, (∏ i : I, P.pmf (y i)) * f y := by
  classical
  let split : (T → V) ≃ (I → V) × (J → V) :=
    (e.symm.arrowCongr (Equiv.refl V)).trans (Equiv.sumArrowEquivProdArrow I J V)
  have hl (z : (I → V) × (J → V)) (i : I) : split.symm z (e (.inl i)) = z.1 i := by
    change ((Equiv.sumArrowEquivProdArrow I J V).symm z) (e.symm (e (.inl i))) = z.1 i
    rw [e.symm_apply_apply]
    exact Equiv.sumArrowEquivProdArrow_symm_apply_inl z.1 z.2 i
  have hr (z : (I → V) × (J → V)) (j : J) : split.symm z (e (.inr j)) = z.2 j := by
    change ((Equiv.sumArrowEquivProdArrow I J V).symm z) (e.symm (e (.inr j))) = z.2 j
    rw [e.symm_apply_apply]
    exact Equiv.sumArrowEquivProdArrow_symm_apply_inr z.1 z.2 j
  have hweight (z : (I → V) × (J → V)) :
      (∏ k : T, P.pmf (split.symm z k)) =
        (∏ i : I, P.pmf (z.1 i)) * ∏ j : J, P.pmf (z.2 j) := by
    rw [← Equiv.prod_comp e (fun k => P.pmf (split.symm z k)), Fintype.prod_sum_type]
    simp only [hl, hr]
  have hnorm : (∑ z : J → V, ∏ j : J, P.pmf (z j)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [P.sum_one]
  calc
    _ = ∑ z : (I → V) × (J → V),
        (∏ k : T, P.pmf (split.symm z k)) * f (fun i => split.symm z (e (.inl i))) :=
      (Equiv.sum_comp split.symm (fun x => (∏ k : T, P.pmf (x k)) * f (fun i => x (e (.inl i))))).symm
    _ = ∑ z : (I → V) × (J → V),
        ((∏ i : I, P.pmf (z.1 i)) * f z.1) * (∏ j : J, P.pmf (z.2 j)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hweight, show (fun i => split.symm z (e (.inl i))) = z.1 from funext (hl z)]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hnorm, mul_one]

end Restriction

variable {V : Type*} [Fintype V]

/-- The restriction of a finite iid word to any injected coordinates has
exactly the shorter iid law. The alphabet law may have zero-mass atoms. -/
theorem iidDist_map_restriction (P : ProbDist V) {m n : ℕ} (e : Fin m ↪ Fin n) :
    (iidDist P n).map (fun x i => x (e i)) = iidDist P m := by
  classical
  let J := (Set.range e)ᶜ
  let u : Fin m ⊕ J ≃ Fin n :=
    ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl J)).trans
      (Equiv.Set.sumCompl (Set.range e))
  apply probability_ext
  intro y
  simp only [ProbDist.map, iidDist]
  have h := iid_sum_restrict_left P u (fun w => if w = y then 1 else 0)
  change (∑ x : Fin n → V, (∏ k, P.pmf (x k)) * (if (fun i => x (e i)) = y then 1 else 0)) =
    ∑ w : Fin m → V, (∏ i, P.pmf (w i)) * (if w = y then 1 else 0) at h
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h
  by_cases hx : (fun i => x (e i)) = y <;> simp [hx]

/-- Read the first `q * m` coordinates as `q` blocks of length `m`. -/
def groupedPrefix (q m r : ℕ) (x : Fin (q * m + r) → V) : Fin q → Fin m → V :=
  fun a b => x ((finProdFinEquiv (a, b)).castAdd r)

private def groupingEquiv (q m : ℕ) : (Fin (q * m) → V) ≃ (Fin q → Fin m → V) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl V)).trans (Equiv.curry (Fin q) (Fin m) V)

private theorem iidDist_map_groupingEquiv (P : ProbDist V) (q m : ℕ) :
    (iidDist P (q * m)).map (groupingEquiv (V := V) q m) = iidDist (iidDist P m) q := by
  classical
  let e := groupingEquiv (V := V) q m
  apply probability_ext
  intro y
  simp only [ProbDist.map, iidDist]
  rw [Finset.sum_eq_single (e.symm y), ite_eq_left (e.apply_symm_apply y)]
  · rw [← Equiv.prod_comp finProdFinEquiv (fun k => P.pmf (e.symm y k)),
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    change P.pmf (y (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1
      (finProdFinEquiv.symm (finProdFinEquiv (a, b))).2) = P.pmf (y a b)
    rw [Equiv.symm_apply_apply]
  · intro x _ hx
    rw [ite_eq_right fun h => hx (e.eq_symm_apply.mpr h)]
  · simp

/-- The complete blocks in an iid word are iid with the product block law.
The trailing letters are summed out exactly. -/
theorem iidDist_map_groupedPrefix (P : ProbDist V) (q m r : ℕ) :
    (iidDist P (q * m + r)).map (groupedPrefix q m r) = iidDist (iidDist P m) q := by
  let e : Fin (q * m) ↪ Fin (q * m + r) := ⟨fun i => i.castAdd r, Fin.castAdd_injective _ r⟩
  have heq : groupedPrefix (V := V) q m r =
      groupingEquiv (V := V) q m ∘ (fun x i => x (e i)) := rfl
  rw [heq, ← map_comp_eq, iidDist_map_restriction, iidDist_map_groupingEquiv]

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
