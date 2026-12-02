import InfoTheory.Solutions.IntrinsicVsSecretKeyGap

open scoped BigOperators
open InfoTheory InfoTheory.Bridge
open InfoTheory.Solutions.IntrinsicVsSecretKeyGap

namespace InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion

variable {X Y Z U J : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype U] [Fintype J]

/-- Apply a channel to the final component, retaining the first two components. -/
def degrade (P : ProbDist (X × Y × Z)) (W : DMC Z J) : ProbDist (X × Y × J) where
  pmf t := ∑ z : Z, P.pmf (t.1, t.2.1, z) * W.trans z t.2.2
  nonneg t := Finset.sum_nonneg fun z _ => mul_nonneg (P.nonneg _) (W.nonneg _ _)
  sum_one := by
    simp_rw [Fintype.sum_prod_type]
    calc ∑ x : X, ∑ y : Y, ∑ j : J, ∑ z : Z, P.pmf (x, y, z) * W.trans z j
        = ∑ x : X, ∑ y : Y, ∑ z : Z, ∑ j : J, P.pmf (x, y, z) * W.trans z j := by
          congr 1
          ext x
          congr 1
          ext y
          exact Finset.sum_comm
      _ = ∑ x : X, ∑ y : Y, ∑ z : Z, P.pmf (x, y, z) := by
          simp_rw [← Finset.mul_sum, W.sum_one, mul_one]
      _ = 1 := by simpa only [Fintype.sum_prod_type] using P.sum_one

theorem tvDistance_degrade_le (P Q : ProbDist (X × Y × Z)) (W : DMC Z J) :
    tvDistance (degrade P W) (degrade Q W) ≤ tvDistance P Q := by
  unfold tvDistance
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  calc
    ∑ j, |(degrade P W).pmf (x, y, j) - (degrade Q W).pmf (x, y, j)| ≤
        ∑ j, ∑ z, |P.pmf (x, y, z) - Q.pmf (x, y, z)| * W.trans z j := by
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [degrade, ← Finset.sum_sub_distrib, ← sub_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun z _ => by rw [abs_mul, abs_of_nonneg (W.nonneg z j)])
    _ = ∑ z, |P.pmf (x, y, z) - Q.pmf (x, y, z)| := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, W.sum_one, mul_one]

theorem degrade_third (P : ProbDist (X × Y × Z)) (W : DMC Z J) (j : J) :
    ((degrade P W).map (fun t => t.2.2)).pmf j =
      ∑ z, (P.map (fun t => t.2.2)).pmf z * W.trans z j := by
  rw [ivsk_map_z]
  change (∑ x : X, ∑ y : Y, ∑ z : Z, P.pmf (x, y, z) * W.trans z j) = _
  simp_rw [ivsk_map_z, Finset.sum_mul]
  calc
    _ = ∑ x : X, ∑ z : Z, ∑ y : Y, P.pmf (x, y, z) * W.trans z j :=
      Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Move the auxiliary into the first coordinate for conditional independence given Eve's observation. -/
noncomputable def auxOrder (Q : ProbDist ((X × Y × Z) × U)) : ProbDist (U × (X × Y) × Z) :=
  Q.map fun t => (t.2, (t.1.1, t.1.2.1), t.1.2.2)

/-- View the original observation and the auxiliary as one channel input. -/
noncomputable def combineSide (P : ProbDist (U × (X × Y) × Z)) : ProbDist (X × Y × (Z × U)) :=
  P.map fun t => (t.2.1.1, t.2.1.2, (t.2.2, t.1))

theorem combineSide_auxOrder (Q : ProbDist ((X × Y × Z) × U)) :
    combineSide (auxOrder Q) = Q.map (fun t => (t.1.1, t.1.2.1, (t.1.2.2, t.2))) := by
  rw [combineSide, auxOrder, map_comp_eq]
  rfl

/-- Total variation does not increase under the rearrangement. -/
theorem auxOrder_tv_le (P Q : ProbDist (U × (X × Y) × Z)) :
    tvDistance (combineSide P) (combineSide Q) ≤ tvDistance P Q :=
  tvDistance_map_le _ _ _


private theorem probDist_ext_pmf {A : Type*} [Fintype A] {P Q : ProbDist A}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

private theorem map_pmf_equiv_apply {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (e : A ≃ B) (a : A) :
    (P.map e).pmf (e a) = P.pmf a := by
  classical
  rw [ivsk_map_pmf]
  simp only [e.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem auxOrder_pmf (Q : ProbDist ((X × Y × Z) × U))
    (u : U) (x : X) (y : Y) (z : Z) :
    (auxOrder Q).pmf (u, (x, y), z) = Q.pmf ((x, y, z), u) := by
  let e : ((X × Y × Z) × U) ≃ U × (X × Y) × Z :=
    { toFun := fun t => (t.2, (t.1.1, t.1.2.1), t.1.2.2)
      invFun := fun t => ((t.2.1.1, t.2.1.2, t.2.2), t.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact map_pmf_equiv_apply Q e ((x, y, z), u)

private theorem combineSide_pmf (P : ProbDist (U × (X × Y) × Z))
    (x : X) (y : Y) (z : Z) (u : U) :
    (combineSide P).pmf (x, y, (z, u)) = P.pmf (u, (x, y), z) := by
  let e : (U × (X × Y) × Z) ≃ X × Y × (Z × U) :=
    { toFun := fun t => (t.2.1.1, t.2.1.2, (t.2.2, t.1))
      invFun := fun t => (t.2.2.2, (t.1, t.2.1), t.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact map_pmf_equiv_apply P e (u, (x, y), z)

private theorem condIndepDist_map_first_third (P : ProbDist (U × (X × Y) × Z)) :
    (condIndepDist P).map (fun t => (t.1, t.2.2)) = P.map (fun t => (t.1, t.2.2)) := by
  classical
  refine probDist_ext_pmf fun uz => ?_
  obtain ⟨u, z⟩ := uz
  rw [ivsk_map_xz, ivsk_map_xz]
  let m := ∑ a : U, ∑ b : X × Y, P.pmf (a, b, z)
  let r := ∑ b : X × Y, P.pmf (u, b, z)
  have hprod (b : X × Y) :
      (condIndepDist P).pmf (u, b, z) = ivskCI m r (∑ a : U, P.pmf (a, b, z)) :=
    ivsk_condIndep_pmf P u b z
  change (∑ b : X × Y, (condIndepDist P).pmf (u, b, z)) = r
  by_cases hm : m = 0
  · have hr : r = 0 := by
      have hrows := (Finset.sum_eq_zero_iff_of_nonneg (fun a (_ : a ∈ Finset.univ) =>
        Finset.sum_nonneg fun b _ => P.nonneg (a, b, z))).mp hm
      exact hrows u (Finset.mem_univ u)
    simp [hprod, ivskCI, hm, hr]
  · simp_rw [hprod, ivskCI, ite_eq_right hm, ← Finset.sum_div, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    exact mul_div_cancel_right₀ r hm

private theorem combineSide_third (P : ProbDist (U × (X × Y) × Z)) :
    (combineSide P).map (fun t => t.2.2) =
      (P.map (fun t => (t.1, t.2.2))).map Prod.swap := by
  rw [combineSide, map_comp_eq, map_comp_eq]
  rfl

/-- Degrading the original and Markovized law gives the same auxiliary marginal. -/
theorem degrade_markov_third_eq (Q : ProbDist ((X × Y × Z) × U))
    (W : DMC (Z × U) J) :
    (degrade (combineSide (auxOrder Q)) W).map (fun t => t.2.2) =
      (degrade (combineSide (condIndepDist (auxOrder Q))) W).map (fun t => t.2.2) := by
  refine probDist_ext_pmf fun j => ?_
  rw [degrade_third, degrade_third, combineSide_third, combineSide_third,
    condIndepDist_map_first_third]

/-- After replacing the auxiliary by its conditionally independent version, applying the
channel to Eve's observation and the auxiliary is a degradation of Eve's observation. -/
theorem degrade_markov_witness (Q : ProbDist ((Fin 2 × Fin 2 × Fin 3) × U))
    (hQ : Q.fst = ivskP) (W : DMC (Fin 3 × U) J) :
    ∃ W' : DMC (Fin 3) J, ∀ x y j,
      (degrade (combineSide (condIndepDist (auxOrder Q))) W).pmf (x, y, j) =
        ∑ z, ivskP.pmf (x, y, z) * W'.trans z j := by
  classical
  let R := auxOrder Q
  let pZ (z : Fin 3) := ∑ x : Fin 2, ∑ y : Fin 2, ivskP.pmf (x, y, z)
  let pUZ (u : U) (z : Fin 3) := ∑ xy : Fin 2 × Fin 2, R.pmf (u, xy, z)
  have hxy (x y : Fin 2) (z : Fin 3) :
      (∑ u : U, R.pmf (u, (x, y), z)) = ivskP.pmf (x, y, z) := by
    simp_rw [R, auxOrder_pmf]
    change Q.fst.pmf (x, y, z) = _
    rw [hQ]
  have hmass (z : Fin 3) : (∑ u : U, pUZ u z) = pZ z := by
    change (∑ u : U, ∑ xy : Fin 2 × Fin 2, R.pmf (u, xy, z)) = pZ z
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    simp_rw [hxy]
    rfl
  have hpZ (z : Fin 3) : 0 < pZ z := by
    fin_cases z <;> norm_num [pZ, Fin.sum_univ_two, ivskP, ivskPXY, ivskWZ, ivskPL]
  let W' : DMC (Fin 3) J :=
    { trans := fun z j => ∑ u : U, pUZ u z / pZ z * W.trans (z, u) j
      nonneg := fun z j => Finset.sum_nonneg fun u _ => mul_nonneg
        (div_nonneg (Finset.sum_nonneg fun xy _ => R.nonneg (u, xy, z)) (hpZ z).le)
        (W.nonneg _ _)
      sum_one := fun z => by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, W.sum_one, mul_one]
        rw [← Finset.sum_div, hmass, div_self (hpZ z).ne'] }
  refine ⟨W', fun x y j => ?_⟩
  change (∑ k : Fin 3 × U, (combineSide (condIndepDist R)).pmf (x, y, k) * W.trans k j) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  change (∑ u : U, (combineSide (condIndepDist R)).pmf (x, y, (z, u)) * W.trans (z, u) j) =
    ivskP.pmf (x, y, z) * ∑ u : U, pUZ u z / pZ z * W.trans (z, u) j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [combineSide_pmf, ivsk_condIndep_pmf]
  change ivskCI (∑ a : U, pUZ a z) (pUZ u z) (∑ a : U, R.pmf (a, (x, y), z)) *
      W.trans (z, u) j = _
  rw [hmass, hxy, ivskCI, ite_eq_right (hpZ z).ne']
  ring

end InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion
