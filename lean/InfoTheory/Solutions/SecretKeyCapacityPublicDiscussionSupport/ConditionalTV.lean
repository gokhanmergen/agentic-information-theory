import InfoTheory.Bridge.Coding
import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.Solutions.IntrinsicVsSecretKeyGap

open scoped BigOperators

namespace InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion

open InfoTheory.Bridge
open InfoTheory.Solutions.IntrinsicVsSecretKeyGap

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Triangle inequality for total variation on a finite alphabet. -/
theorem tvDistance_triangle {A : Type*} [Fintype A] (P Q R : ProbDist A) :
    tvDistance P R ≤ tvDistance P Q + tvDistance Q R := by
  unfold tvDistance
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun a _ => abs_sub_le (P.pmf a) (Q.pmf a) (R.pmf a))
    (by norm_num)

/-- Conditional products with the same conditioning marginal are at most twice as far
apart in total variation as the original joint laws. -/
theorem tvDistance_condIndepDist_le (P Q : ProbDist (X × Y × Z))
    (hz : P.map (fun t => t.2.2) = Q.map (fun t => t.2.2)) :
    tvDistance (condIndepDist P) (condIndepDist Q) ≤ 2 * tvDistance P Q := by
  classical
  have hs :
      ∀ z : Z, (∑ x : X, ∑ y : Y, P.pmf (x, y, z)) =
        ∑ x : X, ∑ y : Y, Q.pmf (x, y, z) := by
    intro z
    rw [← ivsk_map_z, ← ivsk_map_z, hz]
  have hslice (z : Z) :
      (∑ x : X, ∑ y : Y, |(condIndepDist P).pmf (x, y, z) -
          (condIndepDist Q).pmf (x, y, z)|) ≤
        2 * ∑ x : X, ∑ y : Y, |P.pmf (x, y, z) - Q.pmf (x, y, z)| := by
    let px (x : X) := ∑ y : Y, P.pmf (x, y, z)
    let qx (x : X) := ∑ y : Y, Q.pmf (x, y, z)
    let py (y : Y) := ∑ x : X, P.pmf (x, y, z)
    let qy (y : Y) := ∑ x : X, Q.pmf (x, y, z)
    let m := ∑ x, px x
    have hmQ : (∑ x, qx x) = m := (hs z).symm
    have hmP : (∑ y, py y) = m := Finset.sum_comm
    have hm : 0 ≤ m := Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => P.nonneg (x, y, z)
    have hpmf (x : X) (y : Y) :
        (condIndepDist P).pmf (x, y, z) = ivskCI m (px x) (py y) :=
      ivsk_condIndep_pmf P x y z
    have hqmf (x : X) (y : Y) :
        (condIndepDist Q).pmf (x, y, z) = ivskCI m (qx x) (qy y) := by
      rw [ivsk_condIndep_pmf]
      exact congrArg (fun mass => ivskCI mass (qx x) (qy y)) hmQ
    by_cases hm0 : m = 0
    · simp_rw [hpmf, hqmf, ivskCI, ite_eq_left hm0, sub_self, abs_zero, Finset.sum_const_zero]
      positivity
    have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    let sx := ∑ x, |px x - qx x|
    let sy := ∑ y, |py y - qy y|
    let d := ∑ x : X, ∑ y : Y, |P.pmf (x, y, z) - Q.pmf (x, y, z)|
    have hdx : sx ≤ d := by
      refine Finset.sum_le_sum fun x _ => ?_
      simp only [px, qx, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    have hdy : sy ≤ d := by
      unfold d
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun y _ => ?_
      simp only [py, qy, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    have hprod (x : X) (y : Y) : |px x * py y - qx x * qy y| ≤
        |px x - qx x| * py y + qx x * |py y - qy y| := by
      have hpy : 0 ≤ py y := Finset.sum_nonneg fun x _ => P.nonneg (x, y, z)
      have hqx : 0 ≤ qx x := Finset.sum_nonneg fun y _ => Q.nonneg (x, y, z)
      calc
        _ ≤ |px x * py y - qx x * py y| + |qx x * py y - qx x * qy y| :=
          abs_sub_le _ _ _
        _ = _ := by
          rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hpy, abs_of_nonneg hqx]
    have hsum :
        (∑ x : X, ∑ y : Y, (|px x - qx x| * py y + qx x * |py y - qy y|)) =
          (sx + sy) * m := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmP, ← Finset.sum_mul, hmQ, sx, sy]
      ring
    calc
      _ ≤ (∑ x : X, ∑ y : Y, (|px x - qx x| * py y + qx x * |py y - qy y|)) / m := by
        simp_rw [hpmf, hqmf, ivskCI, ite_eq_right hm0, ← sub_div, abs_div, abs_of_pos hmpos,
          Finset.sum_div]
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          div_le_div_of_nonneg_right (hprod x y) hm
      _ = sx + sy := by rw [hsum, mul_div_cancel_right₀ _ hm0]
      _ ≤ 2 * d := by linarith
  have hsum (R S : ProbDist (X × Y × Z)) :
      (∑ t, |R.pmf t - S.pmf t|) =
        ∑ z : Z, ∑ x : X, ∑ y : Y, |R.pmf (x, y, z) - S.pmf (x, y, z)| := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    calc
      _ = ∑ x : X, ∑ z : Z, ∑ y : Y, |R.pmf (x, y, z) - S.pmf (x, y, z)| :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  unfold tvDistance
  rw [hsum, hsum]
  have hbound := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => hslice z)
  rw [← Finset.mul_sum] at hbound
  linarith

/-- Pinsker's inequality for the distance from the law to its conditional product. -/
theorem tvDistance_le_sqrt_condMutualInfo (P : ProbDist (X × Y × Z)) :
    tvDistance P (condIndepDist P) ≤ Real.sqrt (Real.log 2 * condMutualInfo P / 2) := by
  apply Real.le_sqrt_of_sq_le
  have h := pinsker_inequality P (condIndepDist P) (absCont_condIndepDist P)
  rw [← condMutualInfo_eq_klDivergence] at h
  linarith

end InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion
