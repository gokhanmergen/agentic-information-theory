import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.SingleMerge
import InfoTheory.Bridge.Mathlib

/-! # Cell contributions in natural-log units -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

open InfoTheory.Bridge

/-- The observation row's contribution to mutual information in nats. -/
noncomputable def rowContribution {N M : ℕ} (P : ProbDist (Fin N × Fin M)) (i : Fin N) : ℝ :=
  ∑ c, klKernel (P.pmf (i, c)) (P.fst.pmf i * P.snd.pmf c)

/-- The pooled contribution of a set of observation rows. -/
noncomputable def pooledContribution {N M : ℕ} (P : ProbDist (Fin N × Fin M))
    (U : Finset (Fin N)) : ℝ :=
  ∑ c, klKernel (∑ i ∈ U, P.pmf (i, c)) ((∑ i ∈ U, P.fst.pmf i) * P.snd.pmf c)

theorem rowContribution_nonneg {N M : ℕ} (P : ProbDist (Fin N × Fin M))
    (hp : ∀ i, 0 < P.fst.pmf i) (hq : ∀ c, 0 < P.snd.pmf c) (i : Fin N) :
    0 ≤ rowContribution P i := by
  unfold rowContribution
  exact Finset.sum_nonneg fun c _ => klKernel_nonnegative (P.nonneg _) (mul_pos (hp i) (hq c))

theorem mutualInfo_eq_sum_rowContribution {N M : ℕ} (P : ProbDist (Fin N × Fin M)) :
    Real.log 2 * mutualInfo P = ∑ i, rowContribution P i := by
  rw [mutualInfo_eq_klDivergence, klDivergence, Finset.mul_sum]
  have hl (z : Fin N × Fin M) : Real.log 2 *
      (if P.pmf z ≤ 0 then 0 else P.pmf z * log2 (P.pmf z / (P.fst.prod P.snd).pmf z)) =
      P.pmf z * Real.log (P.pmf z / (P.fst.prod P.snd).pmf z) := by
    rcases eq_or_lt_of_le (P.nonneg z) with hz | hz
    · simp [← hz]
    · simp only [ite_eq_right hz.not_ge, log2]
      field_simp [(Real.log_pos one_lt_two).ne']
  simp_rw [hl]
  unfold rowContribution
  rw [← Fintype.sum_prod_type']
  simp only [klKernel, ← show ∀ z : Fin N × Fin M,
    (P.fst.prod P.snd).pmf z = P.fst.pmf z.1 * P.snd.pmf z.2 from fun _ => rfl,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, P.sum_one, (P.fst.prod P.snd).sum_one]
  ring

theorem rowContribution_eq_posterior {N M : ℕ} (P : ProbDist (Fin N × Fin M))
    (i : Fin N) (hp : 0 < P.fst.pmf i) :
    rowContribution P i = P.fst.pmf i *
      ∑ c, klKernel (P.pmf (i, c) / P.fst.pmf i) (P.snd.pmf c) := by
  unfold rowContribution
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by
    rw [← klKernel_scale _ _ hp, row_mul_posterior_eq]

/-- A merge loses the sum of original row contributions minus the
contribution of the pooled row. -/
theorem singleMergeLoss_eq_contributions {N M : ℕ} (P : ProbDist (Fin N × Fin M))
    (hp : ∀ i, 0 < P.fst.pmf i) (hq : ∀ c, 0 < P.snd.pmf c)
    (U : Finset (Fin N)) (hU : U.Nonempty) :
    singleMergeLoss P U = (∑ i ∈ U, rowContribution P i) - pooledContribution P U := by
  classical
  let w := P.fst.pmf
  let q := P.snd.pmf
  let x := fun (i : Fin N) (c : Fin M) => P.pmf (i, c) / w i
  let A := ∑ i ∈ U, w i
  let Z := fun c => ∑ i ∈ U, P.pmf (i, c)
  have hA : 0 < A := Finset.sum_pos (fun i _ => hp i) hU
  have hx (i c) : 0 ≤ x i c := div_nonneg (P.nonneg _) (hp i).le
  have hZ (c) : 0 ≤ Z c := Finset.sum_nonneg fun i _ => P.nonneg (i, c)
  have hw : (∑ i : U, w i.val) = A := Finset.sum_coe_sort U w
  have hz (c : Fin M) : (∑ i : U, w i.val * x i.val c) = Z c := by
    rw [Finset.sum_coe_sort U (fun i => w i * x i c)]
    exact Finset.sum_congr rfl fun i _ => row_mul_posterior_eq P i c
  unfold singleMergeLoss pooledContribution
  conv_rhs =>
    lhs
    simp only [rowContribution]
    rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  change weightedColumnGap (fun i : U => w i.val) (fun i : U => x i.val c) =
    (∑ i ∈ U, klKernel (P.pmf (i, c)) (w i * q c)) - klKernel (Z c) (A * q c)
  unfold weightedColumnGap
  rw [hw, hz]
  have hmean : (∑ i : U, w i.val * x i.val c) = A * (Z c / A) := by
    rw [hz]
    field_simp [hA.ne']
  rw [← weighted_kl_centroid (fun i : U => w i.val) (fun i : U => x i.val c)
    (fun i => hx i.val c) (div_nonneg (hZ c) hA.le) (hq c) hw hmean]
  rw [Finset.sum_coe_sort U (fun i => w i * klKernel (x i c) (q c))]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [← klKernel_scale _ _ (hp i), row_mul_posterior_eq]
  · rw [← klKernel_scale _ _ hA]
    congr 1
    field_simp [hA.ne']

theorem singleMergeLoss_nonneg {N M : ℕ} (P : ProbDist (Fin N × Fin M))
    (hp : ∀ i, 0 < P.fst.pmf i) (U : Finset (Fin N)) (hU : U.Nonempty) :
    0 ≤ singleMergeLoss P U := by
  haveI : Nonempty U := hU.to_subtype
  exact Finset.sum_nonneg fun c _ =>
    weightedColumnGap_nonneg _ _ (fun i => hp i.val)
      (fun i => div_nonneg (P.nonneg _) (hp i.val).le)

/-- If a light group has much smaller observation mass than a heavy row, its
merge has the clipped-dual charge bound in terms of the original row information. -/
theorem exists_sparse_merge_charge {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {N M : ℕ} (P : ProbDist (Fin N × Fin M))
      (hp : ∀ i, 0 < P.fst.pmf i) (hq : ∀ c, 0 < P.snd.pmf c) (U : Finset (Fin N))
      (hU : U.Nonempty) (j : Fin N), j ∉ U →
      (∑ i ∈ U, P.fst.pmf i) ≤ κ * P.fst.pmf j →
      singleMergeLoss P (insert j U) ≤
        (1 + η) * (∑ i ∈ U, rowContribution P i) + η * rowContribution P j := by
  obtain ⟨κ, hk, h⟩ := small_group_merge_loss hη
  refine ⟨κ, hk, ?_⟩
  intro N M P hp hq U hU j hj hm
  have hpool : pooledContribution P U ≤ ∑ i ∈ U, rowContribution P i := by
    have hnn := singleMergeLoss_nonneg P hp U hU
    rw [singleMergeLoss_eq_contributions P hp hq U hU] at hnn
    exact sub_nonneg.mp hnn
  have ha := hp j
  have hb : 0 < ∑ i ∈ U, P.fst.pmf i := Finset.sum_pos (fun i _ => hp i) hU
  have hh := h P.snd.pmf (fun c => P.pmf (j, c)) (fun c => ∑ i ∈ U, P.pmf (i, c))
    ha hb hm (fun c => (hq c).le) (fun c => P.nonneg (j, c))
    (fun c => Finset.sum_nonneg fun i _ => P.nonneg (i, c))
    (fun c hc => absurd hc (hq c).ne') hpool
  rw [singleMergeLoss_eq_contributions P hp hq _ (Finset.insert_nonempty _ _)]
  simp only [pooledContribution, Finset.sum_insert hj]
  rw [add_comm (rowContribution P j)]
  exact hh

end InfoTheory.PaperProofs.EssentialMIFixedReduction
