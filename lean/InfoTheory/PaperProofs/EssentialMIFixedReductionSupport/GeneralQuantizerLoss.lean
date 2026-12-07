import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.QuantizerLoss
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Comparable

/-! # Weighted merge loss for arbitrary supported observation marginals -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

private theorem pmf_le_fst {N M : ℕ} (P : ProbDist (Fin N × Fin M))
    (i : Fin N) (c : Fin M) : P.pmf (i, c) ≤ P.fst.pmf i :=
  Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => P.nonneg (i, j)) (Finset.mem_univ c)

theorem row_mul_posterior_eq {N M : ℕ} (P : ProbDist (Fin N × Fin M))
    (i : Fin N) (c : Fin M) : P.fst.pmf i * (P.pmf (i, c) / P.fst.pmf i) = P.pmf (i, c) := by
  by_cases h : P.fst.pmf i = 0
  · have hz : P.pmf (i, c) = 0 :=
      le_antisymm ((pmf_le_fst P i c).trans h.le) (P.nonneg _)
    simp [h, hz]
  · field_simp [h]

private theorem post_mul_log {p x : ℝ} (hx : 0 ≤ x) (hxp : x ≤ p) :
    p * ((x / p) * Real.log (x / p)) = x * Real.log x - x * Real.log p := by
  rcases eq_or_lt_of_le hx with h | h
  · simp [← h]
  · have hp := h.trans_le hxp
    rw [Real.log_div h.ne' hp.ne']
    field_simp [hp.ne']

/-- The natural-log joint information expressed in row posteriors. -/
theorem mutualInfo_eq_posterior_entropy {N M : ℕ} (P : ProbDist (Fin N × Fin M)) :
    Real.log 2 * mutualInfo P = Real.log 2 * shannonEntropy P.snd +
      ∑ i, ∑ c, P.fst.pmf i *
        ((P.pmf (i, c) / P.fst.pmf i) * Real.log (P.pmf (i, c) / P.fst.pmf i)) := by
  unfold mutualInfo
  rw [mul_sub, mul_add, naturalEntropy P.fst, naturalEntropy P]
  simp_rw [post_mul_log (P.nonneg _) (pmf_le_fst P _ _), Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  change - (∑ i, P.fst.pmf i * _) + _ - - (∑ i, ∑ c, P.pmf (i, c) * _) =
    _ + ((∑ i, ∑ c, P.pmf (i, c) * _) - (∑ i, P.fst.pmf i * _))
  ring

private theorem arbitrary_quantizer_pmf {N M K : ℕ} (P : ProbDist (Fin N × Fin M))
    (f : Fin N → Fin K) (u : Fin K) (c : Fin M) :
    (P.map (fun z => (f z.1, z.2))).pmf (u, c) =
      ∑ i ∈ quantizerCell f u, P.pmf (i, c) := by
  classical
  simp only [ProbDist.map, Prod.mk.injEq, Fintype.sum_prod_type, quantizerCell, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i = u <;> simp [h]

/-- The loss of any quantizer is the sum of weighted Jensen gaps
over its cells, for an arbitrary finite target alphabet. -/
theorem mutualInfo_loss_eq_weighted_cells {N M K : ℕ} (P : ProbDist (Fin N × Fin M))
    (f : Fin N → Fin K) :
    Real.log 2 * (mutualInfo P - mutualInfo (P.map (fun z => (f z.1, z.2)))) =
      ∑ u, ∑ c, weightedColumnGap (fun i : quantizerCell f u => P.fst.pmf i.val)
        (fun i : quantizerCell f u => P.pmf (i.val, c) / P.fst.pmf i.val) := by
  classical
  let C := quantizerCell f
  let Q := P.map (fun z => (f z.1, z.2))
  let p := P.fst.pmf
  let q := Q.fst.pmf
  let x := fun (i : Fin N) (c : Fin M) => P.pmf (i, c) / p i
  let y := fun (u : Fin K) (c : Fin M) => Q.pmf (u, c) / q u
  have hQ (u : Fin K) (c : Fin M) : Q.pmf (u, c) = ∑ i ∈ C u, P.pmf (i, c) :=
    arbitrary_quantizer_pmf P f u c
  have hq (u : Fin K) : q u = ∑ i ∈ C u, p i := by
    change ∑ c, Q.pmf (u, c) = _
    simp_rw [hQ]
    exact Finset.sum_comm
  have hsnd (c : Fin M) : Q.snd.pmf c = P.snd.pmf c := by
    change ∑ u, Q.pmf (u, c) = ∑ i, P.pmf (i, c)
    simp_rw [hQ]
    exact Finset.sum_fiberwise Finset.univ f (fun i => P.pmf (i, c))
  have hS : shannonEntropy Q.snd = shannonEntropy P.snd := by
    unfold shannonEntropy
    simp_rw [hsnd]
  have hPterm :
      (∑ i, ∑ c, p i * (x i c * Real.log (x i c))) =
        ∑ u, ∑ c, ∑ i ∈ C u, p i * (x i c * Real.log (x i c)) := by
    have h (c : Fin M) := Finset.sum_fiberwise Finset.univ f (fun i => p i * (x i c * Real.log (x i c)))
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => (h c).symm
  have hgap (u : Fin K) (c : Fin M) :
      weightedColumnGap (fun i : C u => p i.val) (fun i : C u => x i.val c) =
        (∑ i ∈ C u, p i * (x i c * Real.log (x i c))) -
          q u * (y u c * Real.log (y u c)) := by
    have hnum : ∑ i ∈ C u, p i * x i c = Q.pmf (u, c) := by
      rw [hQ]
      apply Finset.sum_congr rfl
      intro i _
      exact row_mul_posterior_eq P i c
    unfold weightedColumnGap entropyMergeGap
    rw [Finset.sum_coe_sort (C u) (fun i => p i * (x i c * Real.log (x i c))),
      Finset.sum_coe_sort (C u) (fun i => p i * x i c),
      Finset.sum_coe_sort (C u) p, hnum, ← hq]
  change Real.log 2 * (mutualInfo P - mutualInfo Q) = _
  rw [mul_sub, mutualInfo_eq_posterior_entropy P, mutualInfo_eq_posterior_entropy Q, hS]
  change (_ + (∑ i, ∑ c, p i * (x i c * Real.log (x i c)))) -
    (_ + (∑ u, ∑ c, q u * (y u c * Real.log (y u c)))) =
      ∑ u, ∑ c, weightedColumnGap (fun i : C u => p i.val) (fun i : C u => x i.val c)
  rw [hPterm]
  simp_rw [hgap, Finset.sum_sub_distrib]
  ring

end InfoTheory.PaperProofs.EssentialMIFixedReduction
