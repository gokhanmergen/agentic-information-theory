import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Quantizer
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.WitnessInformation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Information loss in the original quantizer definitions -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

open InfoTheory.Problems.EssentialAverageMutualInformation

/-- The input rows assigned to a particular output symbol. -/
def quantizerCell {N M : ℕ} (f : Fin N → Fin M) (u : Fin M) : Finset (Fin N) :=
  Finset.univ.filter fun i => f i = u

/-- The column entropy loss for a cell in a uniform-observation law. -/
noncomputable def quantizerCellLoss {N M : ℕ} (P : ProbDist (Fin N × Fin M))
    (f : Fin N → Fin M) (u c : Fin M) : ℝ :=
  (∑ i ∈ quantizerCell f u, P.pmf (i, c) * Real.log (P.pmf (i, c))) -
    (∑ i ∈ quantizerCell f u, P.pmf (i, c)) *
      Real.log ((∑ i ∈ quantizerCell f u, P.pmf (i, c)) / ((quantizerCell f u).card : ℝ))

private theorem quantizer_pushforward_pmf {N M : ℕ} (P : ProbDist (Fin N × Fin M))
    (f : Fin N → Fin M) (u c : Fin M) :
    (P.map (fun z => (f z.1, z.2))).pmf (u, c) =
      ∑ i ∈ quantizerCell f u, P.pmf (i, c) := by
  classical
  simp only [ProbDist.map, Prod.mk.injEq, Fintype.sum_prod_type, quantizerCell, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : f i = u <;> simp [hi]

/-- For a uniform observation law a surjective quantizer's total loss,
in nats, is the sum of the column contributions of its cells. -/
theorem quantizedInfo_loss_eq_sum_cells {N M : ℕ} (P : ProbDist (Fin N × Fin M))
    (hN : 0 < N) (hU : ∀ i, P.fst.pmf i = (N : ℝ)⁻¹)
    (f : Fin N → Fin M) (hf : Function.Surjective f) :
    Real.log 2 * (mutualInfo P - quantizedInfo P f) =
      ∑ u, ∑ c, quantizerCellLoss P f u c := by
  classical
  let Q := P.map (fun z => (f z.1, z.2))
  let C := quantizerCell f
  let n : ℝ := N
  have hn : 0 < n := Nat.cast_pos.mpr hN
  have hq (u c : Fin M) : Q.pmf (u, c) = ∑ i ∈ C u, P.pmf (i, c) :=
    quantizer_pushforward_pmf P f u c
  have hfst (u : Fin M) : Q.fst.pmf u = ((C u).card : ℝ) * n⁻¹ := by
    change ∑ c, Q.pmf (u, c) = _
    simp_rw [hq]
    rw [Finset.sum_comm]
    change ∑ i ∈ C u, P.fst.pmf i = _
    simp [hU, n, nsmul_eq_mul]
  have hsnd (c : Fin M) : Q.snd.pmf c = P.snd.pmf c := by
    change ∑ u, Q.pmf (u, c) = ∑ i, P.pmf (i, c)
    simp_rw [hq]
    exact Finset.sum_fiberwise Finset.univ f (fun i => P.pmf (i, c))
  have hcard (u : Fin M) : (0 : ℝ) < (C u).card := by
    obtain ⟨i, hi⟩ := hf u
    exact_mod_cast Finset.card_pos.mpr ⟨i, by simp [C, quantizerCell, hi]⟩
  have hrow :
      (∑ u, Q.fst.pmf u * Real.log (Q.fst.pmf u)) -
        (∑ i, P.fst.pmf i * Real.log (P.fst.pmf i)) =
      ∑ u, Q.fst.pmf u * Real.log ((C u).card : ℝ) := by
    have h₁ : (∑ i, P.fst.pmf i * Real.log (P.fst.pmf i)) = Real.log n⁻¹ := by
      conv_lhs =>
        enter [2, i, 2]
        rw [hU i]
      rw [← Finset.sum_mul, P.fst.sum_one, one_mul]
    have h₂ (u : Fin M) : Real.log (Q.fst.pmf u) = Real.log ((C u).card : ℝ) + Real.log n⁻¹ := by
      rw [hfst, Real.log_mul (hcard u).ne' (inv_pos.mpr hn).ne']
    simp_rw [h₁, h₂, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Q.fst.sum_one,
      one_mul, add_sub_cancel_right]
  have hraw : (∑ z, P.pmf z * Real.log (P.pmf z)) =
      ∑ u, ∑ c, ∑ i ∈ C u, P.pmf (i, c) * Real.log (P.pmf (i, c)) := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    exact (Finset.sum_fiberwise Finset.univ f (fun i => P.pmf (i, c) * Real.log (P.pmf (i, c)))).symm
  have hcol (u c : Fin M) :
      Q.pmf (u, c) * Real.log (Q.pmf (u, c) / ((C u).card : ℝ)) =
        Q.pmf (u, c) * Real.log (Q.pmf (u, c)) -
          Q.pmf (u, c) * Real.log ((C u).card : ℝ) := by
    rcases eq_or_lt_of_le (Q.nonneg (u, c)) with h | h
    · simp [← h]
    · rw [Real.log_div h.ne' (hcard u).ne', mul_sub]
  have hS :
      (∑ u, Q.fst.pmf u * Real.log ((C u).card : ℝ)) =
        ∑ u, ∑ c, Q.pmf (u, c) * Real.log ((C u).card : ℝ) := by
    apply Finset.sum_congr rfl
    intro u _
    change (∑ c, Q.pmf (u, c)) * _ = _
    rw [Finset.sum_mul]
  have hLc (u c : Fin M) : quantizerCellLoss P f u c =
      (∑ i ∈ C u, P.pmf (i, c) * Real.log (P.pmf (i, c))) -
      (Q.pmf (u, c) * Real.log (Q.pmf (u, c)) -
        Q.pmf (u, c) * Real.log ((C u).card : ℝ)) := by
    change (_ : ℝ) - (∑ i ∈ C u, P.pmf (i, c)) *
      Real.log ((∑ i ∈ C u, P.pmf (i, c)) / ((C u).card : ℝ)) = _
    rw [← hq u c, hcol]
  change Real.log 2 * (mutualInfo P - mutualInfo Q) = _
  unfold mutualInfo
  simp only [mul_sub, mul_add, naturalEntropy, hsnd]
  rw [hraw]
  have hrow' : (∑ u, Q.fst.pmf u * Real.log (Q.fst.pmf u)) =
      (∑ i, P.fst.pmf i * Real.log (P.fst.pmf i)) + ∑ u, Q.fst.pmf u * Real.log ((C u).card : ℝ) :=
    sub_eq_iff_eq_add'.mp hrow
  rw [hrow', hS, Fintype.sum_prod_type]
  simp_rw [hLc, Finset.sum_sub_distrib]
  ring

end InfoTheory.PaperProofs.EssentialMIFixedReduction
