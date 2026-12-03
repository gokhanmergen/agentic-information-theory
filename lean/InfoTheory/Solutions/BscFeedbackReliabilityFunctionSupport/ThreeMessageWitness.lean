import InfoTheory.Known.Certificates.BscFeedbackReliabilityFunction

/-! A two-use witness for the three-message BSC feedback error. -/

open scoped BigOperators

namespace InfoTheory.Solutions.BscFeedbackReliabilityFunction
open InfoTheory.Problems.BscFeedbackReliabilityFunction

private def witnessEncoder (i : Fin 2) (m : Fin 3) (pre : Fin i.val → Bool) : Bool :=
  if h : 0 < i.val then
    if pre ⟨0, h⟩ then decide (m ≠ 1) else decide (m ≠ 0)
  else decide (m ≠ 0)

private def witnessDecoder (y : Fin 2 → Bool) : Fin 3 :=
  if y 0 then (if y 1 then 2 else 1) else 0

theorem witness_error :
    bscFeedbackAvgError (1 / 9) 2 3 witnessEncoder witnessDecoder = 43 / 243 := by
  simp only [bscFeedbackAvgError, OfNat.ofNat_ne_zero, ite_false, Fin.sum_univ_three]
  simp_rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, bscFeedbackProb, Fin.prod_univ_two,
    witnessEncoder, witnessDecoder, finTwoArrowEquiv, Fin.cons]

theorem threeMessage_error_le :
    bscFeedbackMinError (1 / 9) 2 3 ≤ 43 / 243 := by
  unfold bscFeedbackMinError
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro e ⟨enc, dec, rfl⟩
    exact InfoTheory.Known.Certificates.BscFeedbackReliabilityFunction.bscFeedbackAvgError_nonneg
      (by norm_num) (by norm_num) 2 3 enc dec
  · exact ⟨witnessEncoder, witnessDecoder, witness_error.symm⟩

theorem oneHalf_prefactor_false_at_two :
    bscFeedbackMinError (1 / 9) 2 3 < (1 / 2) * ((2 : ℝ) / 3) ^ 2 := by
  exact threeMessage_error_le.trans_lt (by norm_num)

run_cmd do
  for decl in [``witness_error, ``threeMessage_error_le, ``oneHalf_prefactor_false_at_two] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.BscFeedbackReliabilityFunction
