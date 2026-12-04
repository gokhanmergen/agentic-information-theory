import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliRecoveryLimit
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryRamsey

/-! Exact Ramsey state and SLD information for the recovered physical
matrix semigroup. -/

open Filter ContinuousLinearMap
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Evaluation of one complex matrix entry as a real continuous linear map. -/
def matrixEntryCLM (i j : S) : Matrix S S ℂ →L[ℝ] ℂ :=
  let L : Matrix S S ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun A => A i j
      map_add' := by simp
      map_smul' := by simp }
  L.toContinuousLinearMap

/-- A coordinate that is preserved by a diagonal generator acquires
the exact scalar exponential in the matrix-space semigroup. -/
theorem matrixSuperoperator_exp_entry (L : Matrix S S ℂ →L[ℝ] Matrix S S ℂ)
    (a : ℂ) (i j : S) (h : ∀ ρ : Matrix S S ℂ, L ρ i j = a * ρ i j)
    (t : ℝ) (ρ : Matrix S S ℂ) :
    (NormedSpace.exp (t • L)) ρ i j = Complex.exp ((t:ℂ)*a) * ρ i j := by
  let C := (matrixEntryCLM i j).comp (ContinuousLinearMap.apply ℝ (Matrix S S ℂ) ρ)
  have hC (A : Matrix S S ℂ →L[ℝ] Matrix S S ℂ) : C A = A ρ i j := rfl
  have hpow (n : ℕ) : ((t • L)^n) ρ i j = ((t:ℂ)*a)^n * ρ i j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      simp only [ContinuousLinearMap.smul_apply,Matrix.smul_apply,Complex.real_smul,h,ih]
      rw [pow_succ']
      ring
  change C (NormedSpace.exp (t • L)) = _
  rw [NormedSpace.exp_eq_tsum ℝ,C.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • L))]
  simp_rw [map_smul,hC,hpow,Complex.real_smul]
  rw [Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum ℝ,← tsum_mul_right]
  exact tsum_congr fun n => by simp [Complex.real_smul,mul_assoc]

private def logicalDephasingEntry (Ω Γ ω : ℝ) (i j : Bool) : ℂ :=
  if i=j then 0 else
    if i then (2:ℂ)*Complex.I*(ω:ℂ)*(Ω:ℂ)-2*(Γ:ℂ)
    else -2*Complex.I*(ω:ℂ)*(Ω:ℂ)-2*(Γ:ℂ)

private theorem logicalDephasingCLM_entry (Ω Γ ω : ℝ) (hΓ : 0 ≤ Γ)
    (ρ : Matrix Bool Bool ℂ) (i j : Bool) :
    logicalDephasingCLM Ω Γ ω ρ i j = logicalDephasingEntry Ω Γ ω i j*ρ i j := by
  rw [logicalDephasingCLM_apply Ω Γ ω hΓ]
  cases i <;> cases j <;>
    simp [logicalDephasingGenerator,logicalDephasingEntry,matrixDissipator,purificationLogicalZ,
      Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diagonal_mul_diagonal',Matrix.conjTranspose_apply,
      Matrix.diagonal_apply,smul_eq_mul,-mul_eq_zero] <;> ring

/-- The true state semigroup preserves the logical populations and
has precisely the manuscript's conjugate rotating coherences. -/
theorem logicalDephasingEvolution_apply (Ω Γ ω t : ℝ) (hΓ : 0 ≤ Γ)
    (ρ : Matrix Bool Bool ℂ) (i j : Bool) :
    logicalDephasingEvolution Ω Γ ω t ρ i j =
      (if i=j then 1 else if i then star (recoveredLimitVisibility Ω Γ t ω)
       else recoveredLimitVisibility Ω Γ t ω)*ρ i j := by
  unfold logicalDephasingEvolution
  rw [matrixSuperoperator_exp_entry (logicalDephasingCLM Ω Γ ω) _ i j
    (fun ρ => logicalDephasingCLM_entry Ω Γ ω hΓ ρ i j)]
  cases i <;> cases j <;>
    simp [logicalDephasingEntry,recoveredLimitVisibility,Complex.star_def,← Complex.exp_conj,-mul_eq_zero]
  have htwo : (starRingEnd ℂ) (2:ℂ)=2 := map_ofNat (starRingEnd ℂ) 2
  simp [htwo]

/-- The exact recovered logical Ramsey state, in the usual two-row
notation. -/
theorem logicalDephasingEvolution_ramsey (Ω Γ ω t : ℝ) (hΓ : 0 ≤ Γ) :
    Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm
      (logicalDephasingEvolution Ω Γ ω t (fun _ _ => (1/2:ℂ))) =
      ramseyState (recoveredLimitVisibility Ω Γ t ω) := by
  ext i j
  rw [Matrix.reindex_apply,Matrix.submatrix_apply]
  change logicalDephasingEvolution Ω Γ ω t (Matrix.of fun _ _ => (1/2:ℂ)) (finTwoEquiv i) (finTwoEquiv j) = _
  rw [logicalDephasingEvolution_apply Ω Γ ω t hΓ]
  fin_cases i <;> fin_cases j <;>
    simp [ramseyState,finTwoEquiv,div_eq_mul_inv]

private theorem ramseyLogicalVisibility_hasDerivAt (Ω Γ ω t : ℝ) :
    HasDerivAt (recoveredLimitVisibility Ω Γ t)
      (Complex.I*((-2*Ω*t:ℝ):ℂ)*recoveredLimitVisibility Ω Γ t ω) ω := by
  have h := ((hasDerivAt_id ω).ofReal_comp.mul_const (-2*Complex.I*(Ω:ℂ))).sub_const (2*(Γ:ℂ))
  have h₂ := (h.const_mul (t:ℂ)).cexp
  simp only [id_eq,Complex.ofReal_one,one_mul] at h₂
  convert h₂ using 1
  · funext v
    unfold recoveredLimitVisibility
    congr 1
    ring
  · unfold recoveredLimitVisibility
    push_cast
    ring_nf

/-- The actual frequency derivative of the recovered Ramsey evolution
is the tangent used in the exact one-qubit SLD formula. -/
theorem logicalDephasingEvolution_ramsey_hasDerivAt (Ω Γ ω t : ℝ) (hΓ : 0 ≤ Γ) (i j : Fin 2) :
    HasDerivAt (fun v => Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm
      (logicalDephasingEvolution Ω Γ v t (fun _ _ => (1/2:ℂ))) i j)
      (ramseyTangent (recoveredLimitVisibility Ω Γ t ω) (-2*Ω*t) i j) ω := by
  simp_rw [logicalDephasingEvolution_ramsey Ω Γ _ t hΓ]
  have h := ramseyState_hasDerivAt (ramseyLogicalVisibility_hasDerivAt Ω Γ ω t) i j
  fin_cases i <;> fin_cases j <;> simpa [scalarRamseyTangent,ramseyTangent] using h

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
