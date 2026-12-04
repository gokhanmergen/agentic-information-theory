import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladOperational
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliGram

/-! The jump factor model realizes the manuscript's covariance
master equation, with the same rates and anticommutator convention. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {n : ℕ} {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]

/-- The physical covariance master-equation dissipator of one Pauli
axis, with the noise rate already included in the covariance. -/
def pauliAxisCovarianceDissipator (a : SpinAxis) (covariance : Matrix (Fin n) (Fin n) ℝ)
    (ρ : LogicalOperator n) : LogicalOperator n :=
  ∑ i, ∑ j, (covariance i j:ℂ) • (spinPauli a i * ρ * spinPauli a j -
    (1/2:ℂ) • (spinPauli a j * spinPauli a i * ρ + ρ * (spinPauli a j * spinPauli a i)))

private theorem pauliJump_matrixDissipator_expand (a : SpinAxis) (v : Fin n → ℝ)
    (ρ : LogicalOperator n) :
    matrixDissipator (spinPauliJump a v) ρ =
      ∑ i, ∑ j, ((v i*v j:ℝ):ℂ) • (spinPauli a i*ρ*spinPauli a j -
        (1/2:ℂ) • (spinPauli a j*spinPauli a i*ρ + ρ*(spinPauli a j*spinPauli a i))) := by
  let L := spinPauliJump a v
  let P : Fin n → LogicalOperator n := spinPauli a
  let c (i : Fin n) := (v i:ℂ)
  have hL : L = ∑ i, c i • P i := rfl
  have hSand : L*ρ*L = ∑ i, ∑ j, (c i*c j) • (P i*ρ*P j) := by
    rw [hL]
    simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (c j) (c i)]
  have hSq : L*L = ∑ i, ∑ j, (c i*c j) • (P j*P i) := by
    rw [hL]
    simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_smul]
  have ha : Lᴴ=L := (spinPauliJump_isHermitian a v).eq
  change matrixDissipator L ρ = _
  rw [matrixDissipator,ha,hSand,hSq]
  simp only [P,c,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Complex.ofReal_mul,smul_sub,smul_add,smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_comm, mul_left_comm, mul_assoc]

/-- A real covariance factor gives exactly the corresponding sum of
Hermitian jump dissipators, including off-diagonal covariances. -/
theorem pauliAxisCovarianceDissipator_factor {K : Type*} [Fintype K]
    (a : SpinAxis) (A : Matrix (Fin n) K ℝ) (ρ : LogicalOperator n) :
    (∑ k, matrixDissipator (spinPauliJump a (fun i => A i k)) ρ) =
      pauliAxisCovarianceDissipator a (A*Aᵀ) ρ := by
  simp only [pauliJump_matrixDissipator_expand,pauliAxisCovarianceDissipator,Matrix.mul_apply,
    Matrix.transpose_apply,Complex.ofReal_sum,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

/-- The physical triple of factored axes has exactly the paper's
Hamiltonian term and three covariance dissipators. -/
theorem pauli_covariance_master_equation (X : Matrix (Fin n) KX ℝ)
    (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ) (g : Fin n → ℝ) (ω : ℝ)
    (ρ : LogicalOperator n) :
    matrixLindbladian (spinPauliJump .z g) (physicalPauliJumps X Y Z) ω ρ =
      (-Complex.I*(ω:ℂ)) • (spinPauliJump .z g * ρ - ρ * spinPauliJump .z g) +
        (pauliAxisCovarianceDissipator .x (X*Xᵀ) ρ +
          (pauliAxisCovarianceDissipator .y (Y*Yᵀ) ρ + pauliAxisCovarianceDissipator .z (Z*Zᵀ) ρ)) := by
  rw [matrixLindbladian,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [physicalPauliJumps,Sum.elim_inl,Sum.elim_inr,pauliAxisCovarianceDissipator_factor]

/-- Product-law longitudinal variance has exactly the physical
covariance normalization. -/
theorem pauliLongitudinal_rate_eq_covariance (Z : Matrix (Fin n) KZ ℝ) (w : Fin n → ℝ) :
    (∑ k, (∑ i, Z i k*w i)^2) = w ⬝ᵥ ((Z*Zᵀ).mulVec w) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, pow_two,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
