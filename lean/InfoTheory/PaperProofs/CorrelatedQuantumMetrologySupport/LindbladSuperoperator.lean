import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveredLindbladian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Real bounded superoperators for continuous-time finite-dimensional
Lindblad evolutions and their frequency perturbations. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

/-- A Lindblad dissipator as a complex-linear operator on matrices. -/
def matrixDissipatorLinear (A : Matrix S S ℂ) : Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ where
  toFun := matrixDissipator A
  map_add' ρ σ := by
    simp only [matrixDissipator,Matrix.mul_add,Matrix.add_mul,smul_add]
    abel
  map_smul' c ρ := by
    simp only [matrixDissipator,Matrix.mul_smul,Matrix.smul_mul,← smul_add,← smul_sub]
    rw [smul_comm (1/2:ℂ) c,RingHom.id_apply,smul_sub]

/-- Commutator with the fixed signal, before multiplying by the
frequency and by the factor `-i`. -/
def matrixCommutatorLinear (H : Matrix S S ℂ) : Matrix S S ℂ →ₗ[ℂ] Matrix S S ℂ where
  toFun := fun ρ => H*ρ-ρ*H
  map_add' ρ σ := by simp [Matrix.mul_add,Matrix.add_mul,add_sub_add_comm]
  map_smul' c ρ := by simp [Matrix.mul_smul,Matrix.smul_mul,smul_sub]

/-- The physical frequency tangent of the master-equation generator. -/
def matrixLindbladFrequencyTangent (H : Matrix S S ℂ) : Matrix S S ℂ →L[ℝ] Matrix S S ℂ :=
  ((-Complex.I) • matrixCommutatorLinear H).toContinuousLinearMap.restrictScalars ℝ

/-- The real bounded generator whose exponential is the physical
finite-time evolution. -/
def matrixLindbladianCLM (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (ω : ℝ) :
    Matrix S S ℂ →L[ℝ] Matrix S S ℂ :=
  ((-Complex.I*(ω:ℂ)) • matrixCommutatorLinear H +
    ∑ k, matrixDissipatorLinear (J k)).toContinuousLinearMap.restrictScalars ℝ

@[simp] theorem matrixLindbladianCLM_apply (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (ω : ℝ) (ρ : Matrix S S ℂ) :
    matrixLindbladianCLM H J ω ρ = matrixLindbladian H J ω ρ := by
  simp [matrixLindbladianCLM,matrixLindbladian,matrixCommutatorLinear,matrixDissipatorLinear]

theorem matrixLindbladianCLM_affine (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (ω : ℝ) :
    matrixLindbladianCLM H J ω =
      matrixLindbladianCLM H J 0+ω • matrixLindbladFrequencyTangent H := by
  ext ρ
  simp [matrixLindbladianCLM_apply,matrixLindbladian,matrixLindbladFrequencyTangent,
    matrixCommutatorLinear,Complex.real_smul,smul_smul,mul_comm,add_comm]
  ring

/-- The exact finite-dimensional physical evolution, with the same
time and frequency coordinates as the master equation. -/
def matrixLindbladEvolution (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (ω t : ℝ) :
    Matrix S S ℂ →L[ℝ] Matrix S S ℂ :=
  NormedSpace.exp (t • matrixLindbladianCLM H J ω)

theorem matrixLindbladEvolution_zero (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (ω : ℝ) :
    matrixLindbladEvolution H J ω 0 = 1 := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ (Matrix S S ℂ →L[ℝ] Matrix S S ℂ)
  unfold matrixLindbladEvolution
  exact (congrArg NormedSpace.exp (zero_smul ℝ (matrixLindbladianCLM H J ω))).trans NormedSpace.exp_zero

/-- Differentiating the exact physical evolution in time gives the
finite-dimensional Lindblad master equation. -/
theorem matrixLindbladEvolution_hasDerivAt_time (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (ω t : ℝ) :
    HasDerivAt (matrixLindbladEvolution H J ω)
      (matrixLindbladianCLM H J ω * matrixLindbladEvolution H J ω t) t :=
  hasDerivAt_exp_smul_const' (matrixLindbladianCLM H J ω) t

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
