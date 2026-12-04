import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladSuperoperator
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliSyndromeRecovery

/-! The physical Kraus maps and code embeddings as real continuous
linear operators on the corresponding finite-dimensional matrices. -/

open InfoTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- State evolution under one fixed rectangular Kraus matrix. -/
def matrixSandwichCLM (A : Matrix T S ℂ) : Matrix S S ℂ →L[ℝ] Matrix T T ℂ :=
  let L : Matrix S S ℂ →ₗ[ℂ] Matrix T T ℂ :=
    { toFun := fun ρ => A*ρ*Aᴴ
      map_add' := by simp [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by simp [Matrix.mul_smul,Matrix.smul_mul] }
  L.toContinuousLinearMap.restrictScalars ℝ

@[simp] theorem matrixSandwichCLM_apply (A : Matrix T S ℂ) (ρ : Matrix S S ℂ) :
    matrixSandwichCLM A ρ = A*ρ*Aᴴ := rfl

/-- The ordinary action of a numbered Kraus channel, as a bounded map
on the real vector space of all matrices. -/
def quantumChannelCLM {d e : ℕ} (C : QuantumChannel d e) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin e) (Fin e) ℂ :=
  ∑ k, matrixSandwichCLM (C.kraus k)

@[simp] theorem quantumChannelCLM_apply {d e : ℕ} (C : QuantumChannel d e) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    quantumChannelCLM C ρ = C.applyMat ρ := by
  simp [quantumChannelCLM,QuantumChannel.applyMat]

/-- Fixed basis numbering as a real continuous linear map. -/
def matrixReindexCLM (e : S ≃ T) : Matrix S S ℂ →L[ℝ] Matrix T T ℂ :=
  (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap.toContinuousLinearMap.restrictScalars ℝ

@[simp] theorem matrixReindexCLM_apply (e : S ≃ T) (ρ : Matrix S S ℂ) :
    matrixReindexCLM e ρ = Matrix.reindex e e ρ := rfl

/-- A physical decoder on the original basis of the product code. -/
def pullbackQubitDecoder {d : ℕ} (e : S ≃ Fin d) (D : QuantumChannel d 2) :
    Matrix S S ℂ →L[ℝ] Matrix Bool Bool ℂ :=
  (matrixReindexCLM finTwoEquiv).comp
    ((quantumChannelCLM D).comp (matrixReindexCLM e))

@[simp] theorem pullbackQubitDecoder_apply {d : ℕ} (e : S ≃ Fin d) (D : QuantumChannel d 2)
    (ρ : Matrix S S ℂ) :
    pullbackQubitDecoder e D ρ =
      Matrix.reindex finTwoEquiv finTwoEquiv (D.applyMat (Matrix.reindex e e ρ)) := by
  simp [pullbackQubitDecoder]

/-- Decoding after an arbitrary physical channel and encoding before
it is a continuous linear map between the two operator algebras. -/
def matrixOperatorCompression
    (encode : Matrix T T ℂ →L[ℝ] Matrix S S ℂ) (decode : Matrix S S ℂ →L[ℝ] Matrix T T ℂ) :
    (Matrix S S ℂ →L[ℝ] Matrix S S ℂ) →L[ℝ] (Matrix T T ℂ →L[ℝ] Matrix T T ℂ) :=
  (ContinuousLinearMap.compL ℝ (Matrix T T ℂ) (Matrix S S ℂ) (Matrix T T ℂ) decode).comp
    ((ContinuousLinearMap.compL ℝ (Matrix T T ℂ) (Matrix S S ℂ) (Matrix S S ℂ)).flip encode)

@[simp] theorem matrixOperatorCompression_apply
    (encode : Matrix T T ℂ →L[ℝ] Matrix S S ℂ) (decode : Matrix S S ℂ →L[ℝ] Matrix T T ℂ)
    (L : Matrix S S ℂ →L[ℝ] Matrix S S ℂ) (x : Matrix T T ℂ) :
    matrixOperatorCompression encode decode L x = decode (L (encode x)) := rfl

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
