import InfoTheory.Core.Quantum
import Mathlib.LinearAlgebra.Matrix.Kronecker

open scoped BigOperators Matrix Kronecker ComplexOrder
open Matrix

namespace InfoTheory.ClassicalCapacityAttempt

/-- Transpose on the output index in a qudit–qubit matrix. -/
def transposeOutput {d : ℕ} (A : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) :
    Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ :=
  Matrix.of fun p q => A (p.1, q.2) (q.1, p.2)

private def flip : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1; 1, 0]

/-- Conjugating the output partial transpose by the qubit spin flip gives
the output reduction operator. The identity uses arbitrary matrix entries. -/
theorem qubit_partial_transpose_reduction {d : ℕ}
    (A : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) :
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ flip) * transposeOutput A *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ flip)ᴴ =
      Matrix.of (fun p q =>
        (if p.2 = q.2 then ∑ j : Fin 2, A (p.1, j) (q.1, j) else 0) - A p q) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, transposeOutput, Matrix.of_apply, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, apply_ite, star_zero, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  fin_cases b <;> fin_cases e <;> simp [flip, Fin.sum_univ_two]

private theorem flip_adjoint_mul : flipᴴ * flip = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [flip, Matrix.mul_apply, Fin.sum_univ_two]

private theorem lifted_flip_adjoint_mul (d : ℕ) :
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ flip)ᴴ *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ flip) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, flip_adjoint_mul, Matrix.one_kronecker_one]

/-- For a scaled trace-preserving Choi matrix with input marginal `t I`, the
output has positive partial transpose exactly when `t I - A` is positive semidefinite. -/
theorem qubit_ppt_iff_choi_upper {d : ℕ}
    (A : Matrix (Fin d × Fin 2) (Fin d × Fin 2) ℂ) (t : ℂ)
    (htr : ∀ a c, ∑ j : Fin 2, A (a, j) (c, j) = if a = c then t else 0) :
    (transposeOutput A).PosSemidef ↔ (t • (1 : Matrix _ _ ℂ) - A).PosSemidef := by
  let U := (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ flip
  have hred : U * transposeOutput A * Uᴴ = t • (1 : Matrix _ _ ℂ) - A := by
    dsimp only [U]
    rw [qubit_partial_transpose_reduction]
    ext ⟨a, b⟩ ⟨c, e⟩
    by_cases hb : b = e <;> by_cases ha : a = c <;>
      simp [htr, ha, hb, Prod.mk.injEq]
  constructor
  · intro h
    rw [← hred]
    exact h.mul_mul_conjTranspose_same U
  · intro h
    have hU : Uᴴ * U = 1 := lifted_flip_adjoint_mul d
    rw [← hred] at h
    have hh := h.conjTranspose_mul_mul_same U
    have he : Uᴴ * (U * transposeOutput A * Uᴴ) * U =
        (Uᴴ * U) * transposeOutput A * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    rwa [he, hU, Matrix.one_mul, Matrix.mul_one] at hh

#print axioms qubit_partial_transpose_reduction
#print axioms qubit_ppt_iff_choi_upper

end InfoTheory.ClassicalCapacityAttempt
