import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLD
import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.QuantumSubadd

open InfoTheory
open scoped Matrix ComplexOrder Kronecker

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

open InfoTheory.PaperProofs.MutualInformationSharpContinuity
variable {n : ℕ}

private noncomputable def diagonalSLD (p : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ((2 / (p i + p j) : ℝ) : ℂ) * B i j

private theorem isSLD_diagonal {p : Fin n → ℝ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.IsHermitian) (hzero : ∀ i j, p i + p j = 0 → B i j = 0) :
    IsSLD (Matrix.diagonal fun i => ((p i : ℝ) : ℂ)) B (diagonalSLD p B) := by
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, diagonalSLD, Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hB.eq
    change (starRingEnd ℂ) (B j i) = B i j at h
    rw [h, add_comm (p j)]
  · ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      diagonalSLD, Matrix.of_apply, smul_eq_mul]
    by_cases h : p i + p j = 0
    · simp [h, hzero i j h]
    · have hcomplex : ((p i : ℂ) + (p j : ℂ)) ≠ 0 := by exact_mod_cast h
      push_cast
      field_simp
      <;> ring

set_option maxHeartbeats 900000 in
/-- Existence of an SLD for any finite-dimensional density matrix and Hermitian tangent
that vanishes on the zero-eigenvalue block. The zero block is the only obstruction
to solving the anticommutator equation, including at singular states. -/
theorem exists_sld_of_zero_eigenblock (ρ : DensityMatrix n) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian)
    (hzero : let h := ρ.posSemidef.isHermitian
      ∀ i j, h.eigenvalues i + h.eigenvalues j = 0 → ((eU h)ᴴ * A * eU h) i j = 0) :
    ∃ L, IsSLD ρ.mat A L := by
  let h := ρ.posSemidef.isHermitian
  let U := eU h
  let B := Uᴴ * A * U
  let p := h.eigenvalues
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => ((p i : ℝ) : ℂ)
  let Y := diagonalSLD p B
  have hU : Uᴴ * U = 1 := eU_conj_mul h
  have hU' : U * Uᴴ = 1 := eU_mul_conj h
  have hρ : ρ.mat = U * D * Uᴴ := spectral_eq h
  have hB : B.IsHermitian := by
    change (Uᴴ * A * U)ᴴ = Uᴴ * A * U
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  have hY : IsSLD D B Y := isSLD_diagonal hB hzero
  refine ⟨U * Y * Uᴴ, ?_, ?_⟩
  · change (U * Y * Uᴴ)ᴴ = U * Y * Uᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hY.1.eq, Matrix.mul_assoc]
  have hA' : U * B * Uᴴ = A := by
    calc
      U * B * Uᴴ = (U * Uᴴ) * A * (U * Uᴴ) := by simp only [B, Matrix.mul_assoc]
      _ = A := by simp [hU']
  calc
    A = U * B * Uᴴ := hA'.symm
    _ = (1 / 2 : ℂ) • (U * (D * Y) * Uᴴ + U * (Y * D) * Uᴴ) := by
      rw [hY.2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    _ = (1 / 2 : ℂ) • (ρ.mat * (U * Y * Uᴴ) + (U * Y * Uᴴ) * ρ.mat) := by
      have hmul (X Z : Matrix (Fin n) (Fin n) ℂ) :
          U * (X * Z) * Uᴴ = (U * X * Uᴴ) * (U * Z * Uᴴ) := by
        calc
          U * (X * Z) * Uᴴ = U * (X * ((Uᴴ * U) * Z)) * Uᴴ := by simp [hU]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hmul D Y, hmul Y D, ← hρ]

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
