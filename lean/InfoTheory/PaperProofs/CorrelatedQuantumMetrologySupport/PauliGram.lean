import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.PauliDistance
import Mathlib.Analysis.Matrix.Order

/-! Rate-scaled covariance factors and the Schur–Hadamard kernel in
the physical Pauli model. -/

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {n : ℕ} {KX KY KZ : Type*} [Fintype KX] [Fintype KY] [Fintype KZ]

/-- The columns of the pointwise X–Y products have the Hadamard Gram
matrix of the two transverse spatial factors. -/
def pauliMixedColumns (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) :
    Matrix (Fin n) (KX×KY) ℝ := Matrix.of fun i p => X i p.1*Y i p.2

theorem pauliMixedColumns_gram (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) :
    pauliMixedColumns X Y * (pauliMixedColumns X Y)ᵀ =
      Matrix.hadamard (X*Xᵀ) (Y*Yᵀ) := by
  ext i j
  simp only [pauliMixedColumns,Matrix.hadamard_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem dephasingFactor_zero_iff_gram {K : Type*} [Fintype K]
    (A : Matrix (Fin n) K ℝ) (w : Fin n → ℝ) :
    dephasingFactor A w = 0 ↔ (A*Aᵀ).mulVec w=0 := by
  classical
  have h : Aᴴ = Aᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [← h,Matrix.self_mul_conjTranspose_mulVec_eq_zero,h]
  constructor
  · intro H
    ext k
    have hh : dephasingFactor A w k = 0 := by rw [H]; rfl
    simpa only [dephasingFactor_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Pi.zero_apply] using hh
  · intro H
    ext k
    have hh : (Aᵀ.mulVec w) k = 0 := congrFun H k
    change dephasingFactor A w k = (0 : ℝ)
    simpa only [dephasingFactor_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply] using hh

/-- The combined constraint is exactly the intersection of the two
covariance kernels, including zero ranks. -/
theorem pauliOddColumns_zero_iff (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ)
    (Z : Matrix (Fin n) KZ ℝ) (w : Fin n → ℝ) :
    dephasingFactor (pauliOddColumns X Y Z) w = 0 ↔
      (Z*Zᵀ).mulVec w=0 ∧ (Matrix.hadamard (X*Xᵀ) (Y*Yᵀ)).mulVec w=0 := by
  rw [← pauliMixedColumns_gram,← dephasingFactor_zero_iff_gram,← dephasingFactor_zero_iff_gram]
  have hZ (k : KZ) : dephasingFactor (pauliOddColumns X Y Z) w (Sum.inl k) =
      dephasingFactor Z w k := rfl
  have hXY (k : KX × KY) : dephasingFactor (pauliOddColumns X Y Z) w (Sum.inr k) =
      dephasingFactor (pauliMixedColumns X Y) w k := rfl
  constructor
  · intro h
    constructor <;> ext k
    · rw [← hZ,h]; rfl
    · rw [← hXY,h]; rfl
  · rintro ⟨hz,hxy⟩
    ext k
    rcases k with k|k
    · rw [hZ,hz]; rfl
    · rw [hXY,hxy]; rfl

private theorem pauliFactor_scaled_gram {K : Type*} [Fintype K]
    (A : Matrix (Fin n) K ℝ) (γ : ℝ) (hγ : 0 ≤ γ) :
    (Real.sqrt γ • A) * (Real.sqrt γ • A)ᵀ = γ • (A*Aᵀ) := by
  rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two,Real.sq_sqrt hγ]

private theorem pauli_hadamard_scaling (A B : Matrix (Fin n) (Fin n) ℝ) (γX γY : ℝ) :
    Matrix.hadamard (γX • A) (γY • B) = (γX*γY) • Matrix.hadamard A B := by
  ext i j
  simp only [Matrix.hadamard_apply,Matrix.smul_apply,smul_eq_mul]
  ring

/-- Every real positive semidefinite covariance has a real factor
in every finite probe dimension, including rank zero. -/
theorem realCovariance_has_factor (σ : Matrix (Fin n) (Fin n) ℝ) (hσ : σ.PosSemidef) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, σ=A*Aᵀ := by
  let A := CFC.sqrt σ
  have hnonneg : 0 ≤ A := CFC.sqrt_nonneg σ
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hnonneg
  have ht : Aᵀ = A := hA.isHermitian.isSymm.eq
  refine ⟨A,?_⟩
  rw [ht,← pow_two]
  exact (CFC.sq_sqrt σ (Matrix.nonneg_iff_posSemidef.mpr hσ)).symm

/-- With `√γ` absorbed into each jump column, the two constraints
are exactly those of the manuscript. -/
theorem pauliOddColumns_scaled_zero_iff
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ) (Z : Matrix (Fin n) KZ ℝ)
    (γX γY γZ : ℝ) (hX : 0 ≤ γX) (hY : 0 ≤ γY) (hZ : 0 ≤ γZ) (w : Fin n → ℝ) :
    dephasingFactor (pauliOddColumns (Real.sqrt γX • X) (Real.sqrt γY • Y) (Real.sqrt γZ • Z)) w=0 ↔
      (γZ • (Z*Zᵀ)).mulVec w=0 ∧
        ((γX*γY) • Matrix.hadamard (X*Xᵀ) (Y*Yᵀ)).mulVec w=0 := by
  rw [pauliOddColumns_zero_iff,pauliFactor_scaled_gram _ _ hX,pauliFactor_scaled_gram _ _ hY,
    pauliFactor_scaled_gram _ _ hZ,pauli_hadamard_scaling]

/-- The paper's sole transverse covariance constraint is equivalent to
each scaled on-site X–Y error overlap vanishing on the box direction. -/
theorem pauliMixed_scaled_kernel_iff_overlaps
    (X : Matrix (Fin n) KX ℝ) (Y : Matrix (Fin n) KY ℝ)
    (γX γY : ℝ) (hX : 0 ≤ γX) (hY : 0 ≤ γY) (w : Fin n → ℝ) :
    ((γX*γY) • Matrix.hadamard (X*Xᵀ) (Y*Yᵀ)).mulVec w = 0 ↔
      ∀ (k : KX) (l : KY), ∑ i, (Real.sqrt γX*X i k)*(Real.sqrt γY*Y i l)*w i = 0 := by
  let U := Real.sqrt γX • X
  let V := Real.sqrt γY • Y
  have hGram : Matrix.hadamard (U*Uᵀ) (V*Vᵀ) =
      (γX*γY) • Matrix.hadamard (X*Xᵀ) (Y*Yᵀ) := by
    rw [pauliFactor_scaled_gram _ _ hX,pauliFactor_scaled_gram _ _ hY,pauli_hadamard_scaling]
  rw [← hGram,← pauliMixedColumns_gram,← dephasingFactor_zero_iff_gram]
  constructor
  · intro h k l
    have H := congrArg (fun v : EuclideanSpace ℝ (KX×KY) => v (k,l)) h
    simpa [dephasingFactor_apply,pauliMixedColumns,U,V] using H
  · intro h
    ext ⟨k,l⟩
    change dephasingFactor (pauliMixedColumns U V) w (k,l) = (0:ℝ)
    simpa [dephasingFactor_apply,pauliMixedColumns,U,V] using h k l


end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
