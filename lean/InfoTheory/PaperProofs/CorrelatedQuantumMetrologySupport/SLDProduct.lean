import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLD

open scoped Matrix ComplexOrder Kronecker

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem trace_sld_mul {ρ A L : Matrix ι ι ℂ} (hL : IsSLD ρ A L) :
    A.trace = (ρ * L).trace := by
  rw [hL.2, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_comm L ρ, smul_eq_mul]
  ring

/-- The SLD of the product tangent can be taken as the sum of local SLDs. -/
theorem product_is_sld {ρ A L : Matrix ι ι ℂ} {σ B M : Matrix κ κ ℂ}
    (hL : IsSLD ρ A L) (hM : IsSLD σ B M) :
    IsSLD (ρ ⊗ₖ σ) (A ⊗ₖ σ + ρ ⊗ₖ B) (L ⊗ₖ 1 + 1 ⊗ₖ M) := by
  constructor
  · change (L ⊗ₖ 1 + 1 ⊗ₖ M)ᴴ = L ⊗ₖ 1 + 1 ⊗ₖ M
    simp [Matrix.conjTranspose_kronecker, hL.1.eq, hM.1.eq]
  · rw [hL.2, hM.2]
    simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.add_kronecker, Matrix.kronecker_add, smul_add]
    abel

/-- SLD information adds for product states with trace-one factors and trace-zero
tangents, with no assumption of full rank. -/
theorem product_sld_information {ρ A L : Matrix ι ι ℂ} {σ B M : Matrix κ κ ℂ}
    (hL : IsSLD ρ A L) (hM : IsSLD σ B M)
    (hρ : ρ.trace = 1) (hσ : σ.trace = 1) (hA : A.trace = 0) (hB : B.trace = 0) :
    sldInformation (ρ ⊗ₖ σ) (L ⊗ₖ 1 + 1 ⊗ₖ M) =
      sldInformation ρ L + sldInformation σ M := by
  have hL0 : (ρ * L).trace = 0 := (trace_sld_mul hL).symm.trans hA
  have hM0 : (σ * M).trace = 0 := (trace_sld_mul hM).symm.trans hB
  simp [sldInformation, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, hρ, hσ, hL0, hM0]

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
