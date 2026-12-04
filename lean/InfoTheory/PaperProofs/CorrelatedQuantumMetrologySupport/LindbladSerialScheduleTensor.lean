import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladOperational

/-! A spectator state factors out of the exact Lindblad semigroup. -/

open ContinuousLinearMap
open scoped BigOperators Kronecker Matrix Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

private theorem intertwining_exp_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] E) (B : F →L[ℝ] F) (C : E →L[ℝ] F)
    (h : ∀ x, C (A x) = B (C x)) (x : E) :
    C (NormedSpace.exp A x) = NormedSpace.exp B (C x) := by
  have hp (n : ℕ) : C ((A ^ n) x) = (B ^ n) (C x) := by
    induction n with
    | zero => rfl
    | succ n hn =>
      rw [pow_succ' A n, pow_succ' B n, mul_apply_eq_comp, mul_apply_eq_comp, h, hn]
  let L := C.comp (ContinuousLinearMap.apply ℝ E x)
  let R := ContinuousLinearMap.apply ℝ F (C x)
  change L (NormedSpace.exp A) = R (NormedSpace.exp B)
  simp only [NormedSpace.exp_eq_tsum ℝ]
  rw [L.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) A),
      R.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) B)]
  exact tsum_congr fun n => by
    rw [L.map_smul, R.map_smul]
    exact congrArg ((↑n.factorial : ℝ)⁻¹ • ·) (hp n)

variable {S T K : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] [Fintype K]

/-- The exact physical Lindblad evolution acts on its active factor even when the
spectator is a general fixed matrix. -/
theorem matrixLindbladEvolution_kronecker_spectator (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (ω τ : ℝ) (x : Matrix S S ℂ) (z : Matrix T T ℂ) :
    matrixLindbladEvolution (H ⊗ₖ (1 : Matrix T T ℂ))
        (fun k => J k ⊗ₖ (1 : Matrix T T ℂ)) ω τ (x ⊗ₖ z) =
      matrixLindbladEvolution H J ω τ x ⊗ₖ z := by
  let C : Matrix S S ℂ →ₗ[ℂ] Matrix (S × T) (S × T) ℂ :=
    (Matrix.kroneckerBilinear (R := ℂ) (α := ℂ)).flip z
  let Cℝ : Matrix S S ℂ →L[ℝ] Matrix (S × T) (S × T) ℂ :=
    (C.restrictScalars ℝ).toContinuousLinearMap
  let lift (A : Matrix S S ℂ) := A ⊗ₖ (1 : Matrix T T ℂ)
  have hmulL (A B : Matrix S S ℂ) : C (A * B) = lift A * C B := by
    change (A * B) ⊗ₖ z = (A ⊗ₖ (1 : Matrix T T ℂ)) * (B ⊗ₖ z)
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hmulR (A B : Matrix S S ℂ) : C (A * B) = C A * lift B := by
    change (A * B) ⊗ₖ z = (A ⊗ₖ z) * (B ⊗ₖ (1 : Matrix T T ℂ))
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hmulI (A B : Matrix S S ℂ) : lift (A * B) = lift A * lift B := by
    dsimp only [lift]
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hstar (A : Matrix S S ℂ) : lift Aᴴ = (lift A)ᴴ := by
    dsimp only [lift]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have hD (A y : Matrix S S ℂ) :
      C (matrixDissipator A y) = matrixDissipator (lift A) (C y) := by
    simp only [matrixDissipator, map_sub, map_smul, map_add]
    rw [hmulR (A * y) Aᴴ, hmulL A y, hmulL (Aᴴ * A) y, hmulR y (Aᴴ * A),
      hmulI, hstar]
  have hG (y : Matrix S S ℂ) :
      C (matrixLindbladian H J ω y) = matrixLindbladian (lift H) (fun k => lift (J k)) ω (C y) := by
    simp only [matrixLindbladian, map_add, map_smul, map_sub, map_sum, hD]
    rw [hmulL H y, hmulR y H]
  have h (y : Matrix S S ℂ) :
      Cℝ ((τ • matrixLindbladianCLM H J ω) y) =
        (τ • matrixLindbladianCLM (lift H) (fun k => lift (J k)) ω) (Cℝ y) := by
    simp only [smul_apply, map_smul, matrixLindbladianCLM_apply]
    exact congrArg (τ • ·) (hG y)
  exact (intertwining_exp_apply _ _ Cℝ h x).symm

end

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.matrixLindbladEvolution_kronecker_spectator] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
