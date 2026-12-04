import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringMarginal
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.StinespringTensor
import Mathlib.Analysis.Matrix.Order

/-! Retained-subsystem rows of a tensor product and finite Kraus controls.
The marginal of a dilated control is exactly the original channel, including
when the state is correlated with a carried environment. -/

open InfoTheory
open scoped BigOperators ComplexOrder InnerProductSpace InnerProduct Matrix MatrixOrder TensorProduct

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def tensorRowsLinear :
    EuclideanSpace ℂ ι ⊗[ℂ] E →ₗ[ℂ] PurificationRows ι E :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y => WithLp.toLp 2 fun i => x i • y
          map_add' := fun y z => by ext i; exact smul_add _ _ _
          map_smul' := fun a y => by ext i; exact smul_comm _ _ _ }
      map_add' := fun x z => by ext y i; exact add_smul _ _ _
      map_smul' := fun a x => by ext y i; exact mul_smul _ _ _ }

private theorem tensorRowsLinear_tmul (x : EuclideanSpace ℂ ι) (y : E) (i : ι) :
    tensorRowsLinear (x ⊗ₜ[ℂ] y) i = x i • y := rfl

private theorem tensorRowsLinear_inner
    (x y : EuclideanSpace ℂ ι ⊗[ℂ] E) :
    ⟪tensorRowsLinear x, tensorRowsLinear y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x using TensorProduct.inductionOn with
  | tmul x₁ x₂ =>
    induction y using TensorProduct.inductionOn with
    | tmul y₁ y₂ =>
      simp only [TensorProduct.inner_tmul, PiLp.inner_apply, tensorRowsLinear_tmul,
        inner_smul_left, inner_smul_right, RCLike.inner_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    | add y₁ y₂ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]

/-- Coordinate rows of the actual bipartite tensor product. -/
def tensorRowsIsometry : EuclideanSpace ℂ ι ⊗[ℂ] E →ₗᵢ[ℂ] PurificationRows ι E where
  toLinearMap := tensorRowsLinear
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), tensorRowsLinear_inner]

@[simp] theorem tensorRowsIsometry_tmul (x : EuclideanSpace ℂ ι) (y : E) (i : ι) :
    tensorRowsIsometry (x ⊗ₜ[ℂ] y) i = x i • y :=
  tensorRowsLinear_tmul x y i

/-- Every row family is realized by the corresponding tensor with the standard
orthonormal basis of its retained subsystem. -/
theorem surjective_tensorRowsIsometry :
    Function.Surjective (tensorRowsIsometry (ι := ι) (E := E)) := by
  classical
  intro u
  refine ⟨∑ i, EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ] u i, ?_⟩
  ext j
  change (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : ι => E) j)
    (tensorRowsIsometry (∑ i, EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ] u i)) = u j
  rw [map_sum, map_sum]
  simp [PiLp.single_apply]

/-- Exact isometric identification of joint tensors and their retained rows. -/
def tensorRowsEquiv : EuclideanSpace ℂ ι ⊗[ℂ] E ≃ₗᵢ[ℂ] PurificationRows ι E :=
  LinearIsometryEquiv.ofSurjective tensorRowsIsometry surjective_tensorRowsIsometry

section Finite

variable {d e : ℕ}

/-- Purifying amplitude rows obtained from the positive square root. -/
def squareRootPurification (ρ : DensityMatrix d) :
    PurificationRows (Fin d) (EuclideanSpace ℂ (Fin d)) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => (CFC.sqrt ρ.mat) i j

/-- The square-root purification has exactly the density matrix specified
by the input, including singular states. -/
theorem squareRootPurification_cross (ρ : DensityMatrix d) :
    purificationCross (squareRootPurification ρ) (squareRootPurification ρ) = ρ.mat := by
  let M := CFC.sqrt ρ.mat
  have hM : Mᴴ = M := (CFC.sqrt_nonneg ρ.mat).isSelfAdjoint
  calc
    _ = M * Mᴴ := by
      ext i j
      simp only [purificationCross, Matrix.of_apply, PiLp.inner_apply, squareRootPurification,
        RCLike.inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      apply Finset.sum_congr rfl
      intro k _
      rfl
    _ = _ := by rw [hM]; exact CFC.sqrt_mul_sqrt_self _ ρ.posSemidef.nonneg

/-- The canonical purification of a finite density matrix is normalized. -/
theorem norm_squareRootPurification (ρ : DensityMatrix d) :
    ‖squareRootPurification ρ‖ = 1 := by
  have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M.trace.re)
    (squareRootPurification_cross ρ)
  rw [trace_purificationCross_self, ρ.trace_one] at h
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at h
  nlinarith [norm_nonneg (squareRootPurification ρ)]

/-- The Kraus dilation appends a fresh environment register for the Kraus
index, retaining the prior environment in each new row. -/
def krausPurificationLinear (N : QuantumChannel d e) :
    PurificationRows (Fin d) E →ₗ[ℂ] PurificationRows (Fin e)
      (PurificationRows (Fin N.numKraus) E) where
  toFun u := WithLp.toLp 2 fun i => WithLp.toLp 2 fun k => ∑ j, N.kraus k i j • u j
  map_add' u v := by
    ext i k
    simp [Finset.sum_add_distrib, smul_add]
  map_smul' a u := by
    ext i k
    simp [Finset.smul_sum, smul_smul, mul_comm]

@[simp] theorem krausPurificationLinear_apply (N : QuantumChannel d e)
    (u : PurificationRows (Fin d) E) (i : Fin e) (k : Fin N.numKraus) :
    krausPurificationLinear N u i k = ∑ j, N.kraus k i j • u j := rfl

/-- The unlike-row marginal identity gives the actual Kraus action on the
retained matrix and is valid for arbitrary carried environment vectors. -/
theorem krausPurification_cross (N : QuantumChannel d e)
    (u v : PurificationRows (Fin d) E) :
    purificationCross (krausPurificationLinear N u) (krausPurificationLinear N v) =
      N.applyMat (purificationCross u v) := by
  ext i j
  simp only [purificationCross, Matrix.of_apply, PiLp.inner_apply,
    krausPurificationLinear_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, QuantumChannel.applyMat, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, starRingEnd_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem kraus_trace (N : QuantumChannel d e) (M : Matrix (Fin d) (Fin d) ℂ) :
    (N.applyMat M).trace = M.trace := by
  unfold QuantumChannel.applyMat
  rw [Matrix.trace_sum]
  calc
    _ = ∑ k, (((N.kraus k)ᴴ * N.kraus k) * M).trace := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.trace_mul_comm (N.kraus k * M), Matrix.mul_assoc]
    _ = _ := by
      rw [← Matrix.trace_sum, ← Finset.sum_mul, N.tracePreserving, Matrix.one_mul]

/-- The finite Kraus dilation is isometric on the joint vector. -/
def krausPurificationIsometry (N : QuantumChannel d e) :
    PurificationRows (Fin d) E →ₗᵢ[ℂ] PurificationRows (Fin e)
      (PurificationRows (Fin N.numKraus) E) where
  toLinearMap := krausPurificationLinear N
  norm_map' u := by
    have htr := congrArg (fun M : Matrix (Fin e) (Fin e) ℂ => M.trace)
      (krausPurification_cross N u u)
    rw [kraus_trace] at htr
    rw [trace_purificationCross_self, trace_purificationCross_self] at htr
    have hre := congrArg Complex.re htr
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre

/-- Marginalizing the dilated finite control recovers the same output density
as the physical channel. -/
theorem krausPurificationMarginal (N : QuantumChannel d e)
    (u : PurificationRows (Fin d) E) (hu : ‖u‖ = 1) :
    (purificationMarginal (krausPurificationIsometry N u)
      (by rw [LinearIsometry.norm_map, hu])).mat =
      N.applyMat (purificationMarginal u hu).mat :=
  krausPurification_cross N u u

end Finite
end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
