import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLDSpectral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open InfoTheory
open scoped BigOperators ComplexOrder Matrix Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

open InfoTheory.PaperProofs.MutualInformationSharpContinuity

variable {n : ℕ}
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private theorem tangent_isHermitian (ρ : ℝ → DensityMatrix n) (t : ℝ) {A : Mat n}
    (hA : ∀ i j, HasDerivAt (fun s => (ρ s).mat i j) (A i j) t) :
    A.IsHermitian := by
  ext i j
  change star (A j i) = A i j
  let conj : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have hd : HasDerivAt (fun s => star ((ρ s).mat j i)) (star (A j i)) t := by
    simpa [conj, Complex.star_def, Function.comp_def] using
      conj.hasFDerivAt.comp_hasDerivAt t (hA j i)
  have heq : (fun s => star ((ρ s).mat j i)) = (fun s => (ρ s).mat i j) := by
    funext s
    simpa only [Matrix.conjTranspose_apply] using
      congrArg (fun M : Mat n => M i j) (ρ s).posSemidef.isHermitian.eq
  rw [heq] at hd
  exact hd.unique (hA i j)

private theorem quadratic_hasDerivAt (ρ : ℝ → DensityMatrix n) (t : ℝ) {A : Mat n}
    (hA : ∀ i j, HasDerivAt (fun s => (ρ s).mat i j) (A i j) t)
    (v : Fin n → ℂ) :
    HasDerivAt (fun s => star v ⬝ᵥ ((ρ s).mat *ᵥ v)) (star v ⬝ᵥ (A *ᵥ v)) t := by
  simp only [dotProduct, Matrix.mulVec]
  apply HasDerivAt.fun_sum
  intro i _
  have hd : HasDerivAt (fun s => ∑ j, (ρ s).mat i j * v j) (∑ j, A i j * v j) t := by
    apply HasDerivAt.fun_sum
    intro j _
    simpa [smul_eq_mul, mul_comm] using (hA i j).fun_const_smul (v j)
  simpa [smul_eq_mul] using hd.fun_const_smul ((star v) i)

private theorem quadratic_tangent_eq_zero (ρ : ℝ → DensityMatrix n) (t : ℝ) {A : Mat n}
    (hA : ∀ i j, HasDerivAt (fun s => (ρ s).mat i j) (A i j) t)
    (hHerm : A.IsHermitian) (v : Fin n → ℂ) (hv : (ρ t).mat *ᵥ v = 0) :
    star v ⬝ᵥ (A *ᵥ v) = 0 := by
  let f := fun s => (star v ⬝ᵥ ((ρ s).mat *ᵥ v)).re
  have hft : f t = 0 := by simp [f, hv]
  have hmin : IsLocalMin f t := by
    change ∀ᶠ s in 𝓝 t, f t ≤ f s
    exact Filter.Eventually.of_forall fun s => by
      rw [hft]
      exact (Complex.le_def.mp ((ρ s).posSemidef.dotProduct_mulVec_nonneg v)).1
  have hd : HasDerivAt f (star v ⬝ᵥ (A *ᵥ v)).re t := by
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (quadratic_hasDerivAt ρ t hA v)
  have hr := hmin.hasDerivAt_eq_zero hd
  have hi := congrArg Complex.im (hHerm.star_dotProduct_mulVec_comm v v)
  simp only [Complex.star_def, Complex.conj_im] at hi
  exact Complex.ext (by simpa using hr) (by simp only [Complex.zero_im]; linarith)

/-- For a two-sided differentiable density-state path, the tangent vanishes on
the state kernel block. The proof uses a scalar minimum for every kernel
quadratic form, without differentiating the eigenvectors. The SLD convention is
Braunstein–Caves, Phys. Rev. Lett. 72 (1994), p. 3441, equations (15) and (21)–(23). -/
theorem tangent_zero_eigenblock_of_densityPath (ρ : ℝ → DensityMatrix n) (t : ℝ)
    {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, HasDerivAt (fun s => (ρ s).mat i j) (A i j) t) :
    let h := (ρ t).posSemidef.isHermitian
    ∀ i j, h.eigenvalues i + h.eigenvalues j = 0 → ((eU h)ᴴ * A * eU h) i j = 0 := by
  classical
  let h := (ρ t).posSemidef.isHermitian
  let U := eU h
  let p := h.eigenvalues
  let D : Mat n := Matrix.diagonal fun i => (p i : ℂ)
  let P : Mat n := Matrix.diagonal fun i => if p i = 0 then 1 else 0
  let C := U * P
  let B := Cᴴ * A * C
  have hDP : D * P = 0 := by
    change Matrix.diagonal (fun i => (p i : ℂ)) *
      Matrix.diagonal (fun i => if p i = 0 then 1 else 0) = 0
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : p i = 0 <;> simp [hi]
    · simp [hij]
  have hP : P.IsHermitian := by
    change Pᴴ = P
    dsimp only [P]
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : p i = 0 <;> simp [hi]
  have hρC : (ρ t).mat * C = 0 := by
    rw [show (ρ t).mat = U * D * Uᴴ from spectral_eq h]
    calc
      (U * D * Uᴴ) * C = U * (D * ((Uᴴ * U) * P)) := by
        simp only [C, Matrix.mul_assoc]
      _ = 0 := by simp [U, eU_conj_mul h, hDP]
  have hHerm := tangent_isHermitian ρ t hA
  have hBform (x : Fin n → ℂ) : star x ⬝ᵥ (B *ᵥ x) = 0 := by
    have hx : (ρ t).mat *ᵥ (C *ᵥ x) = 0 := by
      rw [Matrix.mulVec_mulVec, hρC, Matrix.zero_mulVec]
    have hzero := quadratic_tangent_eq_zero ρ t hA hHerm (C *ᵥ x) hx
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec] at hzero
    simpa [B, Matrix.mul_assoc] using hzero
  have hB : B.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_conjTranspose_mul_mul C hHerm)
    (fun x => by rw [hBform])
  have hBzero : B = 0 := by
    ext i j
    have hx := (hB.dotProduct_mulVec_zero_iff (x := Pi.single j 1)).mp (hBform (Pi.single j 1))
    simpa [Matrix.mulVec_single_one] using congrFun hx i
  change ∀ i j, p i + p j = 0 → (Uᴴ * A * U) i j = 0
  intro i j hij
  have hi₀ : 0 ≤ p i := (ρ t).posSemidef.eigenvalues_nonneg i
  have hj₀ : 0 ≤ p j := (ρ t).posSemidef.eigenvalues_nonneg j
  have hi : p i = 0 := by linarith
  have hj : p j = 0 := by linarith
  have hB' : B = P * (Uᴴ * A * U) * P := by
    simp only [B, C, Matrix.conjTranspose_mul, hP.eq, Matrix.mul_assoc]
  have hzero := congrArg (fun M : Mat n => M i j) (hB'.symm.trans hBzero)
  simpa [P, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj] using hzero

/-- The symmetric logarithmic derivative exists at every point where a
two-sided density-state path is entrywise differentiable, including at singular
states. Its operator equation uses the factor one half. -/
theorem exists_sld_of_density_derivative (ρ : ℝ → DensityMatrix n) (t : ℝ)
    {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, HasDerivAt (fun s => (ρ s).mat i j) (A i j) t) :
    ∃ L, IsSLD (ρ t).mat A L :=
  exists_sld_of_zero_eigenblock (ρ t) A (tangent_isHermitian ρ t hA)
    (tangent_zero_eigenblock_of_densityPath ρ t hA)

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
