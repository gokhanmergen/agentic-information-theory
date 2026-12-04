import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Order
import Lean.Elab.Command

/-! An exactly trace-preserving approximation of a physical Lindblad
step. The common normalization absorbs the Euler loss before each
jump and is a function of the constant Hermitian jump Gram. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

/-- The sum of the physical jump adjoint squares. -/
def lindbladJumpGram (J : K → Matrix S S ℂ) : Matrix S S ℂ :=
  ∑ k, (J k)ᴴ*J k

theorem lindbladJumpGram_posSemidef (J : K → Matrix S S ℂ) :
    (lindbladJumpGram J).PosSemidef := by
  exact Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_conjTranspose_mul_self (J k)

/-- A globally defined spectral inverse square root for the step's
positive normalization. -/
def lindbladStepNormalizer (G : Matrix S S ℂ) (hG : G.PosSemidef) (δ : ℝ) : Matrix S S ℂ :=
  Unitary.conjStarAlgAut ℂ _ hG.isHermitian.eigenvectorUnitary
    (Matrix.diagonal fun i => ((Real.sqrt (1+δ*hG.isHermitian.eigenvalues i))⁻¹ : ℝ))

private theorem stepNormalizer_isHermitian (G : Matrix S S ℂ) (hG : G.PosSemidef) (δ : ℝ) :
    (lindbladStepNormalizer G hG δ).IsHermitian := by
  change star (lindbladStepNormalizer G hG δ) = _
  unfold lindbladStepNormalizer
  rw [← map_star]
  congr 1
  apply Matrix.isHermitian_diagonal_iff.2
  intro i
  exact Complex.conj_ofReal _

/-- The step's normalized identity and jump terms sum exactly to the
trace-preserving identity for every nonnegative step duration. -/
theorem lindbladStepNormalizer_identity (G : Matrix S S ℂ) (hG : G.PosSemidef)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (lindbladStepNormalizer G hG δ)ᴴ *(1+(δ:ℂ) • G)* lindbladStepNormalizer G hG δ=1 := by
  let U := Unitary.conjStarAlgAut ℂ (Matrix S S ℂ) hG.isHermitian.eigenvectorUnitary
  let v := hG.isHermitian.eigenvalues
  let d : S → ℂ := fun i => ((Real.sqrt (1+δ*v i))⁻¹ : ℝ)
  let D := Matrix.diagonal (fun i => (v i:ℂ))
  have hg : G = U D := by
    simpa only [U,D,v,RCLike.ofReal_eq_complex_ofReal,Function.comp_def] using hG.isHermitian.spectral_theorem
  have hC : 1+(δ:ℂ) • G = U (1+(δ:ℂ) • D) := by rw [hg,map_add,map_one,map_smul]
  rw [(stepNormalizer_isHermitian G hG δ).eq,hC]
  change U (Matrix.diagonal d) * U (1+(δ:ℂ) • D) * U (Matrix.diagonal d) = _
  have hDiag : 1+(δ:ℂ) • D = Matrix.diagonal (fun i => (1:ℂ)+(δ:ℂ)*(v i:ℂ)) := by
    ext i j
    by_cases h : i=j <;> simp [D,Matrix.diagonal_apply,h]
  have ha : Matrix.diagonal d * (1+(δ:ℂ) • D) * Matrix.diagonal d = 1 := by
    rw [hDiag,Matrix.diagonal_mul_diagonal',Matrix.diagonal_mul_diagonal']
    ext i j
    by_cases hij : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Pi.mul_apply,d]
      have hv : 0 ≤ v i := hG.eigenvalues_nonneg i
      have hb : 0 < 1+δ*v i := by positivity
      have hs : Real.sqrt (1+δ*v i) ≠ 0 := (Real.sqrt_pos.2 hb).ne'
      norm_cast
      have H := Real.sq_sqrt hb.le
      field_simp
      nlinarith
    · simp [Matrix.diagonal_apply,hij]
  rw [← map_mul,← map_mul,ha,map_one]

/-- The exact signal unitary in one Euler step. -/
def lindbladStepSignalUnitary (H : Matrix S S ℂ) (ω δ : ℝ) : Matrix S S ℂ :=
  NormedSpace.exp ((-Complex.I*(ω:ℂ)*(δ:ℂ)) • H)

theorem lindbladStepSignalUnitary_unitary (H : Matrix S S ℂ) (hH : H.IsHermitian) (ω δ : ℝ) :
    (lindbladStepSignalUnitary H ω δ)ᴴ * lindbladStepSignalUnitary H ω δ=1 := by
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Matrix S S ℂ)
  unfold lindbladStepSignalUnitary
  rw [← Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,hH.eq]
  have h : star (-Complex.I*(ω:ℂ)*(δ:ℂ)) = -(-Complex.I*(ω:ℂ)*(δ:ℂ)) := by
    simp [Complex.star_def]
  rw [h,neg_smul,← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left,
    neg_add_cancel,NormedSpace.exp_zero]

/-- The parameter-dependent, normalized Euler Kraus family. The
normalizer and jumps do not depend on the operating frequency. -/
def lindbladEulerKraus (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (ω δ : ℝ) :
    Option K → Matrix S S ℂ :=
  let B := lindbladStepNormalizer (lindbladJumpGram J) (lindbladJumpGram_posSemidef J) δ *
    lindbladStepSignalUnitary H ω δ
  fun
  | none => B
  | some k => (Real.sqrt δ:ℂ) • (J k*B)

/-- No approximate Kraus identity is assumed. The Euler family
preserves trace exactly. -/
theorem lindbladEulerKraus_complete (H : Matrix S S ℂ) (hH : H.IsHermitian) (J : K → Matrix S S ℂ)
    (ω δ : ℝ) (hδ : 0 ≤ δ) :
    (∑ k, (lindbladEulerKraus H J ω δ k)ᴴ * lindbladEulerKraus H J ω δ k)=1 := by
  let U := lindbladStepSignalUnitary H ω δ
  let G := lindbladJumpGram J
  let A := lindbladStepNormalizer G (lindbladJumpGram_posSemidef J) δ
  let B := A*U
  rw [Fintype.sum_option]
  change Bᴴ*B+∑ k, ((Real.sqrt δ:ℂ) • (J k*B))ᴴ * ((Real.sqrt δ:ℂ) • (J k*B)) = _
  have h (k : K) : ((Real.sqrt δ:ℂ) • (J k*B))ᴴ * ((Real.sqrt δ:ℂ) • (J k*B)) =
      Bᴴ * ((δ:ℂ) • ((J k)ᴴ*J k)) * B := by
    rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.conjTranspose_mul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two]
    have hs : (Real.sqrt δ:ℂ)^2 = (δ:ℂ) := by exact_mod_cast (Real.sq_sqrt hδ)
    rw [hs]
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
  simp_rw [h,← Matrix.sum_mul,← Matrix.mul_sum,← Finset.smul_sum]
  have he : Bᴴ*B+Bᴴ*((δ:ℂ) • G)*B = Uᴴ*(Aᴴ*(1+(δ:ℂ) • G)*A)*U := by
    simp only [B,Matrix.conjTranspose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_assoc]
  change Bᴴ*B+Bᴴ*((δ:ℂ) • G)*B = 1
  rw [he,lindbladStepNormalizer_identity G (lindbladJumpGram_posSemidef J) δ hδ,Matrix.mul_one]
  exact lindbladStepSignalUnitary_unitary H hH ω δ

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladJumpGram_posSemidef,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladStepNormalizer_identity,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladStepSignalUnitary_unitary,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerKraus_complete] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
