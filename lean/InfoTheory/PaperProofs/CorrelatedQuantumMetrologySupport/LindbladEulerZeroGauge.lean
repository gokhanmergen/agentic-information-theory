import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerTangent

/-! The exact Gram and connection of the ungauged normalized Euler step. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

/-- The Gram matrix of the actual frequency derivatives of the Euler Kraus operators. -/
def lindbladEulerZeroGaugeAlpha (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (ω δ : ℝ) :
    Matrix S S ℂ :=
  ∑ k, (deriv (fun w => lindbladEulerKraus H J w δ k) ω)ᴴ *
    deriv (fun w => lindbladEulerKraus H J w δ k) ω

/-- The connection of the actual Euler Kraus derivatives, with the sign `i W† V`. -/
def lindbladEulerZeroGaugeBeta (H : Matrix S S ℂ) (J : K → Matrix S S ℂ) (ω δ : ℝ) :
    Matrix S S ℂ :=
  Complex.I • ∑ k, (deriv (fun w => lindbladEulerKraus H J w δ k) ω)ᴴ *
    lindbladEulerKraus H J ω δ k

private theorem lindbladEulerKraus_deriv_frequency (H : Matrix S S ℂ)
    (J : K → Matrix S S ℂ) (ω δ : ℝ) (k : Option K) :
    deriv (fun w => lindbladEulerKraus H J w δ k) ω =
      lindbladEulerKraus H J ω δ k * ((-Complex.I * (δ : ℂ)) • H) :=
  (lindbladEulerKraus_hasDerivAt_frequency H J ω δ k).deriv

private theorem signalFactor_adjoint (H : Matrix S S ℂ) (hH : H.IsHermitian) (δ : ℝ) :
    (((-Complex.I * (δ : ℂ)) • H))ᴴ = (Complex.I * (δ : ℂ)) • H := by
  simp [Matrix.conjTranspose_smul, hH.eq]

private theorem lindbladEulerKraus_deriv_gram (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (J : K → Matrix S S ℂ) (ω δ : ℝ) (hδ : 0 ≤ δ) :
    lindbladEulerZeroGaugeAlpha H J ω δ =
      (((-Complex.I * (δ : ℂ)) • H))ᴴ * ((-Complex.I * (δ : ℂ)) • H) := by
  let A : Matrix S S ℂ := (-Complex.I * (δ : ℂ)) • H
  let L := lindbladEulerKraus H J ω δ
  unfold lindbladEulerZeroGaugeAlpha
  simp_rw [lindbladEulerKraus_deriv_frequency, Matrix.conjTranspose_mul]
  change (∑ k, (Aᴴ * (L k)ᴴ) * (L k * A)) = Aᴴ * A
  calc
    _ = Aᴴ * (∑ k, (L k)ᴴ * L k) * A := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [lindbladEulerKraus_complete H hH J ω δ hδ, Matrix.mul_one]

/-- The ungauged Kraus derivative Gram is exactly `δ² H²` for every physical duration. -/
theorem lindbladEulerZeroGaugeAlpha_eq (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (J : K → Matrix S S ℂ) (ω δ : ℝ) (hδ : 0 ≤ δ) :
    lindbladEulerZeroGaugeAlpha H J ω δ = δ ^ 2 • H ^ 2 := by
  rw [lindbladEulerKraus_deriv_gram H hH J ω δ hδ, signalFactor_adjoint H hH,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two H,
    RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  have hc : (Complex.I * (δ : ℂ)) * (-Complex.I * (δ : ℂ)) = (δ : ℂ) ^ 2 := by
    calc
      _ = -(Complex.I ^ 2) * (δ : ℂ) ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; simp
  rw [hc]

/-- The sign in the Stinespring connection gives exactly `-δ H`. -/
theorem lindbladEulerZeroGaugeBeta_eq (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (J : K → Matrix S S ℂ) (ω δ : ℝ) (hδ : 0 ≤ δ) :
    lindbladEulerZeroGaugeBeta H J ω δ = (-δ) • H := by
  let A : Matrix S S ℂ := (-Complex.I * (δ : ℂ)) • H
  let L := lindbladEulerKraus H J ω δ
  have h : (∑ k, (Aᴴ * (L k)ᴴ) * L k) = Aᴴ := by
    simp_rw [Matrix.mul_assoc]
    rw [← Matrix.mul_sum, lindbladEulerKraus_complete H hH J ω δ hδ, Matrix.mul_one]
  unfold lindbladEulerZeroGaugeBeta
  simp_rw [lindbladEulerKraus_deriv_frequency, Matrix.conjTranspose_mul]
  change Complex.I • (∑ k, (Aᴴ * (L k)ᴴ) * L k) = _
  rw [h, show Aᴴ = (Complex.I * (δ : ℂ)) • H from signalFactor_adjoint H hH δ, smul_smul,
    ← mul_assoc, ← pow_two, Complex.I_sq, neg_one_mul,
    RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_neg]

/-- The entire ungauged Euler tangent is parallel to the isometric range. -/
theorem lindbladEulerZeroGaugeGramDifference_eq_zero (H : Matrix S S ℂ) (hH : H.IsHermitian)
    (J : K → Matrix S S ℂ) (ω δ : ℝ) (hδ : 0 ≤ δ) :
    lindbladEulerZeroGaugeAlpha H J ω δ - (lindbladEulerZeroGaugeBeta H J ω δ) ^ 2 = 0 := by
  rw [lindbladEulerZeroGaugeAlpha_eq H hH J ω δ hδ,
    lindbladEulerZeroGaugeBeta_eq H hH J ω δ hδ, pow_two ((-δ) • H), Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, neg_mul_neg, ← pow_two, ← pow_two, sub_self]

end

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerZeroGaugeAlpha_eq,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerZeroGaugeBeta_eq,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladEulerZeroGaugeGramDifference_eq_zero] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
