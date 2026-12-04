import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.DiagonalDephasing
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The Gaussian random-unitary representation of the diagonal channel. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype K]

/-- The standard Gaussian product density on the real coordinate space. -/
def diagonalGaussianDensity (ξ : K → ℝ) : ℝ :=
  ∏ k, gaussianPDFReal 0 1 (ξ k)

theorem diagonalGaussianDensity_formula (ξ : K → ℝ) :
    diagonalGaussianDensity ξ =
      (1 / Real.sqrt (2 * Real.pi)) ^ Fintype.card K *
        Real.exp (-(∑ k, (ξ k)^2) / 2) := by
  unfold diagonalGaussianDensity
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  rw [one_div, ← Finset.sum_div, ← Finset.sum_neg_distrib]

theorem integral_diagonalGaussianDensity : ∫ ξ : K → ℝ, diagonalGaussianDensity ξ = 1 := by
  unfold diagonalGaussianDensity
  rw [integral_fintype_prod_volume_eq_prod]
  simp [integral_gaussianPDFReal_eq_one]

/-- The real diagonal phase before multiplying by `-i`. -/
def diagonalGaussianPhase (h : S → ℝ) (J : K → S → ℝ)
    (ω τ : ℝ) (ξ : K → ℝ) (s : S) : ℝ :=
  ω * τ * h s + Real.sqrt τ * ∑ k, ξ k * J k s

/-- The diagonal entry of the unitary at noise sample `ξ`. -/
def diagonalGaussianUnitaryEntry (h : S → ℝ) (J : K → S → ℝ)
    (ω τ : ℝ) (ξ : K → ℝ) (s : S) : ℂ :=
  Complex.exp (-(diagonalGaussianPhase h J ω τ ξ s : ℂ) * Complex.I)

theorem norm_diagonalGaussianUnitaryEntry (h : S → ℝ) (J : K → S → ℝ)
    (ω τ : ℝ) (ξ : K → ℝ) (s : S) :
    ‖diagonalGaussianUnitaryEntry h J ω τ ξ s‖ = 1 := by
  unfold diagonalGaussianUnitaryEntry
  rw [← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _

set_option maxHeartbeats 800000 in
private theorem integral_gaussianPDFReal_phase (a : ℝ) :
    (∫ x : ℝ, (gaussianPDFReal 0 1 x : ℂ) * Complex.exp ((x * a : ℝ) * Complex.I)) =
      Complex.exp (-(a^2 : ℝ) / 2) := by
  have h := charFun_gaussianReal (μ := (0:ℝ)) (v := (1:NNReal)) a
  rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul one_ne_zero] at h
  simp only [Complex.real_smul, Complex.ofReal_zero, mul_zero, zero_mul,
    NNReal.coe_one, Complex.ofReal_one, one_mul, zero_sub] at h
  calc
    _ = ∫ x : ℝ, (gaussianPDFReal 0 1 x : ℂ) * Complex.exp ((a * x : ℝ) * Complex.I) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [mul_comm x a]
    _ = _ := by push_cast; simpa only [neg_div] using h

private theorem phase_difference_sum (h : S → ℝ) (J : K → S → ℝ)
    (ω τ : ℝ) (ξ : K → ℝ) (s s' : S) :
    -diagonalGaussianPhase h J ω τ ξ s + diagonalGaussianPhase h J ω τ ξ s' =
      -(ω * τ * (h s - h s')) + ∑ k, ξ k * (-(Real.sqrt τ * (J k s-J k s'))) := by
  have hsum : (∑ k, ξ k * (-(Real.sqrt τ * (J k s-J k s')))) =
      -Real.sqrt τ * (∑ k, ξ k * J k s) + Real.sqrt τ * (∑ k, ξ k * J k s') := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  unfold diagonalGaussianPhase
  ring

private theorem gaussian_phase_product (h : S → ℝ) (J : K → S → ℝ)
    (ω τ : ℝ) (ξ : K → ℝ) (s s' : S) :
    diagonalGaussianUnitaryEntry h J ω τ ξ s *
        star (diagonalGaussianUnitaryEntry h J ω τ ξ s') =
      Complex.exp ((-(ω * τ * (h s-h s')) : ℝ) * Complex.I) *
        ∏ k, Complex.exp ((ξ k * (-(Real.sqrt τ * (J k s-J k s'))) : ℝ) * Complex.I) := by
  unfold diagonalGaussianUnitaryEntry
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
    ← Complex.exp_sum, ← Complex.exp_add]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  have hh := congrArg (fun r : ℝ => (r : ℂ) * Complex.I) (phase_difference_sum h J ω τ ξ s s')
  apply congrArg Complex.exp
  push_cast at hh ⊢
  linear_combination hh

/-- The Gaussian expectation of diagonal unitary conjugation is the exact
uncontrolled step, entry by entry, at every nonnegative duration. -/
theorem diagonalGaussian_randomUnitary_apply (h : S → ℝ) (J : K → S → ℝ)
    (ω τ : ℝ) (hτ : 0 ≤ τ) (ρ : Matrix S S ℂ) (s s' : S) :
    (∫ ξ : K → ℝ, (diagonalGaussianDensity ξ : ℂ) *
      (diagonalGaussianUnitaryEntry h J ω τ ξ s * ρ s s' *
        star (diagonalGaussianUnitaryEntry h J ω τ ξ s'))) =
          diagonalDephasingStep h J ω τ ρ s s' := by
  let a (k : K) : ℝ := -(Real.sqrt τ * (J k s - J k s'))
  let c : ℂ := Complex.exp ((-(ω*τ*(h s-h s')) : ℝ) * Complex.I)
  have hfun (ξ : K → ℝ) : (diagonalGaussianDensity ξ : ℂ) *
      (diagonalGaussianUnitaryEntry h J ω τ ξ s * ρ s s' *
        star (diagonalGaussianUnitaryEntry h J ω τ ξ s')) =
      (c*ρ s s') * ∏ k, (gaussianPDFReal 0 1 (ξ k) : ℂ) *
        Complex.exp ((ξ k * a k : ℝ) * Complex.I) := by
    rw [show diagonalGaussianUnitaryEntry h J ω τ ξ s * ρ s s' *
          star (diagonalGaussianUnitaryEntry h J ω τ ξ s') =
        (diagonalGaussianUnitaryEntry h J ω τ ξ s *
          star (diagonalGaussianUnitaryEntry h J ω τ ξ s')) * ρ s s' by ring,
      gaussian_phase_product h J ω τ ξ s s']
    unfold diagonalGaussianDensity a c
    push_cast
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hfun]
  have hproduct := integral_fintype_prod_volume_eq_prod (E := fun _ : K => ℝ)
    (fun k x => (gaussianPDFReal 0 1 x : ℂ) * Complex.exp ((x*a k : ℝ)*Complex.I))
  rw [integral_const_mul, hproduct]
  simp_rw [integral_gaussianPDFReal_phase]
  rw [← Complex.exp_sum]
  have hsum : (∑ k, a k ^ 2) = τ * ∑ k, (J k s - J k s') ^ 2 := by
    simp_rw [a, neg_sq, mul_pow, Real.sq_sqrt hτ, Finset.mul_sum]
  have hcomplex : (∑ k, -(a k ^ 2 : ℝ) / 2 : ℂ) =
      (-(τ * ∑ k, (J k s-J k s')^2) / 2 : ℝ) := by
    calc
      _ = ((∑ k, -(a k ^ 2) / 2 : ℝ) : ℂ) := by push_cast; rfl
      _ = _ := by
        rw [← Finset.sum_div, Finset.sum_neg_distrib, hsum]
  rw [hcomplex, mul_right_comm, ← Complex.exp_add]
  unfold diagonalDephasingStep diagonalDephasingGenerator
  congr 2
  push_cast
  ring

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
