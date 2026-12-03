import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

noncomputable section

variable {I : Type*} [Fintype I]

/-- The unnormalized Gaussian raw moments. The weights include the factor
`1 / √(2π)` when the zeroth moment is the observation density. -/
def gaussianRawMoment (a w : I → ℝ) (s : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ i, w i * Real.exp (-(y - s * a i) ^ 2 / 2) * a i ^ n

/-- The likelihood-normalized raw moments of the posterior law. -/
def gaussianPosteriorMoment (a w : I → ℝ) (s : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  gaussianRawMoment a w s n y / gaussianRawMoment a w s 0 y

/-- The Gaussian observation density is strictly positive for any nonempty
finite law with positive weights. -/
theorem gaussianRawMoment_zero_pos [Nonempty I] (a w : I → ℝ) (hw : ∀ i, 0 < w i)
    (s y : ℝ) : 0 < gaussianRawMoment a w s 0 y := by
  unfold gaussianRawMoment
  simp only [pow_zero, mul_one]
  exact Finset.sum_pos (fun i _ => mul_pos (hw i) (Real.exp_pos _)) Finset.univ_nonempty

private theorem gaussianRawMoment_hasDerivAt (a w : I → ℝ) (s : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt (gaussianRawMoment a w s n)
      (s * gaussianRawMoment a w s (n+1) y - y * gaussianRawMoment a w s n y) y := by
  unfold gaussianRawMoment
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have hlin : HasDerivAt (fun t => t - s * a i) 1 y := (hasDerivAt_id y).sub_const _
  have h := (((hlin.pow 2).neg.div_const 2).exp.const_mul (w i)).mul_const (a i ^ n)
  convert h using 1
  simp only [Pi.neg_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one]
  rw [pow_succ]
  ring

/-- Differentiation of the normalized raw moments with respect to observation,
using the same `s = √γ` parameter as the paper. -/
theorem gaussianPosteriorMoment_hasDerivAt [Nonempty I] (a w : I → ℝ)
    (hw : ∀ i, 0 < w i) (s : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt (gaussianPosteriorMoment a w s n)
      (s * (gaussianPosteriorMoment a w s (n+1) y -
        gaussianPosteriorMoment a w s 1 y * gaussianPosteriorMoment a w s n y)) y := by
  have h := (gaussianRawMoment_hasDerivAt a w s n y).div
    (gaussianRawMoment_hasDerivAt a w s 0 y) (gaussianRawMoment_zero_pos a w hw s y).ne'
  convert h using 1
  · rfl
  · unfold gaussianPosteriorMoment
    field_simp [(gaussianRawMoment_zero_pos a w hw s y).ne'] <;> ring

/-- The second posterior cumulant (variance), expressed through raw moments. -/
def posteriorVariance (m : ℕ → ℝ) : ℝ := m 2 - (m 1)^2

/-- The third posterior cumulant (third central moment). -/
def posteriorCumulantThree (m : ℕ → ℝ) : ℝ := m 3 - 3 * m 1 * m 2 + 2 * (m 1)^3

/-- The fourth posterior cumulant (fourth central moment minus three times the
variance squared). -/
def posteriorCumulantFour (m : ℕ → ℝ) : ℝ :=
  m 4 - 4 * m 1 * m 3 - 3 * (m 2)^2 + 12 * (m 1)^2 * m 2 - 6 * (m 1)^4

/-- The integrand of the finite Gaussian MMSE identity, density times variance. -/
def finiteMMSEIntegrand (a w : I → ℝ) (s y : ℝ) : ℝ :=
  gaussianRawMoment a w s 0 y * posteriorVariance (fun n => gaussianPosteriorMoment a w s n y)

/-- The finite posterior-variance integrand is smooth on the entire observation axis. -/
theorem finiteMMSEIntegrand_smooth [Nonempty I] (a w : I → ℝ)
    (hw : ∀ i, 0 < w i) (s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (finiteMMSEIntegrand a w s) := by
  have hraw (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (gaussianRawMoment a w s n) := by
    unfold gaussianRawMoment
    apply ContDiff.sum
    intro i _
    exact ((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2 |>.neg.div_const 2 |>.exp))).mul
      contDiff_const
  have hm (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (gaussianPosteriorMoment a w s n) :=
    (hraw n).div (hraw 0) fun y => (gaussianRawMoment_zero_pos a w hw s y).ne'
  exact (hraw 0).mul ((hm 2).sub ((hm 1).pow 2))

/-- Exact second derivative of the finite Gaussian MMSE integrand, Eq. (fpp).
The shape parameter is `s` so that the manuscript's SNR `γ` is `s²`. -/
theorem finiteMMSEIntegrand_secondDerivative [Nonempty I] (a w : I → ℝ)
    (hw : ∀ i, 0 < w i) (s y : ℝ) :
    let m := fun n => gaussianPosteriorMoment a w s n y
    let z := s * m 1 - y
    deriv (deriv (finiteMMSEIntegrand a w s)) y =
      gaussianRawMoment a w s 0 y *
        ((z ^ 2 + s ^ 2 * posteriorVariance m - 1) * posteriorVariance m +
          2 * s * z * posteriorCumulantThree m + s ^ 2 * posteriorCumulantFour m) := by
  dsimp only
  let m (n : ℕ) := gaussianPosteriorMoment a w s n
  let p := gaussianRawMoment a w s 0
  let z : ℝ → ℝ := fun t => s * m 1 t - t
  let k₂ : ℝ → ℝ := fun t => posteriorVariance (fun n => m n t)
  let k₃ : ℝ → ℝ := fun t => posteriorCumulantThree (fun n => m n t)
  let k₄ : ℝ → ℝ := fun t => posteriorCumulantFour (fun n => m n t)
  have hp (t : ℝ) : HasDerivAt p (p t * z t) t := by
    have h := gaussianRawMoment_hasDerivAt a w s 0 t
    convert h using 1
    dsimp [p, z, m, gaussianPosteriorMoment]
    field_simp [(gaussianRawMoment_zero_pos a w hw s t).ne']
  have hm (n : ℕ) (t : ℝ) : HasDerivAt (m n) (s * (m (n+1) t - m 1 t * m n t)) t :=
    gaussianPosteriorMoment_hasDerivAt a w hw s n t
  have hz (t : ℝ) : HasDerivAt z (s ^ 2 * k₂ t - 1) t := by
    convert ((hm 1 t).const_mul s).sub (hasDerivAt_id t) using 1
    · rfl
    · dsimp [k₂, posteriorVariance]
      ring
  have hk₂ (t : ℝ) : HasDerivAt k₂ (s * k₃ t) t := by
    convert (hm 2 t).sub ((hm 1 t).pow 2) using 1
    · rfl
    · dsimp [k₃, posteriorCumulantThree]
      ring
  have hk₃ (t : ℝ) : HasDerivAt k₃ (s * k₄ t) t := by
    convert ((hm 3 t).sub (((hm 1 t).const_mul 3).mul (hm 2 t))).add
      (((hm 1 t).pow 3).const_mul 2) using 1
    · rfl
    · dsimp [k₄, posteriorCumulantFour]
      ring
  have hf (t : ℝ) : HasDerivAt (finiteMMSEIntegrand a w s)
      (p t * (z t * k₂ t + s * k₃ t)) t := by
    convert (hp t).mul (hk₂ t) using 1
    · rfl
    · ring
  have hsecond := (hp y).mul (((hz y).mul (hk₂ y)).add ((hk₃ y).const_mul s))
  have heq : deriv (finiteMMSEIntegrand a w s) =
      fun t => p t * (z t * k₂ t + s * k₃ t) := funext fun t => (hf t).deriv
  rw [heq]
  change deriv (fun t => p t * (z t * k₂ t + s * k₃ t)) y =
    p y * ((z y ^ 2 + s ^ 2 * k₂ y - 1) * k₂ y + 2 * s * z y * k₃ y + s ^ 2 * k₄ y)
  convert hsecond.deriv using 1
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

end

end InfoTheory.PaperProofs.CantorMmseMidpoint
