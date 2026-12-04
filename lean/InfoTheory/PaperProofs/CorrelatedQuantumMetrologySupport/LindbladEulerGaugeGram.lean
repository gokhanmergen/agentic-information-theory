import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerTangent
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladGauge

/-! Exact scaling and limits of the connection and derivative Gram
for the infinitesimal Hermitian Euler gauge. -/

open Filter ContinuousLinearMap
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K]

/-- The Hermitian block matrix of the infinitesimal environment gauge. -/
def lindbladEulerGaugeMatrix (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (δ : ℝ) :
    Matrix (Option K) (Option K) ℂ :=
  Matrix.of fun j k => match j,k with
    | none,none => (δ*h₀:ℝ)
    | none,some l => (Real.sqrt δ:ℂ) * star (a l)
    | some l,none => (Real.sqrt δ:ℂ) * a l
    | some j,some k => η j k

/-- The environment gauge is self-adjoint for every step size. -/
theorem lindbladEulerGaugeMatrix_isHermitian (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ)
    (hη : η.IsHermitian) (δ : ℝ) : (lindbladEulerGaugeMatrix h₀ a η δ).IsHermitian := by
  ext j k
  cases j with
  | none => cases k <;> simp [lindbladEulerGaugeMatrix,Matrix.conjTranspose_apply]
  | some j =>
    cases k with
    | none => simp [lindbladEulerGaugeMatrix,Matrix.conjTranspose_apply]
    | some k =>
      exact congrArg (fun X : Matrix K K ℂ => X j k) hη.eq

/-- One row of the gauged local Kraus derivative, with the explicit
time factor kept outside. -/
def lindbladEulerGaugeRow (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (ω δ : ℝ) : Option K → Matrix S S ℂ :=
  let B := lindbladEulerKraus H J ω δ none
  fun
  | none => ((h₀:ℂ) • 1 + ∑ k, star (a k) • J k) * B - B*H
  | some k => (a k • 1 + ∑ l, η k l • J l) * B - (δ:ℂ) • (J k*B*H)

/-- The row tangent after inserting the scaled environment gauge. -/
def lindbladEulerGaugedDerivative (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (ω δ : ℝ) (k : Option K) : Matrix S S ℂ :=
  Complex.I • (∑ l, lindbladEulerGaugeMatrix h₀ a η δ k l • lindbladEulerKraus H J ω δ l) +
    lindbladEulerKraus H J ω δ k * ((-Complex.I*(δ:ℂ)) • H)

private theorem sq_sqrt_complex (δ : ℝ) (hδ : 0 ≤ δ) :
    (Real.sqrt δ:ℂ) * (Real.sqrt δ:ℂ) = (δ:ℂ) := by
  exact_mod_cast (Real.mul_self_sqrt hδ)

/-- The no-jump tangent has a full time factor. A jump tangent has
only a square-root time factor. -/
theorem lindbladEulerGaugedDerivative_eq_row (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (ω δ : ℝ) (hδ : 0 ≤ δ) (k : Option K) :
    lindbladEulerGaugedDerivative H J h₀ a η ω δ k =
      (Complex.I * (if k.isNone then (δ:ℂ) else (Real.sqrt δ:ℂ))) •
        lindbladEulerGaugeRow H J h₀ a η ω δ k := by
  let B := lindbladEulerKraus H J ω δ none
  have hK (l : K) : lindbladEulerKraus H J ω δ (some l) = (Real.sqrt δ:ℂ) • (J l*B) := rfl
  unfold lindbladEulerGaugedDerivative
  rw [Fintype.sum_option]
  cases k with
  | none =>
    simp only [lindbladEulerGaugeMatrix,Matrix.of_apply,hK,lindbladEulerGaugeRow,Option.isNone_none,if_true,
      Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.sum_mul,Matrix.mul_smul,smul_sub,smul_add,
      smul_smul,Finset.smul_sum,Complex.ofReal_mul]
    have hδ₁ (l : K) : (Real.sqrt δ:ℂ) * star (a l) * (Real.sqrt δ:ℂ) = (δ:ℂ) * star (a l) := by
      rw [mul_right_comm,sq_sqrt_complex δ hδ]
    simp_rw [hδ₁]
    simp [B,neg_mul,neg_smul,sub_eq_add_neg,mul_assoc,mul_left_comm,mul_comm]
  | some k =>
    simp only [lindbladEulerGaugeMatrix,Matrix.of_apply,hK,lindbladEulerGaugeRow,Option.isNone_some,Bool.false_eq_true,ite_false,
      Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.sum_mul,Matrix.mul_smul,smul_sub,smul_add,
      smul_smul,Finset.smul_sum]
    simp [B,neg_mul,neg_smul,sub_eq_add_neg,mul_assoc,mul_left_comm,mul_comm]

/-- Explicit coefficient of δ in the derivative Gram. -/
def lindbladEulerGaugeScaledAlpha (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (ω δ : ℝ) : Matrix S S ℂ :=
  let Q := lindbladEulerGaugeRow H J h₀ a η ω δ
  δ • ((Q none)ᴴ * Q none) + ∑ k, (Q (some k))ᴴ * Q (some k)

/-- Explicit coefficient of δ in the Stinespring connection. -/
def lindbladEulerGaugeScaledBeta (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (ω δ : ℝ) : Matrix S S ℂ :=
  let Q := lindbladEulerGaugeRow H J h₀ a η ω δ
  let B := lindbladEulerKraus H J ω δ none
  (Q none)ᴴ * B + ∑ k, (Q (some k))ᴴ * (J k * B)

private theorem conj_mul_I_ofReal (x : ℝ) : star (Complex.I*(x:ℂ)) = -Complex.I*(x:ℂ) := by simp

/-- The exact finite derivative Gram has a factor of the duration. -/
theorem lindbladEulerGaugedDerivative_gram (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (ω δ : ℝ) (hδ : 0 ≤ δ) :
    let D := lindbladEulerGaugedDerivative H J h₀ a η ω δ
    (∑ k, (D k)ᴴ * D k) = δ • lindbladEulerGaugeScaledAlpha H J h₀ a η ω δ := by
  dsimp only
  have hfactor (x : ℝ) (R : Matrix S S ℂ) :
      ((Complex.I*(x:ℂ)) • R)ᴴ * ((Complex.I*(x:ℂ)) • R) = (x*x) • (Rᴴ*R) := by
    rw [Matrix.conjTranspose_smul,conj_mul_I_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_mul]
    congr 1
    calc
      _ = -(Complex.I^2) * (x:ℂ) * (x:ℂ) := by ring
      _ = _ := by rw [Complex.I_sq]; simp
  simp_rw [lindbladEulerGaugedDerivative_eq_row H J h₀ a η ω δ hδ]
  rw [Fintype.sum_option]
  simp only [Option.isNone_none,Option.isNone_some,if_true,Bool.false_eq_true,ite_false,hfactor,Real.mul_self_sqrt hδ,
    lindbladEulerGaugeScaledAlpha,smul_add,Finset.smul_sum,smul_smul]

/-- The exact finite connection `i W† V` has a factor of the duration. -/
theorem lindbladEulerGaugedDerivative_connection (H : Matrix S S ℂ) (J : K → Matrix S S ℂ)
    (h₀ : ℝ) (a : K → ℂ) (η : Matrix K K ℂ) (ω δ : ℝ) (hδ : 0 ≤ δ) :
    let D := lindbladEulerGaugedDerivative H J h₀ a η ω δ
    Complex.I • (∑ k, (D k)ᴴ * lindbladEulerKraus H J ω δ k) =
      δ • lindbladEulerGaugeScaledBeta H J h₀ a η ω δ := by
  dsimp only
  let B := lindbladEulerKraus H J ω δ none
  have hK (l : K) : lindbladEulerKraus H J ω δ (some l) = (Real.sqrt δ:ℂ) • (J l*B) := rfl
  have hfactor (x y : ℝ) (R T : Matrix S S ℂ) :
      Complex.I • (((Complex.I*(x:ℂ)) • R)ᴴ * ((y:ℂ) • T)) = (x*y) • (Rᴴ*T) := by
    rw [Matrix.conjTranspose_smul,conj_mul_I_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,
      RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_mul]
    congr 1
    calc
      _ = -(Complex.I^2) * (x:ℂ) * (y:ℂ) := by ring
      _ = _ := by rw [Complex.I_sq]; simp
  have hzero (R : Matrix S S ℂ) :
      Complex.I • (((Complex.I*(δ:ℂ)) • R)ᴴ * lindbladEulerKraus H J ω δ none) =
        δ • (Rᴴ*lindbladEulerKraus H J ω δ none) := by
    simpa only [Complex.ofReal_one,one_smul,mul_one] using hfactor δ 1 R B
  simp_rw [lindbladEulerGaugedDerivative_eq_row H J h₀ a η ω δ hδ]
  rw [Fintype.sum_option,smul_add,Finset.smul_sum]
  simp only [Option.isNone_none,Option.isNone_some,if_true,Bool.false_eq_true,ite_false,hzero,hK,hfactor,
    Real.mul_self_sqrt hδ,lindbladEulerGaugeScaledBeta,smul_add,Finset.smul_sum]
  rfl

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
